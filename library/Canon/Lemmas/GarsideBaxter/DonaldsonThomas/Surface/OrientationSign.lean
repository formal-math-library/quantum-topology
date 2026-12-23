/-
Homeomorphisms that preserve the homological orientation lift to symmetries of the cyclic order.
-/
import Canon.Lemmas.FareySet.SymmetryLifts
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.DrawingDegree
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Topology.LocalSignComp
import Canon.TopManifold.OrientationPreserving

/-!
# Lifts of homeomorphisms that preserve a homological orientation

A homeomorphism `h` of a compact surface `M` that preserves an orientation in singular homology
lifts to homeomorphisms of the universal cover of `M ∖ P`.  In a drawing `d` of the cover in the
disc, the part `W` over the interior of `M` is open and connected, and `W → M` has one degree `a`
on `W`, as this is locally constant.  The lift is drawn as a map `κ` of `W`, and the degree is
again `a` after composition with `κ`; so `κ` preserves orientation and the lift preserves the
cyclic order of the cusps.

## Main results

* `GarsideBaxter.DonaldsonThomas.localSign_lift_eq`: the lift keeps the local signs.
* `GarsideBaxter.DonaldsonThomas.sbtw_map_iff_of_preservesOn`: it preserves the cyclic order.
-/

open AlgebraicTopology CategoryTheory Set Metric Filter Topology TopManifold

universe u

namespace GarsideBaxter.DonaldsonThomas

variable {M : Type u} [TopologicalSpace M]

/-- A map that preserves an orientation on the whole surface carries its values to each other. -/
theorem exists_map_interior_of_preservesOn {o : TopManifold.Orientation 2 M} {h : M ≃ₜ M}
    (ho : o.PreservesOn o h univ) :
    ∃ (h₀ : ↥(manifoldInterior 2 M) → ↥(manifoldInterior 2 M)) (hc : Continuous h₀)
      (hi : Function.Injective h₀), (∀ x, (h₀ x : M) = h x) ∧
      ∀ x, (homologyAlong.map ℤ h₀ hc hi x 2).hom (o.toFun x).val = (o.toFun (h₀ x)).val := by
  obtain ⟨hm, hc', hi', hα⟩ := ho
  have hu : ∀ x : ↥(manifoldInterior 2 M), (x : M) ∈ interior (univ : Set M) := fun x => by
    simp
  refine ⟨fun x => ⟨h x, hm x (hu x)⟩,
    (h.continuous.comp continuous_subtype_val).subtype_mk _,
    fun x y hxy => Subtype.ext (h.injective (congrArg Subtype.val hxy)), fun _ => rfl, fun x => ?_⟩
  obtain ⟨α, h1, h2⟩ := hα ⟨x, hu x⟩
  rw [← h1]
  exact (homologyAlong.map_map ℤ _ continuous_subtype_val Subtype.val_injective _ _ _ _ 2
    α).trans h2

variable {g₀ b : ℕ} {P : Finset M} {o : TopManifold.Orientation 2 M} {h : M ≃ₜ M}
  {E : Type*} [TopologicalSpace E] [PreconnectedSpace E] {p : E → ↥((P : Set M)ᶜ)}
  {d : E → ℂ} {Ψ : E ≃ₜ E}

/-- A lift of a homeomorphism that preserves the homological orientation keeps the local signs of
parametrisations in a drawing of the cover in the plane. -/
theorem localSign_lift_eq (hM : Surface.IsOfType M g₀ b 0) (ho : o.PreservesOn o h univ)
    (hp : IsLocalHomeomorph p) (hd : Continuous d) (hdi : Function.Injective d)
    (hΨ : ∀ e, (p (Ψ e) : M) = h (p e)) {g : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hgc : ContinuousOn g U) (hgi : InjOn g U) {w : ℂ} (hw : w ∈ U) :
    Complex.localSign (fun z => d (Ψ (g z))) w = Complex.localSign (fun z => d (g z)) w := by
  have hman := hM.isTopologicalManifold
  have : T2Space M := hman.2.1
  have : Nonempty E := ⟨g w⟩
  obtain ⟨h₀, h₀c, h₀i, h₀h, h₀μ⟩ := exists_map_interior_of_preservesOn ho
  obtain ⟨ν, hνc, hνgen, hνsign⟩ := exists_planeFamily.{u}
  have hμgen : ∀ x, Submodule.span ℤ {(o.toFun x).val} = ⊤ := fun x => (o.toFun x).span_eq_top
  set I := {x | (p x : M) ∈ manifoldInterior 2 M}
  have hgI : g w ∈ I := apply_mem_manifoldInterior hp hd hdi hU hgc hgi hw
  have hΨI : ∀ x ∈ I, Ψ x ∈ I := fun x hx => by
    show (p (Ψ x) : M) ∈ manifoldInterior 2 M
    rw [hΨ, ← h₀h ⟨_, hx⟩]
    exact (h₀ ⟨_, hx⟩).2
  -- the drawing of the part over the interior and its inverse
  set W := d '' I
  have hW : IsOpen W := isOpen_image_drawing hM hp hd hdi (isOpen_over_interior hM hp) subset_rfl
  set inv := Function.invFun d
  have hinv : ∀ x, inv (d x) = x := Function.leftInverse_invFun hdi
  have hinvW : ∀ z ∈ W, inv z ∈ I ∧ d (inv z) = z := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hinv]
    exact ⟨hx, rfl⟩
  have hinvc : ContinuousOn inv W := continuousOn_invFun_drawing hM hp hd hdi
  set κ : ℂ → ℂ := fun z => d (Ψ (inv z))
  have hκc : ContinuousOn κ W := (hd.comp Ψ.continuous).comp_continuousOn hinvc
  have hκi : InjOn κ W := fun z hz z' hz' hzz => by
    rw [← (hinvW z hz).2, Ψ.injective (hdi hzz), (hinvW z' hz').2]
  have hκW : ∀ z ∈ W, κ z ∈ W := fun z hz => ⟨_, hΨI _ (hinvW z hz).1, rfl⟩
  suffices key : ∀ z ∈ W, IsOrientationPreservingAt κ z by
    have hfun : (fun z => d (Ψ (g z))) = κ ∘ fun z => d (g z) :=
      funext fun z => by simp [κ, hinv]
    rw [hfun, Complex.localSign_comp (g := fun z => d (g z)) hU (hd.comp_continuousOn hgc)
      (fun x hx y hy hxy => hgi hx hy (hdi hxy)) hW hκc hκi hw (mem_image_of_mem d hgI)]
    simp [Complex.localSign, if_pos (key _ (mem_image_of_mem d hgI))]
  -- the surface parametrised by the drawing, in the universe of the surface
  classical
  set Wu : Set (ULift.{u} ℂ) := ULift.down ⁻¹' W
  have hWu : IsOpen Wu := hW.preimage continuous_uliftDown
  set q : ULift.{u} ℂ → ↥(manifoldInterior 2 M) := fun z =>
    if hz : (p (inv z.down) : M) ∈ manifoldInterior 2 M then ⟨_, hz⟩ else ⟨_, hgI⟩
  have hq : ∀ z ∈ Wu, (q z : M) = p (inv z.down) := fun z hz => by
    simp only [q, dif_pos (show (p (inv z.down) : M) ∈ manifoldInterior 2 M from (hinvW _ hz).1)]
  have hqκ : ∀ z ∈ Wu, q ⟨κ z.down⟩ = h₀ (q z) := fun z hz => Subtype.ext <| by
    rw [h₀h, hq z hz, hq ⟨κ z.down⟩ (hκW _ hz)]
    show (p (inv (d (Ψ (inv z.down)))) : M) = h (p (inv z.down))
    rw [hinv, hΨ]
  have hsmall : ∀ {B B' : Set (ULift.{u} ℂ)}, IsOpen B' → B' ⊆ B →
      IsOpenEmbedding (B.domRestrict q) → IsOpenEmbedding (B'.domRestrict q) :=
    fun {B B'} hB' hBB hemb => hemb.comp
      ⟨IsEmbedding.inclusion hBB, by
        rw [Set.range_inclusion]
        exact hB'.preimage continuous_subtype_val⟩
  obtain ⟨a, ha⟩ := exists_drawing_degree hM o hp hd hdi hνc hq
  choose r hr hrW hemb hadeg using ha
  intro z₀ hz₀
  set z : ULift.{u} ℂ := ⟨z₀⟩
  have hz : z ∈ Wu := hz₀
  set K : ULift.{u} ℂ → ULift.{u} ℂ := fun x => ⟨κ x.down⟩
  have hKc : ContinuousOn K Wu :=
    continuous_uliftUp.comp_continuousOn (hκc.comp continuous_uliftDown.continuousOn fun x hx => hx)
  have hKz : K z ∈ Wu := hκW _ hz₀
  set B := ball z (r z hz) ∩ K ⁻¹' ball (K z) (r (K z) hKz)
  have hBo : IsOpen B := (hKc.mono (hrW z hz)).isOpen_inter_preimage isOpen_ball isOpen_ball
  have hzB : z ∈ B := ⟨mem_ball_self (hr _ _), mem_ball_self (hr _ _)⟩
  have hdeg : HasDegree ν (fun x => (o.toFun x).val) (fun x => h₀ (q x)) B a := by
    obtain ⟨hc, hi, hB⟩ := (hadeg z hz).mono (V' := B) inter_subset_left
    refine ⟨h₀c.comp hc, h₀i.comp hi, fun v α hα => ?_⟩
    refine ((homologyAlong.map_map ℤ _ hc hi h₀ h₀c h₀i v 2 α).symm).trans ?_
    rw [hB v α hα, map_zsmul, h₀μ]
    rfl
  exact HasDegree.isOrientationPreservingAt hνsign (hadeg (K z) hKz) hdeg
    hμgen isOpen_ball (hemb (K z) hKz) hνgen hBo
    (fun v => ⟨K v, v.2.2⟩)
    (((hKc.mono fun x hx => hrW z hz hx.1).domRestrict).subtype_mk _)
    (fun x y hxy => Subtype.ext (ULift.ext _ _ (hκi (hrW z hz x.2.1) (hrW z hz y.2.1)
      (congrArg (fun v : ↥(ball (K z) (r (K z) hKz)) => v.1.down) hxy))))
    (fun _ => rfl) (fun v => (hqκ _ (hrW z hz v.2.1)).symm) ⟨z, hzB⟩

omit [PreconnectedSpace E] in
/-- **A lift of a homeomorphism that preserves the homological orientation preserves the cyclic
order of the cusps.** -/
theorem sbtw_map_iff_of_preservesOn (hM : Surface.IsOfType M g₀ b 0)
    (ho : o.PreservesOn o h univ) {C ι G : Type*} [Group G] [CircularOrder C] [MulAction G C]
    [MulAction G E] [SimplyConnectedSpace E] {cusp : C → Filter E}
    (T : FareySet.IdealTriangulation G p cusp ι) (hΨ : ∀ e, (p (Ψ e) : M) = h (p e))
    {φ : Equiv.Perm C} (hφ : ∀ c, Filter.map Ψ (cusp c) = cusp (φ c)) (a b c : C) :
    sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c := by
  obtain ⟨d, θ, hd, hdi, hlt, hlim, hθ⟩ := T.exists_disc
  exact FareySet.IdealTriangulation.sbtw_map_iff_of_localSign T hd hdi hlt hlim hθ hφ
    (fun _ _ hU hgc hgi _ hw => localSign_lift_eq hM ho
      T.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph hd hdi hΨ hU hgc hgi hw) a b c

end GarsideBaxter.DonaldsonThomas
