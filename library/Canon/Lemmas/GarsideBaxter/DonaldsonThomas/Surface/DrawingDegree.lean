/-
The degree of a cover of a surface read in a drawing of the cover in the plane.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.InteriorCover
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.LocalDegree
import Canon.Lemmas.Surface.TypeBoundary
import Canon.TopManifold.Orientation

/-!
# The degree of a drawn cover

Let `p : E → M ∖ P` be a local homeomorphism from a connected space onto a part of a compact
surface `M` with an orientation in singular homology, and let `d` draw `E` in the plane.  The
part `I` of `E` over the interior of `M` is open and connected, so is its drawing `W`, and the
map `W → M` has one degree on small balls of `W`, as the degree is locally constant.

## Main results

* `GarsideBaxter.DonaldsonThomas.isOpen_image_drawing`: an open part over the interior is drawn
  as an open set.
* `GarsideBaxter.DonaldsonThomas.exists_drawing_degree`: the degree.
-/

open AlgebraicTopology CategoryTheory Set Metric Filter Topology TopManifold

universe u

namespace GarsideBaxter.DonaldsonThomas

variable {M : Type u} [TopologicalSpace M] {g₀ b : ℕ} {P : Finset M}
  {E : Type*} [TopologicalSpace E] {p : E → ↥((P : Set M)ᶜ)} {d : E → ℂ}

/-- The values of an orientation form a locally consistent family of the interior. -/
theorem isLocallyConsistent_orientation {n : ℕ} (o : TopManifold.Orientation n M) :
    IsLocallyConsistent ℤ n fun x => (o.toFun x).val := by
  intro x
  obtain ⟨e, hx, ht, r, hr, μB, -, hμ⟩ := o.locally_consistent x
  refine ⟨e.symm '' ball (e x) r, e.symm.isOpen_image_of_subset_source isOpen_ball ?_,
    ⟨e x, mem_ball_self hr, e.left_inv hx⟩, μB, hμ⟩
  simp [ht]

/-- The points over the interior form an open set. -/
theorem isOpen_over_interior (hM : Surface.IsOfType M g₀ b 0) (hp : IsLocalHomeomorph p) :
    IsOpen {x | (p x : M) ∈ manifoldInterior 2 M} := by
  have hman := hM.isTopologicalManifold
  have : T2Space M := hman.2.1
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨σ, hxσ, hσ⟩ := exists_parametrisation hman hp hx
  exact mem_of_superset (σ.open_target.mem_nhds hxσ) hσ

/-- An open set of points over the interior is drawn as an open set. -/
theorem isOpen_image_drawing (hM : Surface.IsOfType M g₀ b 0) (hp : IsLocalHomeomorph p)
    (hd : Continuous d) (hdi : Function.Injective d) {O : Set E} (hO : IsOpen O)
    (hOI : O ⊆ {x | (p x : M) ∈ manifoldInterior 2 M}) : IsOpen (d '' O) := by
  have hman := hM.isTopologicalManifold
  have : T2Space M := hman.2.1
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨σ, heσ, -⟩ := exists_parametrisation hman hp (hOI he)
  have hS : IsOpen (σ.source ∩ σ ⁻¹' O) := σ.isOpen_inter_preimage hO
  have himg := Complex.isOpen_image_of_continuousOn_of_injOn hS
    (hd.comp_continuousOn (σ.continuousOn.mono inter_subset_left))
    fun x hx y hy hxy => σ.injOn hx.1 hy.1 (hdi hxy)
  refine mem_of_superset (himg.mem_nhds ⟨σ.symm e, ⟨σ.map_target heσ, ?_⟩, ?_⟩) ?_
  · rwa [mem_preimage, σ.right_inv heσ]
  · rw [Function.comp_apply, σ.right_inv heσ]
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem d hx.2

/-- The inverse of a drawing is continuous on the drawing of the points over the interior. -/
theorem continuousOn_invFun_drawing [Nonempty E] (hM : Surface.IsOfType M g₀ b 0)
    (hp : IsLocalHomeomorph p) (hd : Continuous d) (hdi : Function.Injective d) :
    ContinuousOn (Function.invFun d) (d '' {x | (p x : M) ∈ manifoldInterior 2 M}) := by
  set I := {x | (p x : M) ∈ manifoldInterior 2 M}
  have hinv : ∀ x, Function.invFun d (d x) = x := Function.leftInverse_invFun hdi
  rw [continuousOn_open_iff (isOpen_image_drawing hM hp hd hdi (isOpen_over_interior hM hp)
    subset_rfl)]
  intro O hO
  have e : d '' I ∩ Function.invFun d ⁻¹' O = d '' (O ∩ I) := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hzO⟩
      rw [mem_preimage, hinv] at hzO
      exact mem_image_of_mem d ⟨hzO, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem d hx.2, by rw [mem_preimage, hinv]; exact hx.1⟩
  rw [e]
  exact isOpen_image_drawing hM hp hd hdi (hO.inter (isOpen_over_interior hM hp)) inter_subset_right

/-- **The degree of a drawn cover.**  Let `Wu` be the drawing of the points over the interior,
taken in the universe of `M`, and `q` the map `Wu → M`.  Near every point of `Wu` the map `q` is
an open embedding, and of one and the same degree. -/
theorem exists_drawing_degree [PreconnectedSpace E] [Nonempty E]
    (hM : Surface.IsOfType M g₀ b 0) (o : TopManifold.Orientation 2 M) (hp : IsLocalHomeomorph p)
    (hd : Continuous d) (hdi : Function.Injective d)
    {ν : ∀ c : ULift.{u} ℂ, homologyAlong ℤ ({c} : Set (ULift.{u} ℂ)) 2}
    (hνc : IsLocallyConsistent ℤ 2 ν) {q : ULift.{u} ℂ → ↥(manifoldInterior 2 M)}
    (hq : ∀ z : ULift.{u} ℂ, z.down ∈ d '' {x | (p x : M) ∈ manifoldInterior 2 M} →
      (q z : M) = p (Function.invFun d z.down)) :
    ∃ a, ∀ z : ULift.{u} ℂ, z.down ∈ d '' {x | (p x : M) ∈ manifoldInterior 2 M} →
      ∃ r > 0, ball z r ⊆ ULift.down ⁻¹' (d '' {x | (p x : M) ∈ manifoldInterior 2 M}) ∧
        IsOpenEmbedding ((ball z r).domRestrict q) ∧
        HasDegree ν (fun x => (o.toFun x).val) q (ball z r) a := by
  have hman := hM.isTopologicalManifold
  have : T2Space M := hman.2.1
  have : RegularSpace M := by
    obtain ⟨D, Q, -, -, -, -, ⟨ε⟩⟩ := hM
    exact ε.isEmbedding.toIsInducing.regularSpace
  have hμc := isLocallyConsistent_orientation o
  have hμgen : ∀ x, Submodule.span ℤ {(o.toFun x).val} = ⊤ := fun x => (o.toFun x).span_eq_top
  set I := {x | (p x : M) ∈ manifoldInterior 2 M}
  set inv := Function.invFun d
  have hinv : ∀ x, inv (d x) = x := Function.leftInverse_invFun hdi
  set W := d '' I
  have hinvW : ∀ z ∈ W, inv z ∈ I ∧ d (inv z) = z := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hinv]
    exact ⟨hx, rfl⟩
  have hW : IsOpen W := isOpen_image_drawing hM hp hd hdi (isOpen_over_interior hM hp) subset_rfl
  have hinvc : ContinuousOn inv W := continuousOn_invFun_drawing hM hp hd hdi
  set Wu : Set (ULift.{u} ℂ) := ULift.down ⁻¹' W
  have hgood : ∀ z ∈ Wu, ∃ r > 0, ball z r ⊆ Wu ∧ IsOpenEmbedding ((ball z r).domRestrict q) := by
    intro z hz
    obtain ⟨R, hR, hRp⟩ := hp (inv z.down)
    have hA : IsOpen (W ∩ inv ⁻¹' R.source) := hinvc.isOpen_inter_preimage hW R.open_source
    obtain ⟨r, hr, hrA⟩ := Metric.isOpen_iff.1 (hA.preimage continuous_uliftDown) z ⟨hz, hR⟩
    have hrW : ball z r ⊆ Wu := fun x hx => (hrA hx).1
    have hcq : ∀ x : ↥(ball z r), ((ball z r).domRestrict q x : M) = p (inv (x.1.down)) :=
      fun x => hq _ (hrW x.2)
    refine ⟨r, hr, hrW, .of_continuous_injective_isOpenMap ?_ (fun x y hxy => ?_) fun O hO => ?_⟩
    · rw [Topology.IsInducing.subtypeVal.continuous_iff]
      refine ((continuous_subtype_val.comp hp.continuous).comp (hinvc.comp_continuous
        (continuous_uliftDown.comp continuous_subtype_val) fun x => hrW x.2)).congr fun x => ?_
      exact (hcq x).symm
    · have h1 : (p (inv x.1.down) : M) = p (inv y.1.down) := by
        rw [← hcq x, hxy, hcq y]
      have h2 := R.injOn (hrA x.2).2 (hrA y.2).2
        (by rw [← congrFun hRp, ← congrFun hRp]; exact Subtype.ext h1)
      refine Subtype.ext (ULift.ext _ _ ?_)
      rw [← (hinvW _ (hrW x.2)).2, h2, (hinvW _ (hrW y.2)).2]
    · set A : Set ℂ := ULift.down '' (Subtype.val '' O)
      have hAo : IsOpen A := Homeomorph.ulift.isOpenMap _
        (isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap O hO)
      have hAW : A ⊆ W := by
        rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
        exact hrW x.2
      have hinvA : inv '' A = d ⁻¹' A := by
        ext e
        constructor
        · rintro ⟨a, ha, rfl⟩
          rw [mem_preimage, (hinvW a (hAW ha)).2]
          exact ha
        · exact fun he => ⟨d e, he, hinv e⟩
      have hj : IsOpenEmbedding (Subtype.val : ↥((P : Set M)ᶜ) → M) :=
        P.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
      have hM' : IsOpen (Subtype.val '' (p '' (inv '' A))) := by
        rw [hinvA]
        exact hj.isOpenMap _ (hp.isOpenMap _ (hAo.preimage hd))
      rw [← preimage_image_eq ((ball z r).domRestrict q '' O) Subtype.val_injective]
      have e : Subtype.val '' ((ball z r).domRestrict q '' O) =
          Subtype.val '' (p '' (inv '' A)) := by
        simp only [A, image_image]
        exact image_congr fun x _ => hcq x
      rw [e]
      exact hM'.preimage continuous_subtype_val
  choose r hr hrW hemb using hgood
  choose a ha using fun z (hz : z ∈ Wu) => exists_hasDegree (ν := ν) hνc hμc hμgen isOpen_ball
    (convex_ball z (r z hz)).isPreconnected (hemb z hz)
  -- the degree is the same at all points
  have hlc : IsLocallyConstant fun z : Wu => a z.1 z.2 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
      filter_upwards [(isOpen_ball.preimage continuous_subtype_val).mem_nhds
        (show z.1 ∈ ball z.1 (r z.1 z.2) from mem_ball_self (hr _ _))] with z' hz'
      have hBo : IsOpen (ball z.1 (r z.1 z.2) ∩ ball z'.1 (r z'.1 z'.2)) :=
        isOpen_ball.inter isOpen_ball
      exact ((ha z'.1 z'.2).mono inter_subset_right).eq ((ha z.1 z.2).mono inter_subset_left)
        hμgen hBo ((hemb z.1 z.2).comp ⟨IsEmbedding.inclusion inter_subset_left, by
          rw [Set.range_inclusion]
          exact hBo.preimage continuous_subtype_val⟩) ⟨z'.1, hz', mem_ball_self (hr _ _)⟩
  have hpre : IsPreconnected Wu := by
    have e : Wu = Homeomorph.ulift.symm '' W := by
      ext z
      exact ⟨fun hz => ⟨z.down, hz, rfl⟩, fun ⟨x, hx, hxz⟩ => hxz ▸ hx⟩
    rw [e]
    exact ((isPreconnected_over_interior hman hp).image d hd.continuousOn).image _
      (Homeomorph.continuous _).continuousOn
  have : PreconnectedSpace Wu := Subtype.preconnectedSpace hpre
  rcases Wu.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · exact ⟨0, fun z hz => absurd (show z ∈ Wu from hz) (h0 ▸ Set.notMem_empty z)⟩
  refine ⟨a z₀ hz₀, fun z hz => ⟨r z hz, hr z hz, hrW z hz, hemb z hz, ?_⟩⟩
  exact (hlc.apply_eq_of_preconnectedSpace (⟨z, hz⟩ : Wu) ⟨z₀, hz₀⟩) ▸ ha z hz

end GarsideBaxter.DonaldsonThomas
