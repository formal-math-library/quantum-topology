/-
Homeomorphisms of discs and annuli with given boundary values.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.DiscMap
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Coordinate
import Canon.Lemmas.Topology.CircleOrderIso
import Canon.Lemmas.Topology.SphereCone

/-!
# Homeomorphisms with given boundary values

A homeomorphism of the boundary circles of two discs extends to the discs, by coning.  For annuli
with cuts a homeomorphism of the outer circles that keeps the orientation and the ends of the cuts
extends to one that carries the cut to the cut.

## Main results

* `FurtherNotions.SurfaceStrata.exists_discHomeo`: discs.
* `FurtherNotions.SurfaceStrata.exists_cutHomeo`: annuli with cuts.
-/

open ComplementaryLemmas ComplementaryLemmas.GluingStage Homeomorph.SphereCone Metric Set Topology

noncomputable section

namespace FurtherNotions.SurfaceStrata

/-- A homeomorphism of the circle keeps the orientation if its degree is one. -/
theorem isIncreasing_iff_degree {ψ : Circle ≃ₜ Circle} :
    IsIncreasing ψ ↔ Circle.degree (ψ : C(Circle, Circle)) = 1 := by
  constructor
  · rintro ⟨f, hf, hc, hψ⟩
    refine (Circle.degree_homeomorph ψ).resolve_right fun h => ?_
    have h1 := Circle.lift_add_two_pi (f := (ψ : C(Circle, Circle))) hc (fun t => (hψ t).symm) 0
    have h2 := hf (show (0 : ℝ) < 0 + 2 * Real.pi by positivity)
    rw [h1, h] at h2
    push_cast at h2
    linarith [Real.pi_pos]
  · intro h
    obtain ⟨f, -, hf⟩ := Circle.exists_orderIso_of_homotopic_id ψ
      (Circle.homotopic_id_of_degree_eq_one h)
    exact ⟨f, f.strictMono, f.continuous, hf⟩

section Radial

/-- A homeomorphism of the circle as a map of the unit sphere of the plane. -/
def onSphere (F : Circle ≃ₜ Circle) (ζ : sphere (0 : ℂ) 1) : sphere (0 : ℂ) 1 :=
  ⟨F ⟨ζ, ζ.2⟩, (F ⟨ζ, ζ.2⟩).2⟩

/-- On a ray the radial extension of a homeomorphism of the circle is linear. -/
theorem cone_mul (F : Circle ≃ₜ Circle) {r : ℝ} (hr : 0 < r) (ζ : Circle) :
    cone (onSphere F) (r * ζ) = r * F ζ := by
  have h : ‖(r * ζ : ℂ)‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.le]
  have h0 : (r * ζ : ℂ) ≠ 0 := by
    rw [← norm_pos_iff, h]
    exact hr
  have hd : dir (r * ζ : ℂ) h0 = ⟨ζ, ζ.2⟩ := Subtype.ext (by
    change ‖(r * ζ : ℂ)‖⁻¹ • (r * ζ : ℂ) = ζ
    rw [h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne',
      Complex.ofReal_one, one_mul])
  rw [cone_of_ne_zero _ h0, hd, h]
  exact Complex.real_smul

/-- The radial extension of a homeomorphism of the circle is one of every disc and every ring. -/
theorem pieceMap_cone (F : Circle ≃ₜ Circle) (A : Set ℝ) :
    PieceMap False (norm ⁻¹' A : Set ℂ) (norm ⁻¹' A : Set ℂ) (cone (onSphere F))
      (cone (onSphere F.symm)) := by
  have hc (F : Circle ≃ₜ Circle) : Continuous (onSphere F) :=
    (continuous_subtype_val.comp (F.continuous.comp
      (continuous_subtype_val.subtype_mk fun ζ => ζ.2))).subtype_mk _
  have hm (F : Circle ≃ₜ Circle) : MapsTo (cone (onSphere F)) (norm ⁻¹' A) (norm ⁻¹' A) :=
    fun z hz => by rwa [mem_preimage, norm_cone]
  have hi (F : Circle ≃ₜ Circle) (z : ℂ) : cone (onSphere F.symm) (cone (onSphere F) z) = z := by
    rw [cone_cone, show onSphere F.symm ∘ onSphere F = id from funext fun ζ =>
      Subtype.ext (congrArg Subtype.val (F.symm_apply_apply ⟨ζ, ζ.2⟩)), cone_id]
  have h : InvOn (cone (onSphere F.symm)) (cone (onSphere F)) (norm ⁻¹' A) (norm ⁻¹' A) :=
    ⟨fun z _ => hi F z, fun z _ => hi F.symm z⟩
  exact ⟨h.bijOn (hm F) (hm F.symm), h, (continuous_cone (hc F)).continuousOn,
    (continuous_cone (hc F.symm)).continuousOn, False.elim⟩

end Radial

section Disc

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- A homeomorphism of the boundary circles of two discs extends to the discs. -/
theorem exists_discHomeo {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [CompactSpace X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
    {n m : ℕ} {c : BoundaryCoordinates X n} {c' : BoundaryCoordinates Y m} {i : Fin n} {i' : Fin m}
    (h : BoundsDisc c i) (h' : BoundsDisc c' i') (ψ : Circle ≃ₜ Circle) :
    ∃ Φ Ψ, PieceMap False (piece c i) (piece c' i') Φ Ψ ∧
      ∀ ζ, Φ (c.boundaryParam i ζ) = c'.boundaryParam i' (ψ ζ) := by
  have h1 : (1 : Circle) ≠ Circle.exp Real.pi := fun h => by
    have := congrArg Subtype.val h
    norm_num at this
  obtain ⟨Φ₁, Ψ₁, ψ₁, f₁, hb₁, -⟩ := exists_standardMap h h1
  obtain ⟨Φ₂, Ψ₂, ψ₂, f₂, hb₂, -⟩ := exists_standardMap h' h1
  let F := ψ₁.trans (ψ.trans ψ₂.symm)
  have f : PieceMap False DiscSurface.coords.surface DiscSurface.coords.surface
      (OnePoint.map (cone (onSphere F))) (OnePoint.map (cone (onSphere F.symm))) := by
    have m := pieceMap_cone F (Iic 1)
    have hs : DiscSurface.coords.surface = (↑) '' (norm ⁻¹' Iic 1 : Set ℂ) := by
      rw [DiscSurface.surface_eq]
      congr 1
      ext z
      simp
    rw [hs]
    have hm {k : ℂ → ℂ} (hk : MapsTo k (norm ⁻¹' Iic 1) (norm ⁻¹' Iic 1)) :
        MapsTo (OnePoint.map k) ((↑) '' (norm ⁻¹' Iic 1 : Set ℂ))
          ((↑) '' (norm ⁻¹' Iic 1 : Set ℂ)) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨k z, hk hz, rfl⟩
    have hi : InvOn (OnePoint.map (cone (onSphere F.symm))) (OnePoint.map (cone (onSphere F)))
        ((↑) '' (norm ⁻¹' Iic 1 : Set ℂ)) ((↑) '' (norm ⁻¹' Iic 1 : Set ℂ)) := by
      constructor
      · rintro _ ⟨z, hz, rfl⟩
        exact congrArg _ (m.invOn.1 hz)
      · rintro _ ⟨z, hz, rfl⟩
        exact congrArg _ (m.invOn.2 hz)
    exact ⟨hi.bijOn (hm m.bijOn.mapsTo) (hm m.bijOn_symm.mapsTo), hi,
      DiscSurface.continuousOn_map m.continuousOn, DiscSurface.continuousOn_map m.continuousOn_symm,
      False.elim⟩
  refine ⟨_, _, (f₂.mono False.elim).comp (f.comp (f₁.mono False.elim).symm), fun ζ => ?_⟩
  obtain ⟨ζ, rfl⟩ := ψ₁.surjective ζ
  have hF := cone_mul F one_pos ζ
  rw [Complex.ofReal_one, one_mul, one_mul] at hF
  rw [Function.comp_apply, Function.comp_apply, ← hb₁,
    f₁.invOn.1 (boundaryParam_mem_surface _ _ _), DiscSurface.boundaryParam_eq, OnePoint.map_some,
    hF, ← DiscSurface.boundaryParam_eq 0, hb₂]
  simp [F]

end Disc

section Ring

/-- The interior of the ring. -/
theorem mem_interior_ring {z : ℂ} : z ∈ interior ring ↔ ‖z‖ ∈ Ioo 1 2 := by
  refine ⟨fun hz => ⟨?_, ?_⟩, fun hz => interior_maximal (s := ring) (t := norm ⁻¹' Ioo 1 2)
    (preimage_mono Ioo_subset_Icc_self) (isOpen_Ioo.preimage continuous_norm) hz⟩
  · have h : ring ⊆ (ball 0 1)ᶜ := fun z hz h => hz.1.not_gt (mem_ball_zero_iff.1 h)
    have h1 := interior_mono h hz
    rwa [interior_compl, closure_ball _ one_ne_zero, mem_compl_iff, mem_closedBall_zero_iff,
      not_le] at h1
  · have h : ring ⊆ closedBall 0 2 := fun z hz => mem_closedBall_zero_iff.2 hz.2
    have h1 := interior_mono h hz
    rwa [interior_closedBall _ two_ne_zero, mem_ball_zero_iff] at h1

variable {X : Type*} [TopologicalSpace X]

/-- Two simple closed curves with the same points differ by a homeomorphism of the circle. -/
theorem exists_circleMap [T2Space X] {a b : Circle → X} (ha : Continuous a)
    (ha' : Function.Injective a) (hb : Continuous b) (hb' : Function.Injective b)
    (h : range a = range b) : ∃ ψ : Circle ≃ₜ Circle, ∀ ζ, a ζ = b (ψ ζ) := by
  let e := (ha.isClosedEmbedding ha').isEmbedding.toHomeomorph
  let e' := (hb.isClosedEmbedding hb').isEmbedding.toHomeomorph
  refine ⟨(e.trans (Homeomorph.setCongr h)).trans e'.symm, fun ζ => ?_⟩
  exact (congrArg Subtype.val (e'.apply_symm_apply (Homeomorph.setCongr h (e ζ)))).symm

variable [ChartedSpace ℂ X] [RiemannSurface X] {n : ℕ} {c : BoundaryCoordinates X n} {i j : Fin n}

/-- A coordinate of an annulus carries the circles of the ring to those of the annulus. -/
theorem exists_rimMaps (hij : i ≠ j)
    (h : ∀ k, c.point k ∈ connectedComponent (c.point i) ↔ k = i ∨ k = j) {Φ : ℂ → X} {Ψ : X → ℂ}
    (f : PieceMap True ring (piece c j) Φ Ψ) {μ ζ : Circle} (h1 : Φ 1 = c.boundaryParam j μ)
    (h2 : Φ 2 = c.boundaryParam i ζ) : ∃ χ ω : Circle ≃ₜ Circle,
      (∀ η : Circle, Φ (2 * η) = c.boundaryParam i (χ η)) ∧
      ∀ η : Circle, Φ η = c.boundaryParam j (ω η) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hj : connectedComponent (c.point j) = connectedComponent (c.point i) :=
    (connectedComponent_eq ((h j).2 (.inr rfl))).symm
  have hint : interior (piece c j) = connectedComponent (c.point j) ∩ interior c.surface := by
    rw [piece, interior_inter, isOpen_connectedComponent.interior_eq]
  have hinj (k : Fin n) : Function.Injective (c.boundaryParam k) := fun ζ ξ h =>
    (BorderedDisc.eq_of_boundaryParam_eq c h).2
  have hcl (k : Fin n) : IsClosed (range (c.boundaryParam k)) :=
    (isCompact_range (continuous_boundaryParam c k)).isClosed
  have hdisj : Disjoint (range (c.boundaryParam i)) (range (c.boundaryParam j)) := by
    rw [disjoint_left]
    rintro _ ⟨ζ, rfl⟩ ⟨ξ, h⟩
    exact hij (BorderedDisc.eq_of_boundaryParam_eq c h).1.symm
  -- the boundary goes to the boundary
  have hout (z : ℂ) (hz : z ∈ ring) (hz' : z ∉ interior ring) :
      Φ z ∈ range (c.boundaryParam i) ∪ range (c.boundaryParam j) := by
    have hp := f.bijOn.mapsTo hz
    obtain ⟨k, ξ, hk⟩ := BorderedDisc.exists_boundaryParam_eq c hp.2 fun h => hz' (by
      rw [← f.invOn.1 hz]
      exact f.symm.mapsTo_interior (hint ▸ ⟨hp.1, h⟩))
    have hk' : c.point k ∈ connectedComponent (c.point i) := by
      rw [← hj, connectedComponent_eq hp.1, ← hk, ← connectedComponent_eq
        (disc_subset_connectedComponent c k (boundaryParam_mem_disc c k ξ))]
      exact mem_connectedComponent
    rcases (h k).1 hk' with rfl | rfl
    exacts [.inl ⟨ξ, hk⟩, .inr ⟨ξ, hk⟩]
  have hback (k : Fin n) (hk : k = i ∨ k = j) (ξ : Circle) : ∃ z ∈ ring, z ∉ interior ring ∧
      Φ z = c.boundaryParam k ξ := by
    have hp : c.boundaryParam k ξ ∈ piece c j := ⟨by
      rw [hj, connectedComponent_eq ((h k).2 hk)]
      exact disc_subset_connectedComponent c k (boundaryParam_mem_disc c k ξ),
      boundaryParam_mem_surface c k ξ⟩
    refine ⟨Ψ (c.boundaryParam k ξ), f.bijOn_symm.mapsTo hp, fun hz => ?_, f.invOn.2 hp⟩
    have h1 := f.mapsTo_interior hz
    rw [f.invOn.2 hp, hint] at h1
    exact BorderedDisc.boundaryParam_notMem_interior c k ξ h1.2
  -- the two circles of the ring
  have hn {r : ℝ} (hr : r = 1 ∨ r = 2) (η : Circle) : ‖(r * η : ℂ)‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg]
    rcases hr with rfl | rfl <;> norm_num
  have hr {r : ℝ} (hr : r = 1 ∨ r = 2) (η : Circle) :
      (r * η : ℂ) ∈ ring ∧ (r * η : ℂ) ∉ interior ring := by
    rw [mem_interior_ring, ring, mem_preimage, hn hr]
    rcases hr with rfl | rfl <;> norm_num
  have hc {r : ℝ} (h0 : r = 1 ∨ r = 2) : Continuous fun η : Circle => Φ (r * η) :=
    f.continuousOn.comp_continuous (continuous_const.mul continuous_subtype_val)
      fun η => (hr h0 η).1
  have hmem {r : ℝ} (h0 : r = 1 ∨ r = 2) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
      (hAB : Disjoint A B) (h : ∀ η : Circle, Φ (r * η) ∈ A ∪ B) (h1 : Φ (r * (1 : Circle)) ∈ A)
      (η : Circle) : Φ (r * η) ∈ A := by
    have hU : IsClopen ((fun η : Circle => Φ (r * η)) ⁻¹' A) := by
      refine ⟨hA.preimage (hc h0), ?_⟩
      convert (hB.preimage (hc h0)).isOpen_compl using 1
      ext η
      exact ⟨fun h => disjoint_left.1 hAB h, (h η).resolve_right⟩
    exact (hU.eq_univ ⟨1, h1⟩).ge (mem_univ η)
  have hi := hmem (.inr rfl) (hcl i) (hcl j) hdisj (fun η => hout _ (hr (.inr rfl) η).1
    (hr (.inr rfl) η).2) ⟨ζ, by simp [h2]⟩
  have hj := hmem (.inl rfl) (hcl j) (hcl i) hdisj.symm (fun η => (hout _ (hr (.inl rfl) η).1
    (hr (.inl rfl) η).2).symm) ⟨μ, by simp [h1]⟩
  have key {r : ℝ} (h0 : r = 1 ∨ r = 2) {k : Fin n} (hk : k = i ∨ k = j)
      (h1 : ∀ η : Circle, Φ (r * η) ∈ range (c.boundaryParam k))
      (h2 : ∀ r' : ℝ, r' = 1 ∨ r' = 2 → r' ≠ r → ∀ η : Circle,
        Φ (r' * η) ∉ range (c.boundaryParam k)) :
      ∃ ψ : Circle ≃ₜ Circle, ∀ η : Circle, Φ (r * η) = c.boundaryParam k (ψ η) := by
    refine exists_circleMap (hc h0) (fun η η' e => Circle.ext (mul_left_cancel₀ ?_
      (f.bijOn.injOn (hr h0 η).1 (hr h0 η').1 e))) (continuous_boundaryParam c k) (hinj k)
      ((range_subset_iff.2 h1).antisymm ?_)
    · rcases h0 with rfl | rfl <;> norm_num
    · rintro _ ⟨ξ, rfl⟩
      obtain ⟨z, hz, hz', e⟩ := hback k hk ξ
      have hz0 : ‖z‖ = 1 ∨ ‖z‖ = 2 := by
        rw [mem_interior_ring, mem_Ioo, not_and_or, not_lt, not_lt] at hz'
        exact hz'.imp (fun h => h.antisymm hz.1) fun h => (hz : ‖z‖ ∈ Icc 1 2).2.antisymm h
      have hz1 : z = ‖z‖ * Circle.exp z.arg := by
        rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
      rw [hz1] at e
      by_cases hzr : ‖z‖ = r
      · exact ⟨_, hzr ▸ e⟩
      · exact absurd ⟨ξ, e.symm⟩ (h2 _ hz0 hzr _)
  obtain ⟨χ, hχ⟩ := key (.inr rfl) (.inl rfl) hi fun r h0 hr η hη => by
    obtain rfl := h0.resolve_right hr
    exact disjoint_left.1 hdisj hη (hj η)
  obtain ⟨ω, hω⟩ := key (.inl rfl) (.inr rfl) hj fun r h0 hr η hη => by
    obtain rfl := h0.resolve_left hr
    exact disjoint_left.1 hdisj (hi η) hη
  exact ⟨χ, ω, by simpa using hχ, by simpa using hω⟩

end Ring

variable {L : Type*} {α β : OpenClosedBoundary L} {S T : BorderedNodalSurface α β}
  {c : Fin β.numClosed}

/-- A homeomorphism of the outer circles of two annuli that keeps the orientation and the ends of
the cuts extends to the annuli with their cuts. -/
theorem exists_cutHomeo {i : Fin S.holes} {i' : Fin T.holes} {ζ ζ' : Circle}
    (h : IsCutEnd S c i ζ) (h' : IsCutEnd T c i' ζ') {ψ : Circle ≃ₜ Circle} (hψ : IsIncreasing ψ)
    (hζ : ψ ζ = ζ') :
    ∃ (Φ : S.carrier → T.carrier) (Ψ : T.carrier → S.carrier) (ψ' : Circle ≃ₜ Circle),
      PieceMap False (piece S.coords i) (piece T.coords i') Φ Ψ ∧ IsIncreasing ψ' ∧
      ψ' (S.closedMark c) = T.closedMark c ∧
      (∀ η, Φ (S.coords.boundaryParam i η) = T.coords.boundaryParam i' (ψ η)) ∧
      (∀ η, Φ (S.coords.boundaryParam (S.closedOut c) η) =
        T.coords.boundaryParam (T.closedOut c) (ψ' η)) ∧ Φ '' cut S c = cut T c := by
  have key {S : BorderedNodalSurface α β} {i ζ} (h : IsCutEnd S c i ζ) : ∃ Φ Ψ,
      ∃ χ ω : Circle ≃ₜ Circle, IsCoordinate S c Φ ∧ PieceMap True ring (piece S.coords i) Φ Ψ ∧
        PieceMap True ring (piece S.coords (S.closedOut c)) Φ Ψ ∧
        (∀ η : Circle, Φ (2 * η) = S.coords.boundaryParam i (χ η)) ∧
        (∀ η : Circle, Φ η = S.coords.boundaryParam (S.closedOut c) (ω η)) ∧ χ 1 = ζ ∧
        ω 1 = S.closedMark c := by
    obtain ⟨hS, hi, Φ, ⟨⟨Ψ, f⟩, h1⟩, h2⟩ := h
    obtain ⟨χ, ω, hχ, hω⟩ := exists_rimMaps hi hS f h1 h2
    refine ⟨Φ, Ψ, χ, ω, ⟨⟨Ψ, f⟩, h1⟩, ?_, f, hχ, hω, ?_, ?_⟩
    · rwa [piece, connectedComponent_eq ((hS _).2 (.inr rfl))]
    · exact (BorderedDisc.eq_of_boundaryParam_eq _ ((hχ 1).symm.trans (by simpa using h2))).2
    · exact (BorderedDisc.eq_of_boundaryParam_eq _ ((hω 1).symm.trans (by simpa using h1))).2
  obtain ⟨Φ₁, Ψ₁, χ₁, ω₁, hΦ₁, f₁, g₁, hχ₁, hω₁, hζ₁, hμ₁⟩ := key h
  obtain ⟨Φ₂, Ψ₂, χ₂, ω₂, hΦ₂, f₂, g₂, hχ₂, hω₂, hζ₂, hμ₂⟩ := key h'
  let F := χ₁.trans (ψ.trans χ₂.symm)
  have hF : F 1 = 1 := by simp [F, hζ₁, hζ, ← hζ₂]
  have hring {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) (η : Circle) : (r * η : ℂ) ∈ ring := by
    rwa [ring, mem_preimage, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg (zero_le_one.trans hr.1)]
  have hΦ {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) (η : Circle) :
      (Φ₂ ∘ cone (onSphere F) ∘ Ψ₁) (Φ₁ (r * η)) = Φ₂ (r * F η) := by
    rw [Function.comp_apply, Function.comp_apply, f₁.invOn.1 (hring hr η),
      cone_mul F (zero_lt_one.trans_le hr.1)]
  refine ⟨Φ₂ ∘ cone (onSphere F) ∘ Ψ₁, _, ω₁.symm.trans (F.trans ω₂), (f₂.mono False.elim).comp
    ((pieceMap_cone F (Icc 1 2)).comp (f₁.mono False.elim).symm), ?_, ?_, fun η => ?_, fun η => ?_,
    ?_⟩
  · -- the two circles turn the same way
    let d (A : Circle ≃ₜ Circle) : ℤ := Circle.degree (A : C(Circle, Circle))
    have hi {A : Circle ≃ₜ Circle} : IsIncreasing A ↔ d A = 1 := isIncreasing_iff_degree
    have hd (A B : Circle ≃ₜ Circle) : d (A.trans B) = d B * d A :=
      Circle.degree_comp (B : C(Circle, Circle)) A
    have h1 (A : Circle ≃ₜ Circle) : d A * d A.symm = 1 := by
      rw [← hd, Homeomorph.symm_trans_self]
      exact Circle.degree_id
    have hχ : IsIncreasing (χ₁.symm.trans χ₂) :=
      isIncreasing_of_pieceMap (f₂.comp f₁.symm) fun η => by
        obtain ⟨η, rfl⟩ := χ₁.surjective η
        have h2 := hring (right_mem_Icc.2 one_le_two) η
        push_cast at h2
        rw [← hχ₁, Function.comp_apply, f₁.invOn.1 h2, hχ₂]
        simp
    have hω : IsIncreasing (ω₁.symm.trans ω₂) :=
      isIncreasing_of_pieceMap (g₂.comp g₁.symm) fun η => by
        obtain ⟨η, rfl⟩ := ω₁.surjective η
        have h2 := hring (left_mem_Icc.2 one_le_two) η
        rw [Complex.ofReal_one, one_mul] at h2
        rw [← hω₁, Function.comp_apply, g₁.invOn.1 h2, hω₂]
        simp
    rw [hi] at hψ ⊢
    rw [hi, hd] at hχ hω
    simp only [F, hd, hψ, mul_one]
    linear_combination hω + d ω₂ * d ω₁.symm *
      (d χ₂ * d χ₂.symm * h1 χ₁ + h1 χ₂ - d χ₂.symm * d χ₁ * hχ)
  · simp [← hμ₁, hF, hμ₂]
  · obtain ⟨η, rfl⟩ := χ₁.surjective η
    have h2 := hΦ (right_mem_Icc.2 one_le_two) η
    push_cast at h2
    rw [← hχ₁, h2, hχ₂]
    simp [F]
  · obtain ⟨η, rfl⟩ := ω₁.surjective η
    have h1 := hΦ (left_mem_Icc.2 one_le_two) η
    rw [Complex.ofReal_one, one_mul, one_mul] at h1
    rw [← hω₁, h1, hω₂]
    simp
  · have ht (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) :
        (Φ₂ ∘ cone (onSphere F) ∘ Ψ₁) (Φ₁ t) = Φ₂ t ∧ (t : ℂ) ∈ ring := by
      have h1 := hΦ ht 1
      have h2 := hring ht 1
      rw [hF, Circle.coe_one, mul_one] at h1
      rw [Circle.coe_one, mul_one] at h2
      exact ⟨h1, h2⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨Φ, hΦ, t, h, rfl⟩, rfl⟩
      exact ⟨Φ₂, hΦ₂, t, h, by rw [hΦ.eqOn hΦ₁ (ht t h).2, (ht t h).1]⟩
    · rintro _ ⟨Φ, hΦ, t, h, rfl⟩
      exact ⟨_, ⟨Φ₁, hΦ₁, t, h, rfl⟩, by rw [hΦ.eqOn hΦ₂ (ht t h).2, (ht t h).1]⟩

end FurtherNotions.SurfaceStrata
