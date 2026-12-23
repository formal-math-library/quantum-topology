/-
The closed four-manifold of a triangle of surgeries.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.FourModel
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Attach
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.PlaneChart

/-!
# The closed four-manifold of a triangle of surgeries

The exterior of a tube in a 3-manifold `Y` is filled in three ways in turn, by the triangle of
surgeries.  The three cobordisms between the fillings, one after the other, close up to one
four-manifold with a function to the circle.  It is glued from the product of the circle with the
exterior and from the projective plane less a torus, whose solid tori fill the exterior.

## Main definitions

* `FurtherProofs.InstantonKnot.Circuit`: the closed four-manifold.
* `FurtherProofs.InstantonKnot.Circuit.plane`, `FurtherProofs.InstantonKnot.Circuit.outer`: its
  two parts.
* `FurtherProofs.InstantonKnot.Circuit.height`: the function to the circle.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.plane_eq_outer_iff`: the common points of the two parts.
* `FurtherProofs.InstantonKnot.Circuit.contMDiff_height`: the function is smooth.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Topology Manifold Module
open BordismPresentation.Signature (OverFour)
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Two manifolds with a common open piece can be glued along it. -/
theorem exists_openGluing_of_span {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {A M N : Type*} [TopologicalSpace A]
    [ChartedSpace H' A] [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace H N] [Nonempty A] {i : A → M} {j : A → N} (hi : Function.Injective i)
    (hj : Function.Injective j) (hi' : IsLocalDiffeomorph J I ∞ i)
    (hj' : IsLocalDiffeomorph J I ∞ j) :
    ∃ D : OpenGluing M N, (D.U : Set M) = range i ∧ (D.V : Set N) = range j ∧
      (∀ a, D.σ (i a) = j a) ∧ D.IsSmooth I ∞ := by
  have : Nonempty M := ⟨i (Classical.arbitrary A)⟩
  set σ : M → N := Function.extend i j fun _ => j (Classical.arbitrary A)
  have h1 (a : A) : σ (i a) = j a := hi.extend_apply _ _ a
  obtain ⟨D, hU, hV, hσ, hD⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt (I := I) (n := ∞)
    ⟨range i, hi'.isOpen_range⟩ σ (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
      rw [h1, h1] at h
      rw [hj h]) (by
      rintro _ ⟨a, rfl⟩
      exact isLocalDiffeomorphAt_of_eventually_comp_eq (hi' a) (hj' a) (Eventually.of_forall h1))
  refine ⟨D, by rw [hU]; rfl, ?_, fun a => by rw [hσ, h1], hD⟩
  rw [hV]
  show σ '' range i = range j
  rw [← range_comp]
  exact congrArg range (funext h1)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {τ : Circle × ℂ → Y}

/-- The 3-manifold less the core of a tube. -/
def IsTube.exterior (hτ : IsTube τ) : TopologicalSpace.Opens Y :=
  ⟨(range fun a => τ (a, 0))ᶜ, (isCompact_range (hτ.isLocalDiffeomorph.contMDiff.continuous.comp
    (Continuous.prodMk_left (0 : ℂ)))).isClosed.isOpen_compl⟩

theorem IsTube.tube_mem_exterior_iff (hτ : IsTube τ) {q : Circle × ℂ} :
    τ q ∈ hτ.exterior ↔ q.2 ≠ 0 := by
  refine not_congr ⟨fun ⟨a, ha⟩ => (congrArg Prod.snd (hτ.injective ha)).symm, fun hq => ⟨q.1, ?_⟩⟩
  rw [← hq]

namespace Circuit

theorem continuous_share (k : Fin 3) : Continuous (share k) := (contMDiff_share k).continuous

theorem continuous_imbalance : Continuous imbalance := contMDiff_imbalance.continuous

/-- The torus does not meet the lines. -/
theorem share_ne_zero_of_imbalance_eq_zero {p : ProjectivePlane} (hp : imbalance p = 0)
    (k : Fin 3) : share k p ≠ 0 := by
  intro hk
  have h (i : Fin 3) : 3 * (1 - share i p) ^ 2 = ∑ j, (1 - share j p) ^ 2 := by
    have h1 := re_sum_mul_conj_root (fun j => (1 - share j p) ^ 2) i
    rw [← imbalance, hp, zero_mul, Complex.zero_re] at h1
    linarith
  have h2 (i : Fin 3) : share i p = 0 := by
    have h3 := (h i).trans (h k).symm
    rw [hk] at h3
    nlinarith [share_nonneg i p, share_le_one i p]
  exact zero_ne_one ((Finset.sum_eq_zero fun i _ => h2 i).symm.trans (sum_share p))

/-- The plane less the torus. -/
def planePart : TopologicalSpace.Opens ProjectivePlane :=
  ⟨{p | imbalance p ≠ 0}, isOpen_ne.preimage continuous_imbalance⟩

/-- The circle times a solid torus less its core. -/
def overlap : TopologicalSpace.Opens (Circle × (Circle × ℂ)) :=
  ⟨{q | q.2.2 ≠ 0}, isOpen_ne.preimage (continuous_snd.comp continuous_snd)⟩

instance : Nonempty overlap := ⟨(1, (1, 1)), one_ne_zero⟩

/-- The coordinates of the plane less the torus about the line `k`. -/
def chart (k : Fin 3) : PartialDiffeomorph (𝓡 4) ((𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℂ)))
    ProjectivePlane (Circle × (Circle × ℂ)) ∞ := (exists_chart k).choose

theorem chart_apply (k : Fin 3) (p : ProjectivePlane) : chart k p = (angle p, tube k p) :=
  (exists_chart k).choose_spec.1 p

theorem chart_source (k : Fin 3) : (chart k).source =
    {p | share (k + 1) p ≠ 0 ∧ share (k + 2) p ≠ 0 ∧ imbalance p ≠ 0} :=
  (exists_chart k).choose_spec.2.1

theorem chart_target (k : Fin 3) : (chart k).target = {q | q.2.2 ≠ 0 ∨ q.1 ∈ arc k} :=
  (exists_chart k).choose_spec.2.2

theorem share_ne_zero_of_tube_ne_zero {k : Fin 3} {p : ProjectivePlane} (hp : (tube k p).2 ≠ 0)
    (j : Fin 3) : share j p ≠ 0 := by
  have h1 := norm_ne_zero_iff.2 hp
  rw [norm_tube] at h1
  have h2 : share 0 p * share 1 p * share 2 p ≠ 0 := fun h => h1 (by
    rw [h, Real.sqrt_zero, zero_div])
  fin_cases j
  exacts [left_ne_zero_of_mul (left_ne_zero_of_mul h2),
    right_ne_zero_of_mul (left_ne_zero_of_mul h2), right_ne_zero_of_mul h2]

theorem mem_target_of_mem_overlap {q : Circle × (Circle × ℂ)} (hq : q ∈ overlap) (k : Fin 3) :
    q ∈ (chart k).target := by
  rw [chart_target]
  exact Or.inl hq

/-- The overlap in the plane. -/
def toPlane (q : overlap) : planePart :=
  ⟨(chart 0).symm q, ((chart_source 0).subset
    ((chart 0).map_target (mem_target_of_mem_overlap q.2 0))).2.2⟩

theorem injective_toPlane : Function.Injective toPlane := fun q q' h => Subtype.ext
  ((chart 0).symm.injOn (mem_target_of_mem_overlap q.2 0) (mem_target_of_mem_overlap q'.2 0)
    (congrArg Subtype.val h))

theorem isLocalDiffeomorph_toPlane :
    IsLocalDiffeomorph ((𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞ toPlane :=
  isLocalDiffeomorph_codRestrict_opens (fun q =>
    (isLocalDiffeomorph_subtype_val overlap q).comp _ _
      ((chart 0).symm.isLocalDiffeomorphAt _ _ _ (mem_target_of_mem_overlap q.2 0))) _ _

theorem finrank_circle_prod :
    finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = 4 := by
  simp

variable (hτ : IsTube τ)

/-- The circle times the exterior, with charts in four-space. -/
abbrev Outer : Type := OverFour ((𝓡 1).prod (𝓡 3)) finrank_circle_prod (Circle × hτ.exterior)

variable [IsManifold (𝓡 3) ∞ Y]

/-- The points of the circle times the exterior. -/
def toOuter : (Circle × hτ.exterior) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 3), 𝓡 4⟯ Outer hτ :=
  OverFour.diffeomorph _ _ _

/-- The overlap in the circle times the exterior. -/
def overlapToOuter (q : overlap) : Outer hτ :=
  toOuter hτ (q.1.1, ⟨τ q.1.2, hτ.tube_mem_exterior_iff.2 q.2⟩)

theorem injective_overlapToOuter : Function.Injective (overlapToOuter hτ) := fun q q' h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj ((toOuter hτ).injective h)
  exact Subtype.ext (Prod.ext h1 (hτ.injective (congrArg Subtype.val h2)))

theorem isLocalDiffeomorph_overlapToOuter :
    IsLocalDiffeomorph ((𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞ (overlapToOuter hτ) := by
  intro q
  have h1 := (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
  refine (IsLocalDiffeomorphAt.of_comp_left (I₂ := (𝓡 1).prod (𝓡 3)) (I₃ := (𝓡 1).prod (𝓡 3))
    (q := Prod.map id Subtype.val) (f := fun q : overlap =>
      ((q.1.1, ⟨τ q.1.2, hτ.tube_mem_exterior_iff.2 q.2⟩) : Circle × hτ.exterior))
    ?_ ?_ ?_).comp _ _ ((toOuter hτ).isLocalDiffeomorph _)
  · have h2 := hτ.isLocalDiffeomorph.contMDiff.continuous
    exact ((continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk
      (h2.comp (continuous_snd.comp continuous_subtype_val)) _)).continuousAt
  · exact (h1.prodMap (isLocalDiffeomorph_subtype_val hτ.exterior)) _
  · exact (isLocalDiffeomorph_subtype_val overlap q).comp _ _ ((h1.prodMap hτ.isLocalDiffeomorph) _)

/-- The gluing data. -/
def gluing : OpenGluing planePart (Outer hτ) :=
  (exists_openGluing_of_span injective_toPlane (injective_overlapToOuter hτ)
    isLocalDiffeomorph_toPlane (isLocalDiffeomorph_overlapToOuter hτ)).choose

theorem gluing_spec : ((gluing hτ).U : Set planePart) = range toPlane ∧
    ((gluing hτ).V : Set (Outer hτ)) = range (overlapToOuter hτ) ∧
      (∀ q, (gluing hτ).σ (toPlane q) = overlapToOuter hτ q) ∧ (gluing hτ).IsSmooth (𝓡 4) ∞ :=
  (exists_openGluing_of_span injective_toPlane (injective_overlapToOuter hτ)
    isLocalDiffeomorph_toPlane (isLocalDiffeomorph_overlapToOuter hτ)).choose_spec

end Circuit

/-- **The closed four-manifold of a triangle of surgeries** along a tube. -/
abbrev Circuit [IsManifold (𝓡 3) ∞ Y] (hτ : IsTube τ) : Type := (Circuit.gluing hτ).Space

namespace Circuit

theorem apply_toPlane (q : overlap) : (angle (toPlane q), tube 0 (toPlane q)) = q.1 :=
  (chart_apply 0 _).symm.trans ((chart 0).right_inv (mem_target_of_mem_overlap q.2 0))

theorem angle_toPlane (q : overlap) : angle (toPlane q) = q.1.1 :=
  congrArg Prod.fst (apply_toPlane q)

theorem tube_toPlane (q : overlap) : tube 0 (toPlane q) = q.1.2 :=
  congrArg Prod.snd (apply_toPlane q)

theorem range_toPlane : range toPlane = {p : planePart | (tube 0 (p : ProjectivePlane)).2 ≠ 0} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    rw [mem_ofPred_eq, tube_toPlane]
    exact q.2
  · intro hp
    have h2 := share_ne_zero_of_tube_ne_zero hp
    have h3 : (p : ProjectivePlane) ∈ (chart 0).source := by
      rw [chart_source]
      exact ⟨h2 1, h2 2, p.2⟩
    refine ⟨⟨chart 0 p, ?_⟩, Subtype.ext ((chart 0).left_inv h3)⟩
    rw [chart_apply]
    exact hp

variable [IsManifold (𝓡 3) ∞ Y] (hτ : IsTube τ)

/-- The plane less the torus in the closed manifold. -/
def plane (p : planePart) : Circuit hτ := (gluing hτ).inl p

/-- The circle times the exterior in the closed manifold. -/
def outer (x : Circle × hτ.exterior) : Circuit hτ := (gluing hτ).inr (toOuter hτ x)

theorem plane_eq_outer_iff {p : planePart} {x : Circle × hτ.exterior} :
    plane hτ p = outer hτ x ↔ (tube 0 (p : ProjectivePlane)).2 ≠ 0 ∧
      angle p = x.1 ∧ τ (tube 0 (p : ProjectivePlane)) = x.2 := by
  obtain ⟨hU, -, hσ, -⟩ := gluing_spec hτ
  rw [plane, outer, OpenGluing.inl_eq_inr_iff, ← SetLike.mem_coe, hU, range_toPlane]
  refine and_congr_right fun hp => ?_
  obtain ⟨q, rfl⟩ := range_toPlane.ge hp
  rw [hσ, overlapToOuter, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff, Subtype.ext_iff,
    angle_toPlane, tube_toPlane]

theorem exists_plane_or_outer (x : Circuit hτ) :
    (∃ p, plane hτ p = x) ∨ ∃ y, outer hτ y = x := by
  obtain ⟨p | y, rfl⟩ := (gluing hτ).surjective_proj x
  · exact Or.inl ⟨p, rfl⟩
  · exact Or.inr ⟨(toOuter hτ).symm y, congrArg _ ((toOuter hτ).apply_symm_apply y)⟩

instance : IsManifold (𝓡 4) ∞ (Circuit hτ) := OpenGluing.isManifold (gluing_spec hτ).2.2.2

instance [SecondCountableTopology Y] : SecondCountableTopology (Circuit hτ) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) ProjectivePlane
  have := (toOuter hτ).toHomeomorph.secondCountableTopology
  exact (gluing hτ).secondCountableTopology

theorem isLocalDiffeomorph_plane : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (plane hτ) :=
  OpenGluing.isLocalDiffeomorphAt_inl (gluing_spec hτ).2.2.2

theorem isLocalDiffeomorph_outer :
    IsLocalDiffeomorph ((𝓡 1).prod (𝓡 3)) (𝓡 4) ∞ (outer hτ) := fun x =>
  ((toOuter hτ).isLocalDiffeomorph x).comp _ _
    (OpenGluing.isLocalDiffeomorphAt_inr (gluing_spec hτ).2.2.2 _)

theorem injective_plane : Function.Injective (plane hτ) := (gluing hτ).inl_injective

theorem injective_outer : Function.Injective (outer hτ) :=
  (gluing hτ).inr_injective.comp (toOuter hτ).injective

theorem continuous_norm_tube :
    Continuous fun p : planePart => ‖(tube 0 (p : ProjectivePlane)).2‖ := by
  simp only [norm_tube]
  exact ((((continuous_share 0).mul (continuous_share 1)).mul (continuous_share 2)).sqrt.comp
    continuous_subtype_val).div (continuous_imbalance.norm.comp continuous_subtype_val)
      fun p => norm_ne_zero_iff.2 p.2

instance : T2Space (Circuit hτ) := by
  have := (toOuter hτ).toHomeomorph.symm.isEmbedding.t2Space
  obtain ⟨hU, hV, hσ, -⟩ := gluing_spec hτ
  refine (gluing hτ).t2Space fun p y hp hy => ?_
  have h1 : IsClosed (τ '' (univ ×ˢ Metric.closedBall 0 1)) :=
    ((isCompact_univ.prod (isCompact_closedBall 0 1)).image
      hτ.isLocalDiffeomorph.contMDiff.continuous).isClosed
  refine ⟨{p | ‖(tube 0 (p : ProjectivePlane)).2‖ < 1}, {y | (((toOuter hτ).symm y).2 : Y) ∉
    τ '' (univ ×ˢ Metric.closedBall 0 1)}, isOpen_lt continuous_norm_tube continuous_const,
    h1.isOpen_compl.preimage (continuous_subtype_val.comp
      (continuous_snd.comp (toOuter hτ).symm.continuous)), ?_, ?_, ?_⟩
  · have h2 : ¬(tube 0 (p : ProjectivePlane)).2 ≠ 0 := fun h => hp (by
      rw [← SetLike.mem_coe, hU, range_toPlane]
      exact h)
    rw [mem_ofPred_eq, not_not.1 h2, norm_zero]
    exact one_pos
  · rintro ⟨q, -, hq⟩
    have h2 : q.2 ≠ 0 := hτ.tube_mem_exterior_iff.1 (hq ▸ ((toOuter hτ).symm y).2.2)
    refine hy (hV.ge ⟨⟨(((toOuter hτ).symm y).1, q), h2⟩, ?_⟩)
    refine (toOuter hτ).symm.injective (((toOuter hτ).symm_apply_apply _).trans ?_)
    exact Prod.ext rfl (Subtype.ext hq)
  · rintro p hp hpU hp'
    obtain ⟨q, rfl⟩ := hU.le hpU
    refine hp' ⟨q.1.2, ⟨trivial, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, ← tube_toPlane]
      exact le_of_lt hp
    · rw [hσ, overlapToOuter, (toOuter hτ).symm_apply_apply]

instance [CompactSpace Y] : CompactSpace (Circuit hτ) := by
  obtain ⟨hU, hV, hσ, -⟩ := gluing_spec hτ
  have h0 : IsOpen (τ '' (univ ×ˢ Metric.ball 0 1)) :=
    hτ.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)
  have h1 : IsCompact {p : planePart | ‖(tube 0 (p : ProjectivePlane)).2‖ ≤ 1} := by
    have h2 : IsClosed {p | √(share 0 p * share 1 p * share 2 p) ≤ ‖imbalance p‖} :=
      isClosed_le (((continuous_share 0).mul (continuous_share 1)).mul (continuous_share 2)).sqrt
        continuous_imbalance.norm
    have h3 : {p : planePart | ‖(tube 0 (p : ProjectivePlane)).2‖ ≤ 1} = Subtype.val ⁻¹'
        {p | √(share 0 p * share 1 p * share 2 p) ≤ ‖imbalance p‖} := by
      ext p
      rw [mem_ofPred_eq, norm_tube, div_le_one (norm_pos_iff.2 p.2)]
      rfl
    refine h3 ▸ IsInducing.subtypeVal.isCompact_preimage' h2.isCompact fun p hp =>
      ⟨⟨p, fun h => ?_⟩, rfl⟩
    have h3 (k : Fin 3) : 0 < share k p :=
      (share_nonneg k p).lt_of_ne' (share_ne_zero_of_imbalance_eq_zero h k)
    rw [mem_ofPred_eq, h, norm_zero, Real.sqrt_le_iff, zero_pow two_ne_zero] at hp
    exact hp.2.not_gt (mul_pos (mul_pos (h3 0) (h3 1)) (h3 2))
  have h2 : IsCompact {y : hτ.exterior | (y : Y) ∉ τ '' (univ ×ˢ Metric.ball 0 1)} :=
    IsInducing.subtypeVal.isCompact_preimage' h0.isClosed_compl.isCompact fun y hy =>
      ⟨⟨y, fun ⟨a, ha⟩ => hy ⟨_, ⟨trivial, Metric.mem_ball_self one_pos⟩, ha⟩⟩, rfl⟩
  have h3 := ((isCompact_univ (X := Circle)).prod h2).image (toOuter hτ).continuous
  refine (gluing hτ).compactSpace h1 h3 (fun p => ?_) fun y => ?_
  · rw [or_iff_not_imp_left]
    intro hp
    have h4 : 1 < ‖(tube 0 (p : ProjectivePlane)).2‖ := not_le.1 hp
    obtain ⟨q, rfl⟩ := range_toPlane.ge (norm_pos_iff.1 (one_pos.trans h4))
    refine ⟨hU.ge (mem_range_self q), ?_⟩
    rw [hσ]
    refine mem_image_of_mem _ ⟨trivial, ?_⟩
    rintro ⟨q', hq', h5⟩
    have h6 : q' = q.1.2 := hτ.injective h5
    rw [tube_toPlane, ← h6] at h4
    exact h4.not_gt (mem_ball_zero_iff.1 hq'.2)
  · by_cases hy : (((toOuter hτ).symm y).2 : Y) ∈ τ '' (univ ×ˢ Metric.ball 0 1)
    · obtain ⟨q, hq, hq'⟩ := hy
      have h4 : q.2 ≠ 0 := hτ.tube_mem_exterior_iff.1 (hq' ▸ ((toOuter hτ).symm y).2.2)
      have h5 : overlapToOuter hτ ⟨(((toOuter hτ).symm y).1, q), h4⟩ = y :=
        (toOuter hτ).symm.injective (((toOuter hτ).symm_apply_apply _).trans
          (Prod.ext rfl (Subtype.ext hq')))
      refine Or.inr ⟨hV.ge ⟨_, h5⟩, ?_⟩
      rw [← h5, ← hσ, (gluing hτ).τ_σ _ (hU.ge (mem_range_self _))]
      exact (congrArg (fun q => ‖q.2‖) (tube_toPlane ⟨(_, q), h4⟩)).trans_le
        (mem_ball_zero_iff.1 hq.2).le
    · exact Or.inl ⟨(toOuter hτ).symm y, ⟨trivial, hy⟩, (toOuter hτ).apply_symm_apply y⟩

/-- The function to the circle. -/
def height : Circuit hτ → Circle :=
  (gluing hτ).desc (fun p => angle p) fun y => ((toOuter hτ).symm y).1

theorem angle_eq_of_mem {p : planePart} (hp : p ∈ (gluing hτ).U) :
    angle p = ((toOuter hτ).symm ((gluing hτ).σ p)).1 := by
  obtain ⟨hU, -, hσ, -⟩ := gluing_spec hτ
  obtain ⟨q, rfl⟩ := hU.le hp
  rw [hσ, overlapToOuter, (toOuter hτ).symm_apply_apply]
  exact angle_toPlane q

theorem height_plane (p : planePart) : height hτ (plane hτ p) = angle p := rfl

theorem height_outer (x : Circle × hτ.exterior) : height hτ (outer hτ x) = x.1 := by
  exact ((gluing hτ).desc_inr (fun p hp => angle_eq_of_mem hτ hp) _).trans
    (congrArg Prod.fst ((toOuter hτ).symm_apply_apply x))

theorem contMDiff_angle : ContMDiff (𝓡 4) (𝓡 1) ∞ fun p : planePart => angle p := fun p =>
  (contMDiffAt_direction (neg_ne_zero.2 p.2)).comp p
    ((contDiff_neg.contMDiff.comp contMDiff_imbalance).comp contMDiff_subtype_val p)

theorem contMDiff_height : ContMDiff (𝓡 4) (𝓡 1) ∞ (height hτ) :=
  OpenGluing.contMDiff_desc (gluing_spec hτ).2.2.2 (fun _ hp => angle_eq_of_mem hτ hp)
    contMDiff_angle (contMDiff_fst.comp (toOuter hτ).symm.contMDiff)

end Circuit

end FurtherProofs.InstantonKnot
