/-
The manifold of the square roots of two complex functions.
-/
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Branched
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Space

/-!
# The square roots of two functions

The square roots of two complex functions with simple zeros and no common ones are a manifold with
an action of two signs.  The given manifold is its quotient.

## Main definitions

* `FurtherProofs.Orbifold.IsRootCover I ψ q`: the manifold of the square roots.
* `FurtherProofs.Orbifold.IsRootCover.mulAction`: the action of the signs.

## Main results

* `Manifold.contMDiffAt_of_comp_immersion`: smooth maps to immersed manifolds.
* `FurtherProofs.Orbifold.IsRootCover.isFiniteQuotient`: the quotient.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Topology MeasureTheory

noncomputable section

/-- A continuous map to a manifold is smooth if its composite with an immersion is. -/
theorem Manifold.contMDiffAt_of_comp_immersion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace H'' Z] {q : N → P} (hq : ContMDiff I J ∞ q)
    {g : Z → N} {z : Z} (hi : Injective (mfderiv I J q (g z))) (hg : ContinuousAt g z)
    (h : ContMDiffAt K J ∞ (q ∘ g) z) : ContMDiffAt K I ∞ g z := by
  let D : E →L[ℝ] E' := mfderiv I J q (g z)
  obtain ⟨A, hA⟩ := LinearMap.exists_leftInverse_of_injective D.toLinearMap
    (LinearMap.ker_eq_bot.2 hi)
  let L : E' →L[ℝ] E := A.toContinuousLinearMap
  let c := extChartAt J (q (g z))
  have ho := (chartAt H' (q (g z))).open_source
  have hz : q (g z) ∈ (chartAt H' (q (g z))).source := mem_chart_source _ _
  have hL : ContMDiffOn J 𝓘(ℝ, E) ∞ (L ∘ c) (chartAt H' (q (g z))).source :=
    L.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
  have hD : HasFDerivAt (((L ∘ c) ∘ q) ∘ (extChartAt I (g z)).symm) (.id ℝ E)
      (extChartAt I (g z) (g z)) := by
    have h1 := ((hq (g z)).mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [I.range_eq_univ] at h1
    rw [show ContinuousLinearMap.id ℝ E = L.comp D from
      ContinuousLinearMap.ext fun v => (congrArg (fun T : E →ₗ[ℝ] E => T v) hA).symm]
    exact L.hasFDerivAt.comp _ (hasFDerivWithinAt_univ.1 h1)
  obtain ⟨e, he, hes, h1, -, h2⟩ := exists_openPartialHomeomorph_of_bijective_fderiv
    (ho.preimage hq.continuous) hz (hL.comp hq.contMDiffOn fun y hy => hy)
    (by rw [hD.fderiv]; exact bijective_id)
  have h3 : ContMDiffAt K I ∞ (e.symm ∘ (L ∘ c) ∘ q ∘ g) z :=
    (h2.contMDiffAt (e.open_target.mem_nhds (h1 _ he ▸ e.map_source he))).comp z
      ((hL.contMDiffAt (ho.mem_nhds hz)).comp z h)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hg.preimage_mem_nhds (e.open_source.mem_nhds he)] with y hy
  exact (e.left_inv hy).symm.trans (congrArg e.symm (h1 _ hy))

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N]

/-- The manifold `N` is that of the square roots of the two functions `ψ` on `M`. -/
structure IsRootCover (I : ModelWithCorners ℝ E H) (ψ : M → ℂ × ℂ) (q : N → M × ℂ × ℂ) : Prop where
  isClosedEmbedding : IsClosedEmbedding q
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, ℂ × ℂ)) ∞ q
  injective_mfderiv (y : N) : Injective (mfderiv I (I.prod 𝓘(ℝ, ℂ × ℂ)) q y)
  range_eq : range q = {p | (p.2.1 ^ 2, p.2.2 ^ 2) = ψ p.1}

namespace IsRootCover

variable {I : ModelWithCorners ℝ E H} {ψ : M → ℂ × ℂ} {q : N → M × ℂ × ℂ} (h : IsRootCover I ψ q)
include h

theorem sq_eq (y : N) : ((q y).2.1 ^ 2, (q y).2.2 ^ 2) = ψ (q y).1 :=
  h.range_eq.subset (mem_range_self y)

theorem ne_zero_iff (y : N) :
    (q y).2.1 ≠ 0 ∧ (q y).2.2 ≠ 0 ↔ (ψ (q y).1).1 ≠ 0 ∧ (ψ (q y).1).2 ≠ 0 := by
  rw [← h.sq_eq, pow_ne_zero_iff two_ne_zero, pow_ne_zero_iff two_ne_zero]

theorem contMDiff_proj : ContMDiff I I ∞ fun y => (q y).1 := contMDiff_fst.comp h.contMDiff

theorem contMDiff_root : ContMDiff I 𝓘(ℝ, ℂ × ℂ) ∞ fun y => (q y).2 :=
  contMDiff_snd.comp h.contMDiff

/-- The differential of the embedding has two components. -/
theorem eq_zero {y : N} {v : TangentSpace I y} (h1 : mfderiv I I (fun y => (q y).1) y v = 0)
    (h2 : mvfderiv I (fun y => (q y).2.1) y v = 0) (h3 : mvfderiv I (fun y => (q y).2.2) y v = 0) :
    v = 0 := by
  have h4 := ((h.contMDiff_proj y).mdifferentiableAt (by simp)).hasMFDerivAt
  have h5 := ((h.contMDiff_root y).mdifferentiableAt (by simp)).hasMFDerivAt
  have h6 (L : ℂ × ℂ →L[ℝ] ℂ) : mvfderiv I (fun y => L (q y).2) y v =
      L (mvfderiv I (fun y => (q y).2) y v) :=
    congrArg (fun T : E →L[ℝ] ℂ => T v) (L.hasMFDerivAt.comp y h5).mfderiv
  have h7 : mvfderiv I (fun y => (q y).2) y v = 0 :=
    Prod.ext ((h6 (.fst ℝ ℂ ℂ)).symm.trans h2) ((h6 (.snd ℝ ℂ ℂ)).symm.trans h3)
  refine (injective_iff_map_eq_zero _).1 (h.injective_mfderiv y) v ?_
  exact (congrArg (fun T : E →L[ℝ] E × ℂ × ℂ => T v) (h4.prodMk h5).mfderiv).trans
    (Prod.ext h1 h7)

private theorem contMDiff_comp (L : ℂ × ℂ →L[ℝ] ℂ) : ContMDiff I 𝓘(ℝ, ℂ) 1 fun y => L (q y).2 :=
  (L.contMDiff.comp h.contMDiff_root).of_le (by simp)

omit h in
private theorem _root_.FurtherProofs.Orbifold.IsHopfMap.contMDiff_comp (hψ : IsHopfMap I ψ)
    (L : ℂ × ℂ →L[ℝ] ℂ) : ContMDiff I 𝓘(ℝ, ℂ) 1 fun x => L (ψ x) :=
  (L.contMDiff.comp hψ.contMDiff).of_le (by simp)

/-- A root which is not zero is critical in the directions which the projection contracts. -/
private theorem mvfderiv_eq_zero (hψ : IsHopfMap I ψ) {L : ℂ × ℂ →L[ℝ] ℂ}
    (hL : ∀ y, L (q y).2 ^ 2 = L (ψ (q y).1)) {y : N} {v : TangentSpace I y}
    (hv : mfderiv I I (fun y => (q y).1) y v = 0) (h0 : L (q y).2 ≠ 0) :
    mvfderiv I (fun y => L (q y).2) y v = 0 := by
  have h1 := mvfderiv_eq_of_sq (h.contMDiff_proj.mdifferentiable (by simp) y)
    ((h.contMDiff_comp L).mdifferentiable one_ne_zero y)
    ((hψ.contMDiff_comp L).mdifferentiable one_ne_zero _) (.of_forall hL) v
  rw [hv, map_zero] at h1
  simpa [h0] using h1.symm

/-- The two roots do not vanish together. -/
theorem not_and_eq_zero (hψ : IsHopfMap I ψ) (y : N) : ¬((q y).2.1 = 0 ∧ (q y).2.2 = 0) :=
  fun h0 => hψ.ne_zero (q y).1 ((h.sq_eq y).symm.trans (by simp [h0.1, h0.2]))

/-- The first square root. -/
theorem isSimpleRoot_fst (hψ : IsHopfMap I ψ) : IsSimpleRoot I (fun y => (q y).1)
    (fun y => (q y).2.1) fun x => (ψ x).1 where
  contMDiff_root := h.contMDiff_comp (.fst ℝ ℂ ℂ)
  contMDiff := hψ.contMDiff_comp (.fst ℝ ℂ ℂ)
  sq_eq y := congrArg Prod.fst (h.sq_eq y)
  surjective {y} hy := hψ.surjective_fst (by rw [← h.sq_eq, hy, zero_pow two_ne_zero])
  eq_zero {y v} hy h1 h2 := h.eq_zero h1 h2 (h.mvfderiv_eq_zero hψ (L := .snd ℝ ℂ ℂ)
    (fun y => congrArg Prod.snd (h.sq_eq y)) h1 fun h3 => h.not_and_eq_zero hψ y ⟨hy, h3⟩)

/-- The second square root. -/
theorem isSimpleRoot_snd (hψ : IsHopfMap I ψ) : IsSimpleRoot I (fun y => (q y).1)
    (fun y => (q y).2.2) fun x => (ψ x).2 where
  contMDiff_root := h.contMDiff_comp (.snd ℝ ℂ ℂ)
  contMDiff := hψ.contMDiff_comp (.snd ℝ ℂ ℂ)
  sq_eq y := congrArg Prod.snd (h.sq_eq y)
  surjective {y} hy := hψ.surjective_snd (by rw [← h.sq_eq, hy, zero_pow two_ne_zero])
  eq_zero {y v} hy h1 h2 := h.eq_zero h1 (h.mvfderiv_eq_zero hψ (L := .fst ℝ ℂ ℂ)
    (fun y => congrArg Prod.fst (h.sq_eq y)) h1 fun h3 => h.not_and_eq_zero hψ y ⟨h3, hy⟩) h2

/-- Where both roots are not zero the projection is a local diffeomorphism. -/
theorem injective_mfderiv_proj (hψ : IsHopfMap I ψ) {y : N} (h1 : (q y).2.1 ≠ 0)
    (h2 : (q y).2.2 ≠ 0) : Injective (mfderiv I I (fun y => (q y).1) y) :=
  (injective_iff_map_eq_zero _).2 fun _ hv => h.eq_zero hv
    (h.mvfderiv_eq_zero hψ (L := .fst ℝ ℂ ℂ) (fun y => congrArg Prod.fst (h.sq_eq y)) hv h1)
    (h.mvfderiv_eq_zero hψ (L := .snd ℝ ℂ ℂ) (fun y => congrArg Prod.snd (h.sq_eq y)) hv h2)

omit h in
private theorem units_smul_sq (a : ℤˣ) (u : ℂ) : (a • u) ^ 2 = u ^ 2 := by
  obtain rfl | rfl := Int.units_eq_one_or a <;> simp [Units.smul_def]

private theorem exists_smul (g : ℤˣ × ℤˣ) (y : N) :
    ∃ z, q z = ((q y).1, g.1 • (q y).2.1, g.2 • (q y).2.2) := by
  refine h.range_eq.superset ?_
  show ((g.1 • (q y).2.1) ^ 2, (g.2 • (q y).2.2) ^ 2) = ψ (q y).1
  rw [units_smul_sq, units_smul_sq, h.sq_eq]

/-- The signs of the roots change. -/
private def flip (g : ℤˣ × ℤˣ) (y : N) : N := (h.exists_smul g y).choose

private theorem apply_flip (g : ℤˣ × ℤˣ) (y : N) :
    q (h.flip g y) = ((q y).1, g.1 • (q y).2.1, g.2 • (q y).2.2) := (h.exists_smul g y).choose_spec

/-- Two signs act on the manifold of the roots. -/
@[implicit_reducible]
def mulAction : MulAction (ℤˣ × ℤˣ) N where
  smul := h.flip
  one_smul y := h.isClosedEmbedding.injective ((h.apply_flip 1 y).trans (by simp))
  mul_smul g k y := h.isClosedEmbedding.injective <| by
    refine (h.apply_flip (g * k) y).trans (Eq.trans ?_ (h.apply_flip g (h.flip k y)).symm)
    rw [h.apply_flip k y]
    simp [mul_smul]

theorem apply_smul (g : ℤˣ × ℤˣ) (y : N) : letI := h.mulAction
    q (g • y) = ((q y).1, g.1 • (q y).2.1, g.2 • (q y).2.2) := h.apply_flip g y

theorem surjective_proj : Surjective fun y => (q y).1 := fun x => by
  obtain ⟨y, hy⟩ := h.range_eq.superset (show (x, (ψ x).1 ^ (((2 : ℕ) : ℂ)⁻¹),
    (ψ x).2 ^ (((2 : ℕ) : ℂ)⁻¹)) ∈ {p : M × ℂ × ℂ | (p.2.1 ^ 2, p.2.2 ^ 2) = ψ p.1} from
      Prod.ext (Complex.cpow_nat_inv_pow _ two_ne_zero) (Complex.cpow_nat_inv_pow _ two_ne_zero))
  exact ⟨y, congrArg Prod.fst hy⟩

omit h in
private theorem exists_units_smul {u v : ℂ} (e : u ^ 2 = v ^ 2) : ∃ a : ℤˣ, a • u = v := by
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 e
  · exact ⟨1, one_smul _ u⟩
  · exact ⟨-1, by simp [Units.smul_def]⟩

/-- The points over one point differ by signs. -/
theorem proj_eq_iff {y z : N} : letI := h.mulAction
    (q y).1 = (q z).1 ↔ ∃ g : ℤˣ × ℤˣ, g • y = z := by
  let _ := h.mulAction
  refine ⟨fun e => ?_, fun ⟨g, hg⟩ => by rw [← hg, h.apply_smul]⟩
  have h1 := (h.sq_eq y).trans ((congrArg ψ e).trans (h.sq_eq z).symm)
  obtain ⟨a, ha⟩ := exists_units_smul (congrArg Prod.fst h1)
  obtain ⟨b, hb⟩ := exists_units_smul (congrArg Prod.snd h1)
  exact ⟨(a, b), h.isClosedEmbedding.injective
    ((h.apply_smul _ y).trans (Prod.ext e (Prod.ext ha hb)))⟩

omit h in
private theorem units_smul_eq_iff {a : ℤˣ} {u : ℂ} : a • u = u ↔ a = 1 ∨ u = 0 := by
  obtain rfl | rfl := Int.units_eq_one_or a
  · simp
  · simp [Units.smul_def, neg_eq_self]

/-- The stabilisers. -/
theorem smul_eq_iff {g : ℤˣ × ℤˣ} {y : N} : letI := h.mulAction
    g • y = y ↔ (g.1 = 1 ∨ (q y).2.1 = 0) ∧ (g.2 = 1 ∨ (q y).2.2 = 0) := by
  let _ := h.mulAction
  rw [← h.isClosedEmbedding.injective.eq_iff, h.apply_smul, ← units_smul_eq_iff,
    ← units_smul_eq_iff, Prod.ext_iff, Prod.ext_iff]
  exact and_iff_right rfl

/-- The stabilisers have at most two elements. -/
theorem card_stabilizer_le (hψ : IsHopfMap I ψ) (y : N) : letI := h.mulAction
    Nat.card (MulAction.stabilizer (ℤˣ × ℤˣ) y) ≤ 2 := by
  let _ := h.mulAction
  obtain ⟨f, hf⟩ : ∃ f : MulAction.stabilizer (ℤˣ × ℤˣ) y → ℤˣ, Injective f := by
    obtain h0 | h0 := not_and_or.1 (h.not_and_eq_zero hψ y)
    · exact ⟨fun g => g.1.2, fun g k e => Subtype.ext (Prod.ext
        (((h.smul_eq_iff.1 g.2).1.resolve_right h0).trans
          ((h.smul_eq_iff.1 k.2).1.resolve_right h0).symm) e)⟩
    · exact ⟨fun g => g.1.1, fun g k e => Subtype.ext (Prod.ext e
        (((h.smul_eq_iff.1 g.2).2.resolve_right h0).trans
          ((h.smul_eq_iff.1 k.2).2.resolve_right h0).symm))⟩
  exact (Nat.card_le_card_of_injective f hf).trans_eq (by rw [Nat.card_eq_fintype_card]; rfl)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I ∞ N]

theorem contMDiff_smul (g : ℤˣ × ℤˣ) : letI := h.mulAction
    ContMDiff I I ∞ (g • · : N → N) := by
  let _ := h.mulAction
  let c := ContinuousLinearMap.id ℝ ℂ
  let L : ℂ × ℂ →L[ℝ] ℂ × ℂ := ((g.1 : ℤ) • c).prodMap ((g.2 : ℤ) • c)
  have h1 : q ∘ (g • · : N → N) = (fun p => (p.1, L p.2)) ∘ q := funext (h.apply_smul g)
  have h2 : ContMDiff I (I.prod 𝓘(ℝ, ℂ × ℂ)) ∞ (q ∘ (g • · : N → N)) := by
    rw [h1]
    exact (contMDiff_fst.prodMk (L.contMDiff.comp contMDiff_snd)).comp h.contMDiff
  exact fun y => Manifold.contMDiffAt_of_comp_immersion h.contMDiff (h.injective_mfderiv _)
    (h.isClosedEmbedding.isEmbedding.continuous_iff.2 h2.continuous).continuousAt (h2 y)

omit [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I ∞ N] in
/-- The projection is proper. -/
theorem isProperMap_proj [T2Space M] (hψ : IsHopfMap I ψ) : IsProperMap fun y => (q y).1 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  refine isProperMap_iff_isCompact_preimage.2 ⟨h.contMDiff_proj.continuous, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := (hK.image hψ.contMDiff.continuous).isBounded.subset_closedBall 0
  refine (h.isClosedEmbedding.isCompact_preimage (hK.prod
    (isCompact_closedBall (0 : ℂ × ℂ) (max 1 R)))).of_isClosed_subset
      (hK.isClosed.preimage h.contMDiff_proj.continuous) fun y hy => ⟨hy, ?_⟩
  have h1 : ‖ψ (q y).1‖ ≤ R := mem_closedBall_zero_iff.1 (hR (mem_image_of_mem ψ hy))
  have h2 {u : ℂ} (hu : ‖u ^ 2‖ ≤ R) : ‖u‖ ≤ max 1 R := by
    rw [norm_pow] at hu
    obtain h3 | h3 := le_total ‖u‖ 1
    · exact h3.trans (le_max_left 1 R)
    · exact le_trans (by nlinarith) (le_max_right 1 R)
  rw [← h.sq_eq] at h1
  exact mem_closedBall_zero_iff.2
    (max_le (h2 ((norm_fst_le _).trans h1)) (h2 ((norm_snd_le _).trans h1)))

/-- **The manifold is the quotient** of that of the square roots by two signs. -/
theorem isFiniteQuotient [T2Space M] (hψ : IsHopfMap I ψ) : letI := h.mulAction
    IsFiniteQuotient I (ℤˣ × ℤˣ) fun y => (q y).1 := by
  let _ := h.mulAction
  refine ⟨h.contMDiff_smul, h.contMDiff_proj.continuous, fun U hU => ?_, h.surjective_proj,
    h.proj_eq_iff, fun {_ _ g} c hg => ?_⟩
  · have h1 := (h.isProperMap_proj hψ).isClosedMap.isQuotientMap h.contMDiff_proj.continuous
      h.surjective_proj
    have h2 : (fun y => (q y).1) ⁻¹' ((fun y => (q y).1) '' U) =
        ⋃ g : ℤˣ × ℤˣ, (g • · : N → N) ⁻¹' U := by
      ext y
      simp only [mem_preimage, mem_image, mem_iUnion]
      refine ⟨fun ⟨z, hz, e⟩ => ?_,
        fun ⟨g, hg⟩ => ⟨g • y, hg, h.proj_eq_iff.2 ⟨g⁻¹, inv_smul_smul g y⟩⟩⟩
      obtain ⟨g, rfl⟩ := h.proj_eq_iff.1 e.symm
      exact ⟨g, hz⟩
    rw [← h1.isOpen_preimage, h2]
    exact isOpen_iUnion fun g => hU.preimage (h.contMDiff_smul g).continuous
  · have hp := h.contMDiff_proj.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    refine measure_mono_null (fun z hz => ?_) (measure_union_null
      ((h.isSimpleRoot_fst hψ).addHaar_zeros hp c) ((h.isSimpleRoot_snd hψ).addHaar_zeros hp c))
    obtain ⟨h1, h2⟩ := h.smul_eq_iff.1 hz.2
    refine (not_and_or.1 fun h3 => hg (Prod.ext h3.1 h3.2)).imp (fun h3 => ?_) fun h3 => ?_
    · exact ⟨hz.1, h1.resolve_left h3⟩
    · exact ⟨hz.1, h2.resolve_left h3⟩

end IsRootCover

end FurtherProofs.Orbifold
