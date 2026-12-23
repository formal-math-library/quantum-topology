/-
A faithful representation of a compact group with one index on all simple factors.
-/
import Canon.Lemmas.LowDimensionalTopology.LieDecomposition.ComplexifiedLieAlgebra
import Canon.Lemmas.Lie.SimpleSummands
import Canon.Lemmas.FurtherProofs.CompactFactors.Factors
import Canon.Lemmas.FurtherProofs.CompactFactors.MatrixForm
import Canon.Lemmas.FurtherProofs.CompactFactors.TraceIndex

/-!
# A faithful representation with one index on all simple factors

On each simple factor of a simply connected compact Lie group the trace form of a faithful unitary
representation is a natural multiple, the index, of the form for which long roots have square length
two. Adding multiples of the representations through the projections to the factors makes all
indices equal.

## Main results

* `FurtherProofs.CompactFactors.exists_faithful_trace_eq`
-/

open Matrix TensorProduct
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherProofs.CompactFactors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The sum of unitary representations. -/
theorem exists_unitarySum {A : Type*} [Fintype A] [DecidableEq A] {n : A → ℕ}
    {r : ∀ a, G →* unitaryGroup (Fin (n a)) ℂ} (hr : ∀ a, Continuous (r a)) :
    ∃ R : G →* unitaryGroup (Fin (Fintype.card (Σ a, Fin (n a)))) ℂ, Continuous R ∧
      (∀ a, R.ker ≤ (r a).ker) ∧
      let D := LieGroup.repDeriv (E := E) ((unitaryGroup _ ℂ).subtype.comp R)
      ∀ X Y : E, (D X * D Y).trace =
        ∑ a, (LieGroup.repDeriv (E := E) ((unitaryGroup _ ℂ).subtype.comp (r a)) X *
          LieGroup.repDeriv (E := E) ((unitaryGroup _ ℂ).subtype.comp (r a)) Y).trace := by
  let e := Fintype.equivFin (Σ a, Fin (n a))
  let Ψ : (∀ a, Matrix (Fin (n a)) (Fin (n a)) ℂ) →+* Matrix _ _ ℂ :=
    (reindexAlgEquiv ℂ ℂ e).toRingEquiv.toRingHom.comp (blockDiagonal'RingHom _ ℂ)
  have hΨ x : Ψ x = reindex e e (blockDiagonal' x) := rfl
  have hinj : Function.Injective Ψ :=
    (reindexAlgEquiv ℂ ℂ e).injective.comp blockDiagonal'_injective
  have htr x : (Ψ x).trace = ∑ a, (x a).trace := by
    rw [hΨ, ← trace_blockDiagonal']
    exact e.symm.sum_comp fun i ↦ blockDiagonal' x i i
  let Ψ' : (∀ a, Matrix (Fin (n a)) (Fin (n a)) ℂ) →ₗ[ℝ] Matrix _ _ ℂ :=
    { toFun := Ψ
      map_add' := map_add Ψ
      map_smul' := fun c x ↦ by
        rw [hΨ, blockDiagonal'_smul]
        rfl }
  let R : G →* unitaryGroup (Fin (Fintype.card (Σ a, Fin (n a)))) ℂ :=
    MonoidHom.codRestrict (Ψ.toMonoidHom.comp (MonoidHom.pi fun a ↦
      (unitaryGroup _ ℂ).subtype.comp (r a))) _ fun g ↦ by
        have h : star (Ψ fun a ↦ r a g) = Ψ fun a ↦ star (r a g : Matrix _ _ ℂ) := by
          rw [hΨ, hΨ, star_eq_conjTranspose, conjTranspose_reindex, blockDiagonal'_conjTranspose]
          rfl
        rw [mem_unitaryGroup_iff']
        refine (congrArg (· * Ψ fun a ↦ r a g) h).trans ?_
        rw [← map_mul, ← map_one Ψ]
        exact congrArg Ψ (funext fun a ↦ UnitaryGroup.star_mul_self (r a g))
  have hR g : (R g : Matrix _ _ ℂ) = Ψ fun a ↦ r a g := rfl
  refine ⟨R, ?_, fun a g hg ↦ ?_, ?_⟩
  · exact ((LinearMap.continuous_of_finiteDimensional Ψ').comp
      (continuous_pi fun a ↦ continuous_subtype_val.comp (hr a))).subtype_mk _
  · have h := congrArg Subtype.val (MonoidHom.mem_ker.1 hg)
    exact Subtype.ext (congrFun (hinj ((hR g).symm.trans (h.trans (map_one Ψ).symm))) a)
  · have hD (X : E) : LieGroup.repDeriv ((unitaryGroup _ ℂ).subtype.comp R) X =
        Ψ fun a ↦ LieGroup.repDeriv ((unitaryGroup _ ℂ).subtype.comp (r a)) X := by
      have h := (LinearMap.toContinuousLinearMap Ψ').hasFDerivAt.comp
        (LieGroup.ChartCalculus.origin 𝓘(ℝ, E) G) (hasFDerivAt_pi.2 fun a ↦
          LieGroup.hasFDerivAt_rep_param (φ := (unitaryGroup _ ℂ).subtype.comp (r a))
            (continuous_subtype_val.comp (hr a)))
      exact congrArg (· X) h.fderiv
    intro D X Y
    rw [hD, hD, ← map_mul, htr]
    rfl

/-- Two representations along a one-parameter subgroup. -/
theorem exists_oneParameter_prod {A A' : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A']
    {φ : G →* A} (hφ : Continuous φ) (hinj : Function.Injective φ) {ψ : G →* A'}
    (hψ : Continuous ψ) (v : E) :
    ∃ g : ℝ → G, ∀ t, φ (g t) = NormedSpace.exp (t • LieGroup.repDeriv φ v) ∧
      ψ (g t) = NormedSpace.exp (t • LieGroup.repDeriv ψ v) := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have : CompleteSpace A' := FiniteDimensional.complete ℝ A'
  obtain ⟨g, hg, -⟩ := LieGroup.exists_oneParameter_of_injective (φ := φ.prod ψ)
    (hφ.prodMk hψ) (fun a b h ↦ hinj (congrArg Prod.fst h)) v
  have h : LieGroup.repDeriv (φ.prod ψ) v = (LieGroup.repDeriv φ v, LieGroup.repDeriv ψ v) :=
    congrArg (· v) ((LieGroup.hasFDerivAt_rep_param hφ).prodMk
      (LieGroup.hasFDerivAt_rep_param hψ)).fderiv
  refine ⟨g, fun t ↦ ?_⟩
  have ht := hg t
  rw [h] at ht
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  let +nondep : NormedAlgebra ℚ A' := .restrictScalars ℚ ℝ A'
  exact ⟨(congrArg Prod.fst ht).trans (Prod.fst_exp _),
    (congrArg Prod.snd ht).trans (Prod.snd_exp _)⟩

section Sum

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsKilling ℂ L]

/-- **The trace form on the simple ideals.** -/
theorem exists_projection_trace {H : LieSubalgebra ℂ L} {β : LinearMap.BilinForm ℂ L}
    (hβ : H.IsLongRootNormalized β) {n : Type*} [Fintype n] [DecidableEq n]
    {φ : L →ₗ⁅ℂ⁆ Matrix n n ℂ} (hφ : Function.Injective φ) :
    ∃ (k : ℕ) (P : Fin k → L →ₗ⁅ℂ⁆ L) (m : Fin k → ℕ), (∀ i j, i ≠ j → ∀ x, P i (P j x) = 0) ∧
      (∀ x, ∑ j, P j x = x) ∧ (∀ j x, (∀ y, ⁅P j x, P j y⁆ = 0) → P j x = 0) ∧ (∀ j, 0 < m j) ∧
      (∀ j x y, (φ (P j x) * φ (P j y)).trace = m j * β (P j x) (P j y)) ∧
      (∀ x y, β x y = ∑ j, β (P j x) (P j y)) ∧
      ∀ x y, (φ x * φ y).trace = ∑ j, (φ (P j x) * φ (P j y)).trace := by
  obtain ⟨k, I, hI, ⟨e⟩⟩ := LieAlgebra.IsSemisimple.exists_equiv_directSum (R := ℂ) (L := L)
    (WellFoundedGT.finite_of_sSupIndep LieAlgebra.IsSemisimple.sSupIndep_isAtom)
  have (j : Fin k) : LieAlgebra.IsSimple ℂ (I j) :=
    LieAlgebra.IsSemisimple.isSimple_of_isAtom (I j) (hI j)
  let s := LieAlgebra.summandIncl e
  let p := LieAlgebra.summandProj e
  have h1 : ∀ i y, p i (s i y) = y := LieAlgebra.summandProj_summandIncl e
  have h2 : ∀ i j, i ≠ j → ∀ y, p j (s i y) = 0 := LieAlgebra.summandProj_summandIncl_of_ne e
  have h3 : ∀ x, (∀ i, p i x = 0) → x = 0 := LieAlgebra.eq_zero_of_summandProj_eq_zero e
  have hinj (j) : Function.Injective (s j) := Function.LeftInverse.injective (h1 j)
  have hrange (j) : (LieAlgebra.summandIdeal p j : Set L) = Set.range (s j) :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨p j x, (LieAlgebra.eq_incl_proj_of_mem s p h1 h2 h3 hx).symm⟩, by
      rintro ⟨y, rfl⟩
      exact LieAlgebra.incl_mem_summandIdeal s p h2 j y⟩
  choose H' hH' using fun j ↦ exists_isLongRootNormalized_restrict hβ (s j) (hinj j) ⟨_, hrange j⟩
  choose m hm htr using fun j ↦ exists_trace_mul_eq (hH' j) (φ := φ.comp (s j))
    (hφ.comp (hinj j))
  have hsum : ∀ x, ∑ j, s j (p j x) = x := LieAlgebra.sum_incl_proj s p h1 h2 h3
  have key {C : LinearMap.BilinForm ℂ L} (hC : C.lieInvariant L) (x y : L) :
      C x y = ∑ j, C (s j (p j x)) (s j (p j y)) := by
    conv_lhs => rw [← hsum x, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦
      apply_eq_of_lie_eq hC (LieAlgebra.lie_incl s p h1 h2 h3 y j) (p j x)
  refine ⟨k, fun j ↦ (s j).comp (p j), m, fun i j hij x ↦ ?_, hsum, fun j x h ↦ ?_, hm,
    fun j x y ↦ htr j _ _, key hβ.2.2.2.1, key (lieInvariant_matrixTraceForm φ)⟩
  · exact (congrArg (s i) (h2 j i hij.symm _)).trans (map_zero _)
  · have hz : p j x ∈ LieAlgebra.center ℂ (I j) := fun y ↦ by
      have h := congrArg (p j) (h (s j y))
      simp only [LieHom.comp_apply, h1, ← LieHom.map_lie, map_zero] at h
      rw [← lie_skew, h, neg_zero]
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hz
    exact (congrArg (s j) hz).trans (map_zero _)

end Sum

variable [SimplyConnectedSpace G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)}

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **A faithful representation with one index on all simple factors.** -/
theorem exists_faithful_trace_eq (hB : H.IsLongRootNormalized (-(B.baseChange ℂ))) :
    ∃ (n m : ℕ) (ρ : G →* unitaryGroup (Fin n) ℂ), 0 < n ∧ 0 < m ∧ Continuous ρ ∧
      Function.Injective ρ ∧
      let D := LieGroup.repDeriv (E := E) ((unitaryGroup (Fin n) ℂ).subtype.comp ρ)
      ∀ X Y : E, (D X * D Y).trace = -(m * B X Y : ℝ) := by
  have := LowDimensionalTopology.isKilling_complexifiedLieAlgebra (E := E) (G := G)
  have : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := inferInstanceAs (FiniteDimensional ℝ E)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, ρ, φ, hρ, hinj, hG, hφ⟩ := exists_matrixForm E G
  let ι := (unitaryGroup (Fin n) ℂ).subtype.comp ρ
  have hι : Continuous ι := continuous_subtype_val.comp hρ
  have hι' : Function.Injective ι := Subtype.val_injective.comp hinj
  have hu : MonoidHom.mrange ι ≤ unitaryGroup (Fin n) ℂ := by
    rintro _ ⟨g, rfl⟩
    exact (ρ g).2
  replace hG : LieAlgebra.IsKilling.IsSimplyConnectedCompactForm (MonoidHom.mrange ι) φ := by
    rwa [← show MonoidHom.mrange ι = ρ.range.toSubmonoid.map (unitaryGroup _ ℂ).subtype from
      (MonoidHom.map_mrange ..).symm] at hG
  obtain ⟨k, P, m, hP, hsum, hcentre, hm, htr, hβ, hT⟩ := exists_projection_trace hB
    (φ := { φ with map_lie' := hG.map_lie _ _ }) hG.injective
  choose π hπ hexp using fun j ↦ exists_endomorphism hι hι' hG (P j) fun x hx ↦
    hG.map_mem_lieAlgebra hu hP hsum hcentre hx j
  have hD (j) (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
      LieGroup.repDeriv (E := E) (ι.comp (π j)) X = φ (P j (1 ⊗ₜ[ℝ] X)) := by
    obtain ⟨g, hg⟩ := exists_oneParameter_prod (E := E) hι hι' (ψ := ι.comp (π j))
      (hι.comp (hπ j)) X
    have h (t : ℝ) : ι (g t) = NormedSpace.exp (t • φ (1 ⊗ₜ[ℝ] X)) :=
      (hg t).1.trans (congrArg (fun D ↦ NormedSpace.exp (t • D)) (hφ X).symm)
    refine (JonesRep.hasDerivAt_exp_smul_zero _).unique
      ((JonesRep.hasDerivAt_exp_smul_zero _).congr_of_eventuallyEq (.of_forall fun t ↦ ?_))
    exact (hg t).2.symm.trans (hexp j _ (fun t ↦ ⟨g t, h t⟩) (g t) t (h t))
  let N (j : Fin k) : ℕ := ∏ i ∈ Finset.univ.erase j, m i - 1
  let r : ∀ a : Option (Option (Σ j, Fin (N j))), G →* unitaryGroup (Fin (a.elim 1 fun _ ↦ n)) ℂ
    | none => 1
    | some none => ρ
    | some (some a) => ρ.comp (π a.1)
  have hr : ∀ a, Continuous (r a)
    | none => continuous_const
    | some none => hρ
    | some (some a) => hρ.comp (hπ a.1)
  obtain ⟨R, hR, hker, htrR⟩ := exists_unitarySum (E := E) hr
  refine ⟨_, ∏ j, m j, R, ?_, Finset.prod_pos fun j _ ↦ hm j, hR, ?_, fun X Y ↦ ?_⟩
  · exact Fintype.card_pos_iff.2 ⟨⟨none, (0 : Fin 1)⟩⟩
  · rw [← MonoidHom.ker_eq_bot_iff, ← le_bot_iff, ← (MonoidHom.ker_eq_bot_iff ρ).2 hinj]
    exact hker (some none)
  · have h0 : LieGroup.repDeriv (E := E) ((unitaryGroup _ ℂ).subtype.comp (r none)) = 0 :=
      fderiv_const_apply _
    have hN (j) : ((1 + N j : ℕ) : ℂ) * m j = (∏ i, m i : ℕ) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Nat.cast_mul, Nat.add_sub_cancel']
      exact Finset.prod_pos fun i _ ↦ hm i
    let x : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G := 1 ⊗ₜ[ℝ] X
    let y : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G := 1 ⊗ₜ[ℝ] Y
    have h1 : (LieGroup.repDeriv (E := E) ι X * LieGroup.repDeriv (E := E) ι Y).trace =
        ∑ j, (φ (P j x) * φ (P j y)).trace :=
      (congrArg Matrix.trace (congrArg₂ _ (hφ X).symm (hφ Y).symm)).trans (hT x y)
    have h2 (j) : (LieGroup.repDeriv (E := E) (ι.comp (π j)) X *
        LieGroup.repDeriv (E := E) (ι.comp (π j)) Y).trace = (φ (P j x) * φ (P j y)).trace :=
      congrArg Matrix.trace (congrArg₂ _ (hD j X) (hD j Y))
    rw [htrR, Fintype.sum_option, Fintype.sum_option, Fintype.sum_sigma, h0]
    refine (congrArg₂ _ ((congrArg Matrix.trace (zero_mul (0 : Matrix (Fin 1) (Fin 1) ℂ))).trans
      (Matrix.trace_zero _ _)) (congrArg₂ _ h1 (Finset.sum_congr rfl fun j _ ↦
      (Finset.sum_congr rfl fun c _ ↦ h2 j).trans (Finset.sum_const _)))).trans ?_
    have h3 (j) : (φ (P j x) * φ (P j y)).trace +
        (Finset.univ : Finset (Fin (N j))).card • (φ (P j x) * φ (P j y)).trace =
          (∏ i, m i : ℕ) * (-(B.baseChange ℂ)) (P j x) (P j y) := by
      rw [show (φ (P j x) * φ (P j y)).trace = _ from htr j x y, ← hN, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [zero_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦ h3 j, ← Finset.mul_sum,
      ← hβ, LinearMap.neg_apply, LinearMap.neg_apply,
      show B.baseChange ℂ x y = (B X Y : ℂ) from (LinearMap.BilinForm.baseChange_tmul ..).trans
        (by simp)]
    push_cast
    ring

end FurtherProofs.CompactFactors
