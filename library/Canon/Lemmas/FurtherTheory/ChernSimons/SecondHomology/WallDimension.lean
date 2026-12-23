/-
The dimension of the walls of a simply connected compact form.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.SecondHomology.ExpProduct
import Canon.Lemmas.Lie.CompactStrata.Strata
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The walls of a simply connected compact form

The conjugates of the torus points at which a root has the value one form a set of dimension three
less than the group.  So finitely many smooth triangles of the group can be moved off all these
sets by one left translation.

## Main results

* `FurtherTheory.SecondHomology.exists_forall_mul_notMem_wall`
-/

open Module Set NormedSpace LieAlgebra LieStrata Topology
open scoped Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace FurtherTheory.SecondHomology

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Submonoid (Matrix n n ℂ)}
  {τ : L →ₛₗ[starRingEnd ℂ] L} [IsKilling ℂ L] [FiniteDimensional ℂ L]

/-- A set that contains the exponentials of a subspace has at least its dimension. -/
theorem finrank_le_dimH_of_exp_mem {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] (𝔤 : Submodule ℝ 𝔸) {S : Set 𝔸} (h : ∀ X ∈ 𝔤, exp X ∈ S) :
    (finrank ℝ 𝔤 : ENNReal) ≤ dimH S := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have hd : HasStrictFDerivAt (exp : 𝔸 → 𝔸)
      ((ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 ≃L[ℝ] 𝔸) : 𝔸 →L[ℝ] 𝔸) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℝ)
  obtain ⟨s, h0, hs, happ⟩ := hd.approximates_deriv_on_open_nhds
  have hanti := happ.antilipschitz ((subsingleton_or_nontrivial 𝔸).imp id fun hn => by
    have := hn
    have : 0 < ‖((ContinuousLinearEquiv.refl ℝ 𝔸).symm : 𝔸 →L[ℝ] 𝔸)‖₊ :=
      (ContinuousLinearEquiv.refl ℝ 𝔸).nnnorm_symm_pos
    exact NNReal.half_lt_self (inv_pos.2 this).ne')
  let T : Set s := {X | (X : 𝔸) ∈ 𝔤}
  have h1 : dimH T ≤ dimH S := (hanti.le_dimH_image T).trans (dimH_mono (by
    rintro _ ⟨X, hX, rfl⟩
    exact h X hX))
  have h2 : dimH T = dimH ((↑) '' T : Set 𝔸) := (isometry_subtype_coe.dimH_image T).symm
  have h3 : ((↑) '' T : Set 𝔸) = (↑) '' ((↑) ⁻¹' s : Set 𝔤) := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨⟨Y, hY⟩, Y.2, rfl⟩
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨⟨Y, hY⟩, Y.2, rfl⟩
  have h4 : dimH ((↑) '' ((↑) ⁻¹' s : Set 𝔤) : Set 𝔸) = dimH ((↑) ⁻¹' s : Set 𝔤) :=
    isometry_subtype_coe.dimH_image _
  have h5 : ((↑) ⁻¹' s : Set 𝔤) ∈ 𝓝 (0 : 𝔤) :=
    (hs.preimage continuous_subtype_val).mem_nhds h0
  rw [h2, h3, h4, Real.dimH_of_mem_nhds h5] at h1
  exact h1

variable (b τ φ) in
/-- The torus directions and the plane of a root vector `e`. -/
def rootPlane (e : L) : (ι → ℝ) × ℂ →ₗ[ℝ] Matrix n n ℂ where
  toFun p := torusDir b φ p.1 + φ (p.2 • e + τ (p.2 • e))
  map_add' p q := by simp [torusDir, add_smul]; abel
  map_smul' c p := by
    have h1 := IsCompactFrame.torusDir_map_smul (b := b) (φ := φ) c p.1
    have h2 : (c • p.2) • e + τ ((c • p.2) • e) = (c : ℂ) • (p.2 • e + τ (p.2 • e)) := by
      rw [Complex.real_smul, mul_smul, LinearMap.map_smulₛₗ τ (c : ℂ), Complex.conj_ofReal,
        smul_add]
    rw [Prod.smul_fst, Prod.smul_snd, h1, h2, map_smul φ (c : ℂ), Complex.coe_smul,
      RingHom.id_apply, smul_add]

variable (hF : IsCompactFrame G φ b τ)
include hF

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The torus directions and the plane of a root vector are independent. -/
theorem rootPlane_injective {γ : ι → ℝ} {e : L}
    (ht : IsSl2Triple (cartanVec b γ) e (-τ e)) : Function.Injective (rootPlane b φ τ e) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨x, z⟩ h
  have h0 : (2 * Real.pi * Complex.I : ℂ) • cartanVec b x + (z • e + τ (z • e)) = 0 := by
    refine hF.isCompactForm.injective ?_
    rw [map_zero, map_add]
    exact h
  have h₁ : ⁅cartanVec b γ, e⁆ = (2 : ℂ) • e := by
    rw [ht.lie_h_e_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
  have h₂ : ⁅cartanVec b γ, τ e⁆ = -((2 : ℂ) • τ e) := by
    have h := ht.lie_h_f_nsmul
    rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat, lie_neg, smul_neg, neg_neg] at h
    rw [← neg_eq_iff_eq_neg, h]
  have h₃ : ⁅cartanVec b γ, cartanVec b x⁆ = 0 := by
    simp only [cartanVec, LinearMap.coe_mk, AddHom.coe_mk, sum_lie, lie_sum, smul_lie, lie_smul,
      b.lie_h_h, smul_zero, Finset.sum_const_zero]
  have e₁ := congrArg (fun v => ⁅cartanVec b γ, v⁆) h0
  simp only [LinearMap.map_smulₛₗ, lie_add, lie_smul, h₁, h₂, h₃, lie_zero, smul_zero, zero_add,
    smul_neg] at e₁
  have e₂ := congrArg (fun v => ⁅cartanVec b γ, v⁆) e₁
  simp only [lie_add, lie_smul, lie_neg, h₁, h₂, lie_zero, smul_neg, neg_neg] at e₂
  have hz : (8 * z) • e = 0 := by
    have h := congrArg₂ (· + ·) (congrArg ((2 : ℂ) • ·) e₁) e₂
    simp only [smul_zero, add_zero] at h
    rw [← h]
    module
  have hz0 : z = 0 := by simpa [ht.e_ne_zero] using hz
  subst hz0
  have hx : x = 0 := by
    refine IsCompactFrame.cartanVec_injective (b := b) ?_
    rw [map_zero]
    simpa [Complex.two_pi_I_ne_zero] using h0
  rw [hx]
  rfl

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The torus directions and the plane of a root vector lie in the Lie algebra. -/
theorem rootPlane_mem (e : L) (p : (ι → ℝ) × ℂ) : rootPlane b φ τ e p ∈ Gauge.lieAlgebra G := by
  refine (hF.mem_lieAlgebra _).2 ⟨(((2 * Real.pi : ℝ) : ℂ) * Complex.I) • cartanVec b p.1 +
    (p.2 • e + τ (p.2 • e)), ?_, ?_⟩
  · rw [map_add, hF.conj_smul_cartanVec, map_add, hF.conj_conj, add_comm (τ (p.2 • e))]
  · rw [map_add, ← IsCompactFrame.torusDir_eq]
    rfl

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The torus directions and the plane of a root vector commute with the torus points at which the
root is integral. -/
theorem commute_torusPoint_rootPlane {β : ι → ℤ} {e : L} (he : e ∈ b.weightSpace β) {x : ι → ℝ}
    (hx : ∃ k : ℤ, rootForm b β x = k) (p : (ι → ℝ) × ℂ) :
    Commute (torusPoint b φ x) (rootPlane b φ τ e p) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  refine ((hF.commute_torusDir x p.1).exp_left).add_right ?_
  rw [map_add]
  have he' : p.2 • e ∈ b.weightSpace β := Submodule.smul_mem _ _ he
  refine (hF.commute_torusPoint_map he' hx).add_right (hF.commute_torusPoint_map
    (b.conjugation_mem_weightSpace τ hF.conj_lie hF.conj_h he') ?_)
  obtain ⟨k, hk⟩ := hx
  exact ⟨-k, by rw [rootForm_neg, LinearMap.neg_apply, hk, Int.cast_neg]⟩

/-- A complement of the torus directions and the plane of a root vector in the Lie algebra. -/
theorem exists_complement {𝔤 : Submodule ℝ (Matrix n n ℂ)}
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra G) {β : ι → ℤ} (hβ : β ≠ 0)
    (hne : b.weightSpace β ≠ ⊥) :
    ∃ V W : Submodule ℝ (Matrix n n ℂ), V ⊔ W = 𝔤 ∧
      finrank ℝ V + Fintype.card ι + 2 = finrank ℝ 𝔤 ∧
      ∀ x, rootForm b β x = 1 → ∀ Z ∈ W, Commute (torusPoint b φ x) Z := by
  obtain ⟨γ, e, he, -, ht⟩ := hF.exists_coroot hβ hne
  let W := LinearMap.range (rootPlane b φ τ e)
  have hW : W ≤ 𝔤 := by
    rintro _ ⟨p, rfl⟩
    exact (h𝔤 _).2 (rootPlane_mem hF e p)
  obtain ⟨C, hC⟩ := W.exists_isCompl
  have hsup : 𝔤 ⊓ C ⊔ W = 𝔤 := by
    rw [sup_comm, inf_comm, ← sup_inf_assoc_of_le C hW, hC.sup_eq_top, top_inf_eq]
  refine ⟨𝔤 ⊓ C, W, hsup, ?_, ?_⟩
  · have h := Submodule.finrank_sup_add_finrank_inf_eq (𝔤 ⊓ C) W
    have hbot : 𝔤 ⊓ C ⊓ W = ⊥ := by
      rw [inf_assoc, inf_comm C, hC.inf_eq_bot, inf_bot_eq]
    have hWr : finrank ℝ W = Fintype.card ι + 2 := by
      rw [LinearMap.finrank_range_of_inj (rootPlane_injective hF ht), finrank_prod,
        finrank_fintype_fun_eq_card, Complex.finrank_real_complex]
    rw [hsup, hbot, finrank_bot, add_zero, hWr] at h
    omega
  · rintro x hx _ ⟨p, rfl⟩
    exact commute_torusPoint_rootPlane hF he ⟨1, by rw [hx, Int.cast_one]⟩ p

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- Finitely many translates of the products of two exponentials cover the group. -/
theorem exists_finset_cover {V W : Submodule ℝ (Matrix n n ℂ)}
    (hVW : ∀ X, X ∈ V ⊔ W ↔ X ∈ Gauge.lieAlgebra G) :
    ∃ T : Finset (Matrix n n ℂ), (∀ t ∈ T, t ∈ G) ∧
      ∀ k ∈ G, ∃ t ∈ T, ∃ X ∈ V, ∃ Z ∈ W, t * (exp X * exp Z) = k := by
  have hev := eventually_exists_exp_mul_exp hF.isCompactForm.isCompact.isClosed
    (fun g hg => ⟨_, hF.adjugate_mem hg, hF.mul_adjugate hg⟩) hVW
  obtain ⟨T, hT, hcov⟩ := hF.isCompactForm.isCompact.elim_nhds_subcover
    (fun t => {k | t.adjugate * k ∈ G → ∃ X ∈ V, ∃ Z ∈ W, exp X * exp Z = t.adjugate * k})
    fun t ht => by
      have hc : Filter.Tendsto (fun k => t.adjugate * k) (𝓝 t) (𝓝 1) :=
        (continuous_const.mul continuous_id).tendsto' t 1 (hF.adjugate_mul ht)
      exact hc.eventually hev
  refine ⟨T, hT, fun k hk => ?_⟩
  obtain ⟨t, ht, h⟩ := mem_iUnion₂.1 (hcov hk)
  obtain ⟨X, hX, Z, hZ, hXZ⟩ := h (mul_mem (hF.adjugate_mem (hT t ht)) hk)
  exact ⟨t, ht, X, hX, Z, hZ, by rw [hXZ, ← mul_assoc, hF.mul_adjugate (hT t ht), one_mul]⟩

/-- The conjugates of the torus points at which a root has the value one, multiplied by the points
of a smooth triangle, form a set of dimension less than that of the group. -/
theorem dimH_wall_mul_lt {𝔤 : Submodule ℝ (Matrix n n ℂ)}
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra G) {β : ι → ℤ} (hβ : β ≠ 0)
    (hne : b.weightSpace β ≠ ⊥) {f : (Fin 2 → ℝ) → Matrix n n ℂ} {K : Set (Fin 2 → ℝ)}
    (hK : Convex ℝ K) (hf : ContDiffOn ℝ 1 f K) :
    dimH {w | ∃ k ∈ G, ∃ x, rootForm b β x = 1 ∧ ∃ s ∈ K,
      k * torusPoint b φ x * k.adjugate * f s = w} < finrank ℝ 𝔤 := by
  obtain ⟨V, W, hVW, hdim, hcomm⟩ := exists_complement hF h𝔤 hβ hne
  obtain ⟨T, hT, hcov⟩ := exists_finset_cover hF (V := V) (W := W) fun X => by rw [hVW, h𝔤]
  obtain ⟨γ, e, he, hγ, ht⟩ := hF.exists_coroot hβ hne
  let P := V × LinearMap.ker (rootForm b β) × (Fin 2 → ℝ)
  let F : Matrix n n ℂ → P → Matrix n n ℂ := fun t p =>
    t * exp (p.1 : Matrix n n ℂ) * torusPoint b φ ((1 / 2 : ℝ) • γ + p.2.1) *
      (exp (-(p.1 : Matrix n n ℂ)) * t.adjugate) * f p.2.2
  have hsub : {w | ∃ k ∈ G, ∃ x, rootForm b β x = 1 ∧ ∃ s ∈ K,
      k * torusPoint b φ x * k.adjugate * f s = w} ⊆
      ⋃ t ∈ T, F t '' (univ ×ˢ univ ×ˢ K) := by
    rintro _ ⟨k, hk, x, hx, s, hs, rfl⟩
    obtain ⟨t, ht', X, hX, Z, hZ, rfl⟩ := hcov k hk
    have hexp : ∀ Y ∈ V ⊔ W, exp Y ∈ G ∧ (exp Y).adjugate = exp (-Y) := fun Y hY => by
      have h : exp Y ∈ G := by simpa using (h𝔤 Y).1 (hVW ▸ hY) 1
      exact ⟨h, left_inv_eq_right_inv (hF.adjugate_mul h) (exp_mul_exp_neg Y)⟩
    obtain ⟨hXG, hXa⟩ := hexp X (Submodule.mem_sup_left hX)
    obtain ⟨hZG, -⟩ := hexp Z (Submodule.mem_sup_right hZ)
    have hfix := hF.conj_eq_self_of_commute hZG (hcomm x hx Z hZ).exp_right
    refine mem_iUnion₂.2 ⟨t, ht', (⟨X, hX⟩, ⟨x - (1 / 2 : ℝ) • γ, ?_⟩, s),
      ⟨trivial, trivial, hs⟩, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, map_smul, hγ, hx, smul_eq_mul]
      norm_num
    · show t * exp X * torusPoint b φ ((1 / 2 : ℝ) • γ + (x - (1 / 2 : ℝ) • γ)) *
        (exp (-X) * t.adjugate) * f s = _
      rw [add_sub_cancel, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hXa]
      conv_lhs => rw [← hfix]
      simp only [mul_assoc]
  have hP : finrank ℝ P + 1 = finrank ℝ 𝔤 := by
    have hker : finrank ℝ (LinearMap.ker (rootForm b β)) + 1 = Fintype.card ι := by
      have h0 : rootForm b β ≠ 0 := fun h => by simp [h] at hγ
      rw [Module.Dual.finrank_ker_add_one_of_ne_zero h0, finrank_fintype_fun_eq_card]
    rw [finrank_prod, finrank_prod, finrank_fin_fun]
    omega
  have hle : ∀ t ∈ T, dimH (F t '' (univ ×ˢ univ ×ˢ K)) ≤ finrank ℝ P := fun t _ => by
    have hexp : ContDiff ℝ 1 (exp : Matrix n n ℂ → Matrix n n ℂ) :=
      contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt
    let D : (ι → ℝ) →L[ℝ] Matrix n n ℂ := LinearMap.toContinuousLinearMap
      { toFun := torusDir b φ
        map_add' := IsCompactFrame.torusDir_map_add
        map_smul' := IsCompactFrame.torusDir_map_smul }
    have hX : ContDiff ℝ 1 fun p : P => (p.1 : Matrix n n ℂ) :=
      V.subtypeL.contDiff.comp contDiff_fst
    have hy : ContDiff ℝ 1 fun p : P => (p.2.1 : ι → ℝ) :=
      (LinearMap.ker (rootForm b β)).subtypeL.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have hF' : ContDiffOn ℝ 1 (F t) (univ ×ˢ univ ×ˢ K) := by
      refine ContDiffOn.mul (ContDiff.contDiffOn ?_) (hf.comp (g := f)
        (contDiff_snd.comp contDiff_snd).contDiffOn fun p hp => hp.2.2)
      exact ((contDiff_const.mul (hexp.comp hX)).mul (hexp.comp (D.contDiff.comp
        (contDiff_const.add hy)))).mul ((hexp.comp hX.neg).mul contDiff_const)
    refine (hF'.dimH_image_le (convex_univ.prod (convex_univ.prod hK)) Subset.rfl).trans ?_
    exact (dimH_mono (subset_univ _)).trans (Real.dimH_univ_eq_finrank P).le
  refine (dimH_mono hsub).trans_lt ?_
  rw [← T.set_biUnion_coe, dimH_bUnion T.countable_toSet]
  refine (iSup₂_le hle).trans_lt ?_
  exact_mod_cast (by omega : finrank ℝ P < finrank ℝ 𝔤)

/-- **Triangles can be moved off the walls.**  For finitely many smooth triangles in the group there
is a left translation that takes them off the conjugates of the torus points at which a root has
the value one. -/
theorem exists_forall_mul_notMem_wall {J : Type*} [Finite J] (f : J → (Fin 2 → ℝ) → Matrix n n ℂ)
    (K : J → Set (Fin 2 → ℝ)) (hK : ∀ j, Convex ℝ (K j)) (hf : ∀ j, ContDiffOn ℝ 1 (f j) (K j))
    (hfG : ∀ j, ∀ s ∈ K j, f j s ∈ G) :
    ∃ g ∈ G, ∀ j, ∀ s ∈ K j, ∀ α ∈ rootForms b, ∀ k ∈ G, ∀ x, α x = 1 →
      k * torusPoint b φ x * k.adjugate ≠ g * f j s := by
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hF.isCompactForm.isCompact.isClosed
  by_contra! hcon
  let R : Set (ι → ℤ) := {β | β ≠ 0 ∧ b.weightSpace β ≠ ⊥}
  have hR : Finite R := b.finite_setOf_weightSpace_ne_bot.subset fun _ h => h.2
  let B : J × R → Set (Matrix n n ℂ) := fun q =>
    {w | ∃ k ∈ G, ∃ x, rootForm b q.2 x = 1 ∧ ∃ s ∈ K q.1,
      k * torusPoint b φ x * k.adjugate * Ring.inverse (f q.1 s) = w}
  have hsub : ∀ g ∈ G, ∃ q, g ∈ B q := fun g hg => by
    obtain ⟨j, s, hs, α, hα, k, hk, x, hx, h⟩ := hcon g hg
    obtain ⟨β, hβ, hne, rfl⟩ := mem_rootForms.1 hα
    refine ⟨(j, ⟨β, hβ, hne⟩), k, hk, x, hx, s, hs, ?_⟩
    rw [h, mul_assoc, Ring.mul_inverse_cancel _ (hF.isCompactForm.isUnit _ (hfG j s hs)), mul_one]
  have : Nonempty (J × R) := ⟨(hsub 1 (one_mem G)).choose⟩
  obtain ⟨q, hq⟩ := Finite.exists_max fun q => dimH (B q)
  have h1 := finrank_le_dimH_of_exp_mem 𝔤 (S := ⋃ q, B q) fun X hX =>
    mem_iUnion.2 (hsub _ (by simpa using (h𝔤 X).1 hX 1))
  rw [dimH_iUnion] at h1
  refine ((h1.trans (iSup_le hq)).trans_lt (dimH_wall_mul_lt hF h𝔤 q.2.2.1 q.2.2.2 (hK q.1)
    (f := fun s => Ring.inverse (f q.1 s)) fun s hs => ?_)).false
  obtain ⟨u, hu⟩ := hF.isCompactForm.isUnit _ (hfG q.1 s hs)
  exact (hu ▸ contDiffAt_ringInverse ℝ u :
    ContDiffAt ℝ 1 Ring.inverse (f q.1 s)).comp_contDiffWithinAt s (hf q.1 s hs)

end FurtherTheory.SecondHomology
