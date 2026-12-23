import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Products with an exterior algebra

Suppose that pairs of vectors `(x, y)` act on a module by operators with square `∑ xᵢ yᵢ`.  Then the
module is the product of an exterior algebra with the vectors that all `(0, y)` kill: the `(x, 0)`
act by multiplication and the `(0, y)` by contraction.

## Main results

* `FurtherTheory.exists_exterior_equiv`: the isomorphism.
-/

open scoped TensorProduct

noncomputable section

namespace FurtherTheory

variable {R ι V P : Type*} [CommRing R] [Fintype ι] [AddCommGroup V] [Module R V] [AddCommGroup P]
  [Module R P]

/-- A pair `(x, y)` acts on the exterior algebra by multiplication with `x` and contraction with
`y`. -/
def exteriorPair : (ι → R) × (ι → R) →ₗ[R] Module.End R (ExteriorAlgebra R (ι → R)) :=
  LinearMap.mul R _ ∘ₗ ExteriorAlgebra.ι R ∘ₗ LinearMap.fst R _ _ + CliffordAlgebra.contractLeft ∘ₗ
    Fintype.linearCombination R (fun i => LinearMap.proj i) ∘ₗ LinearMap.snd R _ _

theorem exteriorPair_apply (u : (ι → R) × (ι → R)) (ω : ExteriorAlgebra R (ι → R)) :
    exteriorPair u ω = ExteriorAlgebra.ι R u.1 * ω +
      CliffordAlgebra.contractLeft (∑ i, u.2 i • LinearMap.proj i) ω :=
  rfl

section Pairs

variable {γ : (ι → R) × (ι → R) →ₗ[R] Module.End R P}
  (hγ : ∀ u v, γ u (γ u v) = (∑ i, u.1 i * u.2 i) • v)
include hγ

theorem pair_anticomm (u u' : (ι → R) × (ι → R)) (v : P) :
    γ u (γ u' v) = (∑ i, (u.1 i * u'.2 i + u'.1 i * u.2 i)) • v - γ u' (γ u v) := by
  have h := hγ (u + u') v
  rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, hγ, hγ] at h
  have e : (∑ i, (u + u').1 i * (u + u').2 i) = (∑ i, u.1 i * u.2 i) + (∑ i, u'.1 i * u'.2 i) +
      ∑ i, (u.1 i * u'.2 i + u'.1 i * u.2 i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
  rw [e, add_smul, add_smul, ← sub_eq_zero] at h
  rw [← sub_eq_zero, ← h]
  abel

theorem killed_anticomm (y y' : ι → R) (v : P) :
    γ (0, y) (γ (0, y') v) = -γ (0, y') (γ (0, y) v) := by
  rw [pair_anticomm hγ]
  simp

variable [DecidableEq ι]

/-- The operators of one index. -/
theorem single_anticomm (i : ι) (y : ι → R) (v : P) :
    γ (0, y) (γ (Pi.single i 1, 0) v) = y i • v - γ (Pi.single i 1, 0) (γ (0, y) v) := by
  rw [pair_anticomm hγ]
  simp [Pi.single_apply]

omit hγ [Fintype ι] in
/-- A vector that is killed by the operators away from `insert i B`, and by that of `i`, is killed
by those away from `B`. -/
theorem killed_of_insert {i : ι} {B : Finset ι} {v : P}
    (h : ∀ y : ι → R, (∀ j ∈ insert i B, y j = 0) → γ (0, y) v = 0)
    (hi : γ (0, Pi.single i 1) v = 0) (y : ι → R) (hy : ∀ j ∈ B, y j = 0) : γ (0, y) v = 0 := by
  have e : ((0 : ι → R), y) = y i • (0, Pi.single i 1) + (0, Function.update y i 0) := by
    refine Prod.ext (by simp) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [e, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hi, smul_zero, zero_add]
  refine h _ fun j hj => ?_
  rcases Finset.mem_insert.1 hj with rfl | hj
  · simp
  · by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, hy j hj]

/-- The vectors that the operators of all `(0, y)` kill generate the module. -/
theorem eq_top_of_killed {N : Submodule R P} (h0 : ∀ v, (∀ y, γ (0, y) v = 0) → v ∈ N)
    (h1 : ∀ x, ∀ v ∈ N, γ (x, 0) v ∈ N) : N = ⊤ := by
  suffices ∀ (B : Finset ι) v, (∀ y, (∀ j ∈ B, y j = 0) → γ (0, y) v = 0) → v ∈ N from
    eq_top_iff.2 fun v _ => this Finset.univ v fun y hy => by
      rw [show y = 0 from funext fun j => hy j (Finset.mem_univ j), Prod.mk_zero_zero, map_zero]
      rfl
  intro B
  induction B using Finset.induction_on with
  | empty => exact fun v hv => h0 v fun y => hv y fun j hj => absurd hj (Finset.notMem_empty j)
  | insert i B hi ih =>
    intro v hv
    have hsq : γ (0, Pi.single i 1) (γ (0, Pi.single i 1) v) = 0 := by
      rw [hγ]; simp
    have h₁ : γ (0, Pi.single i 1) v ∈ N := ih _ (killed_of_insert (i := i) (fun y hy => by
      rw [killed_anticomm hγ, hv y hy, map_zero, neg_zero]) hsq)
    have h₂ : v - γ (Pi.single i 1, 0) (γ (0, Pi.single i 1) v) ∈ N :=
      ih _ (killed_of_insert (i := i) (fun y hy => by
        rw [map_sub, hv y hy, single_anticomm hγ, hy i (Finset.mem_insert_self i B), zero_smul,
          killed_anticomm hγ, hv y hy]
        simp) (by rw [map_sub, single_anticomm hγ, hsq]; simp))
    have h := N.add_mem h₂ (h1 (Pi.single i 1) _ h₁)
    rwa [sub_add_cancel] at h

/-- A submodule without vectors that the operators of all `(0, y)` kill is trivial. -/
theorem eq_bot_of_killed {N : Submodule R P} (h0 : ∀ v ∈ N, (∀ y, γ (0, y) v = 0) → v = 0)
    (h1 : ∀ y, ∀ v ∈ N, γ (0, y) v ∈ N) : N = ⊥ := by
  suffices ∀ (B : Finset ι), ∀ v ∈ N, (∀ y, (∀ j ∈ B, y j = 0) → γ (0, y) v = 0) → v = 0 from
    eq_bot_iff.2 fun v hv => (Submodule.mem_bot R).2 (this Finset.univ v hv fun y hy => by
      rw [show y = 0 from funext fun j => hy j (Finset.mem_univ j), Prod.mk_zero_zero, map_zero]
      rfl)
  intro B
  induction B using Finset.induction_on with
  | empty => exact fun v hv h => h0 v hv fun y => h y fun j hj => absurd hj (Finset.notMem_empty j)
  | insert i B hi ih =>
    intro v hv h
    refine ih v hv (killed_of_insert h (ih _ (h1 _ v hv) ?_))
    exact killed_of_insert (i := i) (fun y hy => by
      rw [killed_anticomm hγ, h y hy, map_zero, neg_zero]) (by rw [hγ]; simp)

/-- If the `(x, 0)` and a submodule `N` of killed vectors generate the module, then all killed
vectors are in `N`. -/
theorem mem_of_killed {N : Submodule R P} (h0 : ∀ v ∈ N, ∀ y, γ (0, y) v = 0)
    (h1 : ∀ v, ∃ w ∈ N, ∃ q : ι → P, v = w + ∑ i, γ (Pi.single i 1, 0) (q i)) {v : P}
    (hv : ∀ y, γ (0, y) v = 0) : v ∈ N := by
  suffices ∀ B : Finset ι, ∃ w ∈ N, ∃ q : ι → P, (∀ i ∈ B, q i = 0) ∧
      v = w + ∑ i, γ (Pi.single i 1, 0) (q i) by
    obtain ⟨w, hw, q, hq, e⟩ := this Finset.univ
    rw [e, Finset.sum_eq_zero fun i hi => by rw [hq i hi, map_zero], add_zero]
    exact hw
  intro B
  induction B using Finset.induction_on with
  | empty =>
    obtain ⟨w, hw, q, e⟩ := h1 v
    exact ⟨w, hw, q, fun i hi => absurd hi (Finset.notMem_empty i), e⟩
  | insert i B hi ih =>
    obtain ⟨w, hw, q, hq, e⟩ := ih
    let p : P →ₗ[R] P := γ (0, Pi.single i 1) ∘ₗ γ (Pi.single i 1, 0)
    have hp : ∀ v, (∀ y, γ (0, y) v = 0) → p v = v := fun v hv => by
      show γ (0, Pi.single i 1) (γ (Pi.single i 1, 0) v) = v
      rw [single_anticomm hγ, hv, map_zero]
      simp
    refine ⟨w, hw, fun j => if j = i then 0 else p (q j), fun j hj => ?_, ?_⟩
    · by_cases h : j = i
      · exact if_pos h
      · exact (if_neg h).trans (by rw [hq j ((Finset.mem_insert.1 hj).resolve_left h), map_zero])
    · rw [← hp v hv]
      conv_lhs => rw [e, map_add, map_sum, hp w (h0 w hw)]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      show γ (0, Pi.single i 1) (γ (Pi.single i 1, 0) (γ (Pi.single j 1, 0) (q j))) =
        γ (Pi.single j 1, 0) (if j = i then 0 else p (q j))
      by_cases h : j = i
      · rw [h, hγ, if_pos rfl]
        simp
      · rw [if_neg h, pair_anticomm hγ (Pi.single i 1, 0), map_sub, single_anticomm hγ,
          Pi.single_eq_of_ne h]
        simp [p]

end Pairs

theorem exteriorPair_exteriorPair (u : (ι → R) × (ι → R)) (ω : ExteriorAlgebra R (ι → R)) :
    exteriorPair u (exteriorPair u ω) = (∑ i, u.1 i * u.2 i) • ω := by
  rw [exteriorPair_apply, exteriorPair_apply, map_add, CliffordAlgebra.contractLeft_contractLeft,
    mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_add, add_zero,
    show ExteriorAlgebra.ι R u.1 = CliffordAlgebra.ι _ u.1 from rfl,
    CliffordAlgebra.contractLeft_ι_mul, add_sub_cancel]
  simp [mul_comm]

/-- The module is the product of an exterior algebra with the killed vectors. -/
theorem exists_exterior_equiv {γ : (ι → R) × (ι → R) →ₗ[R] Module.End R P}
    (hγ : ∀ u v, γ u (γ u v) = (∑ i, u.1 i * u.2 i) • v) {vac : V →ₗ[R] P}
    (hinj : Function.Injective vac)
    (hvac : ∀ v, v ∈ LinearMap.range vac ↔ ∀ y, γ (0, y) v = 0) :
    ∃ gens : ExteriorAlgebra R (ι → R) ⊗[R] V ≃ₗ[R] P, (∀ w, gens (1 ⊗ₜ w) = vac w) ∧
      ∀ u ω w, gens (exteriorPair u ω ⊗ₜ w) = γ u (gens (ω ⊗ₜ w)) := by
  classical
  let Θ : ExteriorAlgebra R (ι → R) →ₐ[R] Module.End R P :=
    ExteriorAlgebra.lift R ⟨γ ∘ₗ LinearMap.inl R _ _, fun x => LinearMap.ext fun v => by
      show γ (x, 0) (γ (x, 0) v) = 0
      rw [hγ]
      simp⟩
  let g : ExteriorAlgebra R (ι → R) ⊗[R] V →ₗ[R] P :=
    TensorProduct.lift ((LinearMap.lcomp R P vac) ∘ₗ Θ.toLinearMap)
  have hg : ∀ ω w, g (ω ⊗ₜ w) = Θ ω (vac w) := fun ω w => rfl
  have h1 : ∀ w, g (1 ⊗ₜ w) = vac w := fun w => by rw [hg, map_one]; rfl
  have hι : ∀ x ω w, g ((ExteriorAlgebra.ι R x * ω) ⊗ₜ w) = γ (x, 0) (g (ω ⊗ₜ w)) := fun x ω w => by
    rw [hg, map_mul, ExteriorAlgebra.lift_ι_apply]
    rfl
  have hγ' : ∀ u v, γ u v = γ (u.1, 0) v + γ (0, u.2) v := fun u v => by
    rw [← LinearMap.add_apply, ← map_add]
    simp
  have hmul : ∀ u ω w, g (exteriorPair u ω ⊗ₜ w) = γ u (g (ω ⊗ₜ w)) := fun u ω w => by
    rw [exteriorPair_apply, TensorProduct.add_tmul, map_add, hι, hγ' u]
    congr 1
    induction ω using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [CliffordAlgebra.contractLeft_algebraMap, TensorProduct.zero_tmul, map_zero,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, h1, (hvac _).1 ⟨_, rfl⟩]
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | ι_mul ω x h =>
      rw [CliffordAlgebra.contractLeft_ι_mul, TensorProduct.sub_tmul, map_sub, hι, h, hι,
        pair_anticomm hγ, ← TensorProduct.smul_tmul', map_smul]
      simp [mul_comm]
  let γ' : (ι → R) × (ι → R) →ₗ[R] Module.End R (ExteriorAlgebra R (ι → R) ⊗[R] V) :=
    LinearMap.rTensorHom V ∘ₗ exteriorPair
  have hg' : ∀ u q, g (γ' u q) = γ u (g q) := fun u q => by
    induction q with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul ω w => exact hmul u ω w
  have hsq : ∀ u q, γ' u (γ' u q) = (∑ i, u.1 i * u.2 i) • q := fun u q => by
    induction q with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul ω w =>
      show exteriorPair u (exteriorPair u ω) ⊗ₜ w = _
      rw [exteriorPair_exteriorPair]
      rfl
  have hk : ∀ q, (∀ y, γ' (0, y) q = 0) → ∃ w : V, 1 ⊗ₜ w = q := fun q hq => by
    refine mem_of_killed hsq (N := LinearMap.range (TensorProduct.mk R _ V 1)) ?_ ?_ hq
    · rintro _ ⟨w, rfl⟩ y
      show exteriorPair (0, y) 1 ⊗ₜ w = 0
      rw [exteriorPair_apply, CliffordAlgebra.contractLeft_one]
      simp
    · let L := (TensorProduct.mk R (ExteriorAlgebra R (ι → R)) V 1).coprod
        (∑ i, γ' (Pi.single i 1, 0) ∘ₗ LinearMap.proj i)
      suffices LinearMap.range L = ⊤ by
        intro v
        obtain ⟨⟨w, q⟩, e⟩ := LinearMap.range_eq_top.1 this v
        exact ⟨_, ⟨w, rfl⟩, q, by simp [← e, L]⟩
      refine Submodule.eq_top_iff'.2 fun v => ?_
      induction v with
      | zero => exact Submodule.zero_mem _
      | add x y hx hy => exact Submodule.add_mem _ hx hy
      | tmul ω w =>
        induction ω using CliffordAlgebra.left_induction with
        | algebraMap r =>
          refine ⟨(r • w, 0), ?_⟩
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
          simp [L]
        | add x y hx hy =>
          rw [TensorProduct.add_tmul]
          exact Submodule.add_mem _ hx hy
        | ι_mul ω x h =>
          have e : (x, (0 : ι → R)) = ∑ i, x i • (Pi.single i 1, 0) :=
            Prod.ext (by simpa [Prod.fst_sum] using pi_eq_sum_univ' x) (by simp [Prod.snd_sum])
          have h' : γ' (x, 0) (ω ⊗ₜ w) = (CliffordAlgebra.ι _ x * ω) ⊗ₜ w := by
            show exteriorPair (x, 0) ω ⊗ₜ w = _
            rw [exteriorPair_apply]
            simp
          refine ⟨(0, fun i => x i • ω ⊗ₜ w), ?_⟩
          rw [← h', e, map_sum, LinearMap.sum_apply]
          simp only [L, LinearMap.coprod_apply, map_zero, zero_add, LinearMap.sum_apply,
            LinearMap.comp_apply, LinearMap.proj_apply, map_smul, LinearMap.smul_apply]
  have hker : LinearMap.ker g = ⊥ := eq_bot_of_killed hsq (fun q hq h => by
    obtain ⟨w, rfl⟩ := hk q h
    rw [LinearMap.mem_ker, h1] at hq
    rw [hinj (hq.trans (map_zero vac).symm), TensorProduct.tmul_zero]) fun y q hq => by
      rw [LinearMap.mem_ker, hg', LinearMap.mem_ker.1 hq, map_zero]
  have hrange : LinearMap.range g = ⊤ := eq_top_of_killed hγ (fun v hv => by
    obtain ⟨w, rfl⟩ := (hvac v).2 hv
    exact ⟨_, h1 w⟩) (by
      rintro x _ ⟨q, rfl⟩
      exact ⟨_, hg' (x, 0) q⟩)
  exact ⟨LinearEquiv.ofBijective g ⟨LinearMap.ker_eq_bot.1 hker, LinearMap.range_eq_top.1 hrange⟩,
    h1, hmul⟩

/-- An operator is determined on the product by the killed vectors and by what it does to the
multiplications. -/
theorem apply_exterior_tmul {γ : (ι → R) × (ι → R) →ₗ[R] Module.End R P} {vac : V →ₗ[R] P}
    {gens : ExteriorAlgebra R (ι → R) ⊗[R] V ≃ₗ[R] P} (h1 : ∀ w, gens (1 ⊗ₜ w) = vac w)
    (hmul : ∀ u ω w, gens (exteriorPair u ω ⊗ₜ w) = γ u (gens (ω ⊗ₜ w))) {T : Module.End R P}
    {t : Module.End R V} {θ : (ι → R) → ι → R}
    {s : ExteriorAlgebra R (ι → R) →ₐ[R] ExteriorAlgebra R (ι → R)}
    (hs : ∀ x, s (ExteriorAlgebra.ι R x) = ExteriorAlgebra.ι R (θ x))
    (hT : ∀ x v, T (γ (x, 0) v) = γ (θ x, 0) (T v)) (ht : ∀ w, T (vac w) = vac (t w))
    (ω : ExteriorAlgebra R (ι → R)) (w : V) : T (gens (ω ⊗ₜ w)) = gens (s ω ⊗ₜ t w) := by
  have hι : ∀ x ω w, gens ((ExteriorAlgebra.ι R x * ω) ⊗ₜ w) = γ (x, 0) (gens (ω ⊗ₜ w)) :=
    fun x ω w => by
      rw [← hmul, exteriorPair_apply]
      simp
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      TensorProduct.smul_tmul, h1, h1, ht, map_smul]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | ι_mul ω x h =>
    rw [map_mul, show CliffordAlgebra.ι _ x = ExteriorAlgebra.ι R x from rfl, hs, hι, hι, hT, h]

end FurtherTheory
