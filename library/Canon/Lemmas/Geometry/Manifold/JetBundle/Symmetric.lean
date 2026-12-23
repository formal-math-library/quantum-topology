import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# Symmetric multilinear maps and the model of the jet space

The derivative of order `n` of a map of class `C^n` is a symmetric multilinear map. The jets of
order `k` of maps from `E` to `F` are therefore modelled on the normed space
`Manifold.JetSpace.Model E F k`: a point of `E` and a symmetric multilinear map in each order
`m ≤ k`.

## Main definitions

* `Manifold.JetSpace.symMultilinear E F m`: the symmetric continuous multilinear maps.
* `Manifold.JetSpace.symRetract E F m`: symmetrization, a continuous linear retraction onto them.
* `Manifold.JetSpace.Model E F k`: the model, with its coordinates `Model.incl` and `Model.ofCoord`.
* `Manifold.JetSpace.Model.poly k q`: the polynomial map whose derivatives at the point of `q` are
  the terms of `q`.

## Main statements

* `Manifold.JetSpace.iteratedFDeriv_comp_perm`: higher derivatives are symmetric.
* `Manifold.JetSpace.Model.iteratedFDeriv_poly`: the derivatives of the polynomial map.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section
namespace Manifold.JetSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivative of order `n` of a map of class `C^n` at a point is a symmetric multilinear
map. -/
theorem iteratedFDeriv_comp_perm {f : E → F} {x : E} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → E) :
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  induction n generalizing x with
  | zero => rw [Subsingleton.elim σ 1]; rfl
  | succ n ih =>
    cases n with
    | zero =>
      have : Subsingleton (Equiv.Perm (Fin (0 + 1))) :=
        inferInstanceAs (Subsingleton (Equiv.Perm (Fin 1)))
      rw [Subsingleton.elim σ 1]; rfl
    | succ m =>
      suffices key : ∀ τ ∈ Submonoid.closure
          (Set.range fun i : Fin (m + 1) => Equiv.swap i.castSucc i.succ),
          ∀ w : Fin (m + 1 + 1) → E, iteratedFDeriv ℝ (m + 1 + 1) f x (w ∘ τ) =
            iteratedFDeriv ℝ (m + 1 + 1) f x w by
        exact key σ (by rw [Equiv.Perm.mclosure_swap_castSucc_succ]; exact Submonoid.mem_top σ) v
      intro τ hτ
      induction hτ using Submonoid.closure_induction with
      | one => intro w; rfl
      | mul a b _ _ iha ihb =>
        intro w
        rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ihb, iha]
      | mem τ hτ =>
        obtain ⟨i, rfl⟩ := hτ
        intro w
        induction i using Fin.cases with
        | zero =>
          -- the transposition of the first two variables: symmetry of the second derivative
          have hg : ContDiffAt ℝ 2 (iteratedFDeriv ℝ m f) x :=
            hf.iteratedFDeriv_right (by norm_cast; omega)
          have hsymm : IsSymmSndFDerivAt ℝ (iteratedFDeriv ℝ m f) x :=
            hg.isSymmSndFDerivAt (by simp)
          have hform : ∀ u : Fin (m + 1 + 1) → E, iteratedFDeriv ℝ (m + 1 + 1) f x u =
              fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m f)) x (u 0) (u 1)
                (Fin.tail (Fin.tail u)) := by
            intro u
            rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_eq_comp_left,
              LinearIsometryEquiv.comp_fderiv (𝕜 := ℝ) (E := E →L[ℝ] E [×m]→L[ℝ] F)
                (F := E [×m + 1]→L[ℝ] F)
                (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm]
            rfl
          rw [hform, hform, hsymm.eq]
          have h0 : (w ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1))) (Fin.succ 0)) 0 = w 1 := by
            simp
          have h1 : (w ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1))) (Fin.succ 0)) 1 = w 0 := by
            simp
          have ht : Fin.tail (Fin.tail (w ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1)))
              (Fin.succ 0))) = Fin.tail (Fin.tail w) := by
            funext j
            simp only [Fin.tail, Function.comp_apply]
            rw [Equiv.swap_apply_of_ne_of_ne]
            · simp [Fin.ext_iff]
            · simp [Fin.ext_iff]
          rw [h0, h1, ht]
        | succ j =>
          -- a transposition of two later variables: the derivative of a symmetric map
          set ρ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j.castSucc j.succ with hρ
          have hw0 : (w ∘ Equiv.swap j.succ.castSucc j.succ.succ) 0 = w 0 := by
            simp only [Function.comp_apply]
            rw [Equiv.swap_apply_of_ne_of_ne]
            · simp [Fin.ext_iff]
            · simp [Fin.ext_iff]
          have hwt : Fin.tail (w ∘ Equiv.swap j.succ.castSucc j.succ.succ) = Fin.tail w ∘ ρ := by
            funext l
            simp only [Fin.tail, Function.comp_apply, hρ]
            rw [← Fin.succ_castSucc, (Fin.succ_injective _).swap_apply]
          rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, hw0, hwt]
          set G := iteratedFDeriv ℝ (m + 1) f with hG
          have hGd : DifferentiableAt ℝ G x :=
            (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt (by simp)
          have hev : (fun y => G y (Fin.tail w ∘ ρ)) =ᶠ[𝓝 x] fun y => G y (Fin.tail w) := by
            filter_upwards [hf.eventually (by simp)] with y hy
            exact ih (hy.of_le (by norm_cast; omega)) ρ (Fin.tail w)
          have h1 : HasFDerivAt (fun y => G y (Fin.tail w ∘ ρ))
              ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => E) F
                (Fin.tail w ∘ ρ)).comp (fderiv ℝ G x)) x :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => E) F
              (Fin.tail w ∘ ρ)).hasFDerivAt.comp x hGd.hasFDerivAt
          have h2 : HasFDerivAt (fun y => G y (Fin.tail w))
              ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => E) F
                (Fin.tail w)).comp (fderiv ℝ G x)) x :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => E) F
              (Fin.tail w)).hasFDerivAt.comp x hGd.hasFDerivAt
          have := (h1.congr_of_eventuallyEq hev.symm).unique h2
          exact congrArg (fun L : E →L[ℝ] F => L (w 0)) this

/-! ### Symmetric multilinear maps -/

variable (E F) in
/-- The symmetric continuous multilinear maps of `m` variables of `E` with values in `F`: those
unchanged by every permutation of the variables. -/
def symMultilinear (m : ℕ) : Submodule ℝ (E [×m]→L[ℝ] F) where
  carrier := {A | ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → E), A (v ∘ σ) = A v}
  add_mem' := fun ha hb σ v => by
    rw [add_apply, add_apply, ha σ v, hb σ v]
  zero_mem' := fun σ v => rfl
  smul_mem' := fun c A ha σ v => by
    rw [smul_apply, smul_apply, ha σ v]

/-- A continuous multilinear map is symmetric exactly when every permutation of the variables leaves
its values unchanged. -/
theorem mem_symMultilinear {m : ℕ} {A : E [×m]→L[ℝ] F} :
    A ∈ symMultilinear E F m ↔ ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → E), A (v ∘ σ) = A v :=
  Iff.rfl

instance instNormedAddCommGroupSymMultilinear (m : ℕ) :
    NormedAddCommGroup (symMultilinear E F m) :=
  Submodule.normedAddCommGroup _

instance instNormedSpaceSymMultilinear (m : ℕ) : NormedSpace ℝ (symMultilinear E F m) :=
  Submodule.normedSpace _

/-- The derivative of order `n` of a map of class `C^n` at a point is symmetric. -/
theorem iteratedFDeriv_mem_symMultilinear {f : E → F} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) : iteratedFDeriv ℝ n f x ∈ symMultilinear E F n :=
  fun σ v => iteratedFDeriv_comp_perm hf σ v

variable (E F) in
/-- Symmetrization: the mean of a continuous multilinear map over the permutations of its
variables. -/
def symmetrize (m : ℕ) : (E [×m]→L[ℝ] F) →L[ℝ] (E [×m]→L[ℝ] F) :=
  (m.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin m),
    (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E F σ).toContinuousLinearEquiv.toContinuousLinearMap

/-- The value of the symmetrization of `A` at `v`: the mean over the permutations `σ` of the values
`A (v ∘ σ)`. -/
theorem symmetrize_apply (m : ℕ) (A : E [×m]→L[ℝ] F) (v : Fin m → E) :
    symmetrize E F m A v = (m.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin m), A (v ∘ σ) := by
  simp only [symmetrize, smul_apply, sum_apply]
  rfl

/-- The symmetrization of a continuous multilinear map is symmetric. -/
theorem symmetrize_mem (m : ℕ) (A : E [×m]→L[ℝ] F) :
    symmetrize E F m A ∈ symMultilinear E F m := by
  intro τ v
  rw [symmetrize_apply, symmetrize_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl

/-- Symmetrization does not change a symmetric multilinear map. -/
theorem symmetrize_of_mem {m : ℕ} {A : E [×m]→L[ℝ] F} (hA : A ∈ symMultilinear E F m) :
    symmetrize E F m A = A := by
  ext v
  rw [symmetrize_apply, Finset.sum_congr rfl fun σ _ => hA σ v, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero)]

variable (E F) in
/-- Symmetrization, as a continuous linear retraction of the multilinear maps onto the symmetric
ones. -/
def symRetract (m : ℕ) : (E [×m]→L[ℝ] F) →L[ℝ] symMultilinear E F m :=
  (symmetrize E F m).codRestrict (symMultilinear E F m) (symmetrize_mem m)

/-- The retraction takes a symmetric multilinear map to itself. -/
theorem symRetract_of_mem {m : ℕ} {A : E [×m]→L[ℝ] F} (hA : A ∈ symMultilinear E F m) :
    symRetract E F m A = ⟨A, hA⟩ :=
  Subtype.ext (symmetrize_of_mem hA)

/-- The retraction is the identity on the symmetric multilinear maps. -/
theorem symRetract_coe {m : ℕ} (A : symMultilinear E F m) :
    symRetract E F m (A : E [×m]→L[ℝ] F) = A :=
  symRetract_of_mem A.2

/-! ### The model of the jet space -/

variable (E F) in
/-- The model of the space of jets of order `k` of maps from a manifold modelled on `E` to one
modelled on `F`: a point of `E` and, for each order `m ≤ k`, a symmetric multilinear map of `m`
variables, the one of order `0` standing for a point of `F`. -/
abbrev Model (k : ℕ) : Type _ := E × ∀ m : Fin (k + 1), symMultilinear E F m

namespace Model

/-- The coordinates of a point of the model: the point of `E` and the multilinear maps of every
order, those of order above `k` being `0`. -/
def incl (k : ℕ) (q : Model E F k) : E × ∀ m : ℕ, E [×m]→L[ℝ] F :=
  (q.1, fun m => if h : m < k + 1 then (q.2 ⟨m, h⟩ : E [×m]→L[ℝ] F) else 0)

/-- The point of the model with given coordinates: the terms of order at most `k`,
symmetrized. -/
def ofCoord (k : ℕ) (p : E × ∀ m : ℕ, E [×m]→L[ℝ] F) : Model E F k :=
  (p.1, fun m => symRetract E F m (p.2 m))

/-- The first coordinate of a point of the model is its point of `E`. -/
theorem incl_fst (k : ℕ) (q : Model E F k) : (incl k q).1 = q.1 := rfl

/-- The coordinate of order `m ≤ k` of a point of the model is its multilinear map of order `m`. -/
theorem incl_snd (k : ℕ) (q : Model E F k) (m : Fin (k + 1)) :
    (incl k q).2 m = (q.2 m : E [×m]→L[ℝ] F) :=
  dif_pos m.2

/-- The coordinates of order above `k` of a point of the model are zero. -/
theorem incl_snd_of_lt (k : ℕ) (q : Model E F k) {m : ℕ} (hm : k < m) : (incl k q).2 m = 0 :=
  dif_neg (by omega)

/-- The value of a point of the model: its term of order `0`, a point of `F`. -/
def value (k : ℕ) (q : Model E F k) : F := (incl k q).2 0 0

/-- The value of a point of the model is the value of its term of order `0`. -/
theorem value_eq (k : ℕ) (q : Model E F k) : value k q = (q.2 0).1 0 := by
  change (incl k q).2 ((0 : Fin (k + 1)) : ℕ) 0 = _
  rw [incl_snd]

/-- The value of a point of the model, as a continuous linear map. -/
def valueL (k : ℕ) : Model E F k →L[ℝ] F :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin ((0 : Fin (k + 1)) : ℕ) => E) F 0).comp
    ((symMultilinear E F _).subtypeL.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun m : Fin (k + 1) => symMultilinear E F m) 0).comp
        (ContinuousLinearMap.snd ℝ E _)))

/-- The continuous linear map `valueL` takes a point of the model to its value. -/
theorem valueL_apply (k : ℕ) (q : Model E F k) : valueL k q = value k q :=
  (value_eq k q).symm

/-- Every point of `E` and every point of `F` are the point and the value of a point of the
model. -/
theorem exists_fst_eq_value_eq (k : ℕ) (a : E) (b : F) :
    ∃ q : Model E F k, q.1 = a ∧ value k q = b := by
  have hsym : (continuousMultilinearCurryFin0 ℝ E F).symm b ∈ symMultilinear E F 0 :=
    fun σ v => congrArg _ (Subsingleton.elim _ _)
  refine ⟨(a, Pi.single (0 : Fin (k + 1))
    (⟨(continuousMultilinearCurryFin0 ℝ E F).symm b, hsym⟩ : symMultilinear E F 0)), rfl, ?_⟩
  rw [value_eq]
  rfl

/-- The coordinates are a continuous map of the model. -/
theorem continuous_incl (k : ℕ) : Continuous (incl (E := E) (F := F) k) := by
  refine continuous_fst.prodMk (continuous_pi fun m => ?_)
  by_cases h : m < k + 1
  · simp only [dif_pos h]
    exact continuous_subtype_val.comp ((continuous_apply (⟨m, h⟩ : Fin (k + 1))).comp
      continuous_snd)
  · simp only [dif_neg h]
    exact continuous_const

/-- The value is a continuous function on the model. -/
theorem continuous_value (k : ℕ) : Continuous (value (E := E) (F := F) k) :=
  (continuous_eval_const (0 : Fin 0 → E)).comp
    ((continuous_apply 0).comp (continuous_snd.comp (continuous_incl k)))

/-- The point of the model with given coordinates depends continuously on the coordinates. -/
theorem continuous_ofCoord (k : ℕ) : Continuous (ofCoord (E := E) (F := F) k) :=
  continuous_fst.prodMk (continuous_pi fun m =>
    (symRetract E F m).continuous.comp ((continuous_apply (m : ℕ)).comp continuous_snd))

/-- The point of the model with the coordinates of a point `q` is `q`. -/
theorem ofCoord_incl (k : ℕ) (q : Model E F k) : ofCoord k (incl k q) = q := by
  refine Prod.ext rfl (funext fun m => ?_)
  simp only [ofCoord]
  rw [incl_snd, symRetract_coe]

/-- Coordinates whose terms of order at most `k` are symmetric and whose terms of order above `k`
are zero are the coordinates of the point of the model that they give. -/
theorem incl_ofCoord {k : ℕ} {p : E × ∀ m : ℕ, E [×m]→L[ℝ] F}
    (hp : ∀ m ≤ k, p.2 m ∈ symMultilinear E F m) (hp' : ∀ m, k < m → p.2 m = 0) :
    incl k (ofCoord k p) = p := by
  refine Prod.ext rfl (funext fun m => ?_)
  by_cases h : m < k + 1
  · rw [incl_snd k _ ⟨m, h⟩]
    simp only [ofCoord]
    rw [symRetract_of_mem (hp m (by omega))]
  · rw [incl_snd_of_lt k _ (by omega), hp' m (by omega)]

/-- The polynomial map of degree at most `k` whose derivatives at the point of `q` are the terms
of `q`. -/
def poly (k : ℕ) (q : Model E F k) (y : E) : F :=
  ∑ m : Fin (k + 1), ((m : ℕ).factorial : ℝ)⁻¹ • (q.2 m : E [×m]→L[ℝ] F) fun _ => y - q.1

/-- The value of the polynomial map at the point of `q` is the value of `q`. -/
theorem poly_self (k : ℕ) (q : Model E F k) : poly k q q.1 = value k q := by
  rw [poly, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero, value_eq]
  · simp only [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, sub_self]
    rfl
  · intro i _
    rw [(q.2 i.succ).1.map_coord_zero ⟨0, by simp⟩ (sub_self _), smul_zero]

/-- The polynomial map of a point of the model is smooth. -/
theorem contDiff_poly (k : ℕ) (q : Model E F k) : ContDiff ℝ ∞ (poly k q) := by
  refine ContDiff.sum fun m _ => ContDiff.const_smul _ ?_
  exact (q.2 m : E [×m]→L[ℝ] F).contDiff.comp
    (contDiff_pi.2 fun _ => contDiff_id.sub contDiff_const)

/-- The derivative of order `m ≤ k` of the polynomial map of `q` at the point of `q` is the term of
order `m` of `q`. -/
theorem iteratedFDeriv_poly [CompleteSpace F] (k : ℕ) (q : Model E F k) (m : Fin (k + 1)) :
    iteratedFDeriv ℝ m (poly k q) q.1 = (q.2 m : E [×m]→L[ℝ] F) := by
  set p : FormalMultilinearSeries ℝ E F := fun n =>
    if h : n < k + 1 then (n.factorial : ℝ)⁻¹ • (q.2 ⟨n, h⟩ : E [×n]→L[ℝ] F) else 0 with hp
  have hn : ∀ n, k + 1 ≤ n → p n = 0 := fun n h => dif_neg (by omega)
  have hpoly : poly k q = fun y => p.sum (y - q.1) := by
    funext y
    rw [p.sum_of_finite hn, FormalMultilinearSeries.partialSum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hp, dif_pos i.2, smul_apply]
  have hser : HasFPowerSeriesOnBall p.sum p 0 ⊤ :=
    (p.hasFiniteFPowerSeriesOnBall_of_finite hn).toHasFPowerSeriesOnBall
  ext v
  rw [hpoly, iteratedFDeriv_comp_sub, sub_self, hser.iteratedFDeriv_eq_sum_of_completeSpace]
  simp only [hp, dif_pos m.2, smul_apply]
  have hA := (q.2 m).2
  rw [Finset.sum_congr rfl fun σ _ => by
      rw [show (fun i => v (σ i)) = v ∘ σ from rfl, hA σ v], Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_comm,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (m : ℕ).factorial_ne_zero)]

end Model

end Manifold.JetSpace
