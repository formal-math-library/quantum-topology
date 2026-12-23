/-
Vacua of sl(N) from free fermions.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Invariant
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Words

/-!
# Vacua from free fermions

The basic module of level `r` of affine `sl(N)` maps to the free fermions on the `r × N` matrices of
Laurent series. So a complement `W` of the power series in the `r`-tuples of Laurent series gives a linear
form on the basic module, the determinant of the projection along `W`. It is a vacuum if `W` is
preserved by the functions regular off the point, and its value on the vector of a word of root
loops is a finite determinant.

## Main results

* `LaszloTheta.exists_fermionHom`: the map to the free fermions.
* `LaszloTheta.exists_isThetaForm`: the vacua.
-/

noncomputable section

open Function
open scoped MatrixGroups TensorProduct
open CFT FlatConnection LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear QuantumRep.SUn

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloTheta

variable {N r : ℕ}

/-- The value of the forms at a frame, a vector of the free fermions. -/
def frameVector {b : Type*} [Fintype b] [DecidableEq b] (u : ℕ × b → b → LaurentSeries ℂ) :
    Module.Dual ℂ (frameForms b) where
  toFun α := α.1 u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The root loops as loops of matrices. -/
theorem rowsMul_tensorMatrix_single {i j : Fin N} (hij : i ≠ j) (p : ℤ) :
    rowsMul r (tensorMatrix (HahnSeries.single p (1 : ℂ)) (single i j hij (1 : ℂ))) =
      rootMap r i j p 1 := by
  refine congrArg (rowsMul r) (Matrix.ext fun k l => ?_)
  rw [tensorMatrix_apply, val_single, Matrix.single_apply, Matrix.single_apply]
  split_ifs
  · rw [map_one, one_mul]
  · rw [map_zero, zero_mul]

/-- The loop `E t⁻¹` of the highest root has nilpotency `r + 1` on the standard frame. -/
theorem loopAction_pow_standardFrame {i j : Fin N} (hij : i ≠ j) (α : frameForms (Fin r × Fin N)) :
    ((loopAction (HahnSeries.single (-1 : ℤ) (1 : ℂ)) (single i j hij (1 : ℂ)) ^ (r + 1)) α).1
      standardFrame = 0 := by
  rw [loopAction, frameAction_congr (rowsMul_tensorMatrix_single hij (-1)) _
    (isLoopMap_rootMap hij (-1) 1), frameAction_pow_apply hij α (n := 0) (m := 1) (fun _ _ => rfl)
      (by simp)]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun S hS => ?_)
  obtain ⟨hS1, hS2⟩ := Finset.mem_powersetCard.1 hS
  obtain ⟨l, hl, hlj⟩ : ∃ l ∈ S, l.2.2 ≠ j := by
    by_contra! h
    have hsub : S ⊆ Finset.univ.image fun a : Fin r => (0, a, j) := fun l hl =>
      Finset.mem_image.2 ⟨l.2.1, Finset.mem_univ _, Prod.ext
        (Nat.lt_one_iff.1 (mem_window.1 (hS1 hl))).symm (Prod.ext rfl (h l hl).symm)⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [hS2, Finset.card_univ, Fintype.card_fin] at this
    omega
  exact α.1.map_coord_zero l ((Finset.piecewise_eq_of_mem _ _ _ hl).trans
    (rootMap_standardFrame_of_ne hlj))

/-- **The basic module of level `r` maps to the free fermions.** -/
theorem exists_fermionHom (hN : 2 ≤ N) (r : ℕ) :
    ∃ G : vacuumModule hN r →ₗ[ℂ] Module.Dual ℂ (frameForms (Fin r × Fin N)),
      G (slHighestVector hN (vacuumWeight hN r)) = frameVector standardFrame ∧
        ∀ f x m α, G ((vacuumRep hN r).toLieHom (loop _ _ (f ⊗ₜ x)) m) α =
          G m (loopAction f x α) := by
  obtain ⟨π, hπ⟩ := exists_fermionModule N r
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hpow : ∀ f x (k : ℕ) ξ α, ((π.toLieHom (loop _ _ (f ⊗ₜ x)) ^ k) ξ) α =
      ξ ((loopAction f x ^ k) α) := fun f x k ξ α => by
    induction k generalizing ξ α with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hπ]
  obtain ⟨G, hG, hG'⟩ := exists_hom_of_vacuum (ρ := vacuumRep hN r) (fun _ _ => rfl)
    (isIntegrableHighestWeight_slRep hN (vacuumWeight hN r)).2.1
    (fun f hf x => FarTopology.ConformalBlocks.slRep_apply_eq_zero_of_weight_zero hN _ rfl f hf x)
    (FarTopology.ConformalBlocks.slRep_eq_top_of_mem hN _)
    (slRep_rootLoop_pow_apply_eq_zero hN _) π (w := frameVector standardFrame)
    (fun f hf x => LinearMap.ext fun α => by
      refine (hπ f x _ α).trans ?_
      exact loopAction_apply (q := 0) (fun k hk => hf k (by simpa using hk)) x α (n := 0) (m := 0)
        (fun _ _ => rfl) le_rfl)
    (LinearMap.ext fun α => (hpow _ _ _ _ α).trans (loopAction_pow_standardFrame _ α))
  exact ⟨G, hG, fun f x m α => (LinearMap.congr_fun (hG' f x m) α).trans (hπ f x _ α)⟩

/-- **The vector of a word of root loops goes to the frame of the word.** -/
theorem fermionHom_loopOrbitVector (hN : 2 ≤ N)
    {G : vacuumModule hN r →ₗ[ℂ] Module.Dual ℂ (frameForms (Fin r × Fin N))}
    (hG : G (slHighestVector hN (vacuumWeight hN r)) = frameVector standardFrame)
    (hG' : ∀ f x m α, G ((vacuumRep hN r).toLieHom (loop _ _ (f ⊗ₜ x)) m) α =
      G m (loopAction f x α)) (w : List (RootFactor N)) :
    G (loopOrbitVector hN r w) = frameVector fun k => wordMap r w (standardFrame k) := by
  induction w with
  | nil => exact hG
  | cons f w ih =>
    obtain ⟨⟨⟨i, j⟩, hij⟩, p, a⟩ := f
    refine LinearMap.ext fun α => ?_
    set D := a • (vacuumRep hN r).toLieHom (rootLoop _ _ i j hij p)
    have hD : ∀ u, ∃ n, (D ^ n) u = 0 := fun u => by
      obtain ⟨n, hn⟩ := slRep_rootLoop_pow_apply_eq_zero hN (vacuumWeight hN r) _ _ hij p u
      exact ⟨n, by rw [smul_pow, LinearMap.smul_apply, hn, smul_zero]⟩
    have hpow : ∀ (k : ℕ) m α, G ((D ^ k) m) α =
        G m ((frameAction (isLoopMap_rootMap hij p a) ^ k) α) := by
      intro k m α
      have hA : frameAction (isLoopMap_rootMap (r := r) hij p a) =
          a • loopAction (r := r) (HahnSeries.single p (1 : ℂ)) (single i j hij (1 : ℂ)) := by
        refine frameAction_smul ?_ _ _
        rw [rowsMul_tensorMatrix_single hij p]
        refine LinearMap.ext fun v => funext fun l => ?_
        rw [LinearMap.smul_apply, Pi.smul_apply, rootMap_apply, rootMap_apply]
        split_ifs
        · rw [← HahnSeries.C_mul_eq_smul, ← mul_assoc, HahnSeries.C_mul_eq_smul]
          congr 1
          ext t
          rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
          split_ifs <;> simp
        · exact (smul_zero a).symm
      induction k generalizing m α with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ, Module.End.mul_apply, ih, LinearMap.smul_apply, map_smul,
          LinearMap.smul_apply, pow_succ', Module.End.mul_apply, hA, LinearMap.smul_apply, map_smul]
        exact congrArg (a • ·) (hG' _ _ m _)
    obtain ⟨n, hn⟩ := hD (loopOrbitVector hN r w)
    set I := max n ((window (Fin r × Fin N) (wordBound w + p.natAbs)).card + 1)
    have hval : loopOrbitVector hN r ((⟨(i, j), hij⟩, p, a) :: w) =
        Module.End.truncExp D I (loopOrbitVector hN r w) :=
      Module.End.locExp_apply_eq_truncExp hD hn (le_max_left _ _)
    rw [hval, Module.End.truncExp_apply, map_sum, LinearMap.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) ((sum_frameAction_pow hij (p := p)
      (a := a) α (isStandardFrom_wordMap w) le_rfl (Nat.lt_of_succ_le (le_max_right n _))).trans ?_)
    · rw [map_smul, LinearMap.smul_apply, hpow, ih]
      rfl
    · exact congrArg α.1 (wordMap_cons_standardFrame (⟨(i, j), hij⟩, p, a) w).symm

/-- **Vacua from free fermions.** To each space `W` of `r`-tuples of Laurent series there is a
linear form on the basic module of level `r`, a vacuum if `W` is a complement of the power series
which the functions regular off the marked point preserve, and its values on the vectors of the
words of root loops are determinants. -/
theorem exists_isThetaForm (hN : 2 ≤ N) (r : ℕ) : ∃ Φ, IsThetaForm hN r Φ := by
  classical
  obtain ⟨G, hG, hG'⟩ := exists_fermionHom hN r
  refine ⟨fun W => if hW : IsCompl W (regularSeries (Fin r) 0) then
    G.flip (complementForm hW N) else 0, fun {W} hW {g h} hf => ?_, fun w => ?_⟩
  · rw [dif_pos hW, vacuaFibre, Submodule.mem_dualAnnihilator]
    intro m hm
    refine (Submodule.span_le (p := LinearMap.ker (G.flip (complementForm hW N)))).2 ?_ hm
    rintro _ ⟨x, f, c, u, hfr, hc, rfl⟩
    refine LinearMap.mem_ker.2 ((hG' c x u _).trans ?_)
    rw [loopAction_complementForm hW hN (hf f c hfr hc), map_zero]
  · refine ⟨wordBound w, fun k => wordMap r w (standardFrame (k.1.1, k.2)),
      rowsMul_inv_mem_iff w, fun t => eq_zero_of_sum_wordMap_mem w, fun W hW y hy hu => ?_⟩
    rw [dif_pos hW, LinearMap.flip_apply, fermionHom_loopOrbitVector hN hG hG' w]
    refine (complementForm_apply hW (isStandardFrom_wordMap w)).trans
      (congrArg Matrix.det (Matrix.ext fun k l => ?_))
    have h := (columnProjection_eq_zero_iff hW).2 (hu k)
    rw [map_sub, columnProjection_apply_of_mem hW (hy k), sub_eq_zero] at h
    exact congrArg (coordinate (l.1.1, l.2)) h

end LaszloTheta

end
