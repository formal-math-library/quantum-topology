import Canon.Lemmas.BandInsulator.SystemBand
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# A defect at one site

On a lattice of positive dimension a translation has no eigenvector among the square-summable
functions, so no energy of a Hamiltonian has finite multiplicity.  The operator that changes the
sign at a single site is symmetric, squares to the identity and couples no two sites, but its value
`-1` has finite multiplicity: it is the Hamiltonian of no system, with any translations and
symmetries.

## Main definitions

* `FurtherTheory.BandInsulator.siteDefect`: the identity with the opposite sign at one site.

## Main results

* `FurtherTheory.BandInsulator.eigenspace_eq_bot`: energies have infinite multiplicity.
* `FurtherTheory.BandInsulator.exists_siteDefect_ne`: a defect is no Hamiltonian.
-/

noncomputable section

open AltlandZirnbauer KTheory Module
open scoped InnerProductSpace

namespace FurtherTheory.BandInsulator

variable {d : ℕ} {σ : LatticeSymmetry d} {S : LatticeSystem σ}

/-- A translation of infinite order has no eigenvector. -/
lemma eq_zero_of_rep_eq_smul {n : σ.translations} (hn : ¬ IsOfFinOrder n) {z : ℂ} {v : S.space}
    (h : S.rep (σ.splitting n) v = z • v) : v = 0 := by
  by_contra hv
  have hz : ‖z‖ = 1 := by
    have h₁ := S.rep_inner (σ.splitting n) v v
    rw [σ.rightHom_splitting, σ.antiunitary_translation n n.2, h, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, norm_smul] at h₁
    have h₂ : (‖z‖ * ‖v‖) ^ 2 = ‖v‖ ^ 2 := by
      simp only [signConj, if_true, RingHom.id_apply] at h₁
      exact_mod_cast h₁
    have h₃ := (sq_eq_sq₀ (by positivity) (norm_nonneg v)).1 h₂
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hv) (h₃.trans (one_mul _).symm)
  let f : σ.translations → EuclideanSpace ℂ (Fin S.rank) := S.frame v
  have hf : ∀ l, ‖f (n⁻¹ * l)‖ = ‖f l‖ := fun l => by
    have h₁ := S.frame_translation n l v
    rw [h, map_smul, lp.coeFn_smul, Pi.smul_apply] at h₁
    exact (congrArg norm h₁).symm.trans (by rw [norm_smul, hz, one_mul])
  have hpow : ∀ (k : ℕ) l, ‖f ((n⁻¹) ^ k * l)‖ = ‖f l‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih => exact fun l => by rw [pow_succ', mul_assoc, hf, ih]
  refine hv (S.frame.injective ((lp.ext (funext fun l => ?_)).trans S.frame.map_zero.symm))
  have hs := ((lp.memℓp (S.frame v)).summable (by norm_num)).comp_injective
    (i := fun k : ℕ => (n⁻¹) ^ k * l) fun a b hab =>
      injective_pow_iff_not_isOfFinOrder.2 (mt isOfFinOrder_inv_iff.1 hn) (mul_right_cancel hab)
  have hc := (summable_const_iff _).1 (hs.congr fun k => by
    show _ = ‖f l‖ ^ (2 : ENNReal).toReal
    exact congrArg (· ^ (2 : ENNReal).toReal) (hpow k l))
  rw [Real.rpow_eq_zero (norm_nonneg _) (by norm_num), norm_eq_zero] at hc
  exact hc

/-- A lattice of positive dimension has a translation of infinite order. -/
lemma exists_not_isOfFinOrder (σ : LatticeSymmetry d) (hd : 0 < d) :
    ∃ n : σ.translations, ¬ IsOfFinOrder n := by
  refine ⟨σ.basis (.ofAdd fun _ => 1), fun h => ?_⟩
  obtain ⟨k, hk, h₁⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  rw [← map_pow, EmbeddingLike.map_eq_one_iff, ← ofAdd_nsmul, ofAdd_eq_one] at h₁
  have h₂ := congrFun h₁ ⟨0, hd⟩
  simp only [Pi.smul_apply, Pi.zero_apply, mul_one, nsmul_eq_mul] at h₂
  exact hk.ne' (by exact_mod_cast h₂)

/-- An energy of a Hamiltonian on a lattice of positive dimension has infinite multiplicity. -/
theorem eigenspace_eq_bot (hd : 0 < d) (H : S.Hamiltonian) (z : ℂ)
    [FiniteDimensional ℂ (End.eigenspace (H.op : S.space →ₗ[ℂ] S.space) z)] :
    End.eigenspace (H.op : S.space →ₗ[ℂ] S.space) z = ⊥ := by
  obtain ⟨n, hn⟩ := exists_not_isOfFinOrder σ hd
  let T : End ℂ S.space :=
    { toFun := S.rep (σ.splitting n)
      map_add' := map_add _
      map_smul' := fun c v => by
        rw [S.rep_smul, σ.rightHom_splitting, σ.antiunitary_translation n n.2]
        simp [signConj] }
  have hT : ∀ v ∈ End.eigenspace (H.op : S.space →ₗ[ℂ] S.space) z,
      T v ∈ End.eigenspace (H.op : S.space →ₗ[ℂ] S.space) z := fun v hv => by
    rw [End.mem_eigenspace_iff] at hv ⊢
    have h := H.rep_comm (σ.splitting n) v
    rw [σ.rightHom_splitting, σ.hamiltonian_translation n n.2] at h
    have h' : H.op (T v) = T (H.op v) := (h.trans (by simp; rfl)).symm
    exact h'.trans ((congrArg T hv).trans (map_smul T z v))
  by_contra hne
  have : Nontrivial (End.eigenspace (H.op : S.space →ₗ[ℂ] S.space) z) :=
    Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨c, hc⟩ := End.exists_eigenvalue (T.restrict hT)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  exact hv.2 (Subtype.ext (eq_zero_of_rep_eq_smul hn (congrArg Subtype.val hv.apply_eq_smul)))

/-- An operator with an energy of finite multiplicity is the Hamiltonian of no system on a lattice
of positive dimension, however its space is identified with that of the system. -/
theorem exists_ne_of_hasEigenvalue {E : Type*} [AddCommGroup E] [Module ℂ E] {X : End ℂ E} {z : ℂ}
    (hz : X.HasEigenvalue z) [FiniteDimensional ℂ (End.eigenspace X z)] (hd : 0 < d)
    (H : S.Hamiltonian) (u : E ≃ₗ[ℂ] S.space) : ∃ v, u (X v) ≠ H.op (u v) := by
  by_contra! h
  have hmap : (End.eigenspace X z).map (u : E →ₗ[ℂ] S.space) =
      End.eigenspace (H.op : S.space →ₗ[ℂ] S.space) z := by
    ext w
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [End.mem_eigenspace_iff] at hv ⊢
      exact (h v).symm.trans ((congrArg u hv).trans (map_smul u z v))
    · intro hw
      refine ⟨u.symm w, ?_, u.apply_symm_apply w⟩
      rw [End.mem_eigenspace_iff] at hw ⊢
      refine u.injective ((h _).trans ?_)
      rw [u.apply_symm_apply, map_smul, u.apply_symm_apply]
      exact hw
  have : FiniteDimensional ℂ (End.eigenspace (H.op : S.space →ₗ[ℂ] S.space) z) := by
    rw [← hmap]
    infer_instance
  exact hz ((Submodule.map_eq_bot_iff (e := u)).1 (hmap.trans (eigenspace_eq_bot hd H z)))

variable {m : ℕ}

open Classical in
/-- The identity on lattice functions with the opposite sign at the site `n`. -/
def siteDefect (σ : LatticeSymmetry d) (m : ℕ) (n : σ.translations) :
    σ.LatticeSpace m →L[ℂ] σ.LatticeSpace m :=
  1 - (2 : ℂ) • (lp.singleContinuousLinearMap ℂ (fun _ => EuclideanSpace ℂ (Fin m)) 2 n).comp
    (lp.evalCLM ℂ (fun _ => EuclideanSpace ℂ (Fin m)) 2 n)

open Classical in
/-- The defect changes the sign of the value at its site and no other value. -/
theorem siteDefect_apply (n l : σ.translations) (f : σ.LatticeSpace m) :
    (siteDefect σ m n f : σ.translations → EuclideanSpace ℂ (Fin m)) l =
      if l = n then -(f : σ.translations → EuclideanSpace ℂ (Fin m)) l else
        (f : σ.translations → EuclideanSpace ℂ (Fin m)) l := by
  simp only [siteDefect, sub_apply, one_apply_eq_self, smul_apply,
    ContinuousLinearMap.comp_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.singleContinuousLinearMap_apply, lp.single_apply]
  split_ifs with h
  · subst h
    simp [lp.evalCLM, two_smul]
  · simp [h]

/-- The operator with a defect squares to the identity. -/
theorem siteDefect_siteDefect (n : σ.translations) (f : σ.LatticeSpace m) :
    siteDefect σ m n (siteDefect σ m n f) = f := by
  refine lp.ext (funext fun l => ?_)
  rw [siteDefect_apply, siteDefect_apply]
  split_ifs <;> simp

/-- The operator with a defect is symmetric. -/
theorem isSymmetric_siteDefect (n : σ.translations) :
    (siteDefect σ m n : σ.LatticeSpace m →ₗ[ℂ] σ.LatticeSpace m).IsSymmetric := fun f g => by
  show ⟪siteDefect σ m n f, g⟫_ℂ = ⟪f, siteDefect σ m n g⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun l => ?_
  rw [siteDefect_apply, siteDefect_apply]
  split_ifs <;> simp

/-- **A defect at one site is no Hamiltonian**: the operator with the opposite sign at one site is
symmetric, invertible and couples no two sites, but it is not the Hamiltonian of a system on a
lattice of positive dimension, with any symmetries and any identification of the spaces. -/
theorem exists_siteDefect_ne {d' : ℕ} (σ' : LatticeSymmetry d') (hm : 0 < m)
    (n : σ'.translations) (hd : 0 < d) (H : S.Hamiltonian)
    (u : σ'.LatticeSpace m ≃ₗ[ℂ] S.space) : ∃ f, u (siteDefect σ' m n f) ≠ H.op (u f) := by
  classical
  let X : End ℂ (σ'.LatticeSpace m) := siteDefect σ' m n
  have hX : ∀ f, f ∈ End.eigenspace X (-1) →
      f = σ'.point n ((f : σ'.translations → EuclideanSpace ℂ (Fin m)) n) := fun f hf => by
    refine lp.ext (funext fun l => ?_)
    have h : (siteDefect σ' m n f : σ'.translations → EuclideanSpace ℂ (Fin m)) l =
        -(f : σ'.translations → EuclideanSpace ℂ (Fin m)) l := by
      have := End.mem_eigenspace_iff.1 hf
      exact (congrArg (fun g : σ'.LatticeSpace m => (g : σ'.translations → _) l) this).trans
        (by simp)
    rw [siteDefect_apply] at h
    rw [LatticeSymmetry.point, lp.single_apply]
    by_cases hl : l = n
    · subst hl
      simp
    · rw [if_neg hl, ← add_eq_zero_iff_eq_neg, ← two_smul ℂ,
        smul_eq_zero_iff_right two_ne_zero] at h
      simp [hl, h]
  have hfin : FiniteDimensional ℂ (End.eigenspace X (-1)) :=
    Module.Finite.of_injective
      ((lp.evalₗ (𝕜 := ℂ) (fun _ : σ'.translations => EuclideanSpace ℂ (Fin m)) 2 n).comp
        (End.eigenspace X (-1)).subtype) fun f g h => Subtype.ext <|
      (hX f f.2).trans ((congrArg (σ'.point n) h).trans (hX g g.2).symm)
  refine exists_ne_of_hasEigenvalue (X := X) (z := -1) ?_ hd H u
  refine End.hasEigenvalue_of_hasEigenvector (x := σ'.point n (EuclideanSpace.single ⟨0, hm⟩ 1))
    ⟨End.mem_eigenspace_iff.2 (lp.ext (funext fun l => ?_)), fun h => ?_⟩
  · show (siteDefect σ' m n _ : σ'.translations → EuclideanSpace ℂ (Fin m)) l = _
    rw [siteDefect_apply]
    by_cases hl : l = n
    · simp [hl]
    · simp [hl, LatticeSymmetry.point, lp.single_apply]
  · have h₁ := congrArg (fun g : σ'.LatticeSpace m =>
      (g : σ'.translations → EuclideanSpace ℂ (Fin m)) n ⟨0, hm⟩) h
    simp [LatticeSymmetry.point, lp.single_apply] at h₁

end FurtherTheory.BandInsulator

end
