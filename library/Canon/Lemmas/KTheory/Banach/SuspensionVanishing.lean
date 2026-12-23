/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.ConjugatingPath
import Canon.Lemmas.KTheory.Banach.CurryZeroAtInfty
import Canon.Lemmas.KTheory.Banach.Near
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Vanishing of `K_0` of the suspension when spectra are countable

Let a group act on a Banach algebra `A` such that the invertible matrices over `A` with a unit
adjoined with scalar part `1` have countable spectrum, as for matrices and compact operators.
Then `K_0` of the functions on the line vanishing at infinity with values in `A` is zero: a line
of idempotents is conjugate to its limit by a path of units, and the unit at the end of the path
is joined to `1` by affine combinations with it, which are invertible outside a countable set.

## Main results

* `KTheory.AlgAction.k0_zeroAtInfty_real_eq_zero`: the vanishing.
-/

open Filter Matrix
open scoped ZeroAtInfty Topology Matrix.Norms.Operator

namespace KTheory

/-- A scalar multiple of an intertwiner is an intertwiner. -/
theorem Intertwines.smul {G R : Type*} [Group G] [Semiring R] [Algebra ℂ R]
    {σ : G →* (R →ₐ[ℂ] R)} {ι κ : Type*} [Fintype ι] [Fintype κ] {π : G → Matrix κ κ ℂ}
    {ρ : G → Matrix ι ι ℂ} {u : Matrix κ ι R} (hu : Intertwines σ π ρ u) (c : ℂ) :
    Intertwines σ π ρ (c • u) := fun g => by
  rw [Matrix.map_smul _ c (fun a => map_smul (σ g) c a), Matrix.mul_smul, Matrix.smul_mul, hu g]

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (α : AlgAction G A) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The evaluation at a point of the functions vanishing at infinity. -/
def evalZeroAtInfty {X : Type*} [TopologicalSpace X] (x : X) : C₀(X, A) →ₙₐ[ℂ] A where
  toFun f := f x
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The evaluation is the value. -/
@[simp]
theorem evalZeroAtInfty_apply {X : Type*} [TopologicalSpace X] (x : X) (f : C₀(X, A)) :
    evalZeroAtInfty x f = f x := rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The evaluation commutes with the actions by values. -/
theorem isEquivariant_evalZeroAtInfty {X : Type*} [TopologicalSpace X] (x : X) :
    (α.zeroAtInfty X).IsEquivariant α (evalZeroAtInfty x) :=
  fun _ _ => rfl

/-- Matrices over the functions with a unit adjoined are equal when their evaluations are. -/
theorem matrix_ext_eval {X : Type*} [TopologicalSpace X] [Nonempty X] {m n : Type*}
    {M M' : Matrix m n (Unitization ℂ C₀(X, A))}
    (h : ∀ x : X, M.map (unitMap (evalZeroAtInfty x)) = M'.map (unitMap (evalZeroAtInfty x))) :
    M = M' := by
  ext i j x
  · simpa using congrArg (fun z : Unitization ℂ A => z.fst) (congrFun (congrFun (h (Classical.arbitrary X)) i) j)
  · simpa using congrArg (fun z : Unitization ℂ A => z.snd) (congrFun (congrFun (h x) i) j)

/-- A continuous line of matrices with scalar part `1` that tends to `1` at both ends is a
matrix over the functions on the line with a unit adjoined. -/
theorem exists_matrix_eval_eq {W : ℝ → Matrix ι ι (WithLp 1 (Unitization ℂ A))}
    (hW : Continuous W) (hfst : ∀ t, (toL1.symm (W t)).map (Unitization.fstHom ℂ A) = 1)
    (hlim : Tendsto W (cocompact ℝ) (𝓝 1)) :
    ∃ w : Matrix ι ι (Unitization ℂ C₀(ℝ, A)),
      ∀ t, w.map (unitMap (evalZeroAtInfty t)) = toL1.symm (W t) := by
  have hzero : ∀ i j, Tendsto (fun t => (W t i j).ofLp.snd) (cocompact ℝ) (𝓝 0) := fun i j => by
    refine ((continuous_snd_symm_toL1 (A := A) i j).tendsto' 1 0 ?_).comp hlim
    rcases eq_or_ne i j with rfl | h <;>
      simp [*, show WithLp.ofLp (1 : WithLp 1 (Unitization ℂ A)) = 1 from rfl]
  refine ⟨Matrix.of fun i j => Unitization.inl ((1 : Matrix ι ι ℂ) i j) +
    Unitization.inr
      { toFun := fun t => (W t i j).ofLp.snd
        continuous_toFun := (continuous_snd_symm_toL1 i j).comp hW
        zero_at_infty' := hzero i j }, fun t => ?_⟩
  ext i j
  · have h := congrFun (congrFun (hfst t) i) j
    simp only [Matrix.map_apply, Unitization.fstHom_apply] at h
    simp [h]
  · simp only [Matrix.map_apply, Matrix.of_apply, snd_unitMap, Unitization.snd_add,
      Unitization.snd_inl, Unitization.snd_inr, zero_add, evalZeroAtInfty_apply]
    rfl

/-- The matrices that intertwine a representation with itself, as a subring of the normed
algebra of matrices. -/
noncomputable def intertwinerSubring (ρ : G → Matrix ι ι ℂ) :
    Subring (Matrix ι ι (WithLp 1 (Unitization ℂ A))) where
  carrier := {M | Intertwines α.unitAction ρ ρ (toL1.symm M)}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul]
    exact Intertwines.mul ha hb
  one_mem' := by
    simp only [Set.mem_ofPred_eq, map_one]
    exact intertwines_one
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add]
    exact Intertwines.add ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
    exact intertwines_zero
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, map_neg] at ha ⊢
    intro g
    rw [Matrix.map_neg _ (map_neg _), Matrix.mul_neg, ha g, Matrix.neg_mul]

/-- The matrix of scalar parts, as a homomorphism of rings. -/
noncomputable def scalarHom :
    Matrix ι ι (WithLp 1 (Unitization ℂ A)) →+* Matrix ι ι ℂ :=
  (((Unitization.fstHom ℂ A).mapMatrix).comp (toL1 (ι := ι) (A := A)).symm.toAlgHom).toRingHom

/-- The homomorphism of scalar parts applies the augmentation to each entry. -/
theorem scalarHom_apply (M : Matrix ι ι (WithLp 1 (Unitization ℂ A))) :
    scalarHom M = (toL1.symm M).map (Unitization.fstHom ℂ A) := rfl

/-- A unit with scalar part `1` and countable spectrum that commutes with an idempotent is joined
to `1` by such units that intertwine where it does. -/
theorem exists_path_of_countable_spectrum {e g : Matrix ι ι (WithLp 1 (Unitization ℂ A))}
    {ρ : G → Matrix ι ι ℂ} (hg : IsUnit g) (hge : g * e = e * g)
    (hgS : g ∈ α.intertwinerSubring ρ) (hgχ : scalarHom g = 1)
    (hspec : (spectrum ℂ g).Countable) :
    ∃ γ : ℝ → Matrix ι ι (WithLp 1 (Unitization ℂ A)), Continuous γ ∧
      (∀ t, IsUnit (γ t)) ∧ (∀ t, γ t * e = e * γ t) ∧ (∀ t, γ t ∈ α.intertwinerSubring ρ) ∧
      (∀ t, scalarHom (γ t) = 1) ∧ (∀ t ≤ (0 : ℝ), γ t = 1) ∧ ∀ t, (1 : ℝ) ≤ t → γ t = g := by
  set L : ℂ → Matrix ι ι (WithLp 1 (Unitization ℂ A)) := fun z => (1 - z) • 1 + z • g
  set bad : Set ℂ := {z | ¬IsUnit (L z)}
  have hbad : bad ⊆ (fun l : ℂ => (1 - l)⁻¹) '' spectrum ℂ g := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact absurd (by simp [L]) hz
    refine ⟨(z - 1) / z, fun hu => hz ?_, by field_simp; ring_nf⟩
    have hneg : (-1 : ℂ) • (algebraMap ℂ _ ((z - 1) / z) - g) = z⁻¹ • L z := by
      simp only [L, Algebra.algebraMap_eq_smul_one, smul_add, smul_sub, smul_smul, neg_one_mul,
        neg_one_smul, inv_mul_cancel₀ hz0, one_smul]
      rw [sub_neg_eq_add]
      congr 2
      field_simp
      ring
    have h2 : IsUnit (z⁻¹ • L z) := by
      rw [← hneg, neg_one_smul]
      exact hu.neg
    have h3 := h2.smul (Units.mk0 z hz0)
    rwa [Units.smul_mk0, smul_smul, mul_inv_cancel₀ hz0, one_smul] at h3
  have hconn : IsPathConnected badᶜ := Set.Countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) ((hspec.image _).mono hbad)
  have h0 : (0 : ℂ) ∈ badᶜ := by simp [bad, L]
  have h1 : (1 : ℂ) ∈ badᶜ := by simpa [bad, L] using hg
  obtain ⟨γ, hγ⟩ := hconn.joinedIn 0 h0 1 h1
  refine ⟨fun t => L (γ.extend t), by simp only [L]; fun_prop, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · by_contra h
    exact hγ (Set.projIcc 0 1 zero_le_one t) (by simpa [bad, Path.extend, Set.IccExtend] using h)
  · simp only [L, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hge]
  · show Intertwines α.unitAction ρ ρ (toL1.symm (L (γ.extend t)))
    simp only [L, map_add, map_smul, map_one]
    exact (intertwines_one.smul _).add (hgS.smul _)
  · rw [scalarHom_apply] at hgχ ⊢
    simp only [L, map_add, map_smul, map_one, Matrix.map_add _ (map_add (Unitization.fstHom ℂ A)),
      Matrix.map_smul _ _ (fun a => map_smul (Unitization.fstHom ℂ A) _ a), hgχ,
      Matrix.map_one _ (map_zero (Unitization.fstHom ℂ A)) (map_one _)]
    rw [← add_smul, sub_add_cancel, one_smul]
  · simp [L, γ.extend_of_le_zero ht]
  · simp [L, γ.extend_of_one_le ht]

variable [CompleteSpace A]

/-- `K_0` of the suspension vanishes when the units with scalar part `1` have countable
spectrum. -/
theorem k0_zeroAtInfty_real_eq_zero
    (hspec : ∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) (Unitization ℂ A)), IsUnit g →
      g.map (Unitization.fstHom ℂ A) = 1 → (spectrum ℂ g).Countable)
    (x : (α.zeroAtInfty ℝ).k0) : x = 0 := by
  obtain ⟨n, ρ, hρ, e, he, heq, rfl⟩ := exists_eq_relClass x
  set ev : ℝ → Unitization ℂ C₀(ℝ, A) →ₐ[ℂ] Unitization ℂ A :=
    fun t => unitMap (evalZeroAtInfty t)
  have hev : ∀ t g r, ev t ((α.zeroAtInfty ℝ).unitAction g r) = α.unitAction g (ev t r) :=
    fun t => (α.isEquivariant_evalZeroAtInfty t).unitMap
  set e₀ := (e.map (Unitization.fstHom ℂ C₀(ℝ, A))).map (Algebra.ofId ℂ (Unitization ℂ A))
  set p : ℝ → Matrix (Fin n) (Fin n) (WithLp 1 (Unitization ℂ A)) :=
    fun t => toL1 (e.map (ev t))
  set F : Matrix (Fin n) (Fin n) A → Matrix (Fin n) (Fin n) (WithLp 1 (Unitization ℂ A)) :=
    fun M => toL1 (Matrix.of fun i j => Unitization.inl (e i j).fst + Unitization.inr (M i j))
  have hF : Continuous F := by
    refine continuous_toL1 (fun i j => ?_) fun i j => ?_
    · simpa using continuous_const
    · simpa using continuous_id.matrix_elem i j
  have hpF : ∀ t, p t = F (Matrix.of fun i j => (e i j).snd t) := fun t => by
    simp only [p, F]
    exact congrArg _ (by ext i j <;> simp [ev])
  have hF0 : F 0 = toL1 e₀ := by
    simp only [F, e₀]
    congr 1
    ext i j <;> simp [Algebra.ofId_apply, Unitization.algebraMap_eq_inl]
  have hp : Continuous p := by
    simp only [funext hpF]
    exact hF.comp (continuous_matrix fun i j => map_continuous ((e i j).snd))
  have hlim : Tendsto p (cocompact ℝ) (𝓝 (toL1 e₀)) := by
    rw [← hF0, funext hpF]
    refine (hF.tendsto 0).comp ?_
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => zero_at_infty (e i j).snd
  have he₀ : IsIdempotentElem e₀ :=
    isIdempotentElem_map_algHom (isIdempotentElem_map_algHom he _) _
  have he₀q : Intertwines α.unitAction ρ ρ e₀ :=
    (heq.map_algHom (τ := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) _
      (α.zeroAtInfty ℝ).fstHom_unitAction).map_algHom _ fun g r => α.ofId_unitAction g r
  have hi : ∀ t, IsIdempotentElem (p t) := fun t =>
    (isIdempotentElem_map_algHom he (ev t)).map toL1
  have hχ : ∀ t, scalarHom (p t) = scalarHom (toL1 e₀) := fun t => by
    simp only [scalarHom_apply, p, AlgEquiv.symm_apply_apply]
    ext i j
    simp [e₀, ev, Algebra.ofId_apply, Unitization.algebraMap_eq_inl]
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hlim
  have : CompleteSpace (Matrix (Fin n) (Fin n) (WithLp 1 (Unitization ℂ A))) :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → WithLp 1 (Unitization ℂ A)))
  obtain ⟨u, g, hu, huu, hgu, hconj, hge, hubot, hutop, huS, hgS, huχ, hgχ⟩ :=
    exists_conjugatingPath hp hi (he₀.map toL1) hlim.1 hlim.2 (α.intertwinerSubring ρ)
      (fun t => by
        show Intertwines α.unitAction ρ ρ (toL1.symm (p t))
        simpa [p] using heq.map_algHom (ev t) (hev t))
      (by
        show Intertwines α.unitAction ρ ρ (toL1.symm (toL1 e₀))
        simpa using he₀q) scalarHom hχ
  obtain ⟨γ, hγ, hγu, hγe, hγS, hγχ, hγ0, hγ1⟩ :=
    α.exists_path_of_countable_spectrum hgu hge hgS hgχ (by
      rw [← AlgEquiv.spectrum_eq (toL1 (ι := Fin n) (A := A)).symm]
      exact hspec n _ (hgu.map (toL1 (ι := Fin n) (A := A)).symm) hgχ)
  set W : ℝ → Matrix (Fin n) (Fin n) (WithLp 1 (Unitization ℂ A)) :=
    fun t => Ring.inverse (γ t) * u t
  set V : ℝ → Matrix (Fin n) (Fin n) (WithLp 1 (Unitization ℂ A)) :=
    fun t => Ring.inverse (u t) * γ t
  have hinv : ∀ {f : ℝ → Matrix (Fin n) (Fin n) (WithLp 1 (Unitization ℂ A))},
      Continuous f → (∀ t, IsUnit (f t)) → Continuous fun t => Ring.inverse (f t) :=
    fun {f} hf hfu => continuous_iff_continuousAt.2 fun t => by
      obtain ⟨U, hU⟩ := hfu t
      exact ((hU ▸ NormedRing.inverse_continuousAt U) :
        ContinuousAt Ring.inverse (f t)).comp hf.continuousAt
  have hVW : ∀ t, V t * W t = 1 := fun t => by
    simp only [V, W]
    rw [mul_assoc, ← mul_assoc (γ t), Ring.mul_inverse_cancel _ (hγu t), one_mul,
      Ring.inverse_mul_cancel _ (huu t)]
  have hWV : ∀ t, W t * V t = 1 := fun t => by
    simp only [V, W]
    rw [mul_assoc, ← mul_assoc (u t), Ring.mul_inverse_cancel _ (huu t), one_mul,
      Ring.inverse_mul_cancel _ (hγu t)]
  have hWχ : ∀ t, scalarHom (W t) = 1 := fun t => by
    have h : scalarHom (Ring.inverse (γ t)) = 1 := by
      have h := congrArg (scalarHom (A := A)) (Ring.inverse_mul_cancel _ (hγu t))
      rwa [map_mul, map_one, hγχ, mul_one] at h
    rw [map_mul, h, huχ, one_mul]
  have hVχ : ∀ t, scalarHom (V t) = 1 := fun t => by
    have h := congrArg (scalarHom (A := A)) (hVW t)
    rwa [map_mul, map_one, hWχ, mul_one] at h
  have hWlim : Tendsto W (cocompact ℝ) (𝓝 1) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · refine hubot.congr' ?_
      filter_upwards [eventually_le_atBot 0] with t ht
      simp [W, hγ0 t ht]
    · rw [← Ring.inverse_mul_cancel g hgu]
      refine (hutop.const_mul (Ring.inverse g)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      simp [W, hγ1 t ht]
  have hWc : Continuous W := (hinv hγ hγu).mul hu
  have hVlim : Tendsto V (cocompact ℝ) (𝓝 1) := by
    have h := (NormedRing.inverse_continuousAt
      (1 : (Matrix (Fin n) (Fin n) (WithLp 1 (Unitization ℂ A)))ˣ)).tendsto
    rw [Units.val_one, Ring.inverse_one] at h
    refine (h.comp hWlim).congr fun t => ?_
    calc Ring.inverse (W t) = Ring.inverse (W t) * (W t * V t) := by rw [hWV, mul_one]
      _ = V t := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ ⟨⟨W t, V t, hWV t, hVW t⟩, rfl⟩, one_mul]
  obtain ⟨w, hw⟩ := exists_matrix_eval_eq hWc hWχ hWlim
  have hVc : Continuous V := (hinv hu huu).mul hγ
  obtain ⟨v, hv⟩ := exists_matrix_eval_eq hVc hVχ hVlim
  have hmap : ∀ t (M M' : Matrix (Fin n) (Fin n) (Unitization ℂ C₀(ℝ, A))),
      (M * M').map (ev t) = M.map (ev t) * M'.map (ev t) := fun t M M' => Matrix.map_mul
  have hvw : v * w = 1 := matrix_ext_eval fun t => by
    rw [hmap, hv, hw, ← map_mul, hVW, map_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hwv : w * v = 1 := matrix_ext_eval fun t => by
    rw [hmap, hv, hw, ← map_mul, hWV, map_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hconjW : ∀ t, W t * p t = toL1 e₀ * W t := fun t => by
    have h : Ring.inverse (γ t) * toL1 e₀ = toL1 e₀ * Ring.inverse (γ t) := by
      obtain ⟨U, hU⟩ := hγu t
      rw [← hU, Ring.inverse_unit]
      exact Commute.units_inv_left (show Commute (U : Matrix (Fin n) (Fin n) _) (toL1 e₀) by
        rw [hU]
        exact hγe t)
    simp only [W]
    rw [mul_assoc, hconj, ← mul_assoc, h, mul_assoc]
  have hWS : ∀ t, Intertwines α.unitAction ρ ρ (toL1.symm (W t)) := fun t => by
    simp only [W, map_mul]
    refine Intertwines.mul (Intertwines.of_inverse (hγS t) ?_ ?_) (huS t)
    · rw [← map_mul, Ring.inverse_mul_cancel _ (hγu t), map_one]
    · rw [← map_mul, Ring.mul_inverse_cancel _ (hγu t), map_one]
  have hwq : Intertwines (α.zeroAtInfty ℝ).unitAction ρ ρ w := fun k => matrix_ext_eval fun t => by
    have h₁ : (w.map ((α.zeroAtInfty ℝ).unitAction k)).map (ev t) =
        (w.map (ev t)).map (α.unitAction k) := by
      ext i j <;> simp [hev]
    have h₂ : ((ρ k).map (algebraMap ℂ (Unitization ℂ C₀(ℝ, A)))).map (ev t) =
        (ρ k).map (algebraMap ℂ (Unitization ℂ A)) := by
      ext i j <;> simp
    rw [hmap, hmap, h₁, h₂, hw]
    exact hWS t k
  have hes : ∀ t, (scalarPart e).map (ev t) = e₀ := fun t => by
    ext i j <;> simp [scalarPart, e₀, ev, Algebra.ofId_apply, Unitization.algebraMap_eq_inl]
  have hwe : w * e = scalarPart e * w := matrix_ext_eval fun t => by
    rw [hmap, hmap, hes, hw, show e.map (ev t) = toL1.symm (p t) by simp [p], ← map_mul, hconjW,
      map_mul, AlgEquiv.symm_apply_apply]
  rw [relClass_congr hρ hρ he (isIdempotentElem_scalarPart he) heq (intertwines_scalarPart heq)
    (IdemEquiv.of_conj hwq (hwq.of_inverse hvw hwv) hvw hwv he heq hwe)]
  exact relClass_eq_zero_of_scalarPart_eq _ _ _ (scalarPart_scalarPart e)

end AlgAction

end KTheory
