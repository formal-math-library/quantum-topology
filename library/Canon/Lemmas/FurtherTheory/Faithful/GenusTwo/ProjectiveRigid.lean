/-
First order operators on the Verlinde bundle in homogeneous coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Interface
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LinearField
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveFamily
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveTwist
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Operator

/-!
# First order operators in homogeneous coordinates

In homogeneous coordinates of the moduli space an operator of order one on the holomorphic sections
differentiates polynomials along a linear vector field.  For flat `SU(2)`-connections on a closed
surface of genus two it is a scalar if it commutes with the lifts of the twists.

## Main results

* `FurtherTheory.Faithful.ProjectiveFrame.exists_matrix`: the linear vector field;
* `FurtherTheory.Faithful.isRigid_of_projectiveFrame`: rigidity.
-/

open FlatConnection Matrix QuantumRep.SUn Filter Topology Module
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

namespace HolomorphicLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {J : M → E → E} {P : Type*}

/-- The chain rule for first order operators. -/
theorem IsFirstOrder.apply_eval {L : HolomorphicLine I J P} {D : (P → ℂ) → P → ℂ}
    (hD : L.IsFirstOrder D) {m : M} {e : P → ℂ} (he : e ∈ L.sections)
    (hem : L.IsHolomorphicNear e m) {σ : Type*} [Fintype σ] {φ : σ → M → ℂ}
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (φ i))
    (hφm : ∀ i, ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J (φ i) x) {p : P} (hp : L.proj p = m)
    (F : MvPolynomial σ ℂ) :
    D (fun q => MvPolynomial.eval (fun i => φ i (L.proj q)) F * e q) p =
      MvPolynomial.eval (fun i => φ i m) F * D e p +
        ∑ i, MvPolynomial.eval (fun i => φ i m) (MvPolynomial.pderiv i F) *
          D (fun q => (φ i (L.proj q) - φ i m) * e q) p := by
  classical
  set z : σ → ℂ := fun i => φ i m with hz
  have hX : ∀ i, (fun x => φ i x - φ i m) ∈ vanishingFunctions I J m := fun i =>
    ⟨(hφ i).sub contMDiff_const, (hφm i).mono fun x hx => hx.sub (.const _), sub_self _⟩
  have key : (fun x => MvPolynomial.eval (fun i => φ i x) F - MvPolynomial.eval z F) ∈
        vanishingFunctions I J m ∧
      D (fun q => (MvPolynomial.eval (fun i => φ i (L.proj q)) F - MvPolynomial.eval z F) * e q) p =
        ∑ i, MvPolynomial.eval z (MvPolynomial.pderiv i F) *
          D (fun q => (φ i (L.proj q) - φ i m) * e q) p := by
    induction F using MvPolynomial.induction_on with
    | C a =>
      have h0 : (fun x => MvPolynomial.eval (fun i => φ i x) (MvPolynomial.C a) -
          MvPolynomial.eval z (MvPolynomial.C a)) = (0 : M → ℂ) := funext fun x => by simp
      have h1 := hD.map_smul 0 e he
      simp only [zero_smul] at h1
      refine ⟨h0 ▸ zero_mem _, ?_⟩
      simp only [MvPolynomial.eval_C, sub_self, zero_mul, MvPolynomial.pderiv_C, map_zero,
        Finset.sum_const_zero]
      exact congrFun h1 p
    | add F F' hF hF' =>
      have h0 : (fun x => MvPolynomial.eval (fun i => φ i x) (F + F') -
          MvPolynomial.eval z (F + F')) =
          (fun x => MvPolynomial.eval (fun i => φ i x) F - MvPolynomial.eval z F) +
          fun x => MvPolynomial.eval (fun i => φ i x) F' - MvPolynomial.eval z F' :=
        funext fun x => by simp only [_root_.map_add, Pi.add_apply]; ring
      refine ⟨h0 ▸ add_mem hF.1 hF'.1, ?_⟩
      have h1 := congrFun (hD.map_add _ (L.mul_mem hF.1.1 he) _ (L.mul_mem hF'.1.1 he)) p
      rw [Pi.add_apply, hF.2, hF'.2, ← Finset.sum_add_distrib] at h1
      simp only [_root_.map_add, add_mul]
      rw [← h1]
      congr 1
      funext q
      simp only [Pi.add_apply]
      ring
    | mul_X F j hF =>
      have h0 : (fun x => MvPolynomial.eval (fun i => φ i x) (F * MvPolynomial.X j) -
          MvPolynomial.eval z (F * MvPolynomial.X j)) =
          (fun x => MvPolynomial.eval (fun i => φ i x) F - MvPolynomial.eval z F) *
            (fun x => φ j x - φ j m) +
          (z j • (fun x => MvPolynomial.eval (fun i => φ i x) F - MvPolynomial.eval z F) +
            MvPolynomial.eval z F • fun x => φ j x - φ j m) := funext fun x => by
        simp only [map_mul, MvPolynomial.eval_X, Pi.add_apply, Pi.mul_apply, Pi.smul_apply,
          smul_eq_mul, hz]
        ring
      refine ⟨h0 ▸ add_mem (mul_mem_vanishingFunctions hF.1 (hX j)) (add_mem
        (Submodule.smul_mem _ _ hF.1) (Submodule.smul_mem _ _ (hX j))), ?_⟩
      have m1 := L.mul_mem hF.1.1 (L.mul_mem (hX j).1 he)
      have m2 := L.mul_mem hF.1.1 he
      have m3 := L.mul_mem (hX j).1 he
      have h1 := congrFun (hD.map_add _ m1 _ (L.sections.add_mem (L.sections.smul_mem (z j) m2)
        (L.sections.smul_mem (MvPolynomial.eval z F) m3))) p
      rw [hD.map_add _ (L.sections.smul_mem (z j) m2) _
        (L.sections.smul_mem (MvPolynomial.eval z F) m3), hD.map_smul _ _ m2, hD.map_smul _ _ m3,
        Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hF.2,
        hD.order e he m hem _ hF.1 _ (hX j) p hp, zero_add] at h1
      have h2 : ∀ i, MvPolynomial.eval z (MvPolynomial.pderiv i (F * MvPolynomial.X j)) =
          z j * MvPolynomial.eval z (MvPolynomial.pderiv i F) +
            if i = j then MvPolynomial.eval z F else 0 := fun i => by
        rw [Derivation.leibniz, _root_.map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          MvPolynomial.eval_X, MvPolynomial.pderiv_X, add_comm]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      simp only [h2, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]
      rw [← h1]
      congr 1
      funext q
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul, MvPolynomial.eval_X, hz]
      ring
  rw [← key.2, ← smul_eq_mul, ← Pi.smul_apply, ← hD.map_smul _ _ he, ← Pi.add_apply,
    ← hD.map_add _ (L.sections.smul_mem _ he) _ (L.mul_mem key.1.1 he)]
  congr 1
  funext q
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end HolomorphicLine

namespace ProjectiveFrame

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h} {m : ℕ}
  (F : ProjectiveFrame Q h hh m)

/-- Near a point the coordinates are the products of one of them with holomorphic functions. -/
theorem exists_affine (p₀ : IrrTotal Q) :
    letI := Q.charted
    ∃ (i₀ : Fin m) (φ : Fin m → irreducibleModuli g n d → ℂ),
      (∀ i, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ (φ i)) ∧
      (∀ i, ∀ᶠ x in 𝓝 (Q.projIrr p₀),
        IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) (φ i) x) ∧
      ∀ᶠ p in (𝓝 (Q.projIrr p₀)).comap Q.projIrr, F.restrict p i₀ ≠ 0 ∧
        ∀ i, F.restrict p i = φ i (Q.projIrr p) * F.restrict p i₀ := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (F.ne_zero p₀.1)
  have hs : ∀ i, (fun p : IrrTotal Q => F.restrict p i) ∈ Q.verlindeFibre 1 h hh :=
    F.mem_verlindeFibre
  have hne : ∀ᶠ p in (𝓝 (Q.projIrr p₀)).comap Q.projIrr, F.restrict p i₀ ≠ 0 := by
    have hU : IsOpen {p : IrrTotal Q | F.restrict p i₀ ≠ 0} :=
      isOpen_ne_fun (hs i₀).1.1.continuous continuous_const
    filter_upwards [preimage_mem_comap (exists_projIrr_eq_mem_nhds Q hU (p := p₀) hi₀)]
      with p ⟨q, hq, hqp⟩ h0
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff q.1 p.1).1 (congrArg Subtype.val hqp)
    have h1 := (hs i₀).1.2 c q p hc
    simp only [h0, zero_mul] at h1
    exact hq h1.symm
  have hse : ∀ i (p q : IrrTotal Q), Q.projIrr p = Q.projIrr q →
      F.restrict p i * F.restrict q i₀ = F.restrict q i * F.restrict p i₀ := fun i p q hpq => by
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 q.1).1 (congrArg Subtype.val hpq)
    have h1 := (hs i).1.2 c p q hc
    have h2 := (hs i₀).1.2 c p q hc
    simp only at h1 h2
    rw [← h1, ← h2]
    ring
  choose φ hφ hφs using fun i => exists_coefficient hπ Q.surjective_mfderiv_proj
    (surjective_projIrr Q) (hs i).1.1 (hs i₀).1.1 (hse i) hne
  refine ⟨i₀, φ, hφ, fun i => ?_, hne.and (eventually_all.2 hφs)⟩
  filter_upwards [(eventually_comap.1 (hφs i)).eventually_nhds, eventually_comap.1 hne] with x h1 h2
  obtain ⟨p, rfl⟩ := surjective_projIrr Q x
  have h4 : (fun q => F.restrict q i) =ᶠ[𝓝 p] fun q => φ i (Q.projIrr q) * F.restrict q i₀ :=
    (hπ.continuous.continuousAt.eventually h1).mono fun q hq => hq q rfl
  exact (isHolomorphicSectionAt_mul_iff Q.θ (1 : ℕ+)
    ((hπ p).mdifferentiableAt (by simp)) (Q.surjective_mfderiv_proj p) (hφ i _)
    (((hs i₀).1.1 p).mdifferentiableAt (by simp)) (h2 p rfl) ((hs i₀).2.1 p)).1
      ((isHolomorphicSectionAt_congr h4).1 ((hs i).2.1 p))

/-- **First order operators** differentiate the polynomials along a vector at every point. -/
theorem exists_eq_sum_pderiv {k : ℕ+} {D : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hD : letI := Q.charted; (moduliLine Q h hh k).IsFirstOrder D) (p : IrrTotal Q) :
    ∃ w : Fin m → ℂ, ∀ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous k → D (F.evalHom P) p =
      ∑ i, MvPolynomial.eval (F.restrict p) (MvPolynomial.pderiv i P) * w i := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  obtain ⟨i₀, φ, hφ, hφp, hφF⟩ := F.exists_affine p
  set L := moduliLine Q h hh k
  set x := Q.projIrr p
  have he : F.evalHom (MvPolynomial.X i₀ ^ (k : ℕ)) ∈ Q.verlindeFibre k h hh :=
    F.evalHom_mem_verlindeFibre (MvPolynomial.isHomogeneous_X_pow i₀ _)
  set e := F.evalHom (MvPolynomial.X i₀ ^ (k : ℕ)) with he_def
  have hep : ∀ q, e q = F.restrict q i₀ ^ (k : ℕ) := fun q => by
    rw [he_def, evalHom_apply, map_pow, MvPolynomial.eval_X]
  have hchain := hD.apply_eval he.1 (Eventually.of_forall fun y q _ => he.2.1 q) hφ hφp
    (p := p) rfl
  obtain ⟨h0, hz⟩ := (eventually_comap.1 hφF).self_of_nhds p rfl
  have hk : (k : ℂ) ≠ 0 := by simp
  set z : Fin m → ℂ := fun i => φ i x
  have hzp : F.restrict p = F.restrict p i₀ • z := funext fun i => (hz i).trans (mul_comm _ _)
  have hpd : ∀ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous k → ∀ i,
      MvPolynomial.eval z (MvPolynomial.pderiv i P) = ((F.restrict p i₀) ^ ((k : ℕ) - 1))⁻¹ *
        MvPolynomial.eval (F.restrict p) (MvPolynomial.pderiv i P) := fun P hP i => by
    rw [hzp, eval_smul_of_isHomogeneous hP.pderiv, ← hzp, inv_mul_cancel_left₀ (pow_ne_zero _ h0)]
  refine ⟨fun i => ((F.restrict p i₀) ^ ((k : ℕ) - 1))⁻¹ *
    (D (fun q => (φ i (L.proj q) - φ i x) * e q) p + z i * D e p / k), fun P hP => ?_⟩
  have h1 : F.evalHom P =ᶠ[(𝓝 x).comap L.proj] fun q =>
      MvPolynomial.eval (fun i => φ i (L.proj q)) P * e q := by
    filter_upwards [hφF] with q hq
    have h2 : F.restrict q = F.restrict q i₀ • fun i => φ i (L.proj q) :=
      funext fun i => (hq.2 i).trans (mul_comm _ _)
    rw [evalHom_apply, h2, eval_smul_of_isHomogeneous hP, hep, mul_comm]
  have h2 : (fun q => MvPolynomial.eval (fun i => φ i (L.proj q)) P * e q) ∈ L.sections :=
    L.mul_mem ((contDiff_eval P).contMDiff.comp (contMDiff_pi_space.2 hφ)) he.1
  have h3 := congrArg (MvPolynomial.eval z) hP.sum_X_mul_pderiv
  rw [map_sum, map_nsmul, nsmul_eq_mul] at h3
  simp only [map_mul, MvPolynomial.eval_X] at h3
  have h4 : ∀ i, MvPolynomial.eval (F.restrict p) (MvPolynomial.pderiv i P) *
      (((F.restrict p i₀) ^ ((k : ℕ) - 1))⁻¹ *
        (D (fun q => (φ i (L.proj q) - φ i x) * e q) p + z i * D e p / k)) =
      MvPolynomial.eval z (MvPolynomial.pderiv i P) *
        D (fun q => (φ i (L.proj q) - φ i x) * e q) p +
      z i * MvPolynomial.eval z (MvPolynomial.pderiv i P) * (D e p / k) := fun i => by
    rw [hpd P hP]
    ring
  rw [hD.apply_congr (F.evalHom_mem_verlindeFibre hP).1 h2 h1 rfl, hchain]
  simp only [h4]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, h3, add_comm]
  congr 1
  field_simp

/-- **First order operators are linear vector fields** in homogeneous coordinates. -/
theorem exists_matrix (hm : moduliDim g n + 2 = 2 * m) (hm1 : 1 < m) [Nonempty (IrrTotal Q)]
    {k : ℕ+} {D : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hD : letI := Q.charted; (moduliLine Q h hh k).IsFirstOrder D)
    (hDV : ∀ s ∈ Q.verlindeFibre k h hh, D s ∈ Q.verlindeFibre k h hh) :
    ∃ B : Matrix (Fin m) (Fin m) ℂ, ∀ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous k → ∀ p,
      D (F.evalHom P) p = ∑ i, MvPolynomial.eval (F.restrict p) (MvPolynomial.pderiv i P) *
        (B *ᵥ F.restrict p) i := by
  have hT : ∀ P : MvPolynomial (Fin m) ℂ, ∃ P' : MvPolynomial (Fin m) ℂ, P.IsHomogeneous k →
      P'.IsHomogeneous k ∧ ∀ p, D (F.evalHom P) p = MvPolynomial.eval (F.restrict p) P' := by
    intro P
    by_cases hP : P.IsHomogeneous k
    · obtain ⟨P', h1, h2⟩ := F.exists_isHomogeneous hm (hDV _ (F.evalHom_mem_verlindeFibre hP))
      exact ⟨P', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h0 => (hP h0).elim⟩
  choose T hT using hT
  obtain ⟨l, R, hR, -, hR0⟩ := F.exists_equation
  obtain ⟨B, hB⟩ := exists_linearField k.pos hm1 (fun P hP => (hT P hP).1) hR fun z hz => by
    obtain ⟨a, p, rfl⟩ := F.exists_eq_smul hm z
    obtain ⟨ha, hp, -⟩ := hR0 a p hz
    obtain ⟨w, hw⟩ := F.exists_eq_sum_pderiv hD ⟨p, hp⟩
    refine ⟨a • w, fun P hP => ?_⟩
    have h1 := (hT P hP).2 ⟨p, hp⟩
    rw [hw P hP] at h1
    rw [eval_smul_of_isHomogeneous (hT P hP).1]
    change _ * MvPolynomial.eval (F.restrict ⟨p, hp⟩) (T P) = _
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_smul_of_isHomogeneous hP.pderiv, Pi.smul_apply, smul_eq_mul,
      show (k : ℕ) = (k - 1 : ℕ) + 1 by have := k.pos; omega, Nat.add_sub_cancel, pow_succ]
    change _ = a ^ ((k : ℕ) - 1) * MvPolynomial.eval (F.restrict ⟨p, hp⟩) _ * _
    ring
  exact ⟨B, fun P hP p => ((hT P hP).2 p).trans (hB P hP _)⟩

end ProjectiveFrame

section GenusTwo

variable {Q : QuantumModuli 2 2 0} {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} (F : ProjectiveFrame Q h hh 4) [Nonempty (IrrTotal Q)]

include F

/-- **Rigidity**: an operator of order one that commutes with the lifts of the twists is a
scalar. -/
theorem ProjectiveFrame.exists_scalar {k : ℕ+} {D : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hD : letI := Q.charted; (moduliLine Q h hh k).IsFirstOrder D)
    (hDV : ∀ s ∈ Q.verlindeFibre k h hh, D s ∈ Q.verlindeFibre k h hh)
    (Ψ : ∀ χ : Fin 2 × Fin 2 → ZMod 2, Q.BundleLift (QuantumModuli.IsTwist χ))
    (hDΨ : ∀ χ, ∀ s ∈ Q.verlindeFibre k h hh, D (s ∘ (Ψ χ).restrict) = D s ∘ (Ψ χ).restrict) :
    ∃ a : ℂ, ∀ s ∈ Q.verlindeFibre k h hh, D s = a • s := by
  choose A hA using fun χ => F.exists_twistMatrix rfl (Ψ χ)
  obtain ⟨B, hB⟩ := F.exists_matrix rfl (by norm_num) hD hDV
  have hcomm : ∀ χ, B * A χ = A χ * B := fun χ => by
    refine Matrix.toLin'.injective (LinearMap.ext fun z => funext fun j => ?_)
    -- the operator on the powers of a coordinate
    have hP : (MvPolynomial.X j ^ (k : ℕ) : MvPolynomial (Fin 4) ℂ).IsHomogeneous k :=
      MvPolynomial.isHomogeneous_X_pow j _
    have hP' : ((A χ).toMvPolynomial j ^ (k : ℕ)).IsHomogeneous k := by
      simpa using ((A χ).toMvPolynomial_isHomogeneous j).pow k
    have h1 : F.evalHom (MvPolynomial.X j ^ (k : ℕ)) ∘ (Ψ χ).restrict =
        F.evalHom ((A χ).toMvPolynomial j ^ (k : ℕ)) := funext fun p => by
      rw [Function.comp_apply, F.evalHom_apply, F.evalHom_apply, map_pow, map_pow,
        MvPolynomial.eval_X, toMvPolynomial_eval_eq_apply, restrict, (Ψ χ).restrict_apply, hA,
        restrict]
    have h2 := hDΨ χ _ (F.evalHom_mem_verlindeFibre hP)
    rw [h1] at h2
    have h3 : (A χ).toMvPolynomial j ^ ((k : ℕ) - 1) *
        (B * A χ - A χ * B).toMvPolynomial j = 0 := by
      refine F.eq_zero_of_evalHom rfl ((((A χ).toMvPolynomial_isHomogeneous j).pow _).mul
        ((B * A χ - A χ * B).toMvPolynomial_isHomogeneous j)) (funext fun p => ?_)
      have h4 := congrFun h2 p
      have h5 := sum_pderiv_toMvPolynomial_pow (1 : Matrix (Fin 4) (Fin 4) ℂ) j k
        (F.restrict ((Ψ χ).restrict p)) (B *ᵥ F.restrict ((Ψ χ).restrict p))
      rw [toMvPolynomial_one, one_mulVec, one_mulVec] at h5
      have h6 : F.restrict ((Ψ χ).restrict p) = A χ *ᵥ F.restrict p := by
        rw [restrict, (Ψ χ).restrict_apply, hA, restrict]
      rw [hB _ hP', Function.comp_apply, hB _ hP, sum_pderiv_toMvPolynomial_pow, h5, h6,
        mul_assoc, mul_assoc] at h4
      rw [F.evalHom_apply, map_mul, map_pow, toMvPolynomial_eval_eq_apply,
        toMvPolynomial_eval_eq_apply, sub_mulVec, Pi.sub_apply, ← mulVec_mulVec, ← mulVec_mulVec,
        mul_sub, mul_left_cancel₀ (by simp) h4, sub_self, Pi.zero_apply]
    have h7 : (A χ).toMvPolynomial j ≠ 0 := fun h0 => by
      obtain ⟨u, hu⟩ := F.isUnit_twistMatrix hA χ
      have h1 := congrArg (MvPolynomial.eval ((u⁻¹).1 *ᵥ Pi.single j 1)) h0
      rw [toMvPolynomial_eval_eq_apply, ← hu, mulVec_mulVec, Units.mul_inv, one_mulVec,
        Pi.single_eq_same, map_zero] at h1
      exact one_ne_zero h1
    have h8 := congrArg (MvPolynomial.eval z)
      ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ h7))
    rw [toMvPolynomial_eval_eq_apply, map_zero, sub_mulVec, Pi.sub_apply, sub_eq_zero] at h8
    exact h8
  obtain ⟨b, rfl⟩ := exists_eq_smul_one_of_span (F.span_twistMatrix hA) hcomm
  refine ⟨b * k, fun s hs => ?_⟩
  rw [F.verlindeFibre_eq_map rfl] at hs
  obtain ⟨P, hP, rfl⟩ := hs
  funext p
  change D (F.evalHom P) p = _ * F.evalHom P p
  have h3 := congrArg (MvPolynomial.eval (F.restrict p))
    (MvPolynomial.IsHomogeneous.sum_X_mul_pderiv hP)
  rw [map_sum, map_nsmul, nsmul_eq_mul] at h3
  simp only [map_mul, MvPolynomial.eval_X] at h3
  rw [hB P hP, F.evalHom_apply, mul_assoc, ← h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  ring

end GenusTwo

/-- **The moduli space is rigid** at every level if it has homogeneous coordinates and the twists
have lifts. -/
theorem isRigid_of_projectiveFrame (Q : QuantumModuli 2 2 0) [Nonempty (IrrTotal Q)]
    (hF : ∀ h hh, Nonempty (ProjectiveFrame Q h hh 4))
    (hΨ : ∀ χ : Fin 2 × Fin 2 → ZMod 2, Nonempty (Q.BundleLift (QuantumModuli.IsTwist χ)))
    (k : ℕ+) : IsRigid Q k := fun h hh D hDV hol hDΨ hD => by
  obtain ⟨F⟩ := hF h hh
  exact F.exists_scalar (isFirstOrder_moduliLine hh hol hD) hDV (fun χ => (hΨ χ).some)
    fun χ s hs => hDΨ χ _ s hs.1

end FurtherTheory.Faithful

end
