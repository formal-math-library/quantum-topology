/-
Integrability of the products of direction forms on the configurations of a closed curve.
-/
import Canon.Lemmas.Jacobi.Convergence.Factor
import Canon.Lemmas.Jacobi.Convergence.Form
import Canon.Lemmas.Jacobi.Convergence.Order
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Integrability of the configuration density

The configurations of a smooth embedded closed curve fall into finitely many sectors.  In the
coordinates of a sector the density times the Jacobian is the value of the direction forms on the
derivatives of the factors of the differences, a continuous function on a compact set; so the
density is absolutely integrable.  Without legs it vanishes, being invariant under translations.

## Main results

* `Jacobi.Convergence.exists_sector`: every configuration lies in a sector.
* `Jacobi.Convergence.integrableOn_density_tuples`: the integrability, the legs in any order.
* `Jacobi.Convergence.integrableOn_density`: the integrability.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Manifold Set
open scoped ContDiff

noncomputable section

namespace Jacobi.Convergence

variable {t s : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The derivative of the point of a vertex in the parameters. -/
def velocity (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (c : Config t s) :
    Fin t ⊕ Fin s → (Config t s →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  Sum.elim (fun v => (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin t => EuclideanSpace ℝ (Fin 3)) v).comp (ContinuousLinearMap.snd ℝ _ _))
    fun l => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) l).comp
      (ContinuousLinearMap.fst ℝ _ _)).smulRight (deriv γ (c.1 l))

theorem hasFDerivAt_knotPosition (hγ : ContDiff ℝ ∞ γ) (c : Config t s) (v : Fin t ⊕ Fin s) :
    HasFDerivAt (fun c => Diagram.knotPosition γ c v) (velocity γ c v) c := by
  cases v with
  | inl v =>
    exact (velocity γ c (Sum.inl v)).hasFDerivAt
  | inr l =>
    set P := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) l).comp
      (ContinuousLinearMap.fst ℝ (Fin s → ℝ) (Fin t → EuclideanSpace ℝ (Fin 3)))
    have h := ((hγ.differentiable (by simp) (P c)).hasFDerivAt).comp c P.hasFDerivAt
    refine h.congr_fderiv ?_
    ext q <;> simp [velocity, P, fderiv_eq_smul_deriv]

/-- The basis of the tangent space named by the half-edges. -/
def configBasis : Module.Basis (HalfEdge (Fin t) (Fin s)) ℝ (Config t s) :=
  ((Pi.basisFun ℝ (Fin s)).prod
    (Pi.basis fun _ : Fin t => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)).reindex
    ((Equiv.sumComm _ _).trans
      (Equiv.sumCongr (Equiv.sigmaEquivProd (Fin t) (Fin 3)) (Equiv.refl (Fin s))))

theorem velocity_configBasis (c : Config t s) (a : HalfEdge (Fin t) (Fin s))
    (v : Fin t ⊕ Fin s) :
    velocity γ c v (configBasis a) = Diagram.knotCoordinateVector γ c a v := by
  rcases a with ⟨a, i⟩ | a <;> rcases v with v | l <;>
    simp only [configBasis, Module.Basis.reindex_apply, Equiv.symm_trans_apply,
      Equiv.sumComm_symm, Equiv.sumComm_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr, Equiv.sigmaEquivProd_symm_apply,
      Equiv.refl_symm, Equiv.refl_apply, velocity, Diagram.knotCoordinateVector, Sum.elim_inl,
      Sum.elim_inr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.smulRight_apply, Module.Basis.prod_apply_inl_fst,
      Module.Basis.prod_apply_inl_snd, Module.Basis.prod_apply_inr_fst,
      Module.Basis.prod_apply_inr_snd, Pi.basisFun_apply, Pi.basis_apply, Pi.zero_apply,
      zero_smul]
  · rcases eq_or_ne v a with rfl | h <;> simp [*]
  · simp
  · simp
  · rcases eq_or_ne l a with rfl | h <;> simp [*]

/-- The density as the antisymmetrised product on the derivatives of the differences. -/
theorem density_eq_pairForm (D : Diagram (Fin t) (Fin s))
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) (c : Config t s) :
    D.knotConfigurationDensity T γ c = ((2 : ℝ) ^ T.card)⁻¹ *
      pairForm (pair_involutive D) (mem_iff_pair_notMem hT)
      (fun h => Diagram.knotPosition γ c (Diagram.vertexOf (D.pair h)) -
        Diagram.knotPosition γ c (Diagram.vertexOf h))
      (fun h => ((velocity γ c (Diagram.vertexOf (D.pair h)) -
        velocity γ c (Diagram.vertexOf h) : Config t s →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        Config t s →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))
      configBasis := by
  rw [Diagram.knotConfigurationDensity, directionFormValue_eq_pairForm D hT, pairForm_apply,
    pairForm_apply]
  simp [edgeVelocity, velocity_configBasis]

theorem continuous_knotPosition (hγ : ContDiff ℝ ∞ γ) (v : Fin t ⊕ Fin s) :
    Continuous fun c : Config t s => Diagram.knotPosition γ c v :=
  continuous_iff_continuousAt.2 fun c => (hasFDerivAt_knotPosition hγ c v).continuousAt

theorem continuous_knotCoordinateVector (hγ : ContDiff ℝ ∞ γ) (a : HalfEdge (Fin t) (Fin s))
    (v : Fin t ⊕ Fin s) :
    Continuous fun c : Config t s => Diagram.knotCoordinateVector γ c a v := by
  rcases a with ⟨a, i⟩ | a
  · exact continuous_const
  · have h : Continuous fun c : Config t s => deriv γ (c.1 a) :=
      (hγ.continuous_deriv (by simp)).comp ((continuous_apply a).comp continuous_fst)
    rcases eq_or_ne v (Sum.inr a) with rfl | hv
    · simpa [Diagram.knotCoordinateVector] using h
    · simpa [Diagram.knotCoordinateVector, Pi.single_eq_of_ne hv] using continuous_const

theorem continuous_spaceVolume {X : Type*} [TopologicalSpace X]
    {G A B : X → EuclideanSpace ℝ (Fin 3)} (hG : Continuous G) (hA : Continuous A)
    (hB : Continuous B) : Continuous fun x => spaceVolume ![G x, A x, B x] :=
  spaceVolume.coe_continuous.comp (continuous_pi fun i => by fin_cases i <;> simpa)

/-- The density is measurable. -/
theorem measurable_density (hγ : ContDiff ℝ ∞ γ) (D : Diagram (Fin t) (Fin s))
    (T : Finset (HalfEdge (Fin t) (Fin s))) :
    Measurable fun c : Config t s => D.knotConfigurationDensity T γ c := by
  simp only [Diagram.knotConfigurationDensity, Diagram.directionFormValue, solidAngleForm_apply]
  refine measurable_const.mul (Finset.measurable_sum _ fun σ _ => measurable_const.mul
    (Finset.measurable_prod _ fun h _ => ?_))
  have hy := (continuous_knotPosition hγ (Diagram.vertexOf (D.pair h))).sub
    (continuous_knotPosition (t := t) (s := s) hγ (Diagram.vertexOf h))
  exact ((continuous_const.mul (hy.norm.pow 3)).measurable.inv).mul
    (continuous_spaceVolume hy
      ((continuous_knotCoordinateVector hγ _ _).sub (continuous_knotCoordinateVector hγ _ _))
      ((continuous_knotCoordinateVector hγ _ _).sub
        (continuous_knotCoordinateVector hγ _ _))).measurable

/-- Without legs the density vanishes. -/
theorem density_eq_zero_of_no_legs (D : Diagram (Fin t) (Fin 0))
    {T : Finset (HalfEdge (Fin t) (Fin 0))} (hT : D.IsEdgeDirection T) (ht : 0 < t)
    (c : Config t 0) : D.knotConfigurationDensity T γ c = 0 := by
  classical
  rw [Diagram.knotConfigurationDensity, directionFormValue_eq_pairForm D hT]
  refine mul_eq_zero_of_right _ ?_
  set S : Finset (HalfEdge (Fin t) (Fin 0)) :=
    Finset.univ.image fun v : Fin t => Sum.inl (v, 0) with hS
  refine pairForm_eq_zero_of_sum _ _ _ _ _ (s := S) (a := Sum.inl (⟨0, ht⟩, 0))
    (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) fun h => ?_
  have hsum : ∀ x : Fin t ⊕ Fin 0,
      ∑ b ∈ S, Diagram.knotCoordinateVector γ c b x = EuclideanSpace.single 0 1 := by
    rintro (v | l)
    · rw [hS, Finset.sum_image (fun a _ b _ e => by simpa using e), Finset.sum_eq_single v]
      · simp [Diagram.knotCoordinateVector]
      · intro w _ hw
        simp [Diagram.knotCoordinateVector, Pi.single_eq_of_ne, Ne.symm hw]
      · simp
    · exact l.elim0
  simp [edgeVelocity, hsum]

/-- Every configuration with a leg lies in a sector. -/
theorem exists_sector (hper : Function.Periodic γ (2 * Real.pi))
    (hs : 0 < s) {c : Config t s} (hIco : ∀ l, c.1 l ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hinj : Function.Injective (Diagram.knotPosition γ c)) :
    ∃ S : Sector t s, S.Valid ∧ S.Region γ c := by
  classical
  set x := Diagram.knotPosition γ c with hx
  obtain ⟨e, par, hroot, hpar⟩ := exists_closestPair_order (fun a b => ‖x a - x b‖)
    (fun v : Fin t ⊕ Fin s => v.isRight = true) (fun a b => norm_sub_rev _ _)
    ⟨Sum.inr ⟨0, hs⟩, rfl⟩ (n := t + s) (by simp)
  have hne : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → x (e k) - x (e (par k)) ≠ 0 := fun k hk h =>
    (hpar k hk).1.ne' (e.injective (hinj (sub_eq_zero.1 h)))
  set z : Fin t → EuclideanSpace ℝ (Fin 3) := fun v =>
    x (e (e.symm (Sum.inl v))) - x (e (par (e.symm (Sum.inl v)))) with hz
  have hface : ∀ v, ∃ i : Fin 3, ∀ j, |z v j| ≤ |z v i| := fun v => by
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun j => |z v j|) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose face hface using hface
  set Δ : Fin s → ℝ := fun l =>
    c.1 l - Sum.elim (fun _ => 0) c.1 (e (par (e.symm (Sum.inr l)))) with hΔ
  have hshift : ∀ l, ∃ m : Fin 3,
      |Δ l - (((m : ℕ) : ℤ) - 1 : ℤ) * (2 * Real.pi)| ≤ Real.pi := fun l => by
    have hπ := Real.pi_pos
    have hb : -(2 * Real.pi) < Δ l ∧ Δ l < 2 * Real.pi := by
      obtain ⟨h1, h2⟩ := hIco l
      have hr : ∀ a : Fin t ⊕ Fin s,
          Sum.elim (fun _ => (0 : ℝ)) c.1 a ∈ Ico (0 : ℝ) (2 * Real.pi) := by
        rintro (v | l')
        · exact ⟨le_rfl, by positivity⟩
        · exact hIco l'
      obtain ⟨h3, h4⟩ := hr (e (par (e.symm (Sum.inr l))))
      simp only [hΔ]
      constructor <;> linarith
    rcases lt_or_ge (Δ l) (-Real.pi) with h | h
    · refine ⟨0, abs_le.2 ?_⟩
      push_cast [Fin.val_zero]
      constructor <;> linarith
    rcases le_or_gt (Δ l) Real.pi with h' | h'
    · exact ⟨1, by simpa using abs_le.2 ⟨h, h'⟩⟩
    · refine ⟨2, abs_le.2 ?_⟩
      push_cast [Fin.val_two]
      constructor <;> linarith
  choose shift hshift using hshift
  set δ : Fin s → ℝ := fun l => Δ l - (((shift l : ℕ) : ℤ) - 1 : ℤ) * (2 * Real.pi) with hδ
  set positive : Fin t ⊕ Fin s → Bool :=
    Sum.elim (fun v => decide (0 ≤ z v (face v))) (fun l => decide (0 ≤ δ l))
  -- the scales do not depend on the cut
  set S₀ : Sector t s := ⟨e, par, face, positive, shift, 0⟩ with hS₀
  have hsgn : ∀ r : ℝ, (if decide (0 ≤ r) then (1 : ℝ) else -1) * r = |r| := fun r => by
    by_cases h : 0 ≤ r
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.1 h)]
  have hwl : ∀ k v, e k = Sum.inl v → S₀.width γ c k = |z v (face v)| ∧
      S₀.point γ c k - S₀.point γ c (S₀.par k) = z v := fun k v hv => by
    have hk : e.symm (Sum.inl v) = k := by rw [← hv, Equiv.symm_apply_apply]
    have hzk : S₀.point γ c k - S₀.point γ c (S₀.par k) = z v := by
      simp only [hz, hk]
      rfl
    refine ⟨?_, hzk⟩
    rw [Sector.width, show S₀.order k = Sum.inl v from hv, Sum.elim_inl, hzk]
    exact hsgn _
  have hwr : ∀ k l, e k = Sum.inr l → S₀.width γ c k = |δ l| := fun k l hv => by
    have hk : e.symm (Sum.inr l) = k := by rw [← hv, Equiv.symm_apply_apply]
    have hd : δ l = c.1 l - S₀.angle c (S₀.par k) - (S₀.period l : ℝ) * (2 * Real.pi) := by
      simp only [hδ, hΔ, hk]
      rfl
    rw [Sector.width, show S₀.order k = Sum.inr l from hv, Sum.elim_inr, ← hd]
    exact hsgn (δ l)
  have hpos : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → 0 < S₀.width γ c k := fun k hk => by
    cases hv : e k with
    | inl v =>
      obtain ⟨hw, hzk⟩ := hwl k v hv
      rw [hw, abs_pos]
      intro h0
      refine hne k hk (show S₀.point γ c k - S₀.point γ c (S₀.par k) = 0 from ?_)
      rw [hzk]
      ext i
      simpa [h0] using hface v i
    | inr l =>
      rw [hwr k l hv, abs_pos]
      intro h0
      obtain ⟨l', hl'⟩ := Sum.isRight_iff.1 ((hpar k hk).2.1 (by simp [hv]))
      have hk' : e.symm (Sum.inr l) = k := by rw [← hv, Equiv.symm_apply_apply]
      refine hne k hk ?_
      rw [hx, hv, hl', sub_eq_zero]
      change γ (c.1 l) = γ (c.1 l')
      simp only [hδ, hΔ, hk', hl', Sum.elim_inr, sub_eq_zero] at h0
      rw [show c.1 l = c.1 l' + (((shift l : ℕ) : ℤ) - 1 : ℤ) * (2 * Real.pi) by linarith,
        (hper.int_mul _) _]
  -- the first place of small scale
  have hex : ∃ m : ℕ, 1 ≤ m ∧ (t + s ≤ m ∨ S₀.widthAt γ c m ≤ 4) :=
    ⟨t + s, by omega, Or.inl le_rfl⟩
  have hfind : Nat.find hex ≤ t + s := Nat.find_min' hex ⟨by omega, Or.inl le_rfl⟩
  have hlarge : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (k : ℕ) < Nat.find hex → 4 < S₀.width γ c k :=
    fun k hk hlt => by
      have h := Nat.find_min hex hlt
      rw [not_and, not_or, not_le, Sector.widthAt, dif_pos k.isLt] at h
      exact not_le.1 (h (Nat.one_le_iff_ne_zero.2 hk)).2
  have hleg : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (e k).isRight = true →
      S₀.width γ c k ≤ Real.pi := fun k hk hr => by
    obtain ⟨l, hl⟩ := Sum.isRight_iff.1 hr
    rw [hwr k l hl]
    exact hshift l
  refine ⟨⟨e, par, face, positive, shift, ⟨Nat.find hex, Nat.lt_succ_of_le hfind⟩⟩,
    ⟨(Nat.find_spec hex).1, hroot, fun k hk => (hpar k hk).1,
      fun k hk hr => ⟨(hpar k hk).2.1 hr, not_lt.1 fun hlt => ?_⟩⟩,
    ⟨fun k hk => ?_, hpos, fun k hk v hv i => ?_, hleg, hlarge, fun k hk hcut => ?_,
      fun k hk i j hij hjk => (hpar k hk).2.2 i j hij hjk⟩⟩
  · have h4 := hlarge k hk hlt
    linarith [hleg k hk hr, Real.pi_le_four]
  · obtain ⟨l, hl⟩ := Sum.isRight_iff.1 (hroot k hk)
    change Sum.elim (fun _ => 0) c.1 (e k) ∈ _
    rw [hl]
    exact ⟨(hIco l).1, (hIco l).2.le⟩
  · obtain ⟨hw, hzk⟩ := hwl k v hv
    change |(S₀.point γ c k - S₀.point γ c (S₀.par k)) i| ≤ S₀.width γ c k
    rw [hw, hzk]
    exact hface v i
  · rcases (Nat.find_spec hex).2 with h | h
    · have := k.isLt
      simp only at hcut
      omega
    · simp only at hcut
      rw [Sector.widthAt, ← hcut, dif_pos k.isLt] at h
      exact h

/-- The density is integrable on the image of a bounded set of coordinates of a sector where the
factors stay away from zero. -/
theorem integrableOn_region (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hb : ∀ u δ, |δ| ≤ Real.pi → a ≤ ‖chord γ (u, δ)‖ ∧ a * ‖chord γ (u, δ)‖ ≤ 1)
    (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree)
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    (S : Sector t s) (hS : S.Valid) :
    IntegrableOn (D.knotConfigurationDensity T γ) {c | S.Region γ c} := by
  classical
  have hvert : ∀ h, S.order.symm (Diagram.vertexOf (D.pair h)) ≠
      S.order.symm (Diagram.vertexOf h) := fun h e => hD h (S.order.symm.injective e)
  choose G σ b hσ0 hσle hGc hb0 hG hGb using fun h =>
    S.exists_factor hγ hper ha ha2 hb hS _ _ (hvert h)
  obtain ⟨B, hB⟩ := S.exists_coordinates_bound hγ hper ha ha2 hb hS
  set K : Set (Config t s) := Metric.closedBall 0 B ∩ {p | ∀ h, b h ≤ ‖G h p‖} with hK
  set P : Set (Config t s) := S.positiveSet ∩ K with hP
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right (by
    simp only [ofPred_forall]
    exact isClosed_iInter fun h => isClosed_le continuous_const (hGc h).continuous.norm)
  have hPm : MeasurableSet P := S.isOpen_positiveSet.measurableSet.inter hKc.measurableSet
  have hsub : {c | S.Region γ c} ⊆ S.chart γ '' P := fun c hc =>
    ⟨S.coordinates γ c, ⟨S.coordinates_mem_positiveSet γ hS hc,
      mem_closedBall_zero_iff.2 (hB c hc), fun h => hGb h c hc⟩,
      S.chart_coordinates γ hS c hc.width_pos⟩
  refine IntegrableOn.mono_set ?_ hsub
  have hinj : InjOn (S.chart γ) P := fun p hp q hq e => by
    rw [← S.coordinates_chart γ hS hp.1, e, S.coordinates_chart γ hS hq.1]
  have hdiff : ∀ p ∈ P, HasFDerivWithinAt (S.chart γ) (fderiv ℝ (S.chart γ) p) P p := fun p hp =>
    (S.differentiableAt_chart hγ hS hp.1).hasFDerivAt.hasFDerivWithinAt
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hPm hdiff hinj]
  -- the density times the Jacobian in the coordinates
  set F : Config t s → ℝ := fun p => ((2 : ℝ) ^ T.card)⁻¹ *
    pairForm (pair_involutive D) (mem_iff_pair_notMem hT)
    (fun h => G h p)
    (fun h => (fderiv ℝ (G h) p : Config t s →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) configBasis with hF
  have hFc : ContinuousOn F K := by
    have hterm : ∀ (h : HalfEdge (Fin t) (Fin s)) (u w : Config t s), ContinuousOn
        (fun p => solidAngleForm (G h p) ![fderiv ℝ (G h) p u, fderiv ℝ (G h) p w]) K := by
      intro h u w
      simp only [solidAngleForm_apply]
      have hd : ∀ u, Continuous fun p => fderiv ℝ (G h) p u := fun u =>
        ((hGc h).continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact ((continuousOn_const.mul ((hGc h).continuous.norm.pow 3).continuousOn).inv₀
        fun p hp => (mul_pos (by positivity : (0 : ℝ) < 4 * Real.pi)
          (pow_pos ((hb0 h).trans_le (hp.2 h)) 3)).ne').mul
        (continuous_spaceVolume (hGc h).continuous (hd u) (hd w)).continuousOn
    simp only [hF, pairForm_apply]
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun π _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun h _ => hterm h _ _))
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hFc
  have hkey : ∀ p ∈ P, (fderiv ℝ (S.chart γ) p).det *
      D.knotConfigurationDensity T γ (S.chart γ p) = F p := by
    intro p hp
    rw [density_eq_pairForm D hT, hF, mul_left_comm]
    change _ * (LinearMap.det (fderiv ℝ (S.chart γ) p : Config t s →ₗ[ℝ] Config t s) * _) = _
    rw [← pairForm_comp]
    congr 1
    rw [pairForm_apply, pairForm_apply]
    refine Finset.sum_congr rfl fun π _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun h _ => ?_
    have hscale := S.differentiableAt_scale hS hp.1 (Nat.one_le_iff_ne_zero.2 (hσ0 h)) (σ h).isLt
    have hchain : HasFDerivAt (fun q => Diagram.knotPosition γ (S.chart γ q)
          (Diagram.vertexOf (D.pair h)) -
        Diagram.knotPosition γ (S.chart γ q) (Diagram.vertexOf h))
        ((velocity γ (S.chart γ p) (Diagram.vertexOf (D.pair h)) -
          velocity γ (S.chart γ p) (Diagram.vertexOf h)).comp (fderiv ℝ (S.chart γ) p)) p :=
      ((hasFDerivAt_knotPosition hγ _ _).sub (hasFDerivAt_knotPosition hγ _ _)).comp p
        (S.differentiableAt_chart hγ hS hp.1).hasFDerivAt
    have hval : ∀ q ∈ S.positiveSet,
        Diagram.knotPosition γ (S.chart γ q) (Diagram.vertexOf (D.pair h)) -
          Diagram.knotPosition γ (S.chart γ q) (Diagram.vertexOf h) =
        S.scale q (σ h) • G h q := fun q hq => by
      rw [← hG h q hq, ← S.knotPosition_chart, ← S.knotPosition_chart, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    have hprod := hscale.hasFDerivAt.smul ((hGc h).differentiable one_ne_zero p).hasFDerivAt
    have huniq := hchain.unique (hprod.congr_of_eventuallyEq
      (Filter.eventually_of_mem (S.isOpen_positiveSet.mem_nhds hp.1) hval))
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [hval p hp.1]
    have happ : ∀ u, (velocity γ (S.chart γ p) (Diagram.vertexOf (D.pair h)) -
          velocity γ (S.chart γ p) (Diagram.vertexOf h)) (fderiv ℝ (S.chart γ) p u) =
        S.scale p (σ h) • fderiv ℝ (G h) p u +
          fderiv ℝ (fun q => S.scale q (σ h)) p u • G h p := fun u => by
      simpa using DFunLike.congr_fun huniq u
    rw [happ, happ]
    exact solidAngleForm_rescale
      (S.scale_pos hp.1 hS (Nat.one_le_iff_ne_zero.2 (hσ0 h)) (σ h).isLt) _ _ _ _ _
  have hPfin : volume P < ⊤ := (measure_mono inter_subset_right).trans_lt hKc.measure_lt_top
  refine IntegrableOn.of_bound hPfin ?_ C ?_
  · have hchart : AEMeasurable (S.chart γ) (volume.restrict P) :=
      (ContinuousOn.aemeasurable (fun p hp =>
        (S.differentiableAt_chart hγ hS hp.1).continuousAt.continuousWithinAt) hPm)
    have hdet : Measurable fun p => |(fderiv ℝ (S.chart γ) p).det| :=
      continuous_abs.measurable.comp
        (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ (S.chart γ)))
    exact (hdet.aemeasurable.smul
      ((measurable_density hγ D T).comp_aemeasurable hchart)).aestronglyMeasurable
  · refine (ae_restrict_iff' hPm).2 (ae_of_all _ fun p hp => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs, ← norm_mul, hkey p hp]
    exact hC p hp.2

/-- **Absolute integrability of the configuration density**, on the configurations with the
legs in any order. -/
theorem integrableOn_density_tuples (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (hγ' : ∀ u, deriv γ u ≠ 0)
    (hinj : ∀ u v, γ u = γ v → ∃ k : ℤ, u - v = k * (2 * Real.pi))
    (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree)
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) :
    IntegrableOn (D.knotConfigurationDensity T γ)
      {c | (∀ l, c.1 l ∈ Ico (0 : ℝ) (2 * Real.pi)) ∧
        Function.Injective (Diagram.knotPosition γ c)} := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hfin : volume ({c | (∀ l, c.1 l ∈ Ico (0 : ℝ) (2 * Real.pi)) ∧
          Function.Injective (Diagram.knotPosition γ c)} : Set (Config 0 0)) < ⊤ :=
        (measure_mono (subset_univ _)).trans_lt (isCompact_univ.measure_lt_top)
      refine Integrable.congr (integrableOn_const (C := D.knotConfigurationDensity T γ default)
        hfin.ne) (ae_of_all _ fun c => ?_)
      rw [Subsingleton.elim c default]
    · exact Integrable.congr (integrableOn_zero (s := {c : Config t 0 |
          (∀ l, c.1 l ∈ Ico (0 : ℝ) (2 * Real.pi)) ∧
            Function.Injective (Diagram.knotPosition γ c)}))
        (ae_of_all _ fun c => (density_eq_zero_of_no_legs D hT ht c).symm)
  · obtain ⟨a₀, ha₀, hb⟩ := exists_chord_bounds hγ hper hγ' hinj
    have hcover : {c | (∀ l, c.1 l ∈ Ico (0 : ℝ) (2 * Real.pi)) ∧
          Function.Injective (Diagram.knotPosition γ c)} ⊆
        ⋃ S ∈ {S : Sector t s | S.Valid}, {c | S.Region γ c} := fun c hc => by
      obtain ⟨S, hS, hR⟩ := exists_sector hper hs hc.1 hc.2
      exact mem_biUnion hS hR
    refine IntegrableOn.mono_set ?_ hcover
    rw [integrableOn_finite_biUnion (toFinite _)]
    refine fun S hS => integrableOn_region hγ hper (lt_min ha₀ one_half_pos) (min_le_right _ _)
      (fun u δ hδ => ⟨(min_le_left _ _).trans (hb u δ hδ).1,
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (hb u δ hδ).2⟩)
      D hD hT S hS

/-- **Absolute integrability of the configuration density.** -/
theorem integrableOn_density (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (hγ' : ∀ u, deriv γ u ≠ 0)
    (hinj : ∀ u v, γ u = γ v → ∃ k : ℤ, u - v = k * (2 * Real.pi))
    (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree)
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) :
    IntegrableOn (D.knotConfigurationDensity T γ) (D.knotConfigurationDomain γ) :=
  (integrableOn_density_tuples hγ hper hγ' hinj D hD hT).mono_set fun _ hc => ⟨hc.1, hc.2.2⟩

end Jacobi.Convergence
