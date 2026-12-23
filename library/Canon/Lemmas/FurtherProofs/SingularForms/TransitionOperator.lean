/-
The linearised operators of paths of singular connections over the cylinder of an orbifold.
-/
import Canon.InstantonFloer.Orientation.TrajectorySign
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexPath
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.ThinSet
import Canon.Lemmas.FurtherProofs.SingularForms.ComplexStructure
import Canon.Lemmas.FurtherProofs.SingularForms.SphereHessian
import Canon.Lemmas.FurtherProofs.SingularForms.SquareSpace
import Canon.Lemmas.FurtherProofs.SingularForms.TestSections

/-!
# Linearised operators of paths of singular connections

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  The linearised
operator of a path of connections over the complement of the link and the arc, deformed to its
complex linear part, acts on smooth sections with compact support.  Between spaces of sections with
a weight it is the restriction of an elliptic operator over the cylinder over the orbifold, which is
its closure.

## Main definitions and results

* `FurtherProofs.Orbifold.IsSphere.is_toClass`, `FurtherProofs.Orbifold.IsSphere.dense_jets`:
  paths of pairs as sections over the cylinder, and the dense ones with compact support.
* `FurtherProofs.Orbifold.IsLineOnTests`: operators which are `d/dt + D₀ + b t` over the orbifold.
* `FurtherProofs.Orbifold.IsLineOnTests.isClosure`: they are closures.
* `FurtherProofs.Orbifold.IsSphere.isClosure_transitionOperator`: **linearised operators**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open SingularInstanton Set MeasureTheory Filter Manifold
open SingularInstanton.SobolevData (SquareSpace IsClosure)
open Quaternion (linearIsometryEquivTuple)
open FurtherProofs.InstantonKnot (ImaginaryForm fieldForm imaginary imaginaryPair
  imaginaryProduct pairProduct pairsIn readForm readPair valuesIn)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

set_option maxSynthPendingDepth 3

namespace IsSphere

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]}
  {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ} {v : N.UnitForm} {ε : ℝ}
  {A : (cylinderData V G).SquareSpace (fun u t => pairNorm G (u t)) ε
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}

/-- The section over the cylinder given by a path of pairs. -/
theorem is_toClass (h : IsSphere V G A₀ R N.bundle r)
    (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ p ∂N.frame.cylinder.volume,
      (imaginaryPair (y p)).1 = Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2)
    {ψ : PairPath} (hψ : ∀ t, ∀ x ∉ V, (ψ t).1 x = 0 ∧ ∀ a, (ψ t).2 a x = 0)
    {y : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}
    (hy : ∀ᵐ p ∂N.frame.cylinder.volume,
      (imaginaryPair (y p)).1 = Real.exp (ε * p.1) • readPair R r (ψ p.1) p.2) :
    A.Is (toClass ψ) y := by
  let u : SectionClass := A.equiv.symm y
  have hu : A.Is u y := A.is_symm y
  have h1 : ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ V → valueAt ψ p = u p := by
    refine h.ae_of_ae ?_
    filter_upwards [(hA u hu.mem y).1 hu, hy, h.ae_mem] with p e1 e2 hp
    obtain ⟨e3, e4⟩ := (h.readPair_inj hp).1
      (smul_right_injective _ (Real.exp_pos (ε * p.1)).ne' (e2.symm.trans e1))
    have e5 : toQuaternion (linearIsometryEquivTuple (r p.2)) = r p.2 :=
      linearIsometryEquivTuple.symm_apply_apply _
    refine Prod.ext ?_ (funext fun a => ?_)
    · exact (congrArg (ψ p.1).1 e5).trans e3
    · exact (congrArg ((ψ p.1).2 a) e5).trans (e4 a)
  have h2 : valueAt ψ =ᵐ[cylinderMeasure] u := by
    filter_upwards [(A.mem_space_iff.1 hu.mem).1, h1] with p e1 e2
    by_cases hp : toQuaternion p.2 ∈ V
    · exact e2 hp
    · rw [e1.2.2 hp]
      exact Prod.ext (hψ _ _ hp).1 (funext (hψ _ _ hp).2)
  have h3 := u.aestronglyMeasurable.congr h2.symm
  have h4 : toClass ψ = u := by
    rw [toClass, dif_pos h3]
    exact AEEqFun.ext ((AEEqFun.coeFn_mk _ h3).trans h2)
  exact h4 ▸ hu

/-- The complex structure of the field on the fibres. -/
private theorem coe_pairProduct (h : IsSphere V G A₀ R N.bundle r) {x : N.Slice} (hx : r x ∈ V)
    (hv : v.toFun x = -readField G R r w x) {q : pairsIn imaginary (valuesIn 3 imaginary)}
    {ψ : Pair} (hq : q.1 = readPair R r ψ x) :
    (-pairProduct (v.toFun x) q).1 = readPair R r (complexStructure G w ψ) x := by
  have h1 := h.imaginaryPair_imaginaryProduct (w := w) hx (a := imaginaryPair.symm q)
    ((congrArg Subtype.val (imaginaryPair.apply_symm_apply q)).trans hq)
  have h2 (z : PiLp 2 fun _ : Fin 3 => ℝ) : fieldForm (-z) = -fieldForm z :=
    PiLp.ext (Fin.cases neg_zero.symm fun _ => rfl)
  have h3 : -pairProduct (v.toFun x) q = imaginaryPair
      (imaginaryProduct (fieldForm (readField G R r w x)) (imaginaryPair.symm q)) := by
    change -imaginaryPair (imaginaryProduct (fieldForm (v.toFun x)) (imaginaryPair.symm q)) = _
    rw [hv, h2, map_neg, LinearMap.neg_apply, map_neg, neg_neg]
  rw [h3, h1]

section Slices

variable {φ : PairPath} {u : ℝ × N.Slice → pairsIn imaginary (valuesIn 3 imaginary)}

/-- The derivative in time of a section with compact support. -/
private theorem coe_deriv_zero (h : IsSphere V G A₀ R N.bundle r)
    (hφ : φ ∈ (cylinderData V G).testSections) (hu : N.bundle.imaginaryPairs.cylinder.IsSmooth u)
    (e : ∀ p, (u p).1 = readPair R r (φ p.1) p.2) {p : ℝ × N.Slice} (hp : r p.2 ∈ V) :
    (N.bundle.imaginaryPairs.cylinder.deriv 0 u p).1 = readPair R r (timeDeriv φ p.1) p.2 := by
  have h1 : HasDerivAt (fun s => (u (s, p.2)).1) (N.bundle.imaginaryPairs.cylinder.deriv 0 u p).1
      p.1 := (pairsIn imaginary (valuesIn 3 imaginary)).subtypeL.hasFDerivAt.comp_hasDerivAt p.1
    (MetricBundle.hasDerivAt_cylinder (hu.isDiffAt p))
  obtain ⟨h2, h3⟩ := h.contDiffOn_of_mem_testSections hφ
  have h4 := InstantonKnot.IsReading.iteratedDeriv_readPair h2 h3 h.isReading
    (y := lift p.2) (by rwa [Function.comp_apply, proj_lift]) 1 p.1
  simp only [iteratedDeriv_one, Function.iterate_one] at h4
  have h5 (ψ : Pair) : readPair R (r ∘ proj) ψ (lift (I := 𝓡 3) p.2) = readPair R r ψ p.2 :=
    congrArg (readPair R r ψ) (proj_lift p.2)
  simp only [h5, ← e (_, p.2)] at h4
  exact h1.deriv.symm.trans h4

variable [CompactSpace (Cover (𝓡 3) N.Slice)]

/-- The perturbed Hessian of a section with compact support. -/
private theorem coe_hessian_path (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f N.term) {B : Form} (hB : B ∈ configurationSpace V G A₀)
    (hc : N.bundle.IsConnection (toForm V R r N.bundle (B - A₀)))
    (hφ : φ ∈ (cylinderData V G).testSections) (hu : N.bundle.imaginaryPairs.cylinder.IsSmooth u)
    (e : ∀ p, (u p).1 = readPair R r (φ p.1) p.2) (t : ℝ) {x : N.Slice} (hx : r x ∈ V) :
    (N.term.hessian hc (hu.path t) x).1 = readPair R r (perturbedHessian V G f B (φ t)) x := by
  have h1 : (N.bundle.prod N.bundle.forms).IsSmooth fun x => (u (t, x)).1 :=
    (MetricBundle.isSmooth_restrict _).1 (hu.path t).isSmooth
  obtain ⟨h2, h3⟩ := h.contDiffOn_of_mem_testSections hφ
  have h4 : SmoothOn (φ t).1 V := h2.comp (contDiff_prodMk_right t).contDiffOn fun x hx => hx
  have h5 (a) : SmoothOn ((φ t).2 a) V :=
    (h3 a).comp (contDiff_prodMk_right t).contDiffOn fun x hx => hx
  have h6 := h.isOrbifoldSmooth_of_isSmooth h1 h4 h5 (fun q _ => hφ.2.2.1 t q) fun x _ => e (t, x)
  have h7 : toSection V R r N.bundle (φ t) = fun x => (u (t, x)).1 :=
    h.toSection_eq h1 fun x _ => e (t, x)
  exact h.coe_hessian hf hB hc h6 h7.symm hx

omit [CompactSpace (Cover (𝓡 3) N.Slice)] in
/-- The deformed operator at a point of the complement. -/
private theorem readPair_transitionOperator {x : N.Slice} (hx : r x ∈ V) (B : ℝ → Form)
    (s : ℝ → ℝ) (φ : PairPath) (t : ℝ) :
    readPair R r (transitionOperator V G f w B s φ t) x = readPair R r (timeDeriv φ t) x +
      readPair R r (perturbedHessian V G f (B t) (φ t)) x - (s t / 2) •
        (readPair R r (perturbedHessian V G f (B t) (φ t)) x + readPair R r (complexStructure G w
          (perturbedHessian V G f (B t) (complexStructure G w (φ t)))) x) := by
  have h1 (c : ℝ) (q : Pair) : readPair R r (c • q) x = c • readPair R r q x :=
    WithLp.ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => by
      simp [readPair, readForm, Finset.smul_sum, smul_comm c]))
  have h2 (q : Pair) : readPair R r (SingularInstanton.restrict V q) x = readPair R r q x := by
    simp only [readPair, readForm, SingularInstanton.restrict, indicator_of_mem hx]
  rw [transitionOperator, h2, sub_eq_add_neg, ← neg_one_smul ℝ, readPair_add, readPair_add,
    h1, h1, h1]
  module

/-- The deformed operator on sections with compact support. -/
private theorem coe_transitionOperator (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f N.term) (hw : ∀ a, SmoothOn (w a) V)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x) {B : ℝ → Form}
    (hB : ∀ t, B t ∈ configurationSpace V G A₀)
    (hc : N.bundle.IsConnectionPath fun t => toForm V R r N.bundle (B t - A₀)) (s : ℝ → ℝ)
    (hφ : φ ∈ (cylinderData V G).testSections) (hu : N.bundle.imaginaryPairs.cylinder.IsSmooth u)
    (e : ∀ p, (u p).1 = readPair R r (φ p.1) p.2)
    {u' : ℝ × N.Slice → pairsIn imaginary (valuesIn 3 imaginary)}
    (hu' : N.bundle.imaginaryPairs.cylinder.IsSmooth u')
    (e' : ∀ p, (u' p).1 = readPair R r (complexStructure G w (φ p.1)) p.2) {p : ℝ × N.Slice}
    (hp : r p.2 ∈ V) :
    (N.bundle.imaginaryPairs.cylinder.deriv 0 u p +
      N.term.hessian (hc.isConnection p.1) (hu.path p.1) p.2 - (s p.1 / 2) •
        (N.term.hessian (hc.isConnection p.1) (hu.path p.1) p.2 + -pairProduct (v.toFun p.2)
          (N.term.hessian (hc.isConnection p.1) (hu'.path p.1) p.2))).1 =
      readPair R r (transitionOperator V G f w B s φ p.1) p.2 := by
  have h1 := h.coe_deriv_zero hφ hu e hp
  have h2 := h.coe_hessian_path hf (hB p.1) (hc.isConnection p.1) hφ hu e p.1 hp
  have h3 := h.coe_hessian_path hf (hB p.1) (hc.isConnection p.1)
    (h.complexStructure_mem_testSections hw hφ) hu' e' p.1 hp
  have h4 := h.coe_pairProduct hp (hv _ hp) h3
  rw [readPair_transitionOperator hp, ← h1, ← h2, ← h4]
  rfl

end Slices

section Tests

variable {φ : PairPath} {u u' : ℝ × N.Slice → pairsIn imaginary (valuesIn 3 imaginary)}
  {J : N.bundle.cylinder.imaginaryForms.jets}

/-- Sections with compact support in the Banach spaces. -/
private theorem is_jetValue (h : IsSphere V G A₀ R N.bundle r)
    (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ p ∂N.frame.cylinder.volume,
      (imaginaryPair (y p)).1 = Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2)
    (hφ : φ ∈ (cylinderData V G).testSections) (e : ∀ p, (u p).1 = readPair R r (φ p.1) p.2)
    (hJ : N.bundle.imaginaryPairs.cylinder.IsJet (N.bundle.toPairJets J).1
      fun p => Real.exp (ε * p.1) • u p) :
    A.Is (toClass φ) (N.bundle.cylinder.imaginaryForms.jetValue J) := by
  have h0 (t : ℝ) (x) (hx : x ∉ V) : (φ t).1 x = 0 ∧ ∀ a, (φ t).2 a x = 0 := by
    obtain ⟨-, -, -, K, -, hKV, hK⟩ := hφ
    exact hK t x fun h1 => hx (hKV _ h1)
  refine h.is_toClass hA h0 ?_
  have h1 : toPairs N.frame (N.bundle.cylinder.imaginaryForms.jetValue J)
      =ᵐ[N.frame.cylinder.volume] fun p => Real.exp (ε * p.1) • u p :=
    (Lp.ext_iff.1 (QuaternionBundle.jetValue_toPairJets J)).symm.trans hJ.fst_ae_eq
  filter_upwards [h1, coeFn_toPairs (N.bundle.cylinder.imaginaryForms.jetValue J)] with p e1 e2
  rw [← e2, e1, ← e]
  rfl

variable [CompactSpace (Cover (𝓡 3) N.Slice)]

/-- The operator on sections with compact support over the orbifold. -/
private theorem ae_line_eq (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f N.term) (hw : ∀ a, SmoothOn (w a) V)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    {B : ℝ → Form} (hB : ∀ t, B t ∈ configurationSpace V G A₀)
    (hc : N.bundle.IsConnectionPath fun t => toForm V R r N.bundle (B t - A₀))
    {s : ℝ → ℝ} (hs : Continuous s) {b : ℝ →ᵇ N.ZeroTerm} (hb : ∀ t, b t =
      (1 - s t) • N.term.limitTerm (hc.isConnection t) +
        s t • v.complexPart (N.term.limitTerm (hc.isConnection t)) - ε • .id ℝ _)
    (hφ : φ ∈ (cylinderData V G).testSections) (hu : N.bundle.imaginaryPairs.cylinder.IsSmooth u)
    (hcu : HasCompactSupport u) (e : ∀ p, (u p).1 = readPair R r (φ p.1) p.2)
    (hu' : N.bundle.imaginaryPairs.cylinder.IsSmooth u') (hcu' : HasCompactSupport u')
    (e' : ∀ p, (u' p).1 = readPair R r (complexStructure G w (φ p.1)) p.2)
    (hJ : N.bundle.imaginaryPairs.cylinder.IsJet (N.bundle.toPairJets J).1
      fun p => Real.exp (ε * p.1) • u p) :
    ∀ᵐ p ∂N.frame.cylinder.volume, (imaginaryPair (N.line b J p)).1 =
      Real.exp (ε * p.1) • readPair R r (transitionOperator V G f w B s φ p.1) p.2 := by
  have h1 : ∀ᵐ p ∂N.frame.cylinder.volume, u' p = -pairProduct (v.toFun p.2) (u p) := by
    filter_upwards [h.ae_mem] with p hp
    exact Subtype.ext ((e' p).trans (h.coe_pairProduct hp (hv _ hp) (e p)).symm)
  filter_upwards [v.coeFn_toPairs_line hc hs hb hu hcu hu' hcu' h1 hJ, coeFn_toPairs (N.line b J),
    h.ae_mem] with p e1 e2 hp
  rw [← e2, e1, ← h.coe_transitionOperator hf hw hv hB hc s hφ hu e hu' e' hp]
  rfl

end Tests

/-- Operators which differ from an invertible one by a term of order zero are elliptic. -/
private theorem exists_norm_le_of_isInvertible {E Y Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {i : E →L[ℝ] Y} {K L : E →L[ℝ] Z} {T : Y →L[ℝ] Z} (hK : K.IsInvertible)
    (h : K = L + T ∘L i) : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * (‖i x‖ + ‖L x‖) := by
  obtain ⟨M, rfl⟩ := hK
  refine ⟨‖(M.symm : Z →L[ℝ] E)‖ * (1 + ‖T‖), fun x => ?_⟩
  have h1 := (M.symm : Z →L[ℝ] E).le_opNorm (M x)
  have h2 : M x = L x + T (i x) := DFunLike.congr_fun h x
  rw [ContinuousLinearEquiv.coe_coe, M.symm_apply_apply, h2] at h1
  rw [mul_assoc]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  nlinarith [norm_add_le (L x) (T (i x)), T.le_opNorm (i x), norm_nonneg (i x), norm_nonneg (L x),
    norm_nonneg T, mul_nonneg (norm_nonneg T) (norm_nonneg (L x))]

/-- The operators over the cylinder are elliptic. -/
private theorem exists_norm_le_line (b : ℝ →ᵇ N.ZeroTerm) : ∃ C : ℝ, ∀ J,
    ‖J‖ ≤ C * (‖N.bundle.cylinder.imaginaryForms.jetValue J‖ + ‖N.line b J‖) := by
  have h0 : ∀ x y, ⟪(0 : N.ZeroTerm) x, y⟫ = ⟪x, (0 : N.ZeroTerm) y⟫ := fun x y =>
    (inner_zero_left y).trans (inner_zero_right x).symm
  obtain ⟨δ, hδ⟩ := (SliceDatum.eventually_isInvertible_line h0).exists
  refine exists_norm_le_of_isInvertible hδ
    ((congrArg N.line ?_).trans (SliceDatum.line_add b (.const ℝ (0 + δ • .id ℝ _) - b)))
  exact (add_sub_cancel b _).symm

/-- The sections with compact support are dense. -/
theorem dense_jets (h : IsSphere V G A₀ R N.bundle r)
    (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ p ∂N.frame.cylinder.volume,
      (imaginaryPair (y p)).1 = Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2) :
    Dense {J | ∃ φ ∈ (cylinderData V G).testSections,
      A.Is (toClass φ) (N.bundle.cylinder.imaginaryForms.jetValue J)} := by
  refine (MetricBundle.dense_isJet_of_isThin _ (S := {x | r x ∉ V}) h.isThin).mono ?_
  rintro J ⟨z, hJ, hc, hz⟩
  have h1 := QuaternionBundle.isJet_toPairJets hJ
  have h2 (p : ℝ × N.Slice) (hp : z p = 0) : Real.exp (-ε * p.1) • imaginaryPair (z p) = 0 := by
    rw [hp, map_zero, smul_zero]
  have h3 : (fun p : ℝ × N.Slice => Real.exp (ε * p.1) • Real.exp (-ε * p.1) •
      imaginaryPair (z p)) = fun p => imaginaryPair (z p) := funext fun p => by
    rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
  exact (h.exists_mem_testSections (isSmooth_exp_smul (-ε) h1.isSmooth)
    (.intro hc.isCompact fun p hp => h2 p (image_eq_zero_of_notMem_tsupport hp)) fun p hp =>
      not_not.1 (hz (closure_mono (fun q hq => mt (h2 q) hq) hp)).2).elim fun φ hφ =>
        ⟨φ, hφ.1, h.is_jetValue hA hφ.1 (fun p => (hφ.2 p).symm) ((congrArg
          (N.bundle.imaginaryPairs.cylinder.IsJet (N.bundle.toPairJets J).1) h3).mpr h1)⟩

end IsSphere

variable {N : SliceDatum (𝓡 3)}

/-- On smooth sections with compact support in `V`, and with the weight `ε`, the operator `D` is the
operator `d/dt + D₀ + b t` over the orbifold. -/
structure IsLineOnTests (V : Set ℍ[ℝ]) (G R : Gram) (r : N.Slice → ℍ[ℝ]) (ε : ℝ)
    (D : PairPath → PairPath) (b : ℝ →ᵇ N.ZeroTerm) : Prop where
  eq_zero {φ : PairPath} : φ ∈ (cylinderData V G).testSections →
    ∀ t, ∀ x ∉ V, (D φ t).1 x = 0 ∧ ∀ a, (D φ t).2 a x = 0
  ae_eq {φ : PairPath} : φ ∈ (cylinderData V G).testSections →
    ∀ {u : ℝ × N.Slice → pairsIn imaginary (valuesIn 3 imaginary)},
      (∀ p, (u p).1 = readPair R r (φ p.1) p.2) →
        ∀ {J : N.bundle.cylinder.imaginaryForms.jets},
          (N.bundle.imaginaryPairs.cylinder.IsJet (N.bundle.toPairJets J).1
            fun p => Real.exp (ε * p.1) • u p) →
              ∀ᵐ p ∂N.frame.cylinder.volume, (imaginaryPair (N.line b J p)).1 =
                Real.exp (ε * p.1) • readPair R r (D φ p.1) p.2

variable {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]} {ε : ℝ}
  {A : (cylinderData V G).SquareSpace (fun u t => pairNorm G (u t)) ε
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}

/-- **Operators over the orbifold** are closures of their restrictions to smooth sections away from
the link and the arc. -/
theorem IsLineOnTests.isClosure {D : PairPath → PairPath} {b : ℝ →ᵇ N.ZeroTerm}
    (hD : IsLineOnTests V G R r ε D b) (h : IsSphere V G A₀ R N.bundle r)
    (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ p ∂N.frame.cylinder.volume,
      (imaginaryPair (y p)).1 = Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2) :
    IsClosure A A N.bundle.cylinder.imaginaryForms.jetValue D (N.line b) where
  injective := N.bundle.cylinder.imaginaryForms.injective_jetValue
  exists_norm_le := IsSphere.exists_norm_le_line b
  exists_test hφ :=
    (h.exists_isSmooth_readPair hφ).elim fun _ hu =>
      (SliceDatum.exists_isJet_exp_smul ε hu.1 hu.2.1).elim fun J hJ =>
        ⟨J, h.is_jetValue hA hφ hu.2.2 hJ, h.is_toClass hA (hD.eq_zero hφ) (hD.ae_eq hφ hu.2.2 hJ)⟩
  dense := h.dense_jets hA

namespace IsSphere

variable {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ} {v : N.UnitForm}
  [CompactSpace (Cover (𝓡 3) N.Slice)]

/-- The linearised operators of paths of connections over the orbifold. -/
theorem isLineOnTests_transitionOperator (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f N.term) (hw : ∀ a, SmoothOn (w a) V)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    {B : ℝ → Form} (hB : ∀ t, B t ∈ configurationSpace V G A₀)
    (hc : N.bundle.IsConnectionPath fun t => toForm V R r N.bundle (B t - A₀))
    {s : ℝ → ℝ} (hs : Continuous s) {b : ℝ →ᵇ N.ZeroTerm} (hb : ∀ t, b t =
      (1 - s t) • N.term.limitTerm (hc.isConnection t) +
        s t • v.complexPart (N.term.limitTerm (hc.isConnection t)) - ε • .id ℝ _) :
    IsLineOnTests V G R r ε (transitionOperator V G f w B s) b where
  eq_zero _ _ _ hx := ⟨indicator_of_notMem hx _, fun _ => indicator_of_notMem hx _⟩
  ae_eq hφ u e J hJ := by
    obtain ⟨u₀, h1, h2, h3⟩ := h.exists_isSmooth_readPair hφ
    obtain rfl : u₀ = u := funext fun p => Subtype.ext ((h3 p).trans (e p).symm)
    obtain ⟨u', h4, h5, h6⟩ :=
      h.exists_isSmooth_readPair (h.complexStructure_mem_testSections hw hφ)
    exact h.ae_line_eq hf hw hv hB hc hs hb hφ h1 h2 h3 h4 h5 h6 hJ

/-- **The official operators over the cylinder** are closures of their restrictions to smooth
sections away from the link and the arc. -/
theorem isClosure_transitionOperator (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f N.term) (hw : ∀ a, SmoothOn (w a) V)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ p ∂N.frame.cylinder.volume,
      (imaginaryPair (y p)).1 = Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2)
    {B : ℝ → Form} (hB : ∀ t, B t ∈ configurationSpace V G A₀)
    (hc : N.bundle.IsConnectionPath fun t => toForm V R r N.bundle (B t - A₀))
    {s : ℝ → ℝ} (hs : Continuous s) {b : ℝ →ᵇ N.ZeroTerm} (hb : ∀ t, b t =
      (1 - s t) • N.term.limitTerm (hc.isConnection t) +
        s t • v.complexPart (N.term.limitTerm (hc.isConnection t)) - ε • .id ℝ _) :
    IsClosure A A N.bundle.cylinder.imaginaryForms.jetValue (transitionOperator V G f w B s)
      (N.line b) :=
  (h.isLineOnTests_transitionOperator hf hw hv hB hc hs hb).isClosure h hA

end IsSphere

end FurtherProofs.Orbifold
