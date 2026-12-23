/-
The Seiberg-Witten equations for a family of Riemannian metrics, on pairs of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProdParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilySection
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.ParallelMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.QuadraticFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.OperatorFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.OtherMetric
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SmoothEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.NearMetrics

/-!
# The monopole equations for a family of metrics

Let a smooth family of Riemannian metrics be constant off a compact set.  The Seiberg-Witten
equations and the gauge fixing for its members, at a smooth pair plus one of class `L²_2`, differ
from those for a fixed metric by smooth maps of the parameter and the second pair to the values of
class `L²_1`.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.isSmoothFamily_theory_equation`,
  `FurtherProofs.MonopoleKnot.SpincBundle.isSmoothFamily_fixing`: the equations and the gauge
  fixing at a smooth pair are smooth families.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_metricPart`: the equations and the gauge fixing
  on pairs of class `L²_2`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace NNReal
open Set Manifold MeasureTheory WithLp
open FurtherProofs.PropertyP (IsSobolevPiece)

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace InstantonKnot.MetricBundle

variable {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : MetricBundle T V}

section

variable {G : T.Stretch} {B : MetricBundle (T.stretch G) V}
  (h : ∀ (k : T.Index) x, B.turn k x = F.turn k x)
include h

/-- Bundles for two metrics with the same changes of gauge have the same smooth sections. -/
private theorem IsSmooth.of_turn_eq {f : M → V} (hf : F.IsSmooth f) : B.IsSmooth f :=
  fun (k : T.Index) => by
    have h1 : B.read k f = F.read k f := funext fun y => DFunLike.congr_fun (h k y) (f y)
    exact h1 ▸ hf k

/-- The changes of gauge of one-forms. -/
private theorem forms_turn_eq [CompleteSpace E] [FiniteDimensional ℝ V] (k : T.Index) (x : M) :
    B.forms.turn k x = F.forms.turn k x :=
  LinearIsometryEquiv.ext fun a => PiLp.ext fun i => by
    refine (B.forms_turn_apply k x a i).trans (Eq.trans ?_ (F.forms_turn_apply k x a i).symm)
    rw [h]
    rfl

end

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → T.Stretch} {K : Set M}
  {B : ∀ s, MetricBundle (T.stretch (G s)) V} {Y : P → M → V ≃L[ℝ] V}

/-- The isomorphisms with the bundles of a family carry a smooth section to a smooth family. -/
theorem IsFamilyEquiv.isSmoothFamily [FiniteDimensional ℝ V] (hY : IsFamilyEquiv K F B Y)
    (h : ∀ s (k : T.Index) x, (B s).turn k x = F.turn k x) {w : M → V} (hw : F.IsSmooth w) :
    F.IsSmoothFamily univ fun s x => Y s x (w x) := fun k z hz => by
  have hO := ((isOpen_univ (X := P)).prod (T.isOpen_source k)).mem_nhds hz
  let A (z : P × M) : V →L[ℝ] V := (F.turn k z.2).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (Y z.1 z.2 : V →L[ℝ] V) ∘L (F.turn k z.2).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] V) ∞ A z :=
    contMDiffAt_clm_of_apply (I := 𝓘(ℝ, P).prod I) fun p => by
      have h2 := (hY.contMDiffOn k p).contMDiffAt hO
      simp only [h] at h2
      exact h2
  refine ((h1.clm_apply ((hw.contMDiffAt hz.2).comp z contMDiffAt_snd)).congr_of_eventuallyEq
    (.of_forall fun y => ?_)).contMDiffWithinAt
  simp [A, read]

end InstantonKnot.MetricBundle

namespace MonopoleKnot.SpincBundle

open InstantonKnot MetricBundle

variable {T : MetricFrame I M 4}

section FunctionPart

/-- The function of a triple of a function, a self-dual form and a spinor. -/
private def headPart : PairSpace →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 ∘L fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]

/-- The projection to the functions. -/
private def functionPart : PairSpace →L[ℝ] PairSpace :=
  ContinuousLinearMap.adjoint headPart ∘L headPart

/-- The projection is parallel. -/
private theorem isParallel_functionPart [CompleteSpace E] (S : SpincBundle T) :
    IsParallel S.targets S.targets functionPart :=
  have h : IsParallel S.targets (trivial T ℝ) headPart :=
    (trivial T ℝ).isParallel_values_proj.comp isParallel_fstL
  h.adjoint.comp h

/-- The values of the projection. -/
private theorem functionPart_apply (p : PairSpace) :
    functionPart p = toLp 2 (toLp 2 (Fin.cons (p.fst 0) 0), 0) :=
  ext_inner_right ℝ fun q => by
    have h : ⟪functionPart p, q⟫ = ⟪headPart p, headPart q⟫ :=
      ContinuousLinearMap.adjoint_inner_left headPart q (headPart p)
    have h1 (p : PairSpace) : headPart p = p.fst 0 := rfl
    rw [h, h1, h1, prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_succ (n := 3)]
    simp

/-- The gauge fixing is the part of functions. -/
private theorem functionPart_add [CompleteSpace E] (S : SpincBundle T) (u v w : M → PairSpace)
    (x : M) : functionPart (S.equation v x + fixing T u w x) = fixing T u w x := by
  rw [functionPart_apply, add_fst, PiLp.add_apply, equation, fixing]
  simp

end FunctionPart

variable [FiniteDimensional ℝ E] {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {G : Λ → T.Stretch} {u w : M → PairSpace}

section SmoothFamily

variable (hG : MetricFrame.IsSmoothFamily G)
include hG

/-- The pairs in the frames of the metrics of a smooth family. -/
theorem isSmoothFamily_stretchPair (hw : S.pairs.IsSmooth w) :
    S.pairs.IsSmoothFamily univ fun l => stretchPair (G l) w := by
  have h := (S.isFamilyEquiv_pairs hG (K := univ) fun _ x hx => (hx (mem_univ x)).elim)
    |>.isSmoothFamily (fun _ _ _ => rfl) hw
  simpa only [stretchEquiv_apply] using h

/-- A smooth pair in the frame of another metric is smooth. -/
private theorem isDiffAt_stretchPair (l : Λ) (x : M) (hw : S.pairs.IsSmooth w) :
    (S.stretch (G l)).pairs.IsDiffAt (stretchPair (G l) w) x :=
  (IsSmooth.of_turn_eq (F := S.pairs) (B := (S.stretch (G l)).pairs) (fun _ _ => rfl)
    ((isSmoothFamily_stretchPair hG hw).isSmooth (mem_univ l))).isDiffAt x

/-- The linearised equations for the metrics of a smooth family. -/
private theorem isSmoothFamily_linearisation (hu : S.pairs.IsSmooth u) (hw : S.pairs.IsSmooth w) :
    S.targets.IsSmoothFamily univ fun l =>
      (S.stretch (G l)).linearisation (stretchPair (G l) u) (stretchPair (G l) w) := by
  have hY := S.isFamilyEquiv_pairs hG (K := univ) fun _ x hx => (hx (mem_univ x)).elim
  have h1 := isSmoothFamily_stretchPair hG hw
  have h2 := (isParallelSymbol_iff.1 S.isParallelSymbol_pairSymbol).isSmoothFamily
    (hY.isFamily.isSmoothFamily_gradient hG (F := S.pairs) (fun _ _ _ => rfl) h1)
  have h3 := S.isParallelPairing_pairProduct.isSmoothFamily (isSmoothFamily_stretchPair hG hu) h1
  refine (h2.add h3).congr fun l _ x => ?_
  simp [linearisation]

/-- The equations and the gauge fixing for two metrics, at a sum. -/
private theorem equation_add_fixing_sub (hu : S.pairs.IsSmooth u) (hw : S.pairs.IsSmooth w) (l : Λ)
    (x : M) : S.theory.equation (G l) (u + w) x + S.theory.fixing (G l) u w x -
      (S.equation (u + w) x + fixing T u w x) =
        S.theory.equation (G l) u x - S.equation u x +
          ((S.stretch (G l)).linearisation (stretchPair (G l) u) (stretchPair (G l) w) x -
            S.linearisation u w x) +
          (1 / 2 : ℝ) • (pairProduct (stretchPair (G l) w x) (stretchPair (G l) w x) -
            pairProduct (w x) (w x)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := equation_add (isDiffAt_stretchPair hG l x hu) (isDiffAt_stretchPair hG l x hw)
  have h2 : stretchPair (G l) (u + w) = fun y => stretchPair (G l) u y + stretchPair (G l) w y :=
    funext fun y => by simp only [← stretchEquiv_apply, Pi.add_apply, map_add]
  rw [← h2] at h1
  have h3 : S.theory.equation (G l) (u + w) x + S.theory.fixing (G l) u w x =
      S.theory.equation (G l) u x +
        (S.stretch (G l)).linearisation (stretchPair (G l) u) (stretchPair (G l) w) x +
          (1 / 2 : ℝ) • pairProduct (stretchPair (G l) w x) (stretchPair (G l) w x) := h1
  have h4 : S.equation (u + w) x + fixing T u w x =
      S.equation u x + S.linearisation u w x + (1 / 2 : ℝ) • pairProduct (w x) (w x) :=
    equation_add (hu.isDiffAt x) (hw.isDiffAt x)
  rw [h3, h4, smul_sub]
  abel

variable [BoundarylessManifold I M]

/-- The curvature of the connection which belongs to the zero form. -/
private theorem isSmoothFamily_curvatureForm : (trivial T ℝ).forms.forms.IsSmoothFamily univ
    fun l => (S.stretch (G l)).curvatureForm 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 (l : Λ) (x : M) (hx : x ∉ univ) : (G l).toFun x = 1 := (hx (mem_univ x)).elim
  have h0 : (trivial T ℝ).forms.IsSmooth 0 := isSmooth_zero
  have h2 (l : Λ) (k : T.Index) (x : M) :
      (trivial (T.stretch (G l)) ℝ).forms.forms.turn k x = (trivial T ℝ).forms.forms.turn k x :=
    forms_turn_eq (F := (trivial T ℝ).forms) (B := (trivial (T.stretch (G l)) ℝ).forms)
      (fun _ _ => rfl) k x
  refine ((((isFamilyEquiv_trivial (V := ℝ) h1).forms hG h1).forms hG h1).isSmoothFamily h2
    (S.isSmooth_curvatureForm h0)).congr fun l _ x => PiLp.ext fun i => PiLp.ext fun j => ?_
  have h3 : (G l).components (0 : M → PiLp 2 fun _ : Fin 4 => ℝ) = 0 := by
    funext y
    ext k
    simp [MetricFrame.Stretch.components_apply]
  have h4 := S.curvature_stretch h0 (G l) i j x
  rw [h3] at h4
  refine h4.trans ?_
  rw [(G l).formEquiv_apply, ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, (G l).formEquiv_apply, Finset.smul_sum, smul_smul]
  rfl

/-- The equations at the zero pair. -/
private theorem isSmoothFamily_equation_zero :
    S.targets.IsSmoothFamily univ fun l => (S.stretch (G l)).equation 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 : IsParallel (trivial T ℝ).forms.forms S.targets _ :=
    (isParallelSymbol_iff.1 (trivial T ℝ).isParallelSymbol_valueSymbol).toLp_prod
      (L' := 0) ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
  refine (h1.isSmoothFamily ((isSmoothFamily_curvatureForm (S := S) hG).const_smul (1 / 2))).congr
    fun l _ x => ofLp_injective 2 (Prod.ext ?_ ?_)
  · have h2 (i j : Fin 4) := (S.stretch (G l)).curvature_swap (a := 0) i j x
    refine Eq.trans ?_ ((symbolMap_apply _ _).trans (sum_valueSymbol _)).symm
    refine PiLp.ext fun i => Fin.cases ?_ (fun i => ?_) i
    · have h3 (i : Fin 4) : (S.stretch (G l)).curvature 0 i i x = 0 := by linarith [h2 i i]
      show (0 : ℝ) = ∑ k, 1 / 2 * (S.stretch (G l)).curvature 0 k k x
      simp [h3]
    · show PropertyP.selfDual (fun j k => (S.stretch (G l)).curvature 0 j k x) i +
        spinorSquare 0 i = PropertyP.selfDual (fun j k =>
          1 / 2 * (S.stretch (G l)).curvature 0 j k x -
            1 / 2 * (S.stretch (G l)).curvature 0 k j x) i
      have h3 : spinorSquare 0 i = 0 := by fin_cases i <;> simp [spinorSquare]
      rw [h3]
      simp only [PropertyP.selfDual, h2 _ 0, h2 (i + 2).succ]
      ring
  · have h2 (i : Fin 4) : (S.stretch (G l)).plus.deriv i 0 x = 0 :=
      deriv_eq_zero_of_notMem_tsupport i (by simp [tsupport])
    show (S.stretch (G l)).dirac 0 0 x = 0
    simp [dirac, covariant, h2]

/-- **The equations for the metrics of a smooth family** at a smooth pair. -/
theorem isSmoothFamily_theory_equation (hu : S.pairs.IsSmooth u) :
    S.targets.IsSmoothFamily univ fun l => S.theory.equation (G l) u := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h0 : S.pairs.IsSmooth 0 := isSmooth_zero
  have h1 := isSmoothFamily_stretchPair hG hu
  have h2 := ((isSmoothFamily_equation_zero (S := S) hG).add
    (isSmoothFamily_linearisation hG h0 hu)).add
      ((S.isParallelPairing_pairProduct.isSmoothFamily h1 h1).const_smul (1 / 2))
  refine (h2.sub ((isParallel_functionPart S).isSmoothFamily h2)).congr fun l _ x => ?_
  have h3 : stretchPair (G l) 0 = 0 :=
    funext fun y => (stretchEquiv_apply (G l) 0 y).symm.trans (map_zero _)
  have h4 := equation_add (isDiffAt_stretchPair hG l x h0) (isDiffAt_stretchPair hG l x hu)
  rw [h3] at h4 ⊢
  simp only [Pi.zero_apply, zero_add] at h4
  simp only [ContinuousLinearMap.coe_coe]
  rw [← h4, functionPart_add, add_sub_cancel_right]
  rfl

/-- **The gauge fixing for the metrics of a smooth family.** -/
theorem isSmoothFamily_fixing (hu : S.pairs.IsSmooth u) (hw : S.pairs.IsSmooth w) :
    S.targets.IsSmoothFamily univ fun l => S.theory.fixing (G l) u w := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := isSmoothFamily_stretchPair hG hw
  refine ((isParallel_functionPart S).isSmoothFamily (((isSmoothFamily_theory_equation hG hu).add
    (isSmoothFamily_linearisation hG hu hw)).add
      ((S.isParallelPairing_pairProduct.isSmoothFamily h1 h1).const_smul (1 / 2)))).congr
        fun l _ x => ?_
  have h2 := equation_add (isDiffAt_stretchPair hG l x hu) (isDiffAt_stretchPair hG l x hw)
  exact (functionPart_add (S.stretch (G l)) _ _ _ x).symm.trans (congrArg functionPart h2)

end SmoothFamily

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {K : Set M}

/-- The coefficients of the linearised equations. -/
theorem exists_isFieldFamily_linearisation (hG : MetricFrame.IsSmoothFamily G)
    (hK : IsCompact K) (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (hu : S.pairs.IsSmooth u) :
    ∃ (A : Λ → M → PairSpace →L[ℝ] PairSpace)
      (Z : Λ → M → (PiLp 2 fun _ : Fin 4 => PairSpace) →L[ℝ] PairSpace),
      S.pairs.IsFieldFamily S.targets K A ∧ S.pairs.forms.IsFieldFamily S.targets K Z ∧
        ∀ l w, S.pairs.IsSmooth w → ∀ x,
          (S.stretch (G l)).linearisation (stretchPair (G l) u) (stretchPair (G l) w) x -
            S.linearisation u w x = A l x (w x) + Z l x (S.pairs.gradient w x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hY := S.isFamilyEquiv_pairs hG h1
  have h2 (l : Λ) := exists_deriv_field_of_isCompact (F := S.pairs)
    (F' := (S.stretch (G l)).pairs) (S := (G l).toFun)
    (Y := fun x => (stretchEquiv (G l) x : PairSpace →L[ℝ] PairSpace)) (fun _ _ => rfl)
    (G l).stronglyMeasurable_apply (fun _ => (G l).exists_abs_le) (fun v hv =>
      IsSmooth.of_turn_eq (F := S.pairs) (fun _ _ => rfl)
        ((hY.isSmoothFamily (fun _ _ _ => rfl) hv).isSmooth (mem_univ l))) hK fun x hx v hv i => by
      refine (congrArg (fun a => a i) (hY.gradient_eq hK.isClosed l hx hv)).trans ?_
      simp [h1 l x hx, hY.eq_refl l hx, Matrix.one_apply]
  choose R _ _ hR0 hR using h2
  let A (l : Λ) (x : M) : PairSpace →L[ℝ] PairSpace := ∑ i, pairSymbol i ∘L R l i x +
    (pairProduct (stretchPair (G l) u x)).toContinuousLinearMap ∘L
      (stretchEquiv (G l) x : PairSpace →L[ℝ] PairSpace) - (pairProduct (u x)).toContinuousLinearMap
  let Z (l : Λ) (x : M) : (PiLp 2 fun _ : Fin 4 => PairSpace) →L[ℝ] PairSpace :=
    ∑ i, pairSymbol i ∘L (∑ j, (G l).toFun x i j •
      (stretchEquiv (G l) x : PairSpace →L[ℝ] PairSpace) ∘L
        PiLp.proj 2 (fun _ : Fin 4 => PairSpace) j - PiLp.proj 2 (fun _ : Fin 4 => PairSpace) i)
  have key (l : Λ) (w) (hw : S.pairs.IsSmooth w) (x : M) :
      (S.stretch (G l)).linearisation (stretchPair (G l) u) (stretchPair (G l) w) x -
        S.linearisation u w x = A l x (w x) + Z l x (S.pairs.gradient w x) := by
    have h3 (i : Fin 4) : (S.stretch (G l)).pairs.deriv i (stretchPair (G l) w) x =
        ∑ j, (G l).toFun x i j • stretchEquiv (G l) x (S.pairs.deriv j w x) + R l i x (w x) := by
      have h4 := hR l x w (hw.isDiffAt x) i
      simp only [ContinuousLinearEquiv.coe_coe, stretchEquiv_apply] at h4
      exact h4
    simp only [linearisation, h3, A, Z, map_add, map_sum, map_smul, Finset.sum_add_distrib,
      _root_.sub_apply, _root_.add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      _root_.smul_apply, map_sub, Finset.sum_sub_distrib, ContinuousLinearEquiv.coe_coe,
      LinearMap.coe_toContinuousLinearMap', stretchEquiv_apply, PiLp.proj_apply, gradient_apply]
    abel
  obtain ⟨hA, hZ⟩ := isFieldFamily_of_operator (F := S.pairs) (F' := S.targets) (A := A) (Z := Z) hK
    (fun l x hx => by
      have h4 := stretchEquiv_apply (G l) u x
      rw [hY.eq_refl l hx] at h4
      simp [A, hR0 l x hx, hY.eq_refl l hx, ← h4])
    (fun l x hx => ContinuousLinearMap.ext fun a => by
      simp only [Z, _root_.sum_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply,
        _root_.smul_apply, PiLp.proj_apply]
      simp [h1 l x hx, hY.eq_refl l hx, Matrix.one_apply]) fun w hw => by
      have h4 : S.targets.IsSmooth (S.linearisation u w) := by
        refine (congrArg S.targets.IsSmooth (funext fun x => ?_)).mp
          (((isParallelSymbol_iff.1 S.isParallelSymbol_pairSymbol).isSmooth
            (isSmooth_gradient hw)).add (S.isParallelPairing_pairProduct.isSmooth hu hw))
        simp [linearisation]
      exact ((isSmoothFamily_linearisation hG hu hw).sub h4.isSmoothFamily).congr fun l _ x =>
        (key l w hw x).symm
  exact ⟨A, Z, hA, hZ, key⟩

omit [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The frames of the metrics of a smooth family. -/
theorem isFieldFamily_stretchEquiv_sub (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K)
    (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) : S.pairs.IsFieldFamily S.pairs K fun l x =>
      (stretchEquiv (G l) x : PairSpace →L[ℝ] PairSpace) - .id ℝ PairSpace where
  isCompact := hK
  eq_zero l x hx := by
    rw [(S.isFamilyEquiv_pairs hG h1).eq_refl l hx]
    exact sub_self _
  isSmoothFamily {w} hw := ((isSmoothFamily_stretchPair hG hw).sub hw.isSmoothFamily).congr
    fun l _ x => congrArg (· - w x) (stretchEquiv_apply (G l) w x)

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [FiniteDimensional ℝ Λ]
  {C : ℝ≥0}

/-- The sum of the equations and the gauge fixing. -/
private theorem exists_totalPart (hC : IsSobolevPiece I T.frame univ C)
    (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K) (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1)
    (hu : S.pairs.IsSmooth u) :
    ∃ m : Λ × S.pairs.secondJets → S.targets.jets, ContDiff ℝ ∞ m ∧
      ∀ l (J : S.pairs.secondJets) w, S.pairs.IsSecondJet J.1 w →
        S.targets.jetValue (m (l, J)) =ᵐ[T.volume] fun x =>
          S.theory.equation (G l) (u + w) x + S.theory.fixing (G l) u w x -
            (S.equation (u + w) x + fixing T u w x) := by
  obtain ⟨A, Z, hA, hZ, hAZ⟩ := exists_isFieldFamily_linearisation hG hK h1 hu
  have hc0 (l : Λ) (x : M) (hx : x ∉ K) : S.theory.equation (G l) u x - S.equation u x = 0 :=
    sub_eq_zero.2 (S.theory_equation_eq hu (Filter.eventually_of_mem
      (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => h1 l y hy))
  refine (IsFieldFamily.exists_contDiff_quadratic hC S.isParallelPairing_pairProduct
    ((isSmoothFamily_theory_equation hG hu).sub (S.isSmooth_equation hu).isSmoothFamily) hc0 hA hZ
      (isFieldFamily_stretchEquiv_sub hG hK h1)).imp fun m hm => ⟨hm.1, fun l J w hJ =>
        (hm.2 l J w hJ).trans (ae_of_all _ fun x => ?_)⟩
  have h2 : w x + ((stretchEquiv (G l) x : PairSpace →L[ℝ] PairSpace) - .id ℝ PairSpace) (w x) =
      stretchPair (G l) w x := (add_sub_cancel _ _).trans (stretchEquiv_apply (G l) w x)
  refine Eq.trans ?_ (equation_add_fixing_sub hG hu hJ.fst.isSmooth l x).symm
  rw [hAZ l w hJ.fst.isSmooth x]
  simp only [h2, add_assoc]

/-- **The metrics of a smooth family** in the equations and in the gauge fixing, on pairs of class
`L²_2`. -/
theorem exists_metricPart (hC : IsSobolevPiece I T.frame univ C)
    (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K) (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1)
    (hu : S.pairs.IsSmooth u) :
    ∃ m f : Λ × S.pairs.secondJets → S.targets.jets, ContDiff ℝ ∞ m ∧ ContDiff ℝ ∞ f ∧
      ∀ l (J : S.pairs.secondJets) w, S.pairs.IsSecondJet J.1 w →
        (S.targets.jetValue (m (l, J)) =ᵐ[T.volume] fun x =>
          S.theory.equation (G l) (u + w) x - S.equation (u + w) x) ∧
        S.targets.jetValue (f (l, J)) =ᵐ[T.volume] fun x =>
          S.theory.fixing (G l) u w x - fixing T u w x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine (exists_totalPart hC hG hK h1 hu).elim fun m hm => ?_
  have hL := isParallel_functionPart S
  have hf : ContDiff ℝ ∞ fun z => mapJets hL (m z) := (mapJets hL).contDiff.comp hm.1
  refine ⟨fun z => m z - mapJets hL (m z), fun z => mapJets hL (m z), hm.1.sub hf, hf,
    fun l J w hJ => ?_⟩
  have h2 : S.targets.jetValue (mapJets hL (m (l, J))) =ᵐ[T.volume] fun x =>
      S.theory.fixing (G l) u w x - fixing T u w x := by
    filter_upwards [coeFn_jetValue_mapJets hL (m (l, J)), hm.2 l J w hJ] with x h3 h4
    rw [h3, h4, map_sub]
    exact congrArg₂ (· - ·) (functionPart_add (S.stretch (G l)) _ (stretchPair (G l) (u + w)) _ x)
      (functionPart_add S u (u + w) w x)
  refine ⟨?_, h2⟩
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (S.targets.jetValue (m (l, J)))
    (S.targets.jetValue (mapJets hL (m (l, J)))), hm.2 l J w hJ, h2] with x h3 h4 h5
  rw [h3, Pi.sub_apply, h4, h5]
  abel

end MonopoleKnot.SpincBundle

end FurtherProofs
