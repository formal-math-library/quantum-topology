/-
The square of the operator of a point, if the generators are one connection with two lifts.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TangentVectors
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Official
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.EndOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Turn

/-!
# One connection with two lifts

Without terms the equation of the trajectories does not see the lift of the bundle to the spin
group.  So if the generators are one connection with two lifts, which a change of the lift
exchanges, then the matrix of the operator of a point is symmetric.  Its diagonal entries vanish,
since the generators have degrees modulo eight.  So the square of the operator is the square of a
real number.

## Main result

* `FurtherProofs.InstantonKnot.exists_muPoint_apply_apply`: the square of the operator of a point.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open SingularInstanton (Border)
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {w : Set M}

section NoTerms

variable {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A}
  {π : InstantonWeb.Perturbation A univ w} (hπ : π = []) {P P' : BifoldBundle A}
  (L : SpinLift P (univ \ (∅ ∪ w))) (L' : SpinLift P' (univ \ (∅ ∪ w)))
include hπ

private theorem vectorField_eq (B : FrameOneForm A) :
    vectorField g π L B = vectorField g π L' B := by
  subst hπ
  simp only [vectorField, FlatModel.gradient_nil_eq]

private theorem extendedHessian_eq (B : FrameOneForm A) :
    extendedHessian g π L B = extendedHessian g π L' B := by
  subst hπ
  have h (b : FrameOneForm A) : InstantonWeb.Perturbation.gradientDeriv (U := univ) (w := w) [] g L
      B b = InstantonWeb.Perturbation.gradientDeriv (U := univ) (w := w) [] g L' B b := by
    funext i x μ
    show deriv (fun s : ℝ => _) 0 = deriv (fun s : ℝ => _) 0
    simp only [FlatModel.gradient_nil_eq]
  funext u
  simp only [extendedHessian, h]

private theorem pathOperator_eq (ξ : UnitField g) (B : ℝ → FrameOneForm A) (s : ℝ → ℝ) :
    pathOperator ξ π L B s = pathOperator ξ π L' B s := by
  have h (t : ℝ) : deformedHessian ξ π L (s t) (B t) = deformedHessian ξ π L' (s t) (B t) := by
    funext u
    simp only [deformedHessian, extendedHessian_eq hπ L L']
  funext u t
  simp only [pathOperator, h]

private theorem isFlowLine_iff (hP : P = P') {α β : FrameOneForm A} {B : ℝ → FrameOneForm A} :
    IsFlowLine g π L α β B ↔ IsFlowLine g π L' α β B := by
  subst hP
  simp only [IsFlowLine, vectorField_eq hπ L L']

private theorem hasIndex_iff (hP : P = P') {B : ℝ → FrameOneForm A} {d : ℤ} :
    HasIndex g π L B d ↔ HasIndex g π L' B d := by
  subst hP
  have h : linearizedOperator g π L B = linearizedOperator g π L' B := by
    funext u t
    simp only [linearizedOperator, extendedHessian_eq hπ L L']
  simp only [HasIndex, h]

end NoTerms

section Algebra

/-- An operator which commutes with the differential and whose square is a number. -/
private theorem inducedEndomorphism_apply_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D T : V →ₗ[ℂ] V} (h : ∀ v, D (T v) = T (D v)) {c : ℂ} (hT : ∀ v, T (T v) = c • v)
    (x : CyclesModBoundaries D) :
    inducedEndomorphism D T (inducedEndomorphism D T x) = c • x := by
  have h1 : ∃ hT : ∀ z ∈ LinearMap.ker D, T z ∈ LinearMap.ker D,
      boundariesIn D ≤ (boundariesIn D).comap (T.restrict hT) := by
    refine ⟨fun z hz => ?_, ?_⟩
    · rw [LinearMap.mem_ker, h, LinearMap.mem_ker.1 hz, map_zero]
    · rintro ⟨z, hz⟩ ⟨v, hv⟩
      exact ⟨T v, (h v).trans (congrArg T hv)⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [inducedEndomorphism, dif_pos h1]
  exact congrArg (Submodule.Quotient.mk (p := boundariesIn D)) (Subtype.ext (hT z))

/-- A symmetric matrix without diagonal entries on two generators. -/
private theorem operatorOfMatrix_eq {α : Type*} {e : α → α} (he : ∀ x y, y = x ∨ y = e x) (x₀ : α)
    {n : α → α → ℂ} (hn : ∀ x y, n (e x) (e y) = n x y)
    (hn0 : ∀ x, n x x = 0) : operatorOfMatrix n = n x₀ (e x₀) • Finsupp.lmapDomain ℂ ℂ e := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  have h1 : n x (e x) = n x₀ (e x₀) := by
    obtain rfl | rfl := he x₀ x
    · rfl
    · exact hn x₀ (e x₀)
  simp only [operatorOfMatrix, LinearMap.comp_apply, Finsupp.lsingle_apply,
    Finsupp.linearCombination_single, one_smul, LinearMap.smul_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [finsum_eq_single _ (e x) fun y hy => ?_, h1]
  rw [(he x y).resolve_right hy, hn0, Finsupp.single_zero]

end Algebra

section Signs

variable {A : BifoldAtlas 3 I M (∅ : Set M)}

/-- The signs of bases as a property of a bundle, of the operators along paths and of the
orientations of the two ends. -/
private def HasSign {g : BifoldMetric A} (ξ : UnitField g) {k : ℕ} (B : ℝ → FrameOneForm A)
    (v : Fin k → FramePairPath A) (σ : ℤ) (P : BifoldBundle A)
    (op : (ℝ → FrameOneForm A) → (ℝ → ℝ) → FramePairPath A → FramePairPath A)
    (O O' : Border (FramePairPath A) (FramePairPath A) → Prop)
    (E : FrameZeroForm A → FrameOneForm A → Prop) (F : FrameOneForm A → Prop) : Prop :=
  ∃ o : DetOrientation P (op B fun _ => 0), o.IsGivenByKernel v ∧ IsUnit σ ∧
    ∃ (τ : FrameZeroForm A) (β : FrameOneForm A), E τ β ∧ F β ∧
      ∃ b bx by' c : Border (FramePairPath A) (FramePairPath A),
        o.IsGivenBy b ∧ Even b.m ∧ O bx ∧ O' by' ∧
          IsComplexFraming P (op B fun _ => 1) (fun u t => ξ.pairI (u t)) c ∧
            IsTransportSign P
              (fun T r => op (fun t => B (InstantonFloer.Admissible.switchTime T r t)) fun t =>
                Real.smoothTransition (-InstantonFloer.Admissible.switchTime (-T) r t))
              (fun T => (b.transport (shift T) (shift (-T))).append
                (bx.transport (shift (-T)) (shift T)))
              (fun T => (c.transport (shift (-T)) (shift T)).append
                ((by'.transport (InstantonFloer.Admissible.conjugate τ)
                  (InstantonFloer.Admissible.conjugate fun i r => star (τ i r))).transport
                    (shift T) (shift (-T))))
              σ

variable {P P' : BifoldBundle A} {D D' : FramePairPath A → FramePairPath A} (hP : P = P')
  (hD : D = D') {b : Border (FramePairPath A) (FramePairPath A)} (h : IsFraming P D b)
include hP hD h

private theorem isFraming_of_eq : IsFraming P' D' b := by
  subst hP hD
  exact h

/-- One framing gives one orientation for equal operators. -/
private theorem isGivenBy_iff (h' : IsFraming P' D' b)
    (b' : Border (FramePairPath A) (FramePairPath A)) :
    DetOrientation.IsGivenBy (P := P) (D := D) (Quot.mk _ ⟨b, h⟩) b' ↔
      DetOrientation.IsGivenBy (P := P') (D := D') (Quot.mk _ ⟨b, h'⟩) b' := by
  subst hP hD
  rfl

end Signs

section Symmetric

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w} {d : OrientationData a}
  {e : a.CriticalClass → a.CriticalClass} (hπ : a.perturbation = [])
  (hb : ∀ x, (d.rep (e x)).bundle = (d.rep x).bundle)
  (hf : ∀ x, (d.rep (e x)).form = (d.rep x).form)
  (ho : ∀ x b, (d.orientation (e x)).IsGivenBy b ↔ (d.orientation x).IsGivenBy b)
  (he : ∀ x y τ β, d.IsEnd (e x) (e y) τ β ↔ d.IsEnd x y τ β)

include hπ hb hf he in
private theorem trajectories_eq (x y : a.CriticalClass) (k : ℤ) :
    d.trajectories (e x) (e y) k = d.trajectories x y k := by
  ext B
  simp only [OrientationData.trajectories, mem_ofPred_eq, he, hf,
    isFlowLine_iff hπ (d.rep (e x)).spin (d.rep x).spin (hb x),
    hasIndex_iff hπ (d.rep (e x)).spin (d.rep x).spin (hb x)]

/-- The entry of the matrix of an operator on the chains. -/
private def entry (p : ℝ → Prop) : ℝ :=
  open Classical in if h : ∃ r, p r then h.choose else 0

private theorem capOperator_eq {k : ℕ}
    (V : a.CriticalClass → FrameOneForm a.atlas → (Fin k → FrameOneForm a.atlas) → ℝ → Prop) :
    d.capOperator V =
      operatorOfMatrix fun x y => ((entry (d.IsClassIntegral x y (V x)) : ℝ) : ℂ) := by
  refine congrArg operatorOfMatrix (funext₂ fun x y => ?_)
  rw [entry]
  split_ifs
  · rfl
  · exact Complex.ofReal_zero.symm

private theorem entry_eq_zero {x y : a.CriticalClass} {k : ℕ} (h : d.trajectories x y k = ∅)
    (V : FrameOneForm a.atlas → (Fin k → FrameOneForm a.atlas) → ℝ → Prop) :
    entry (d.IsClassIntegral x y V) = 0 := by
  rw [entry]
  split_ifs with h1
  · exact OrientationData.eq_zero_of_isClassIntegral h h1.choose_spec
  · rfl

include hπ hb hf ho he

private theorem isFrameSign_iff (x y : a.CriticalClass) {k : ℕ} (B : ℝ → FrameOneForm a.atlas)
    (v : Fin k → FramePairPath a.atlas) (σ : ℤ) :
    d.IsFrameSign (e x) (e y) B v σ ↔ d.IsFrameSign x y B v σ := by
  have h1 : pathOperator d.field a.perturbation (d.rep (e x)).spin =
      pathOperator d.field a.perturbation (d.rep x).spin :=
    funext₂ fun B s => pathOperator_eq hπ _ _ d.field B s
  have h2 (x : a.CriticalClass) : (d.orientation (e x)).IsGivenBy = (d.orientation x).IsGivenBy :=
    funext fun b => propext (ho x b)
  have h3 : d.IsEnd (e x) (e y) = d.IsEnd x y := funext₂ fun τ β => propext (he x y τ β)
  have h4 : (fun β => IsFlowLine a.metric a.perturbation (d.rep (e x)).spin (d.rep (e x)).form β
      B) = fun β => IsFlowLine a.metric a.perturbation (d.rep x).spin (d.rep x).form β B :=
    funext fun β => propext
      (hf x ▸ isFlowLine_iff hπ (d.rep (e x)).spin (d.rep x).spin (hb x))
  have h5 (x y) : d.IsFrameSign x y B v σ = HasSign d.field B v σ (d.rep x).bundle
      (pathOperator d.field a.perturbation (d.rep x).spin) (d.orientation x).IsGivenBy
        (d.orientation y).IsGivenBy (d.IsEnd x y) fun β =>
          IsFlowLine a.metric a.perturbation (d.rep x).spin (d.rep x).form β B := rfl
  rw [h5, h5, h1, h2, h2, h3, h4, hb]

private theorem count_eq (x y : a.CriticalClass) : d.count (e x) (e y) = d.count x y := by
  have h1 : d.IsTrajectorySign (e x) (e y) = d.IsTrajectorySign x y := funext₂ fun B σ =>
    propext (and_congr (by rw [trajectories_eq hπ hb hf he])
      (isFrameSign_iff hπ hb hf ho he x y B _ σ))
  rw [OrientationData.count, trajectories_eq hπ hb hf he, h1]
  rfl

private theorem isClassIntegral_iff (x y : a.CriticalClass) {k : ℕ}
    (V : FrameOneForm a.atlas → (Fin k → FrameOneForm a.atlas) → ℝ → Prop) (r : ℝ) :
    d.IsClassIntegral (e x) (e y) V r ↔ d.IsClassIntegral x y V r := by
  have h1 : d.IsParametrisation (k := k) (e x) (e y) = d.IsParametrisation x y := by
    funext V φ v σ
    simp only [OrientationData.isParametrisation_iff, trajectories_eq hπ hb hf he, hb,
      isFrameSign_iff hπ hb hf ho he]
  rw [OrientationData.IsClassIntegral, OrientationData.IsClassIntegral]
  simp only [OrientationData.IsModuliIntegral, trajectories_eq hπ hb hf he, h1]

variable [T2Space M] [CompactSpace M]

/-- The operator of a point on two generators with the same trajectories. -/
private theorem exists_muPoint_eq (hxy : ∀ x y, y = x ∨ y = e x)
    (hes : ∀ x, e (e x) = x) (x₀ : a.CriticalClass) {δ : a.CriticalClass → ZMod 8}
    (hδ : ∀ x y k, (d.trajectories x y k).Nonempty → δ y = δ x - k) :
    ∃ r : ℝ, ∀ x, d.muPoint (d.muPoint x) = (r : ℂ) ^ 2 • x := by
  have h0 {k : ℤ} (hk : (k : ZMod 8) ≠ 0) (x : a.CriticalClass) : d.trajectories x x k = ∅ :=
    not_nonempty_iff_eq_empty.1 fun h => hk (sub_eq_self.1 (hδ x x k h).symm)
  have hD : d.differential = _ := operatorOfMatrix_eq hxy x₀
    (fun x y => congrArg _ (count_eq hπ hb hf ho he x y)) fun x => by
      have h1 := h0 (k := 1) (by decide) x
      simp [OrientationData.count, OrientationData.signedCount, InstantonFloer.Closed.signedSum, h1]
  let n (x y : a.CriticalClass) : ℝ :=
    entry (d.IsClassIntegral x y (IsPointClassValue a.metric (d.rep x).bundle o))
  have hP : d.capOperator (fun x => IsPointClassValue a.metric (d.rep x).bundle o) = _ :=
    (capOperator_eq _).trans (operatorOfMatrix_eq hxy x₀ (n := fun x y => (n x y : ℂ))
      (fun x y => by
        have h1 (V) : d.IsClassIntegral (k := 4) (e x) (e y) V = d.IsClassIntegral x y V :=
          funext fun r => propext (isClassIntegral_iff hπ hb hf ho he x y V r)
        simp only [n, h1, hb]) fun x =>
          (congrArg _ (entry_eq_zero (h0 (k := 4) (by decide) x) _)).trans Complex.ofReal_zero)
  have h1 (v : a.CriticalClass →₀ ℂ) :
      Finsupp.lmapDomain ℂ ℂ e (Finsupp.lmapDomain ℂ ℂ e v) = v := by
    rw [Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
      show e ∘ e = id from funext hes, Finsupp.mapDomain_id]
  refine ⟨n x₀ (e x₀), fun x => inducedEndomorphism_apply_apply (fun v => ?_) (fun v => ?_) x⟩
  · rw [hP, hD]
    simp only [LinearMap.smul_apply, map_smul]
    exact smul_comm _ _ _
  · rw [hP]
    simp only [LinearMap.smul_apply, map_smul, h1, smul_smul, sq]

end Symmetric

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
  {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}

/-- **The square of a point is the square of a real number**, if there are no terms and the
generators are one connection with two lifts. -/
theorem exists_muPoint_apply_apply (ξ : UnitField a.metric) (hπ : a.perturbation = [])
    {c c' : a.toWebData.CriticalPoint}
    (hb : c'.1.bundle = c.1.bundle) (hf : c'.1.form = c.1.form)
    (hne : (Quot.mk _ c : a.CriticalClass) ≠ Quot.mk _ c')
    (hc : ∀ x : a.CriticalClass, x = Quot.mk _ c ∨ x = Quot.mk _ c')
    (hL : ∀ τ, c.1.spin.IsCompatible c.1.spin (univ \ (∅ ∪ w)) τ ↔
      c'.1.spin.IsCompatible c'.1.spin (univ \ (∅ ∪ w)) τ)
    (hL' : ∀ τ, c.1.spin.IsCompatible c'.1.spin (univ \ (∅ ∪ w)) τ ↔
      c'.1.spin.IsCompatible c.1.spin (univ \ (∅ ∪ w)) τ)
    {θ : M → ℂ} (hw : IsTransverseCurve (𝓡 3) θ w) :
    ∃ (d : OrientationData a) (r : ℝ), ∀ x, d.muPoint (d.muPoint x) = (r : ℂ) ^ 2 • x := by
  classical
  obtain ⟨b, hbF⟩ := Official.exists_isFraming_endOperator a.isOriented
    (fun i => (a.isPositive i).1) ξ (π := a.perturbation) (L := c.1.spin) c.1.isConnection
  have hD : endOperator ξ a.perturbation c.1.spin c.1.form =
      endOperator ξ a.perturbation c'.1.spin c'.1.form :=
    (pathOperator_eq hπ c.1.spin c'.1.spin ξ _ _).trans
      (congrArg (endOperator ξ a.perturbation c'.1.spin) hf.symm)
  let O : DetOrientation c.1.bundle (endOperator ξ a.perturbation c.1.spin c.1.form) :=
    Quot.mk _ ⟨b, hbF⟩
  let O' : DetOrientation c'.1.bundle (endOperator ξ a.perturbation c'.1.spin c'.1.form) :=
    Quot.mk _ ⟨b, isFraming_of_eq hb.symm hD hbF⟩
  let x₀ : a.CriticalClass := Quot.mk _ c
  let x₁ : a.CriticalClass := Quot.mk _ c'
  have h2 (x : a.CriticalClass) :
      ∃ (r : {c : a.toWebData.CriticalPoint // (Quot.mk _ c : a.CriticalClass) = x})
        (p : DetOrientation r.1.1.bundle (endOperator ξ a.perturbation r.1.1.spin r.1.1.form)),
        (x = x₀ → r.1 = c) ∧ (x = x₁ → r.1 = c') ∧ ∀ b', p.IsGivenBy b' ↔ O.IsGivenBy b' := by
    obtain rfl | rfl := hc x
    · exact ⟨⟨c, rfl⟩, O, fun _ => rfl, fun h => absurd h hne, fun _ => .rfl⟩
    · exact ⟨⟨c', rfl⟩, O', fun h => absurd h hne.symm, fun _ => rfl, fun b' =>
        (isGivenBy_iff hb.symm hD hbF _ b').symm⟩
  choose r p h0 h1 hp using h2
  let d : OrientationData a := ⟨ξ, r, p⟩
  let e : a.CriticalClass → a.CriticalClass := Equiv.swap x₀ x₁
  replace h0 : d.rep x₀ = c.1 := congrArg Subtype.val (h0 x₀ rfl)
  replace h1 : d.rep x₁ = c'.1 := congrArg Subtype.val (h1 x₁ rfl)
  have he0 : e x₀ = x₁ := Equiv.swap_apply_left _ _
  have he1 : e x₁ = x₀ := Equiv.swap_apply_right _ _
  have hbe (x) : (d.rep (e x)).bundle = (d.rep x).bundle := by
    obtain rfl | rfl := hc x
    · exact (congrArg (fun x => (d.rep x).bundle) he0).trans (by rw [h1, h0, hb])
    · exact (congrArg (fun x => (d.rep x).bundle) he1).trans (by rw [h1, h0, hb])
  have hfe (x) : (d.rep (e x)).form = (d.rep x).form := by
    obtain rfl | rfl := hc x
    · exact (congrArg (fun x => (d.rep x).form) he0).trans (by rw [h1, h0, hf])
    · exact (congrArg (fun x => (d.rep x).form) he1).trans (by rw [h1, h0, hf])
  have hend (x y τ β) : d.IsEnd (e x) (e y) τ β ↔ d.IsEnd x y τ β := by
    have h2 : (d.rep (e y)).spin.IsCompatible (d.rep (e x)).spin (univ \ (∅ ∪ w)) τ ↔
        (d.rep y).spin.IsCompatible (d.rep x).spin (univ \ (∅ ∪ w)) τ := by
      obtain hx | hx : x = x₀ ∨ x = x₁ := hc x <;> obtain hy | hy : y = x₀ ∨ y = x₁ := hc y <;>
        rw [hx, hy]
      · rw [he0, h0, h1]
        exact (hL τ).symm
      · rw [he0, he1, h0, h1]
        exact hL' τ
      · rw [he0, he1, h0, h1]
        exact (hL' τ).symm
      · rw [he1, h0, h1]
        exact hL τ
    have h3 (x y : a.CriticalClass) : d.IsEnd x y τ β ↔ (d.rep x).bundle.IsConnection β ∧
        (d.rep y).bundle.IsBundleIso (d.rep x).bundle τ ∧ InstantonWeb.Carries τ (d.rep y).form β ∧
          (d.rep y).spin.IsCompatible (d.rep x).spin (univ \ (∅ ∪ w)) τ :=
      ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩
    simp only [h3, hbe, hfe, h2]
  have hes (x : a.CriticalClass) : e (e x) = x := Equiv.swap_apply_self x₀ x₁ x
  have hxy (x y : a.CriticalClass) : y = x ∨ y = e x := by
    obtain hx | hx : x = x₀ ∨ x = x₁ := hc x <;> obtain hy | hy : y = x₀ ∨ y = x₁ := hc y <;>
      rw [hx, hy]
    exacts [.inl rfl, .inr he0.symm, .inr he1.symm, .inl rfl]
  obtain ⟨δ, hδ⟩ := d.exists_degree_eq_sub hw
  exact ⟨d, exists_muPoint_eq hπ hbe hfe (fun x b => (hp (e x) b).trans (hp x b).symm) hend hxy hes
    x₀ hδ⟩

end FurtherProofs.InstantonKnot
