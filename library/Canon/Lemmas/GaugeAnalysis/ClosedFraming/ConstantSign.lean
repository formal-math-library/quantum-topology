/-
The sign of the constant lines of the constant interpolating data.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ConstantData
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SwitchPath

/-!
# The sign of a constant line

Along a constant line at a critical point the operators which move the switch to the complex
linear operator are the translates `E c` of the operator of the critical point, and the framing of
the point is carried along by translation.  The transported sign from `c = 0` to `c = T` equals,
by translation, that from `-T` to `0`, so that from `-T` to `T` is its square, which is `1`.  The
auxiliary borders of a constant line are empty, as both of its operators are bijective.  So the
constant line counts `1`.

## Main results

* `FarTopology.InstantonClosed.transportSign_translates`: the framing translated from `-T` to `T`
  keeps its orientation.
* `FarTopology.InstantonClosed.isSolutionSign_constantData_iff`: the sign of a constant line.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter InstantonFloer.Closed
open SingularInstanton (Border TransportSign relSign)

noncomputable section

namespace FarTopology.InstantonClosed

section Borders

variable {U T : Type*}

/-- An empty border followed by another is that one. -/
theorem append_eq_of_level_zero {b : Border U T} (hm : b.m = 0) (hn : b.n = 0) (f : Border U T) :
    b.append f = f := by
  have key : ∀ {m m' n n' : ℕ} (h : m = m') (h' : n = n') {φ : Fin m → T} {φ' : Fin m' → T}
      {R : U → Fin n → ℝ} {R' : U → Fin n' → ℝ} {N : Matrix (Fin n) (Fin m) ℝ}
      {N' : Matrix (Fin n') (Fin m') ℝ}, (∀ j, φ j = φ' (Fin.cast h j)) →
      (∀ u i, R u i = R' u (Fin.cast h' i)) →
      (∀ i j, N i j = N' (Fin.cast h' i) (Fin.cast h j)) →
      (⟨m, n, φ, R, N⟩ : Border U T) = ⟨m', n', φ', R', N'⟩ := by
    intro m m' n n' h h' φ φ' R R' N N' h1 h2 h3
    subst h h'
    simp only [Fin.cast_eq_self] at h1 h2 h3
    rw [funext h1, funext fun u => funext (h2 u),
      show N = N' from Matrix.ext fun i j => h3 i j]
  obtain ⟨m₀, n₀, φ₀, R₀, N₀⟩ := b
  obtain ⟨m, n, φ, R, N⟩ := f
  change m₀ = 0 at hm
  change n₀ = 0 at hn
  subst hm hn
  refine key (Nat.zero_add m) (Nat.zero_add n) (fun j => ?_) (fun u i => ?_) fun i j => ?_
  · refine Fin.addCases (fun k => k.elim0) (fun k => ?_) j
    rw [Fin.append_right]
    exact congrArg φ (Fin.ext (by simp))
  · refine Fin.addCases (fun k => k.elim0) (fun k => ?_) i
    rw [Fin.append_right]
    exact congrArg (R u) (Fin.ext (by simp))
  · refine Fin.addCases (fun k => k.elim0) (fun k => ?_) i
    refine Fin.addCases (fun k' => k'.elim0) (fun k' => ?_) j
    simp only [Matrix.of_apply, Fin.addCases_right]
    congr 1 <;> exact Fin.ext (by simp)

variable [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

/-- An empty border frames a map which is bijective on the admitted sets. -/
theorem isFraming_of_level_zero {D : U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}
    {b : Border U T} (hm : b.m = 0) (hn : b.n = 0) (hD : ∀ w ∈ T0, ∃! u, u ∈ U0 ∧ D u = w) :
    b.IsFraming D U0 T0 Q0 := by
  obtain ⟨m, n, φ, R, N⟩ := b
  change m = 0 at hm
  change n = 0 at hn
  subst hm hn
  refine ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ => Subsingleton.elim _ _, fun w hw y => ?_⟩
  obtain ⟨u, ⟨hu, hDu⟩, huniq⟩ := hD w hw
  refine ⟨(u, 0), ⟨hu, Prod.ext (by simp [Border.extend, hDu]) (Subsingleton.elim _ _)⟩,
    fun x hx => Prod.ext (huniq x.1 ⟨hx.1, ?_⟩) (Subsingleton.elim _ _)⟩
  have h1 := congrArg Prod.fst hx.2
  simpa [Border.extend] using h1

end Borders

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- Translation by the time `k` as a change of the orientation sections. -/
def shiftBorderEquiv [CompactSpace M] (k : ℝ) :
    BorderEquiv (Cylinder.orientationSubmodule e : Set (PairPath M))
      (Cylinder.orientationSubmodule e : Set (PairPath M)) (evalForms M)
      (Cylinder.orientationSubmodule e : Set (PairPath M))
      (Cylinder.orientationSubmodule e : Set (PairPath M)) (evalForms M) where
  unknown := shiftEquiv M k
  rhs := shiftEquiv M k
  mem_unknown := shift_mem_iff k
  mem_rhs := shift_mem_iff k
  mem_form q := ⟨fun h => by simpa [shift_shift] using comp_shift_mem_evalForms k h,
    fun h => comp_shift_mem_evalForms (-k) h⟩

/-- The change of a border by a translation is its transport. -/
theorem push_shiftBorderEquiv [CompactSpace M] (k : ℝ) (b : Border (PairPath M) (PairPath M)) :
    (shiftBorderEquiv e k).push b = b.transport (shift k) (shift (-k)) := by
  obtain ⟨m, n, φ, R, N⟩ := b
  rfl

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  [T2Space M] [CompactSpace M]

omit [T2Space M] in
/-- **The framing of a critical point translated from `-T` to `T` keeps its orientation**, if
near every point of its switch square one border frames continuously. -/
theorem transportSign_translates {α : Form M} {f : Border (PairPath M) (PairPath M)}
    (hf : f.IsFraming (endOperator P π α) (orientationSections e) (orientationSections e)
      (evalForms M))
    (hL : IsLocallyFramed e fun _ => hessian P π α) (T : ℝ) :
    TransportSign
      (fun r => pathOperator (fun _ => hessian P π α)
        fun t => Real.smoothTransition (-switchTime (-T) r t))
      (orientationSections e) (orientationSections e) (evalForms M)
      (f.transport (shift (-T)) (shift T)) (f.transport (shift T) (shift (-T))) 1 := by
  set E : ℝ → PairPath M → PairPath M := fun c =>
    switchOperator (fun _ => hessian P π α) (0, c) with hE
  have hEk : ∀ c k u, E (c + k) (shift k u) = shift k (E c u) := fun c k u => by
    simp only [hE, switchOperator]
    rw [← pathOperator_shift]
    simp only [show ∀ t, t - k - c = t - (c + k) from fun t => by ring]
  set S := Cylinder.orientationSubmodule e
  rw [← Cylinder.coe_orientationSubmodule] at hf ⊢
  have h0 : f.IsFraming (E 0) S S (evalForms M) := by
    simpa [hE, switchOperator, endOperator] using hf
  obtain ⟨s, hsu, hs⟩ := exists_transportSign_of_local (U0 := S) (T0 := S) (Q0 := evalForms M)
    (D := fun r => E (r * T)) (f₀ := f) (f₁ := f.transport (shift T) (shift (-T)))
    (fun r _ => (hL _).1) (fun r _ => by
      obtain ⟨g, V, hV, hg⟩ := (hL (0, r * T)).2
      have hc : Continuous fun r : ℝ => ((0 : ℝ), r * T) := by fun_prop
      exact ⟨g, _, mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds hV),
        hg.comp hc.continuousOn fun _ hr => hr⟩)
    (by simpa using h0)
    (by simpa using isFraming_transport_shift T (fun u => by simpa using hEk 0 T u) h0)
  have hneg : TransportSign (fun r => E (r * T + -T)) S S (evalForms M)
      (f.transport (shift (-T)) (shift T)) f s := by
    have h := (shiftBorderEquiv e (-T)).transportSign_push
      (fun w hw w' hw' => S.sub_mem hw hw') S.zero_mem
      (D := fun r => E (r * T)) (D' := fun r => E (r * T + -T))
      (fun r u => hEk (r * T) (-T) u) hs
    rw [push_shiftBorderEquiv, push_shiftBorderEquiv, transport_shift_shift, neg_add_cancel,
      neg_zero, neg_neg] at h
    convert h using 1
    obtain ⟨m, n, φ, R, N⟩ := f
    simp only [SingularInstanton.Border.transport, shift_zero]
    rfl
  have hjoin := hneg.trans (D' := fun r => E (r * T)) (hL _).1 (by simp) (by simpa using h0) hs
  rw [show s * s = 1 by rcases Int.isUnit_iff.1 hsu with rfl | rfl <;> norm_num] at hjoin
  refine FloerAnalysis.Orientation.transportSign_congr (fun r _ u _ => ?_) hjoin
  have hsw : ∀ t, -switchTime (-T) r t = -(t - (2 * r * T + -T)) := fun t => by
    simp only [switchTime]; ring
  simp only [hE, hsw, switchOperator]
  split_ifs with h
  · simp
  · simp only [show (2 * r - 1) * T = 2 * r * T + -T by ring]

variable {H : Homotopy P π P π}

omit [T2Space M] [CompactSpace M] in
/-- The operators of constant data are the Hessians. -/
theorem operatorAt_constantData (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0) (t : ℝ)
    (A : Form M) : H.operatorAt t A = hessian P π A := by
  funext u
  simp only [Homotopy.operatorAt, hessian, frameVelocity_constantData hf, matForm_zero,
    gradient_constantData hf hc, hf, add_zero, Matrix.trace_zero, zero_smul]
  rfl

/-- **The constant line at a representative counts `1`**: if its two auxiliary operators are
bijective, near every time one border frames continuously the translated operators of the
representative, and late gluing of a complex framing keeps orientations. -/
theorem isSolutionSign_constantData_iff (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0)
    (d : OrientationData P π) (a : IrreducibleCriticalClass P π)
    (hline : ∀ w ∈ orientationSections e, ∃! u, u ∈ orientationSections e ∧
      linearizedOperator P π (fun _ => d.rep a) u = w)
    (hcomplex : ∀ w ∈ orientationSections e, ∃! u, u ∈ orientationSections e ∧
      pathOperator (fun _ => hessian P π (d.rep a)) (fun _ => 1) u = w)
    (hL : IsLocallyFramed e fun _ => hessian P π (d.rep a))
    (hglue : ∀ c : Border (PairPath M) (PairPath M),
      c.IsComplexFraming (pathOperator (fun _ => hessian P π (d.rep a)) fun _ => 1)
        (fun u t => pairI (u t)) (fun u t => pairI (u t)) (orientationSections e)
        (orientationSections e) (evalForms M) →
      ∀ᶠ T in atTop,
        relSign (switchOperator (fun _ => hessian P π (d.rep a)) (-T, T))
          (Cylinder.orientationSubmodule e : Set (PairPath M)) (Cylinder.orientationSubmodule e)
          (evalForms M) (gluedBorder c (d.framing a) (-T, T))
          ((d.framing a).transport (shift T) (shift (-T))) = 1)
    (σ : ℤ) : H.IsSolutionSign d d a a (fun _ => d.rep a) σ ↔ σ = 1 := by
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  have hB' : B.1 = d.rep a := hB
  have hα : IsConnection (d.rep a) := hB' ▸ B.2.1.1
  have hop : ∀ t, H.operatorAt t (d.rep a) = hessian P π (d.rep a) := fun t =>
    operatorAt_constantData hf hc t _
  have hg1 : gaugeTransform e (1 : M → ℍ[ℝ]) (d.rep a) = d.rep a := by
    funext i x
    simp [gaugeTransform, Pi.one_def, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]
  have hfr : ∀ T : ℝ, TransportSign
      (fun r => pathOperator (fun _ => hessian P π (d.rep a))
        fun t => Real.smoothTransition (-switchTime (-T) r t))
      (orientationSections e) (orientationSections e) (evalForms M)
      ((d.framing a).transport (shift (-T)) (shift T))
      ((d.framing a).transport (shift T) (shift (-T))) 1 :=
    transportSign_translates (d.orientation a).2 hL
  have htr0 : ∀ (k : PairPath M → PairPath M) (k' : PairPath M → PairPath M)
      (b : Border (PairPath M) (PairPath M)), (b.transport k k').m = b.m ∧
        (b.transport k k').n = b.n := fun k k' ⟨_, _, _, _, _⟩ => ⟨rfl, rfl⟩
  have hid : ∀ g ∈ gaugeGroup M, gaugeTransform e g (d.rep a) = d.rep a →
      (d.framing a).transport (gaugeConj g) (gaugeConj g⁻¹) = d.framing a := fun g hg hga => by
    rw [transport_gaugeConj_eq (isIrreducible_rep d a) hg one_mem_gaugeGroup (hga.trans hg1.symm)]
    rw [show (fun _ : M => (1 : ℍ[ℝ]))⁻¹ = fun _ => 1 from funext fun _ => inv_one,
      show gaugeConj (fun _ : M => (1 : ℍ[ℝ])) = id by funext u t; simp [gaugeConj]]
    obtain ⟨m, n, φ, R, N⟩ := d.framing a
    rfl
  simp only [Homotopy.IsSolutionSign, hop]
  constructor
  · rintro ⟨g, hmem, bA, c, hm, hn, -, hcc, T₀, hT₀⟩
    have hga : gaugeTransform e g (d.rep a) = d.rep a :=
      (eq_const_of_isFlowLine ((isFlowLine_constantData_iff hf hc _ _ _).1 hmem.2.1)
        fun u hu h0 => hmem.2.2 u hu (by rw [linearizedOperator_constantData hf hc, h0])).2
    obtain ⟨T, hT, hrel⟩ := ((eventually_ge_atTop T₀).and (hglue c hcc)).exists
    have h := hT₀ T hT
    rw [hid g hmem.1 hga, append_eq_of_level_zero ((htr0 _ _ bA).1.trans hm)
      ((htr0 _ _ bA).2.trans hn)] at h
    have hsw : (fun t => Real.smoothTransition (-switchTime (-T) 1 t)) =
        fun t => Real.smoothTransition (-(t - T)) := by
      funext t; congr 1; simp only [switchTime]; ring
    rw [← Cylinder.coe_orientationSubmodule] at h
    simp only [switchOperator, gluedBorder, neg_neg] at hrel
    set f := (d.framing a).transport (shift (-T)) (shift T)
    set f' := (d.framing a).transport (shift T) (shift (-T))
    have hF : ∀ {D : PairPath M → PairPath M} {x y : Border (PairPath M) (PairPath M)},
        relSign D (Cylinder.orientationSubmodule e : Set (PairPath M))
          (Cylinder.orientationSubmodule e) (evalForms M) x y = 1 →
        x.IsFraming D (Cylinder.orientationSubmodule e) (Cylinder.orientationSubmodule e)
            (evalForms M) ∧
          y.IsFraming D (Cylinder.orientationSubmodule e) (Cylinder.orientationSubmodule e)
            (evalForms M) := fun {D x y} hxy => by
      by_contra hne
      rw [relSign, if_neg fun h' => hne ⟨h'.1, h'.2.1⟩] at hxy
      exact zero_ne_one hxy
    have hF0 : f.IsFraming (pathOperator (fun _ => hessian P π (d.rep a))
        fun t => Real.smoothTransition (-switchTime (-T) 0 t))
        (Cylinder.orientationSubmodule e) (Cylinder.orientationSubmodule e) (evalForms M) := by
      by_contra hne
      have := hfr T
      rw [← Cylinder.coe_orientationSubmodule] at this
      exact one_ne_zero (this.eq_zero_left hne)
    obtain ⟨hF1, hF2⟩ := hF hrel
    have h' := transportSign_change_ends (Q0 := evalForms M) h hF0 hF0
      (by rw [hsw]; exact hF1) (by rw [hsw]; exact hF2)
    have hlin : IsLinearMap ℝ fun u : Cylinder.orientationSubmodule e =>
        pathOperator (fun _ => hessian P π (d.rep a))
          (fun t => Real.smoothTransition (-switchTime (-T) 0 t)) (u : PairPath M) :=
      Cylinder.isLinearMap_pathOperator (P := P) (π := π) (A := fun _ => d.rep a) (fun _ => hα) _
        Cylinder.orientationSubmodule_le_smoothPaths
    rw [hsw, hrel, mul_one, SingularInstanton.relSign_self hF0 (zero_mem _) (zero_mem _)
      hlin.map_zero, one_mul, Cylinder.coe_orientationSubmodule] at h'
    exact h'.eq_sign (hfr T)
  · rintro rfl
    set c : Border (PairPath M) (PairPath M) := Border.ofComplex (fun u t => pairI (u t)) 0 0
      Fin.elim0 (fun _ => Fin.elim0) 0
    have hcm : c.m = 0 := rfl
    have hcn : c.n = 0 := rfl
    refine ⟨1, ⟨one_mem_gaugeGroup, ?_, fun u hu h0 => ?_⟩, c, c, hcm, hcn,
      isFraming_of_level_zero hcm hcn ?_, ⟨0, 0, _, _, _, rfl, fun _ _ i => i.elim0,
        isFraming_of_level_zero hcm hcn hcomplex⟩, 0, fun T _ => ?_⟩
    · rw [hg1, isFlowLine_constantData_iff hf hc]
      exact isFlowLine_const P π (hB' ▸ B.2.1)
    · exact eq_zero_of_linearizedOperator_const hα hu
        (by rw [← linearizedOperator_constantData hf hc]; exact h0)
    · rw [show H.linearizedOperator (fun _ => d.rep a) = linearizedOperator P π fun _ => d.rep a
        from funext (linearizedOperator_constantData hf hc _)]
      exact hline
    · rw [hid 1 one_mem_gaugeGroup hg1, append_eq_of_level_zero ((htr0 _ _ c).1.trans hcm)
        ((htr0 _ _ c).2.trans hcn), append_eq_of_level_zero ((htr0 _ _ c).1.trans hcm)
        ((htr0 _ _ c).2.trans hcn)]
      exact hfr T

end FarTopology.InstantonClosed

end
