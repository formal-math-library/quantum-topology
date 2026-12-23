/-
The numbers of monopoles on four-manifolds with long necks, for one metric and one perturbation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionFormula

/-!
# Numbers of monopoles on four-manifolds with long necks

Let a metric and a perturbation be given on both halves of a four-manifold with a long neck, such
that the monopoles on the halves are regular.  Then there are no monopoles of small negative
dimension on the four-manifold, those of dimension zero are regular, and their number is a sum over
the pairs of monopoles on the halves with the same limits on the neck.

## Main result

* `FurtherProofs.MonopoleKnot.IsStretching.eventually_number_eq`: the number of monopoles.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Isomorphisms of the zero space have the sign one. -/
private theorem basisSign_eq_one {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Subsingleton W] (e : V ≃L[ℝ] W) : basisSign e = 1 := by
  have h0 : IsEmpty (Fin (finrank ℝ W)) := by
    rw [finrank_zero_of_subsingleton]
    infer_instance
  have h1 : basisSign e = SignType.sign ((finBasis ℝ W).det
    (((finBasis ℝ V).map e.toLinearEquiv).reindex (finCongr e.finrank_eq))) := rfl
  rw [h1, Basis.det_apply, Matrix.det_isEmpty, sign_one, SignType.coe_one]

/-- The signs without parameters and conditions. -/
private theorem signOf_eq {E F Z Z' Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [TopologicalSpace Z']
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [Subsingleton Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
    [FiniteDimensional ℝ Φ'] [Subsingleton Φ'] {D : Z → E →L[ℝ] F} {D' : Z' → E →L[ℝ] F}
    {o : Orientation D} {o' : Orientation D'} {z : Z} {z' : Z'}
    (h : ∀ {p q : ℕ} (L : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)), o.sign z L = o'.sign z' L)
    {L : Λ × E →L[ℝ] F × Φ} (hz : .fst ℝ F Φ ∘L L ∘L .inr ℝ Λ E = D' z') (hL : L.IsInvertible)
    (e : Λ' ≃L[ℝ] Λ) (f : Φ ≃L[ℝ] Φ') :
    o.signOf z (((ContinuousLinearEquiv.refl ℝ F).prodCongr f : F × Φ →L[ℝ] F × Φ') ∘L L ∘L
      (e.prodCongr (.refl ℝ E) : Λ' × E →L[ℝ] Λ × E)) = o'.signOf z' L := by
  refine (h _).trans ((o'.signOf_comp_equiv hz hL e f).trans ?_)
  rw [basisSign_eq_one, basisSign_eq_one, one_mul, one_mul]

section Change

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {P : S.Family (Unit × Unit)} {Q : S.Family Unit}

/-- Pairs of the only parameter. -/
private def unitProd : Unit ≃L[ℝ] Unit × Unit where
  toFun _ := ((), ())
  invFun _ := ()
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The problem with one parameter as a problem with a pair of parameters. -/
private theorem change_problem (h : Q.AgreesAt () P ((), ())) :
    (P.problem fun _ _ => ((), ())).change unitProd unitProd.symm = Q.problem fun _ _ => () :=
  congrArg₂ (fun m t => (⟨m, t, fun _ _ => ()⟩ : Problem S.theory Unit Unit))
    (funext fun _ => h.1.symm) (funext fun _ => h.2.symm)

variable (h : Q.AgreesAt () P ((), ())) {v : M → PairSpace}
include h

/-- Solutions for a pair of parameters. -/
private theorem isSolution_iff : (Q.problem fun _ _ => ()).IsSolution ((), v) ↔
    (P.problem fun _ _ => ((), ())).IsSolution (((), ()), v) := by
  rw [← change_problem h, Problem.isSolution_change_iff]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Regular solutions for a pair of parameters. -/
private theorem isRegular_iff : (Q.problem fun _ _ => ()).IsRegular ((), v) ↔
    (P.problem fun _ _ => ((), ())).IsRegular (((), ()), v) := by
  rw [← change_problem h, Problem.isRegular_change_iff]

/-- Dimensions for a pair of parameters. -/
private theorem hasDimension {d : ℤ} (hd : (Q.problem fun _ _ => ()).HasDimension ((), v) d) :
    (P.problem fun _ _ => ((), ())).HasDimension (((), ()), v) d := by
  have h1 : (Q.problem fun _ _ => ()).change unitProd.symm unitProd =
      P.problem fun _ _ => ((), ()) := congrArg₂ (fun m t =>
    (⟨m, t, fun _ _ => ((), ())⟩ : Problem S.theory (Unit × Unit) (Unit × Unit)))
      (funext fun _ => h.1) (funext fun _ => h.2)
  obtain ⟨L, hL, hF, rfl⟩ := hd
  exact h1 ▸ ⟨_, Problem.IsLinearization.change (z := (((), ()), v)) unitProd.symm unitProd hL,
    FloerAnalysis.isFredholm_equiv_comp hF (unitProd.symm.prodCongr (.refl ℝ S.theory.bundle.jets))
      ((ContinuousLinearEquiv.refl ℝ (Lp PairSpace 2 T.volume)).prodCongr unitProd)⟩

variable [I.Boundaryless] [T2Space M] {V : Set (M → PairSpace)} {o : Q.Signs V} (ho : o.IsInvariant)
include ho

/-- Equivalent solutions for a pair of parameters have the same signs. -/
private theorem sgn_eq : ∀ w ∈ (P.problem fun _ _ => ((), ())).solutions
    {w | w.2 ∈ V ∧ w.1 ∈ univ ×ˢ univ}, ∀ w' ∈ (P.problem fun _ _ => ((), ())).solutions
      {w | w.2 ∈ V ∧ w.1 ∈ univ ×ˢ univ}, w.1 = w'.1 → IsGaugeEquivalent T w.2 w'.2 →
        (P.problem fun _ _ => ((), ())).IsRegular w →
          (P.problem fun _ _ => ((), ())).IsRegular w' ∧
            o.sgn ((), w.2) ((Q.problem fun _ _ => ()).linearization ((), w.2)) =
              o.sgn ((), w'.2) ((Q.problem fun _ _ => ()).linearization ((), w'.2)) := by
  rintro ⟨⟨⟨⟩, ⟨⟩⟩, v⟩ hv ⟨⟨⟨⟩, ⟨⟩⟩, v'⟩ hv' - h1 h2
  have h3 := ho.sgn_eq (S.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const)
    (z := ((), v)) (w := ((), v')) ⟨(isSolution_iff h).2 hv.1, hv.2.1⟩
      ⟨(isSolution_iff h).2 hv'.1, hv'.2.1⟩ rfl h1 ((isRegular_iff h).2 h2)
  exact ⟨(isRegular_iff h).1 h3.1, h3.2⟩

/-- Numbers for a pair of parameters. -/
private theorem number_eq_count :
    (Q.problem fun _ _ => ()).number {w | w.2 ∈ V ∧ w.1 ∈ univ} o.sgn =
      (P.problem fun _ _ => ((), ())).count {w | w.2 ∈ V ∧ w.1 ∈ univ ×ˢ univ} fun w =>
        o.sgn ((), w.2) ((Q.problem fun _ _ => ()).linearization ((), w.2)) := by
  let A := P.problem fun _ _ => ((), ())
  let e : Unit ≃L[ℝ] Unit × Unit := unitProd
  have h1 {v : M → PairSpace} : (Q.problem fun _ _ => ()).linearization ((), v) =
      Problem.changeOperator e e.symm (A.linearization (((), ()), v)) := by
    rw [← change_problem h]
    by_cases hL : ∃ L, A.IsLinearization (((), ()), v) L
    · obtain ⟨L, hL⟩ := hL
      rw [hL.linearization_eq]
      exact (Problem.IsLinearization.change (z := ((), v)) e e.symm hL).linearization_eq
    · have h2 : ¬∃ L, (A.change e e.symm).IsLinearization ((), v) L := fun ⟨L, h⟩ =>
        hL (((Problem.exists_isLinearization_change_iff e e.symm (p := fun _ => True)).1
          ⟨L, h, trivial⟩).imp fun _ => And.left)
      rw [Problem.linearization, dif_neg h2, Problem.linearization, dif_neg hL]
      rfl
  have h2 : {w : (Unit × Unit) × (M → PairSpace) | w.2 ∈ V ∧ w.1 ∈ univ ×ˢ univ} =
      {w | w.2 ∈ V ∧ w.1.1 ∈ univ} := by simp
  have h3 := sgn_eq h ho
  simp_rw [h1] at h3 ⊢
  rw [h2] at h3 ⊢
  have h4 (g : Unit × (M → PairSpace) → (Unit × S.theory.bundle.jets →L[ℝ]
      Lp PairSpace 2 T.volume × Unit) → ℤ) (K : Set (Unit × (M → PairSpace))) :
      (Q.problem fun _ _ => ()).number K g = (A.change e e.symm).number K g := by
    rw [← change_problem h]
  refine (h4 _ _).trans ?_
  have h5 := Problem.number_change (P := A) e e.symm (s := 1) (K := {w | w.2 ∈ V ∧ w.1.1 ∈ univ})
    (sgn := fun w L => o.sgn ((), w.2) (Problem.changeOperator e e.symm L))
      (sgn' := o.sgn) h3 fun _ _ _ _ _ => (one_mul _).symm
  exact h5.trans (one_mul _)

omit ho [I.Boundaryless] [T2Space M] in
/-- Signs for a pair of parameters. -/
private theorem sgn_eq_sgn {o' : P.Signs V} (hv : ((), v) ∈ Q.solutions V)
    (hv' : (((), ()), v) ∈ P.solutions V)
    (ho : ∀ {p q : ℕ} (L : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)),
      o.sign ⟨((), v), hv⟩ L = o'.sign ⟨(((), ()), v), hv'⟩ L)
    (hr : (P.problem fun _ _ => ((), ())).IsRegular (((), ()), v)) :
    o.sgn ((), v) ((Q.problem fun _ _ => ()).linearization ((), v)) =
      o'.sgn (((), ()), v) ((P.problem fun _ _ => ((), ())).linearization (((), ()), v)) := by
  obtain ⟨L, hL, hi⟩ := hr
  have h1 : (Q.problem fun _ _ => ()).linearization ((), v) =
      Problem.changeOperator unitProd unitProd.symm L := by
    rw [← change_problem h]
    exact (Problem.IsLinearization.change (z := ((), v)) unitProd unitProd.symm hL).linearization_eq
  have h2 : o'.sgn (((), ()), v) L = o'.signOf ⟨(((), ()), v), hv'⟩ L := dif_pos hv'
  rw [h1, hL.linearization_eq, h2]
  exact (dif_pos hv).trans (signOf_eq ho (SpincBundle.Family.fst_comp_eq_fieldOperator hL
    hv.1.isField) hi unitProd unitProd.symm)

end Change

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  [Fintype K] [Fintype κ] [Fintype κ'] {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
  [∀ n, SigmaCompactSpace (M n)] [∀ n, T2Space (M n)]
  {T : ∀ n, MetricFrame I (M n) 4} {S : ∀ n, SpincBundle (T n)}
  {r : ℕ → ℝ} {X : ∀ n, LongNeck T' s T'' s' (T n) (r n)}
  {W : ∀ n, (S n).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {P : ∀ n, (S n).Family (Unit × Unit)}
  {P' : S'.Family Unit} {P'' : S''.Family Unit} {Q : ∀ n, (S n).Family Unit}
  {c : ∀ k, (N₁ k).CriticalClass} {c' : ∀ k, (N₂ k).CriticalClass}
  (hE : finrank ℝ E = 4)
  (hX : IsStretching atTop X W' W'' W P P' P'' (fun _ _ _ => ((), ())) (fun _ _ => ())
    fun _ _ => ())
  (h' : P'.IsRegularOver W' (fun _ _ => ()) univ 0)
  (h'' : P''.IsRegularOver W'' (fun _ _ => ()) univ 0)
  (hQ : ∀ n, (Q n).AgreesAt () (P n) ((), ()))
include hE hX h' h'' hQ

/-- **Monopoles on long necks** of small negative dimension do not exist, and those of dimension
zero are regular. -/
theorem IsStretching.eventually_isRegular_of_agreesAt (D : ℤ) :
    ∀ᶠ n in atTop, ∀ (c : ∀ k, (N₁ k).CriticalClass) (c' : ∀ k, (N₂ k).CriticalClass),
      ∀ d ∈ Icc D 0, ∀ w ∈ ((Q n).problem fun _ _ => ()).solutions ((W n).ofDimension
        ((Q n).problem fun _ _ => ()) (fun | .inl k => c k | .inr k => c' k) d),
          ((Q n).problem fun _ _ => ()).IsRegular w := by
  filter_upwards [hX.eventually_isRegular_mem hE h' h'' D] with n hn c c' d hd w hw
  have h1 : (((), ()), w.2) ∈ ((P n).problem fun _ _ => ((), ())).solutions ((W n).ofDimension
      ((P n).problem fun _ _ => ((), ())) (fun | .inl k => c k | .inr k => c' k) d) := by
    exact ⟨(isSolution_iff (hQ n)).1 hw.1, hw.2.1, hasDimension (hQ n) hw.2.2⟩
  exact (isRegular_iff (hQ n)).2 (hn c c' d hd _ h1 (by simp)).1

/-- **The number of monopoles on long necks** is a sum over the pairs of monopoles on the halves. -/
theorem IsStretching.eventually_number_eq {γ : Type*} [Fintype γ]
    {z : γ → (Unit × (L → PairSpace)) × (Unit × (R → PairSpace))}
    (hz : IsPairSystem W' W'' (P'.problem fun _ _ => ()) (P''.problem fun _ _ => ()) univ univ
      c c' z)
    {V : ∀ n, Set (M n → PairSpace)}
    (hV : ∀ n, V n = withLimits (W n).toEnd fun | .inl k => c k | .inr k => c' k)
    {o : ∀ n, (Q n).Signs (V n)} (ho : ∀ n, (o n).IsInvariant) {o' : ∀ n, (P n).Signs (V n)}
    (ho' : ∀ n v (hv : ((), v) ∈ (Q n).solutions (V n))
      (hv' : (((), ()), v) ∈ (P n).solutions (V n)) {p q : ℕ}
      (L : (S n).pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 (T n).volume × (Fin q → ℝ)),
        (o n).sign ⟨((), v), hv⟩ L = (o' n).sign ⟨(((), ()), v), hv'⟩ L) {a : γ → ℤ}
    (ha : ∀ j (y : ∀ n, (Unit × Unit) × (M n → PairSpace)), (∀ᶠ n in atTop,
      y n ∈ ((P n).problem fun _ _ => ((), ())).solutions {w | w.2 ∈ V n} ∧
        ((P n).problem fun _ _ => ((), ())).IsRegular (y n) ∧ (S n).pairs.IsBounded (y n).2) →
      (∀ e > 0, ∀ᶠ n in atTop, (S n).IsWithin e (y n).2 ((X n).glue (z j).1.2 (z j).2.2)) →
        ∀ᶠ n in atTop, (o' n).sgn (y n)
          (((P n).problem fun _ _ => ((), ())).linearization (y n)) = a j) :
    ∀ᶠ n in atTop, ((Q n).problem fun _ _ => ()).number {w | w.2 ∈ V n ∧ w.1 ∈ univ} (o n).sgn =
      ∑ j, a j := by
  obtain rfl : V = fun n => withLimits (W n).toEnd fun | .inl k => c k | .inr k => c' k := funext hV
  obtain ⟨y, hyz, hy, hcount⟩ := hX.exists_solutions hE h' h'' hz
  filter_upwards [hcount _ (.of_forall fun n => sgn_eq (hQ n) (ho n)), hy, eventually_all.2 fun j =>
    ha j (y j) (hy.mono fun n hn => ⟨⟨(hn j).1.1, (hn j).1.2.1⟩, (hn j).2⟩)
      fun e he => (hyz j e he).mono fun n hn => hn.2] with n h1 h2 h3
  refine (number_eq_count (hQ n) (ho n)).trans (h1.trans (Finset.sum_congr rfl fun j _ => ?_))
  exact (sgn_eq_sgn (o := o n) (o' := o' n) (hQ n)
    ⟨(isSolution_iff (hQ n)).2 (h2 j).1.1, (h2 j).1.2.1⟩
    ⟨⟨(h2 j).1.1.isField, (h2 j).1.1.equation_eq_zero, rfl⟩, (h2 j).1.2.1⟩ (ho' n _ _ _)
      (h2 j).2.1).trans (h3 j)

end FurtherProofs.MonopoleKnot
