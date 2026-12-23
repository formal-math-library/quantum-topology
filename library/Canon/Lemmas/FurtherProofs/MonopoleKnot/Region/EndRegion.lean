/-
A clock far out on an end of a cobordism, for monopoles in a region.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.EndPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.ChainMaps

/-!
# A clock at an end, in a region

A clock of trajectories may be read far out on an end of a cobordism.  The monopoles in a region of
the cobordism for which it shows zero are then pairs of a trajectory with this clock and a monopole
in the region.  So their numbers are those of the composite of two maps.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.lateClockSign`: the sign of a clock at the
  second end.

## Main results

In the namespace `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsRegion`:

* `exists_eventually_clockEntries_eq`: a clock at the first end.
* `eventually_clockEntries_eq_inr`: a clock at the second end.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory Module
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The coordinates of the parameters: the values of the two regions. -/
private abbrev parameters : ((Unit × ℝ) × Unit × ℝ) ≃L[ℝ] (Unit × ℝ) × ℝ :=
  (ContinuousLinearEquiv.prodComm ℝ (Unit × ℝ) (Unit × ℝ)).trans
    ((ContinuousLinearEquiv.refl ℝ (Unit × ℝ)).prodCongr (.uniqueProd ℝ ℝ Unit))

/-- The coordinates of the conditions: a clock and the two regions. -/
private abbrev conditions : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (Unit × ℝ) × ℝ × ℝ :=
  (ContinuousLinearEquiv.prodComm ℝ (ℝ × ℝ) ℝ).trans
    ((ContinuousLinearEquiv.uniqueProd ℝ ℝ Unit).symm.prodCongr (.refl ℝ (ℝ × ℝ)))

/-- The sign of the coordinates. -/
private def coordinateSign : ℤ := basisSign parameters * basisSign conditions *
  (lastSign (Unit × ℝ) * lastSign (ℝ × ℝ) * (lastSign Unit * lastSign ℝ))

private theorem isUnit_coordinateSign : IsUnit coordinateSign := by
  have h1 {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (e : V ≃L[ℝ] W) :
      IsUnit (basisSign e) := .of_mul_eq_one _ (basisSign_mul_self e)
  have h2 (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
      IsUnit (lastSign V) := Int.isUnit_iff.2 (lastSign_eq V)
  exact ((h1 _).mul (h1 _)).mul (((h2 _).mul (h2 _)).mul ((h2 _).mul (h2 _)))

/-- The sign of a pair of a monopole and a trajectory with two parameters, at an end. -/
private def pairSign (k : Unit ⊕ Unit) : ℤ :=
  gluedSign (Unit × ℝ) (Unit × ℝ) (Unit × ℝ) (ℝ × ℝ) *
    if 0 < Sum.elim (fun _ => (-1 : ℝ)) (fun _ => 1) k then
      (-1) ^ ((finrank ℝ (ℝ × ℝ) + 1) * (finrank ℝ (Unit × ℝ) + finrank ℝ (Unit × ℝ))) else 1

/-- The sign of a clock that is read far out on an end. -/
private def clockSign (k : Unit ⊕ Unit) : ℤ :=
  coordinateSign * pairSign k * (-(lastSign Unit * lastSign ℝ) * -(lastSign Unit * lastSign Unit))

private theorem isUnit_clockSign (k : Unit ⊕ Unit) : IsUnit (clockSign k) := by
  have h2 (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
      IsUnit (lastSign V) := Int.isUnit_iff.2 (lastSign_eq V)
  have hg : IsUnit (pairSign k) := by
    refine (((IsUnit.of_mul_eq_one _ productSign_mul_self).mul
      (.of_mul_eq_one _ productSign_mul_self)).mul (isUnit_one.neg.pow _)).mul ?_
    split_ifs
    exacts [isUnit_one.neg.pow _, isUnit_one]
  exact (isUnit_coordinateSign.mul hg).mul
    (((h2 _).mul (h2 _)).neg.mul ((h2 _).mul (h2 _)).neg)

/-- **The sign of a clock at the second end** of a cobordism, for all cobordisms and clocks. -/
def SpincBundle.Continuation.lateClockSign : ℤˣ :=
  (isUnit_clockSign (.inr ())).unit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {N N' : CountedDatum} {V : S.Continuation N N'} {P : S.Family Unit}

omit [SigmaCompactSpace M] in
/-- **The number of monopoles with a clock in two regions**, if the values of the regions are
parameters. -/
private theorem number_withValues {K : Set (M → PairSpace)} {o : P.Signs K}
    {o₁ : (P.constant (Unit × ℝ)).Signs K}
    {o₂ : ((P.constant (Unit × ℝ)).comp (f := Prod.fst) (contDiff_fst (F := ℝ))).Signs K}
    (ho₁ : ∀ l v (hv : (l, v) ∈ (P.constant (Unit × ℝ)).solutions K) (hv' : ((), v) ∈ P.solutions K)
      {p q : ℕ} (A : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)),
      o₁.sign ⟨(l, v), hv⟩ A = o.sign ⟨((), v), hv'⟩ A)
    (ho₂ : ∀ l t v (hv : ((l, t), v) ∈
      ((P.constant (Unit × ℝ)).comp (f := Prod.fst) (contDiff_fst (F := ℝ))).solutions K)
      (hv' : (l, v) ∈ (P.constant (Unit × ℝ)).solutions K) {p q : ℕ}
      (A : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)),
      o₂.sign ⟨((l, t), v), hv⟩ A = o₁.sign ⟨(l, v), hv'⟩ A)
    (ho : o.IsInvariant) (ho₁' : o₁.IsInvariant) (ho₂' : o₂.IsInvariant)
    {h b e c : (M → PairSpace) → ℝ} (hh : S.theory.IsCondition fun _ : Unit => h)
    (hb : S.theory.IsCondition fun _ : Unit => b) (he : S.theory.IsCondition fun _ : Unit => e)
    (hc : ∀ v, c v < 0 ↔ b v < 0 ∧ e v < 0) {φ φ₀ : Unit × ℝ → ℝ}
    (hφ : ∀ v, φ ((), b v) < 0 ↔ b v < 0) (hφ₀ : ∀ v, φ₀ ((), e v) < 0 ↔ e v < 0) :
    ((P.constant (Unit × ℝ)).withParameter.problem fun l v =>
      (((), e v - l.1.2), (h v, b v - l.2.2))).number
        {z | z.2 ∈ K ∧ z.1 ∈ {l | φ₀ l < 0} ×ˢ {l | φ l < 0}}
          (SpincBundle.Family.Signs.change o₂ parameters).sgn =
      coordinateSign * (P.problem fun _ => h).number {z | z.2 ∈ K ∧ c z.2 < 0} o.sgn := by
  have h1 := SpincBundle.Family.number_withParameter (P := P) (fun l t v => ho₁ (l, t) v) ho hh hb
    (K₁ := {z | z.2 ∈ K ∧ c z.2 < 0}) (fun z hz => hz.1)
    (K₂ := {z | z.2 ∈ K ∧ φ z.1 < 0 ∧ e z.2 < 0})
    fun z => and_congr_right' (by simp only [hφ, hc])
  have hC := isCondition_withValue hh hb
  have he' : S.theory.IsCondition fun _ : Unit × ℝ => e := he.precomp (contDiff_const (c := ()))
  have h2 := SpincBundle.Family.number_withParameter (P := P.constant (Unit × ℝ)) ho₂ ho₁' hC he'
    (K₁ := {z | z.2 ∈ K ∧ φ z.1 < 0 ∧ e z.2 < 0}) (fun z hz => hz.1)
    (K₂ := {z | z.2 ∈ K ∧ z.1 ∈ {l : (Unit × ℝ) × ℝ | φ l.1 < 0 ∧ φ₀ ((), l.2) < 0}})
    fun z => and_congr_right' (and_congr_right' (hφ₀ z.2))
  have h3 := ho₂'.number_change (C := fun l v => ((h v, b v - l.1.2), e v - l.2))
    ((hC.precomp contDiff_fst).prodMk ((he'.precomp contDiff_fst).comp
      (f := fun y : ((Unit × ℝ) × ℝ) × ℝ => y.2 - y.1.2) (by fun_prop))) parameters conditions
      (U := {l | φ l.1 < 0 ∧ φ₀ ((), l.2) < 0})
  have h4 : {z : ((Unit × ℝ) × Unit × ℝ) × (M → PairSpace) | z.2 ∈ K ∧
      z.1 ∈ {l | φ₀ l < 0} ×ˢ {l | φ l < 0}} = {z | z.2 ∈ K ∧
        parameters z.1 ∈ {l : (Unit × ℝ) × ℝ | φ l.1 < 0 ∧ φ₀ ((), l.2) < 0}} :=
    Set.ext fun z => and_congr_right' and_comm
  rw [h4]
  refine h3.trans ((congrArg (_ * ·) (h2.trans (congrArg (_ * ·) h1))).trans ?_)
  rw [coordinateSign]
  ring

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- **Monopoles with a clock in two regions** have the same dimension if the values of the regions
are parameters, and those which are regular with the parameters are regular. -/
private theorem hasDimension_withValues {h b e : (M → PairSpace) → ℝ}
    (hb : S.theory.IsCondition fun _ : Unit => b) (he : S.theory.IsCondition fun _ : Unit => e)
    {v : M → PairSpace} (hv : (P.problem fun _ => h).IsSolution ((), v)) {d : ℤ}
    (hd : (P.problem fun _ => h).HasDimension ((), v) d) :
    let Q := (P.constant (Unit × ℝ)).withParameter.problem fun l v =>
      (((), e v - l.1.2), (h v, b v - l.2.2))
    let z := ((((), e v), ((), b v)), v)
    Q.IsSolution z ∧ Q.HasDimension z d ∧
      (Q.IsRegular z → (P.problem fun _ => h).IsRegular ((), v)) := by
  have he' : S.theory.IsCondition fun _ : Unit × ℝ => e := he.precomp (contDiff_const (c := ()))
  let Q := ((P.problem fun _ => h).withValue fun _ => b).withValue fun _ => e
  have h1 : Q.HasDimension ((((), b v), e v), v) d :=
    (Problem.hasDimension_withValue_iff he' hv.isField).2
      ((Problem.hasDimension_withValue_iff hb hv.isField).2 hd)
  have h2 : (Q.change parameters conditions).change parameters.symm conditions.symm = Q := rfl
  rw [← h2] at h1
  refine ⟨(Problem.isSolution_change_iff (P := Q) parameters conditions).2
    (Problem.isSolution_withValue_iff.2 ⟨Problem.isSolution_withValue_iff.2 ⟨hv, rfl⟩, rfl⟩),
      h1.of_change, fun h => ?_⟩
  have h3 := (Problem.isRegular_change_iff (P := Q) (z := ((((), e v), ((), b v)), v)) parameters
    conditions).1 h
  exact (Problem.isRegular_withValue_iff hb hv.isField).1
    ((Problem.isRegular_withValue_iff he' hv.isField).1 h3)

/-- A matrix with the entries of a multiple of a linear map. -/
private theorem mapOfMatrix_eq_smul {α β : Type*} [Finite β] {z : α → β → ℤ}
    {L : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)} {e : ℤ} (h : ∀ a b, z a b = e * L (.single a 1) b) :
    mapOfMatrix z = e • L :=
  Finsupp.lhom_ext' fun a => LinearMap.ext_ring (Finsupp.ext fun b =>
    (mapOfMatrix_single_apply ..).trans ((one_mul _).trans (h a b)))

namespace SpincBundle.Continuation

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] in
/-- The numbers of pairs of a monopole and a trajectory at an end, with common factors. -/
private theorem lossNumber_smul {k : Unit ⊕ Unit} {v w : ℤ}
    {n : ∀ k, (slices N N' k).CriticalClass → (slices N N' k).CriticalClass → ℤ}
    {m : (∀ k, (slices N N' k).CriticalClass) → ℤ} {x : ∀ k, (slices N N' k).CriticalClass} :
    V.lossNumber (fun _ => 0) parity (fun k s t => v * n k s t) (fun y => w * m y) x k =
      v * w * V.lossNumber (fun _ => 0) parity n m x k := by
  rw [Ends.lossNumber, Ends.lossNumber, ← smul_eq_mul (v * w), smul_finsum]
  refine finsum_congr fun s => ?_
  rw [smul_eq_mul]
  split_ifs <;> ring

/-- **A clock at an end, in a region**, for both ends. -/
private theorem IsRegion.eventually_number_eq (hE : finrank ℝ E = 4)
    {e : (M → PairSpace) → ℝ} (he : V.IsRegion P e) (k : Unit ⊕ Unit) :
    let hP := he.isRegularOver.hasRegularEnds.toIsCylindrical
    ∀ {h b : (ℝ × (slices N N' k).Slice → PairSpace) → ℝ} {r : ℝ}, (∀ u, r < b u) →
      (∀ φ : Unit × ℝ → ℝ, ContDiff ℝ ∞ φ → IsCompact {l | φ l ≤ 1} →
        (∀ u, φ ((), b u) = 0 → b u = 0) → ((slices N N' k).family (Unit × ℝ)).IsRegularOver
          (slices N N' k).cylinder (fun l u => (h u, b u - l.2)) {l | φ l < 0} 1) →
      ∀ {n : ∀ k, (slices N N' k).CriticalClass → (slices N N' k).CriticalClass → ℤ},
      (∀ {U : Set (Unit × ℝ)}, (∀ u, ((), b u) ∈ U ↔ b u < 0) → ∀ s t,
        (((slices N N' k).family (Unit × ℝ)).problem fun l u => (h u, b u - l.2)).number
          {u | u.2 ∈ withLimits (slices N N' k).cylinder.toEnd (SliceDatum.limits s t) ∧ u.1 ∈ U}
            ((endSigns N N' k).signs.withParameter (SliceDatum.limits s t)).sgn =
          -(lastSign Unit * lastSign ℝ) * n k s t) →
      ∀ {h' b' c : ℝ → (M → PairSpace) → ℝ}, (∀ R > 0, S.theory.IsCondition fun _ : Unit => h' R) →
      (∀ R > 0, S.theory.IsCondition fun _ : Unit => b' R) →
      (∀ R > 0, ∀ v u, (∀ p : ℝ × (slices N N' k).Slice,
        0 ≤ Sum.elim (fun _ => -1) (fun _ => 1) k * p.1 →
          v ((Ends.toEnd V k).map (p.1 + Sum.elim (fun _ => -1) (fun _ => 1) k * R, p.2)) = u p) →
            h' R v = h u ∧ b' R v = b u) →
      (∀ R > 0, ∀ v, c R v < 0 ↔ b' R v < 0 ∧ e v < 0) →
      ∀ᶠ R in atTop, (∀ x v, ((), v) ∈ (P.problem fun _ => h' R).solutions
        (Ends.ofDimension V (P.problem fun _ => h' R) x 0) → c R v < 0 →
          (P.problem fun _ => h' R).IsRegular ((), v)) ∧ ∀ x, (P.problem fun _ => h' R).number
            {z | z.2 ∈ withLimits (Ends.toEnd V) x ∧ c R z.2 < 0} (V.signs.signs hP x).sgn =
              clockSign k * V.lossNumber (fun _ => 0) parity n (fun y =>
                (P.problem fun _ _ => ()).number {z | z.2 ∈ withLimits (Ends.toEnd V) y ∧
                  e z.2 < 0} (V.signs.signs hP y).sgn) x k := by
  intro hP' h b r hr hN n hn h' b' c hh' hb' h1 hc
  have hP := he.isRegularOver.hasRegularEnds
  have hP0 := hP.toIsCylindrical
  have hu {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
      S.theory.IsCondition fun (_ : Λ) (_ : M → PairSpace) => () :=
    S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const
  have hP1 : (P.constant (Unit × ℝ)).IsCylindrical V := (hP.comp contDiff_const hu).toIsCylindrical
  have hP2 : ((P.constant (Unit × ℝ)).comp (f := Prod.fst) (contDiff_fst (F := ℝ))).IsCylindrical
    V := (hP.comp (contDiff_const (E := (Unit × ℝ) × ℝ)) hu).toIsCylindrical
  obtain ⟨r₀, hr₀⟩ := he.exists_lt
  obtain ⟨φ₀, hφ₀, hφc₀, hφr₀⟩ := exists_border r₀
  have h0 := he.isRegularOver_withValue hφ₀.continuous hφc₀ fun v => (hφr₀ _ (hr₀ v)).2
  obtain ⟨φ, hφ, hφc, hφr⟩ := exists_border r
  have h3 := hN φ hφ hφc fun v => (hφr _ (hr v)).2
  have h4 := (V.signs.isCoherent hP1).eventually_number_eq (k := k)
    (o' := fun x => Family.Signs.change (V.signs.signs hP2 x) parameters)
    (fun x l v hv hv' p q A => V.signs.sign_eq hP2 hP1 ⟨rfl, rfl⟩ x _ hv' A)
    (h0.of_withLimits zero_le_one h0.hasRegularEnds fun x => ⟨x, rfl⟩)
    (fun x => ((V.signs.isCoherent hP2).isInvariant x).change _) hE
    (by
      rcases k with k | k
      exacts [N.isCoherent_normalSigns.isInvariant, N'.isCoherent_normalSigns.isInvariant])
    (h3.of_withLimits zero_le_one h3.hasRegularEnds fun x => ⟨x, rfl⟩)
    (C := fun R l v => (h' R v, b' R v - l.2))
    (fun R hR => isCondition_withValue (hh' R hR) (hb' R hR)) (fun R hR l v u hu => ?_)
    (hn (U := {l | φ l < 0}) fun v => (hφr _ (hr v)).1)
  · have hb {R} (hR : 0 < R) (v : M → PairSpace) : r < b' R v :=
      (hr _).trans_eq (h1 R hR v _ fun _ _ => rfl).2.symm
    have h5 (x) := Family.number_withValue (U := {l | φ₀ l < 0})
      (o := V.signs.signs hP0 x) (o' := V.signs.signs hP1 x)
      (fun l v hv hv' p q A => V.signs.sign_eq hP1 hP0 ⟨rfl, rfl⟩ _ hv hv' A)
      ((V.signs.isCoherent hP0).isInvariant _) hu he.isCondition fun v => (hφr₀ _ (hr₀ v)).1
    filter_upwards [h4, eventually_gt_atTop 0] with R h4 hR
    refine ⟨fun x v hv hcv => ?_, fun x => ?_⟩
    · obtain ⟨h6, h7, h8⟩ := hasDimension_withValues (hb' R hR) he.isCondition hv.1 hv.2.2
      have h9 := (hc R hR v).1 hcv
      exact h8 (h4.1 x 0 (by simp) _ ⟨h6, hv.2.1, h7⟩
        ⟨subset_closure ((hφr₀ _ (hr₀ v)).1.2 h9.2), subset_closure ((hφr _ (hb hR v)).1.2 h9.1)⟩).1
    have h6 := (number_withValues (o := V.signs.signs hP0 x)
      (o₁ := V.signs.signs hP1 x) (o₂ := V.signs.signs hP2 x)
        (fun l v hv hv' p q A => V.signs.sign_eq hP1 hP0 ⟨rfl, rfl⟩ _ hv hv' A)
        (fun l t v hv hv' p q A => V.signs.sign_eq hP2 hP1 ⟨rfl, rfl⟩ _ hv hv' A)
        ((V.signs.isCoherent hP0).isInvariant _) ((V.signs.isCoherent hP1).isInvariant _)
        ((V.signs.isCoherent hP2).isInvariant _) (hh' R hR) (hb' R hR) he.isCondition (hc R hR)
        (fun v => (hφr _ (hb hR v)).1) fun v => (hφr₀ _ (hr₀ v)).1).symm.trans ((h4.2 x).trans
          (congrArg (fun m => pairSign k * V.lossNumber (fun _ => 0) parity
            (fun k s t => -(lastSign Unit * lastSign ℝ) * n k s t) m x k) (funext h5)))
    have h7 := congrArg (coordinateSign * ·) (h6.trans (congrArg (pairSign k * ·) lossNumber_smul))
    beta_reduce at h7
    rw [← mul_assoc, Int.isUnit_mul_self isUnit_coordinateSign, one_mul] at h7
    rw [h7, clockSign]
    ring
  · obtain ⟨h3, h4⟩ := h1 R hR v u hu
    rw [h3, h4]

/-- **A clock at an end, in a region.**  Far out on the first end a clock shows zero on pairs of a
trajectory and a monopole in the region `e < 0`.  These monopoles are regular. -/
theorem IsRegion.exists_eventually_clockEntries_eq (hE : finrank ℝ E = 4)
    {e : (M → PairSpace) → ℝ} (he : V.IsRegion P e) : ∃ χ : ℤˣ,
    ∀ {h b : (ℝ × N.Slice → PairSpace) → ℝ}, N.IsClock h b →
      ∀ {h' b' c : ℝ → (M → PairSpace) → ℝ}, (∀ R > 0, S.theory.IsCondition fun _ : Unit => h' R) →
      (∀ R > 0, S.theory.IsCondition fun _ : Unit => b' R) →
      (∀ R > 0, ∀ v u, (∀ p : ℝ × N.Slice, p.1 ≤ 0 →
        v ((Ends.toEnd V (.inl ())).map (p.1 - R, p.2)) = u p) → h' R v = h u ∧ b' R v = b u) →
      (∀ R > 0, ∀ v, c R v < 0 ↔ b' R v < 0 ∧ e v < 0) →
      ∀ᶠ R in atTop, (∀ x v, ((), v) ∈ (P.problem fun _ => h' R).solutions
          (Ends.ofDimension V (P.problem fun _ => h' R) x 0) → c R v < 0 →
            (P.problem fun _ => h' R).IsRegular ((), v)) ∧
        let hP := he.isRegularOver.hasRegularEnds.toIsCylindrical
        mapOfMatrix (V.clockEntries hP (h' R) (c R)) = (χ : ℤ) •
          mapOfMatrix (V.clockEntries hP (fun _ => ()) e) ∘ₗ mapOfMatrix (N.clockEntries h b) := by
  refine ⟨(isUnit_clockSign (.inl ())).unit, fun {h b} hN {h' b' c} hh' hb' h1 hc => ?_⟩
  have := N'.isRegular.finite_criticalClass
  obtain ⟨r, hr⟩ := hN.exists_lt
  let n (k) : (slices N N' k).CriticalClass → (slices N N' k).CriticalClass → ℤ :=
    Sum.rec (fun _ => N.clockEntries h b) (fun _ _ _ => 0) k
  filter_upwards [he.eventually_number_eq hE (.inl ()) hr (fun φ hφ hφc =>
    hN.isRegularOver hφ.continuous hφc) (n := n) hN.number_eq hh' hb' (fun R hR v u hu =>
      h1 R hR v u fun p hp => Eq.trans (congrArg (fun t =>
        v ((Ends.toEnd V (.inl ())).map (t, p.2))) (show p.1 - R = p.1 + -1 * R by ring))
          (hu p (show (0 : ℝ) ≤ -1 * p.1 by linarith))) hc] with R hR
  exact ⟨hR.1, mapOfMatrix_eq_smul fun a c₀ =>
    (hR.2 (limits a c₀)).trans (congrArg (_ * ·) (lossNumber_inl ..))⟩

/-- **A clock at the second end, in a region.**  Far out on this end a clock shows zero on pairs of
a monopole in the region `e < 0` and a trajectory.  These monopoles are regular. -/
theorem IsRegion.eventually_clockEntries_eq_inr (hE : finrank ℝ E = 4)
    {e : (M → PairSpace) → ℝ} (he : V.IsRegion P e) {h b : (ℝ × N'.Slice → PairSpace) → ℝ}
    (hN : N'.IsClock h b) {h' b' c : ℝ → (M → PairSpace) → ℝ}
    (hh' : ∀ R > 0, S.theory.IsCondition fun _ : Unit => h' R)
    (hb' : ∀ R > 0, S.theory.IsCondition fun _ : Unit => b' R)
    (h1 : ∀ R > 0, ∀ v u, (∀ p : ℝ × N'.Slice, 0 ≤ p.1 →
      v ((Ends.toEnd V (.inr ())).map (p.1 + R, p.2)) = u p) → h' R v = h u ∧ b' R v = b u)
    (hc : ∀ R > 0, ∀ v, c R v < 0 ↔ b' R v < 0 ∧ e v < 0) :
    ∀ᶠ R in atTop, (∀ x v, ((), v) ∈ (P.problem fun _ => h' R).solutions
        (Ends.ofDimension V (P.problem fun _ => h' R) x 0) → c R v < 0 →
          (P.problem fun _ => h' R).IsRegular ((), v)) ∧
      let hP := he.isRegularOver.hasRegularEnds.toIsCylindrical
      mapOfMatrix (V.clockEntries hP (h' R) (c R)) = (lateClockSign : ℤ) •
        mapOfMatrix (N'.clockEntries h b) ∘ₗ mapOfMatrix (V.clockEntries hP (fun _ => ()) e) := by
  have := N'.isRegular.finite_criticalClass
  obtain ⟨r, hr⟩ := hN.exists_lt
  let n (k) : (slices N N' k).CriticalClass → (slices N N' k).CriticalClass → ℤ :=
    Sum.rec (fun _ _ _ => 0) (fun _ => N'.clockEntries h b) k
  filter_upwards [he.eventually_number_eq hE (.inr ()) hr (fun φ hφ hφc =>
    hN.isRegularOver hφ.continuous hφc) (n := n) hN.number_eq hh' hb' (fun R hR v u hu =>
      h1 R hR v u fun p hp => Eq.trans (congrArg (fun t =>
        v ((Ends.toEnd V (.inr ())).map (t, p.2))) (show p.1 + R = p.1 + 1 * R by ring))
          (hu p (show (0 : ℝ) ≤ 1 * p.1 by linarith))) hc] with R hR
  exact ⟨hR.1, mapOfMatrix_eq_smul fun a c₀ =>
    (hR.2 (limits a c₀)).trans (congrArg (_ * ·) (lossNumber_inr ..))⟩

end SpincBundle.Continuation

end FurtherProofs.MonopoleKnot
