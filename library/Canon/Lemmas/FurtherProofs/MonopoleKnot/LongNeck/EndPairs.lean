/-
Pairs of a monopole on a four-manifold and a trajectory far out on an end.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.EndNumbers
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.EndStretching
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.OuterEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.ProductNumber
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CylinderParameter

/-!
# Pairs far out on an end

Conditions on the pairs on a cylinder are imposed far out on an end of a four-manifold, with a
further parameter.  The monopoles of dimension zero which satisfy them are glued from a monopole on
the four-manifold and a trajectory with the conditions.  The far part of the end is a long neck
between the four-manifold and a cylinder, so the sum formula for long necks gives their number.  The
monopoles on the four-manifold may have conditions and parameters, too.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsCoherent.eventually_number_eq`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (lateTime lateTime_nonpos)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The sum over the classes on a neck. -/
private theorem finsum_eq_mul {X : Type*} {e : ℤ} {F : (Unit → X) → ℤ} {G : X → ℤ}
    (hF : ∀ t, F t = e * G (t ())) : ∑ᶠ t, F t = e * ∑ᶠ s, G s := by
  rw [← smul_eq_mul, smul_finsum, ← finsum_comp_equiv (Equiv.funUnique Unit X)]
  exact finsum_congr hF

/-- A term of the sum over the classes on a neck. -/
private theorem term_eq {e c m m' n n' : ℤ} (hm : m' = m) (hn : n' = n) :
    e * c * (m' * n') = e * (c * n * m) := by
  rw [hm, hn]
  ring

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

open SliceDatum in
/-- The trajectories on an attached cylinder are counted as on the cylinder. -/
private theorem number_attached {D : SliceDatum} {δ : ℝ} (hδ : δ * δ = 1) {o : D.Signs}
    {C : Unit × ℝ → (ℝ × D.Slice → PairSpace) → Φ} {U : Set (Unit × ℝ)}
    {n : D.CriticalClass → D.CriticalClass → ℤ}
    (hn : ∀ s t, ((D.family (Unit × ℝ)).problem C).number
      {u | u.2 ∈ withLimits D.cylinder.toEnd (limits s t) ∧ u.1 ∈ U}
        (o.withParameter (limits s t)).sgn = n s t) (s t : D.CriticalClass) :
    ((D.family (Unit × ℝ)).problem C).number
      {u | u.2 ∈ withLimits (D.attached hδ).toEnd (Sum.rec (fun _ => s) fun _ => t) ∧ u.1 ∈ U}
      (D.attachedSigns hδ o.withParameter (Sum.rec (fun _ => s) fun _ => t)).sgn =
        if 0 < δ then n s t else n t s := by
  refine (SpincBundle.Family.number_mono (U := U) ((D.attached_eq hδ).2 _)).trans ?_
  by_cases h0 : 0 < δ
  · rw [if_pos h0, ← hn s t]
    refine congrArg (fun y => ((D.family (Unit × ℝ)).problem C).number
      {u | u.2 ∈ withLimits D.cylinder.toEnd y ∧ u.1 ∈ U} (o.withParameter y).sgn) ?_
    exact (if_pos h0).trans (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  · rw [if_neg h0, ← hn t s]
    refine congrArg (fun y => ((D.family (Unit × ℝ)).problem C).number
      {u | u.2 ∈ withLimits D.cylinder.toEnd y ∧ u.1 ∈ U} (o.withParameter y).sgn) ?_
    exact (if_neg h0).trans (funext (Sum.rec (fun _ => rfl) fun _ => rfl))

namespace SpincBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {k : κ} {Λ Ψ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
  [FiniteDimensional ℝ Ψ] {P : S.Family Λ} {C₀ : Λ → (M → PairSpace) → Ψ} {U₀ : Set Λ}

/-- The family `P` with a further parameter, on which it does not depend. -/
abbrev Family.withParameter (P : S.Family Λ) : S.Family (Λ × Unit × ℝ) :=
  P.comp (f := Prod.fst) (contDiff_fst (E := Λ) (F := Unit × ℝ))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [FiniteDimensional ℝ Λ] in
/-- The linearised equations do not depend on the further parameter. -/
private theorem fieldOperator_withParameter (P : S.Family Λ) (l : Λ × Unit × ℝ)
    (v : M → PairSpace) : (P.withParameter.problem fun _ _ => ()).fieldOperator (l, v) =
      (P.problem fun _ _ => ()).fieldOperator (l.1, v) :=
  (Problem.fieldOperator_change (z := (l, v))
    (P := (P.comp (f := Prod.fst) (contDiff_fst (E := Λ) (F := ℝ))).problem fun _ _ => ())
    ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr (.uniqueProd ℝ ℝ Unit)) (.refl ℝ Unit)).trans
      (Problem.AgreesNear.fieldOperator_eq (.of_forall fun _ => ⟨rfl, rfl, rfl⟩))

namespace Ends

variable [T2Space M] [I.Boundaryless] [SigmaCompactSpace M] [Fintype κ] {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
  {o : ∀ x, P.Signs (withLimits W.toEnd x)}
  {o' : ∀ x, P.withParameter.Signs (withLimits W.toEnd x)}
  (ho : W.IsCoherent r d o₀ P o)
  (ho' : ∀ x l v (hv : (l, v) ∈ P.withParameter.solutions (withLimits W.toEnd x))
    (hv' : (l.1, v) ∈ P.solutions (withLimits W.toEnd x)) {p q : ℕ}
    (A : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)),
    (o' x).sign ⟨(l, v), hv⟩ A = (o x).sign ⟨(l.1, v), hv'⟩ A)
include ho ho'

omit [FiniteDimensional ℝ Λ] in
open Classical in
/-- **Coherent signs are glued** at a neck in an end, also with a further parameter. -/
private theorem isGlued_withParameter {ρ : ℕ → ℝ} {hρ : ∀ i, 0 < ρ i}
    {W₁ : ℕ → S.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Unit => N k)
      (Sum.elim (fun j => ε j) fun _ => ε k)} (hW₁ : ∀ i, (W.split k).swap.IsShift (W₁ i))
    (h' : ∀ i, S.pairs.IsIdentification S.pairs (W.endNeck k (hρ i)).left)
    (h'' : ∀ i, (N k).spinc.pairs.IsIdentification S.pairs (W.endNeck k (hρ i)).right)
    (hl : Tendsto ρ atTop atTop) (m : Λ) {x : ∀ j, (N j).CriticalClass}
    {B : ∀ j, (N j).Monopole} {C : (N k).Monopole}
    (hB : ∀ j ≠ k, (B j).toClass = x j) (hC : C.toClass = x k) : ∃ V ∈ 𝓝 m,
      Orientation.IsGlued atTop (fun i => (W.endNeck k (hρ i)).pieces PairSpace (h' i) (h'' i))
      (fun _ z z' => (if 0 < ε k then
        (-1) ^ (((N k).family Unit).fieldParity ((), z'.1.2) * P.fieldParity z.1).val else 1) *
          W.changeSign r d x k (B k).toClass)
      (fun i => (W₁ i).nearSigns (outerSigns (.refl ℝ (Λ × Unit × ℝ)) (hW₁ i) o') (V ×ˢ univ)
        (Sum.rec (fun j => B j) fun _ => C))
      ((W.split k).nearSigns (W.splitSigns o) V (Sum.rec (fun _ => B k) fun j => B j))
      (((N k).attached (W.sign_mul_self k)).nearSigns
        ((N k).attachedSigns _ (o₀ k).withParameter) univ (Sum.rec (fun _ => B k) fun _ => C)) := by
  obtain ⟨V, hV, h⟩ := ho.isGlued_endNeck hW₁ h' h'' hl m hB hC
  refine ⟨V, hV, h.comap (φ := id) (f := fun i z => ⟨((z.1.1.1, ()), z.1.2),
      ⟨z.2.1.isField, z.2.1.equation_eq_zero, rfl⟩, ⟨z.2.2.1.1, trivial⟩, z.2.2.2⟩)
    (f₁ := id)
    (f₂ := fun z => ⟨((), z.1.2), ⟨z.2.1.isField, z.2.1.equation_eq_zero, rfl⟩, trivial, z.2.2.2⟩)
    tendsto_id ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun _ => rfl
  · exact fun _ _ _ => rfl
  · exact fun i z => (fieldOperator_withParameter P _ _).trans
      (Problem.fieldOperator_change (P := P.problem fun _ _ => ()) (.prodUnique ℝ Λ Unit)
        (.refl ℝ Unit) (z := ((z.1.1.1, ()), z.1.2))).symm
  · exact fun _ => rfl
  · exact fun z => SliceDatum.fieldOperator_family z.1.1 z.1.2
  · exact fun i z _ _ A => ho' _ _ _ _ _ A
  · exact fun z _ _ A => rfl
  · exact fun z _ _ A => rfl

variable {U : Set (Unit × ℝ)} {C' : Unit × ℝ → (ℝ × (N k).Slice → PairSpace) → Φ}

open Classical in
/-- Conditions far out if the equations are those of cylinders from the start of the ends on. -/
private theorem eventually_number_eq (hP : P.IsCylindricalAfter W 0)
    (hr : P.IsRegularOver W C₀ U₀ 0) (hi' : ∀ x, (o' x).IsInvariant) (hE : finrank ℝ E = 4)
    (hi : ∀ x, (o₀ k x).IsInvariant)
    (hC' : ((N k).family (Unit × ℝ)).IsRegularOver (N k).cylinder C' U 0)
    {C : ℝ → Unit × ℝ → (M → PairSpace) → Φ} (hC : ∀ R > 0, S.theory.IsCondition (C R))
    (h : ∀ R > 0, ∀ l v u, (∀ p : ℝ × (N k).Slice, 0 ≤ ε k * p.1 →
      v (W.map k (p.1 + ε k * R, p.2)) = u p) → C R l v = C' l u)
    {n : (N k).CriticalClass → (N k).CriticalClass → ℤ}
    (hn : ∀ s t, (((N k).family (Unit × ℝ)).problem C').number
      {u | u.2 ∈ withLimits (N k).cylinder.toEnd (SliceDatum.limits s t) ∧ u.1 ∈ U}
        ((o₀ k).withParameter (SliceDatum.limits s t)).sgn = n s t) :
    ∀ᶠ R in atTop, let Q := P.withParameter.problem fun l v => (C₀ l.1 v, C R l.2 v)
      (∀ x, ∀ d ∈ Icc (1 - finrank ℝ Φ : ℤ) 0, ∀ w ∈ Q.solutions (W.ofDimension Q x d),
        w.1 ∈ closure U₀ ×ˢ closure U → Q.IsRegular w ∧ w.1 ∈ U₀ ×ˢ U) ∧
      ∀ x, Q.number {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ U₀ ×ˢ U} (o' x).sgn =
        gluedSign Λ (Unit × ℝ) Ψ Φ * (if 0 < ε k then
          (-1) ^ ((finrank ℝ Φ + 1) * (finrank ℝ Λ + finrank ℝ Ψ)) else 1) *
            ∑ᶠ s, W.changeSign r d x k s * (if 0 < ε k then n s (x k) else n (x k) s) *
              (P.problem C₀).number {z | z.2 ∈ withLimits W.toEnd (update x k s) ∧ z.1 ∈ U₀}
                (o (update x k s)).sgn := by
  choose W₁ hW₁ using fun r : Ioi (0 : ℝ) => (W.isNeckOf_endNeck k r.2).exists_hasOuterEnds
  have hpos (r : Ioi (0 : ℝ)) : 0 < 2 * (r : ℝ) + 3 := by
    have h1 : 0 < (r : ℝ) := r.2
    positivity
  have hX := isStretching_endNeck hP hr.hasRegularEnds k (c := fun r => C (2 * r + 3)) (C' := C')
    (fun r => hC _ (hpos r)) hC'.hasRegularEnds.isCondition
    (fun r l v u hu => h _ (hpos r) l v u fun p hp => hu p (lateTime_nonpos (by linarith))) hW₁
  have hsh (r) := isShift_of_hasOuterEnds (hW₁ r)
  have h' : P.IsRegularOver (W.split k) C₀ U₀ 0 := hr.of_withLimits le_rfl
    hX.hasRegularEnds_left fun x => ⟨_, W.withLimits_split x⟩
  have h'' : ((N k).family (Unit × ℝ)).IsRegularOver ((N k).attached (W.sign_mul_self k)) C' U 0 :=
    hC'.of_withLimits le_rfl hX.hasRegularEnds_right fun x => ⟨_, ((N k).attached_eq _).2 x⟩
  refine eventually_iff_seq_eventually.2 fun u hu => ?_
  let ψ (n : ℕ) : Ioi (0 : ℝ) :=
    ⟨max 1 ((u n - 3) / 2), mem_Ioi.2 (zero_lt_one.trans_le (le_max_left _ _))⟩
  have hψ : Tendsto ψ atTop atTop := tendsto_Ioi_atTop.2 (tendsto_atTop_mono
    (fun n => le_max_right _ _) (Tendsto.atTop_div_const two_pos
      (tendsto_atTop_add_const_right _ (-3) hu)))
  have h1 := (hX.comp hψ).eventually_isRegular_mem hE h' h'' (1 - finrank ℝ Φ)
  have h2 (x : ∀ k, (N k).CriticalClass) := (hX.comp hψ).eventually_number_eq_attached hE h' h''
    (c := fun j : {j // j ≠ k} => x j)
    (c' := fun _ => x k) (o := fun n => outerSigns (.refl ℝ (Λ × Unit × ℝ)) (hsh (ψ n)) o')
    (o' := W.splitSigns o) (o'' := (N k).attachedSigns _ (o₀ k).withParameter)
    (χ := fun s => (if 0 < ε k then
      (-1) ^ ((finrank ℝ Φ + 1) * (finrank ℝ Λ + finrank ℝ Ψ)) else 1) *
        W.changeSign r d x k (s ()))
    (fun n y => ((hi' _).mono.change _).mono) (fun y => (ho.isInvariant _).mono)
    (fun y => (SliceDatum.Signs.isInvariant_withParameter (hi _)).mono)
    (fun l _ B B' hB hx hx' => by
      obtain ⟨B, C₁, rfl, rfl⟩ := exists_eq_sumRec hB
      obtain ⟨V, hV, h3⟩ := isGlued_withParameter ho ho' (hρ := fun n => (ψ n).2)
        (W₁ := fun n => W₁ (ψ n)) (fun n => hsh (ψ n))
        (fun n => isIdentification_pairs ((hX.comp hψ).isNeckOf n).isIdentification_plus_left)
        (fun n => isIdentification_pairs ((hX.comp hψ).isNeckOf n).isIdentification_plus_right)
        (tendsto_Ioi_atTop.1 hψ) l (x := x) (B := B) (C := C₁) (fun j hj => hx ⟨j, hj⟩) (hx' ())
      refine ⟨V, hV, univ, univ_mem, _, h3, fun n z z' hz hzr hz' hzr' => ?_⟩
      refine congrArg (· * W.changeSign r d x k (B k).toClass) (if_congr Iff.rfl ?_ rfl)
      have h4 : ((N k).family Unit).fieldParity ((), z'.1.2) = (finrank ℝ Φ + 1 : ℕ) := by
        have h5 := Family.fieldParity_eq hzr' hz'.isField
        rw [finrank_prod, finrank_zero_of_subsingleton, finrank_self, zero_add, add_comm] at h5
        exact (congrArg (fun L => (L.toLinearMap.index : ZMod 2))
          (SliceDatum.fieldOperator_family z'.1.1 z'.1.2)).symm.trans h5
      rw [h4, Family.fieldParity_eq hzr hz.isField, ← Nat.cast_mul, ZMod.val_natCast,
        ← neg_one_pow_eq_pow_mod_two])
  have (k : κ) : Finite (N k).CriticalClass := (hr.hasRegularEnds.isRegular k).finite_criticalClass
  filter_upwards [h1, eventually_all.2 h2, hu.eventually_ge_atTop 5] with i h1 h2 h0
  have h3 : 2 * (ψ i : ℝ) + 3 = u i := by
    have h3 : (ψ i : ℝ) = (u i - 3) / 2 := max_eq_right (by linarith)
    rw [h3]
    ring
  have hCi : S.theory.IsCondition fun (l : Λ × Unit × ℝ) v => (C₀ l.1 v, C (u i) l.2 v) :=
    (hr.hasRegularEnds.isCondition.precomp contDiff_fst).prodMk
      ((hC _ (by linarith)).precomp contDiff_snd)
  simp only [h3] at h1 h2
  refine ⟨fun x d hd w hw hwU => h1 (fun j => x j) (fun _ => x k) d hd w ⟨hw.1, ?_, hw.2.2⟩ hwU,
    fun x => ?_⟩
  · refine (congrArg (withLimits (W₁ (ψ i)).toEnd) ?_).subset
      ((withLimits_of_hasOuterEnds (hW₁ (ψ i))).symm.subset hw.2.1)
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  · have h5 := number_outerSigns (U := U₀ ×ˢ U) hi' hCi (.refl ℝ (Λ × Unit × ℝ))
      (.refl ℝ (Ψ × Φ)) (hsh (ψ i)) x (V := U₀ ×ˢ U) rfl
    rw [basisSign_refl, basisSign_refl, one_mul, one_mul] at h5
    have h6 := h5.symm.trans (h2 x)
    have h7 (t : Unit → (N k).CriticalClass) := number_splitSigns (P := P) (C := C₀)
      (U := U₀) (o := o) (x := Sum.rec t fun j : {j // j ≠ k} => x j)
        (joinAt_eq_update (X := fun j => (N j).CriticalClass) (t ()) x)
    have h8 (t : Unit → (N k).CriticalClass) :=
      number_attached (W.sign_mul_self k) hn (t ()) (x k)
    exact h6.trans ((congrArg (_ * ·) (finsum_eq_mul (X := (N k).CriticalClass) fun t =>
      term_eq (h7 t) (h8 t))).trans (mul_assoc _ _ _).symm)

open Classical in
/-- **Conditions far out on an end** are satisfied by pairs of a monopole and a trajectory. -/
theorem IsCoherent.eventually_number_eq (hr : P.IsRegularOver W C₀ U₀ 0)
    (hi' : ∀ x, (o' x).IsInvariant) (hE : finrank ℝ E = 4) (hi : ∀ x, (o₀ k x).IsInvariant)
    (hC' : ((N k).family (Unit × ℝ)).IsRegularOver (N k).cylinder C' U 0)
    {C : ℝ → Unit × ℝ → (M → PairSpace) → Φ} (hC : ∀ R > 0, S.theory.IsCondition (C R))
    (h : ∀ R > 0, ∀ l v u, (∀ p : ℝ × (N k).Slice, 0 ≤ ε k * p.1 →
      v (W.map k (p.1 + ε k * R, p.2)) = u p) → C R l v = C' l u)
    {n : (N k).CriticalClass → (N k).CriticalClass → ℤ}
    (hn : ∀ s t, (((N k).family (Unit × ℝ)).problem C').number
      {u | u.2 ∈ withLimits (N k).cylinder.toEnd (SliceDatum.limits s t) ∧ u.1 ∈ U}
        ((o₀ k).withParameter (SliceDatum.limits s t)).sgn = n s t) :
    ∀ᶠ R in atTop, let Q := P.withParameter.problem fun l v => (C₀ l.1 v, C R l.2 v)
      (∀ x, ∀ d ∈ Icc (1 - finrank ℝ Φ : ℤ) 0, ∀ w ∈ Q.solutions (W.ofDimension Q x d),
        w.1 ∈ closure U₀ ×ˢ closure U → Q.IsRegular w ∧ w.1 ∈ U₀ ×ˢ U) ∧
      ∀ x, Q.number {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ U₀ ×ˢ U} (o' x).sgn =
        gluedSign Λ (Unit × ℝ) Ψ Φ * (if 0 < ε k then
          (-1) ^ ((finrank ℝ Φ + 1) * (finrank ℝ Λ + finrank ℝ Ψ)) else 1) *
            ∑ᶠ s, W.changeSign r d x k s * (if 0 < ε k then n s (x k) else n (x k) s) *
              (P.problem C₀).number {z | z.2 ∈ withLimits W.toEnd (update x k s) ∧ z.1 ∈ U₀}
                (o (update x k s)).sgn := by
  obtain ⟨R₀, hR, hPR⟩ := hr.hasRegularEnds.hasEnds.isAdapted.exists_isCylindricalAfter
  have h1 := W.isShift_late hR
  have h2 := Ends.eventually_number_eq (o' := h1.signs o') (ho.late hR)
    (fun x l v hv hv' p q A => ho' x l v _ _ A) ((hPR R₀ le_rfl).late hR)
    (hr.of_withLimits le_rfl (h1.hasRegularEnds hr.hasRegularEnds)
      fun x => ⟨x, h1.withLimits_eq x⟩) (fun x => (hi' x).mono) hE hi hC' (C := fun R => C (R + R₀))
    (fun R hR' => hC _ (by linarith)) (fun R hR' l v u hu => h _ (by linarith) l v u fun p hp => by
      rw [← hu p hp, late_map, mul_add, add_assoc]) hn
  filter_upwards [(tendsto_atTop_add_const_right atTop (-R₀) tendsto_id).eventually h2] with R h2
  simp only [id, neg_add_cancel_right] at h2
  refine ⟨fun x d hd w hw hwU => h2.1 x d hd w
    ⟨hw.1, (h1.withLimits_eq x).symm.subset hw.2.1, hw.2.2⟩ hwU, fun x => ?_⟩
  exact (Family.number_mono (U := U₀ ×ˢ U) (h1.withLimits_eq x)).symm.trans
    ((h2.2 x).trans (congrArg (_ * ·) (finsum_congr fun s => congrArg (_ * ·)
      (Family.number_mono (h1.withLimits_eq (update x k s))))))

end Ends

end SpincBundle

end FurtherProofs.MonopoleKnot
