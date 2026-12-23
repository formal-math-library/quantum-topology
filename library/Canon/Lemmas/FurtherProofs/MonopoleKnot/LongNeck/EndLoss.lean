/-
The number of monopoles which lose a trajectory at an end.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Losses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.EndNumbers
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.EndStretching
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.OuterEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.ProductNumber

/-!
# Pairs of a monopole and a trajectory

Monopoles of dimension one which lose a trajectory at an end of the four-manifold are glued from a
monopole of dimension zero and a trajectory.  The far part of the end is a long neck between the
four-manifold and a cylinder, so the sum formula for long necks gives the number of these monopoles.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsCoherent.hasLoss`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The sum over the classes on a neck, without the signs of other coordinates. -/
private theorem eq_of_mul_eq {X : Type*} {c : Prop} [Decidable c] {a b : ℕ} {p q w : ℤ}
    {F : (Unit → X) → ℤ} {g : X → ℤ} (hp : p * p = 1) (h : p * w = p * q * (-1) ^ a * ∑ᶠ t, F t)
    (hF : ∀ t, F t = (if c then (-1) ^ (a + b) else 1) * g (t ())) :
    w = (if c then (-1) ^ b else (-1) ^ a) * q * ∑ᶠ s, g s := by
  have h1 : ∑ᶠ t, F t = (if c then (-1) ^ (a + b) else 1) * ∑ᶠ s, g s := by
    rw [← smul_eq_mul, smul_finsum, ← finsum_comp_equiv (Equiv.funUnique Unit X)]
    exact finsum_congr hF
  have h2 : (-1) ^ a * (if c then (-1) ^ (a + b) else 1) =
      (if c then (-1) ^ b else (-1) ^ a : ℤ) := by
    split_ifs
    · rw [← pow_add, ← add_assoc, pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · exact mul_one _
  rw [← h2]
  rw [h1] at h
  linear_combination p * h +
    (q * (-1) ^ a * ((if c then (-1) ^ (a + b) else 1) * ∑ᶠ s, g s) - w) * hp

/-- A term of the sum over the classes on a neck. -/
private theorem term_eq {e c m m' n n' : ℤ} (hm : m' = m) (hn : n' = n) :
    e * c * (m' * n') = e * (c * n * m) := by
  rw [hm, hn]
  ring

/-- The same with the sign of lost trajectories. -/
private theorem loss_eq {e c m m' n n' : ℤ} (hn : n' = e * n) (hm : m' = m) :
    c * n' * m' = e * (c * n * m) := by
  rw [hm, hn]
  ring

/-- Trajectories which leave all classes but `t`, or `t` itself. -/
private theorem count_eq {X : Type*} {c : Prop} [Decidable c] {n : X → X → ℤ}
    (hn : ∀ s, n s s = 0) (s t : X) :
    (if c then (({t}ᶜ : Set X).indicator 1 s - ({t}ᶜ : Set X).indicator 1 t) * n s t
      else (({t}ᶜ : Set X).indicator 1 t - ({t}ᶜ : Set X).indicator 1 s) * n t s) =
        (if c then 1 else -1) * if c then n s t else n t s := by
  by_cases hs : s = t
  · simp [hs, hn]
  · split_ifs <;> simp [hs]

/-- The sign of lost trajectories. -/
private theorem mul_finsum_eq {X : Type*} {c : Prop} [Decidable c] {u v q : ℤ} {F G : X → ℤ}
    (h : ∀ s, F s = (if c then 1 else -1) * G s) : (if c then u else v) * q * ∑ᶠ s, F s =
      (if c then u * q else -v * q) * ∑ᶠ s, G s := by
  rw [finsum_congr h]
  simp only [← smul_eq_mul (if c then (1 : ℤ) else -1), ← smul_finsum]
  split_ifs <;> simp

section Number

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : S.Family Λ}

/-- The signs for orientations at the same solutions. -/
private theorem sgn_mono_eq {K K' : Set (M → PairSpace)} (hK : K' = K) {o : P.Signs K}
    {h : P.solutions K' ⊆ P.solutions K} {Ψ : Type*} [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
    [FiniteDimensional ℝ Ψ] [FiniteDimensional ℝ Λ] :
    (Problem.Signs.mono o h).sgn (Ψ := Ψ) = o.sgn := by
  subst hK
  rfl

/-- A level is regular if the solutions on it of dimension `-1` and `0` are regular. -/
private theorem isRegularTo_level {Q : Problem S.theory Λ Φ} {K : Set (Λ × (M → PairSpace))}
    (hQ : Q.IsRegularTo K 1) {u : Λ → (M → PairSpace) → ℝ} {a : ℝ}
    (h : ∀ d ∈ Icc (-1) 0, ∀ z ∈ (Q.level u a).solutions K,
      ((Q.level u a).change (.prodUnique ℝ Λ Unit) (.refl ℝ (Φ × ℝ))).HasDimension
        ((z.1, ()), z.2) d →
      ((Q.level u a).change (.prodUnique ℝ Λ Unit) (.refl ℝ (Φ × ℝ))).IsRegular
        ((z.1, ()), z.2)) : (Q.level u a).IsRegularTo K 0 := by
  intro z hz L hL hF hi
  have h1 : (Q.level u a).HasDimension z L.toLinearMap.index := ⟨L, hL, hF, rfl⟩
  have h2 := hQ.nonneg ⟨(Problem.mem_solutions_level.1 hz).1.1, hz.2⟩ h1.of_level (by linarith)
  obtain ⟨h3, h4⟩ := FloerAnalysis.isFredholm_equiv_comp hF
    ((ContinuousLinearEquiv.prodUnique ℝ Λ Unit).prodCongr (.refl ℝ S.pairs.jets))
    ((ContinuousLinearEquiv.refl ℝ (Lp PairSpace 2 T.volume)).prodCongr (.refl ℝ (Φ × ℝ)))
  obtain ⟨L', hL', hi'⟩ := (Problem.isRegular_change_iff _ _).1 (h _ ⟨by linarith, hi⟩ z hz
    ⟨_, Problem.IsLinearization.change (z := ((z.1, ()), z.2)) _ _ hL, h3, h4⟩)
  rw [hL.eq hL']
  exact hi'.surjective

end Number

namespace SliceDatum

variable {D : SliceDatum} {δ : ℝ} (hδ : δ * δ = 1) {f : MonopoleFloer.Field D.Slice → ℝ} {ρ R : ℝ}

/-- The clock at the free end of an attached cylinder. -/
private theorem clock_attached (v : ℝ × D.Slice → PairSpace) :
    (D.attached hδ).clock (k := .inr ()) f ρ R v =
      if 0 < δ then D.cylinder.clock (k := .inr ()) f ρ (R + 4) v
      else D.cylinder.clock (k := .inl ()) f ρ (R + 4) v := by
  rcases mul_self_eq_one_iff.1 hδ with rfl | rfl
  · rw [if_pos one_pos]
    refine Eq.trans ?_ (clock_add ρ R 4 _).symm
    refine congrArg (InstantonKnot.clock ρ R) (funext fun t => congrArg f ?_)
    change ((D.attached hδ).toEnd (.inr ())).slice v (1 * t) =
      (D.cylinder.toEnd (.inr ())).slice v (1 * (t + 4))
    refine (((D.attached hδ).toEnd (.inr ())).time_slice_eq (u := v) (t := 1 * t)
      (c := fun _ => (D.cylinder.toEnd (.inr ())).time v (1 * (t + 4)))
      (z := fun _ => (D.cylinder.toEnd (.inr ())).slice v (1 * (t + 4))) fun y => Eq.trans ?_
        ((D.cylinder.toEnd (.inr ())).toPath_time_slice v (1 * (t + 4), y)).symm).2
    refine congrArg (fun t => v (t, y)) ?_
    change 1 * t + 1 + 4 * 1 = 1 * (t + 4) + 1
    ring
  · rw [if_neg (by norm_num)]
    refine Eq.trans ?_ (clock_add ρ R 4 _).symm
    refine congrArg (InstantonKnot.clock ρ R) (funext fun t => congrArg f ?_)
    change ((D.attached hδ).toEnd (.inr ())).slice v (-1 * t) =
      (D.cylinder.toEnd (.inl ())).slice v (-1 * (t + 4))
    refine (((D.attached hδ).toEnd (.inr ())).time_slice_eq (u := v) (t := -1 * t)
      (c := fun _ => (D.cylinder.toEnd (.inl ())).time v (-1 * (t + 4)))
      (z := fun _ => (D.cylinder.toEnd (.inl ())).slice v (-1 * (t + 4))) fun y => Eq.trans ?_
        ((D.cylinder.toEnd (.inl ())).toPath_time_slice v (-1 * (t + 4), y)).symm).2
    refine congrArg (fun t => v (t, y)) ?_
    change -1 * t + -1 + 4 * -1 = -1 * (t + 4) + -1
    ring

/-- The trajectories on an attached cylinder are counted as on the cylinder. -/
theorem number_attached {o : D.Signs} {a : ℝ} {s t : D.CriticalClass} {n : ℤ}
    (h : 0 < δ → D.HasNumber o s t
      (fun u => D.cylinder.clock (k := .inr ()) f ρ (R + 4) u - a) n)
    (h' : ¬0 < δ → D.HasNumber o t s
      (fun u => D.cylinder.clock (k := .inl ()) f ρ (R + 4) u - a) n) :
    ((D.family Unit).problem fun _ v =>
      (D.attached hδ).clock (k := .inr ()) f ρ R v - a).IsRegularTo
        {z | z.2 ∈ withLimits (D.attached hδ).toEnd (Sum.rec (fun _ => s) fun _ => t)} 0 ∧
    ((D.family Unit).problem fun _ v => (D.attached hδ).clock (k := .inr ()) f ρ R v - a).number
      {z | z.2 ∈ withLimits (D.attached hδ).toEnd (Sum.rec (fun _ => s) fun _ => t) ∧ z.1 ∈ univ}
        (D.attachedSigns hδ o (Sum.rec (fun _ => s) fun _ => t)).sgn = n := by
  let x : ∀ i : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D) i).CriticalClass :=
    Sum.rec (fun _ => s) fun _ => t
  have key {s' t'} {u : (ℝ × D.Slice → PairSpace) → ℝ} (hy : (if 0 < δ then x else
      Sum.rec (fun _ => x (.inr ())) fun _ => x (.inl ())) = limits s' t')
      (hu : ∀ v, (D.attached hδ).clock (k := .inr ()) f ρ R v - a = u v)
      (h : D.HasNumber o s' t' u n) :
      ((D.family Unit).problem fun _ v =>
        (D.attached hδ).clock (k := .inr ()) f ρ R v - a).IsRegularTo
          {z | z.2 ∈ withLimits (D.attached hδ).toEnd x} 0 ∧
      ((D.family Unit).problem fun _ v => (D.attached hδ).clock (k := .inr ()) f ρ R v - a).number
        {z | z.2 ∈ withLimits (D.attached hδ).toEnd x ∧ z.1 ∈ univ}
          (D.attachedSigns hδ o x).sgn = n := by
    obtain rfl := funext hu
    have h1 := (D.attached_eq hδ).2 x
    refine ⟨h.1.mono fun z hz => hy ▸ h1.subset hz,
      (SpincBundle.Family.number_mono (U := univ) h1).trans
      ((congrArg (fun y => Problem.number _ {z | z.2 ∈ withLimits D.cylinder.toEnd y ∧ z.1 ∈ univ}
        (o y).sgn) hy).trans ?_)⟩
    simpa only [mem_univ, and_true] using h.2
  by_cases h0 : 0 < δ
  · exact key ((if_pos h0).trans (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
      (fun v => by rw [clock_attached, if_pos h0]) (h h0)
  · exact key ((if_neg h0).trans (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
      (fun v => by rw [clock_attached, if_neg h0]) (h' h0)

end SliceDatum

namespace SpincBundle.Ends

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {P : S.Family Λ}
  {C : Λ → (M → PairSpace) → Φ} {U : Set Λ} {k : κ} {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
  {o : ∀ x, P.Signs (withLimits W.toEnd x)}

open Classical in
/-- The monopoles at which the clock of the end `k` shows the time `a`, for windows far out. -/
private theorem eventually_level (hP : P.IsCylindricalAfter W 0) (hU : P.IsRegularOver W C U 1)
    (ho : W.IsCoherent r d o₀ P o) (hE : finrank ℝ E = 4) (hi : ∀ x, (o₀ k x).IsInvariant)
    {f : MonopoleFloer.Field (N k).Slice → ℝ} (hf : (N k).IsInvariantFunction f) {ρ R a : ℝ}
    (hR : ρ < R) (x : ∀ k, (N k).CriticalClass) {n : (N k).CriticalClass → (N k).CriticalClass → ℤ}
    (hn : 0 < ε k → ∀ s t, (N k).HasNumber (o₀ k) s t
      (fun u => (N k).cylinder.clock (k := .inr ()) f ρ (R + 4) u - a) (n s t))
    (hn' : ¬0 < ε k → ∀ s t, (N k).HasNumber (o₀ k) t s
      (fun u => (N k).cylinder.clock (k := .inl ()) f ρ (R + 4) u - a) (n s t)) :
    ∀ᶠ R' in atTop, ((P.problem C).level (fun _ v => W.clock f ρ R' v) a).IsRegularTo
        {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ U} 0 ∧
      ((P.problem C).level (fun _ v => W.clock f ρ R' v) a).number
        {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ U} ((o x).sgn (Ψ := Φ × ℝ)) =
          (if 0 < ε k then (-1) ^ finrank ℝ Φ else (-1) ^ finrank ℝ Λ) * productSign Φ ℝ *
            ∑ᶠ s, W.changeSign r d x k s * n s (x k) * (P.problem C).number
              {z | z.2 ∈ withLimits W.toEnd (update x k s) ∧ z.1 ∈ U} (o (update x k s)).sgn := by
  choose W₁ hW₁ using fun r : Ioi (0 : ℝ) => (W.isNeckOf_endNeck k r.2).exists_hasOuterEnds
  have hX := isStretching_clock hP hU.hasRegularEnds k hf hR a hW₁
  have hsh (r) := isShift_of_hasOuterEnds (hW₁ r)
  have hn₀ (s t) := SliceDatum.number_attached (W.sign_mul_self k) (f := f) (ρ := ρ) (R := R)
    (fun h => hn h s t) fun h => hn' h s t
  have h' : P.IsRegularOver (W.split k) C U 0 := hU.of_withLimits zero_le_one
    hX.hasRegularEnds_left fun x => ⟨_, W.withLimits_split x⟩
  have h'' : ((N k).family Unit).IsRegularOver ((N k).attached (W.sign_mul_self k))
      (fun _ v => ((N k).attached (W.sign_mul_self k)).clock (k := .inr ()) f ρ R v - a) univ 0 :=
    { hasRegularEnds := hX.hasRegularEnds_right
      isOpen := isOpen_univ
      isCompact_closure := by
        rw [closure_univ]
        exact isCompact_univ
      isRegularTo := fun x => by
        have h1 : x = Sum.rec (fun _ => x (.inl ())) fun _ => x (.inr ()) :=
          funext (Sum.rec (fun _ => rfl) fun _ => rfl)
        rw [h1]
        exact (hn₀ _ _).1.mono fun z hz => hz.1
      notMem_frontier := fun x z _ => by
        rw [frontier_univ]
        exact notMem_empty _ }
  refine eventually_iff_seq_eventually.2 fun u hu => ?_
  let ψ (n : ℕ) : Ioi (0 : ℝ) :=
    ⟨max 1 ((u n - R - 8) / 2), mem_Ioi.2 (zero_lt_one.trans_le (le_max_left _ _))⟩
  have hψ : Tendsto ψ atTop atTop := tendsto_Ioi_atTop.2 (tendsto_atTop_mono
    (fun n => le_max_right _ _) (Tendsto.atTop_div_const two_pos
      (tendsto_atTop_add_const_right _ (-8) (tendsto_atTop_add_const_right _ (-R) hu))))
  have h1 := (hX.comp hψ).eventually_isRegular_mem hE h' h'' (-1)
  have h2 := (hX.comp hψ).eventually_number_eq_attached hE h' h''
    (c := fun j : {j // j ≠ k} => x j)
    (c' := fun _ => x k) (o := fun n => outerSigns (.prodUnique ℝ Λ Unit) (hsh (ψ n)) o)
    (o' := W.splitSigns o) (o'' := (N k).attachedSigns _ (o₀ k)) (χ := fun s =>
      (if 0 < ε k then (-1) ^ (finrank ℝ Λ + finrank ℝ Φ) else 1) * W.changeSign r d x k (s ()))
    (fun n y => ((ho.isInvariant _).mono.change _).mono) (fun y => (ho.isInvariant _).mono)
    (fun y => (hi _).mono)
    (fun l _ B B' hB hx hx' => by
      obtain ⟨B, C₀, rfl, rfl⟩ := exists_eq_sumRec hB
      obtain ⟨V, hV, h3⟩ := ho.isGlued_endNeck (k := k) (hρ := fun n => (ψ n).2)
        (W₁ := fun n => W₁ (ψ n)) (fun n => hsh (ψ n))
        (fun n => isIdentification_pairs ((hX.comp hψ).isNeckOf n).isIdentification_plus_left)
        (fun n => isIdentification_pairs ((hX.comp hψ).isNeckOf n).isIdentification_plus_right)
        (tendsto_Ioi_atTop.1 hψ) l (x := x) (B := B) (C := C₀) (fun j hj => hx ⟨j, hj⟩) (hx' ())
      refine ⟨V, hV, univ, univ_mem, _, h3, fun n z z' hz hzr hz' hzr' => ?_⟩
      refine congrArg (· * W.changeSign r d x k (B k).toClass) (if_congr Iff.rfl ?_ rfl)
      rw [Family.fieldParity_eq hzr hz.isField, Family.fieldParity_eq hzr' hz'.isField,
        finrank_zero_of_subsingleton, finrank_self, zero_add, Nat.cast_one, one_mul,
        ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two])
  filter_upwards [h1, h2, hu.eventually_ge_atTop (R + 10)] with n h1 h2 hn
  have h3 : R + (2 * (ψ n : ℝ) + 8) = u n := by
    have h3 : (ψ n : ℝ) = (u n - R - 8) / 2 := max_eq_right (by linarith)
    rw [h3]
    ring
  rw [← h3]
  constructor
  · refine isRegularTo_level ((hU.isRegularTo x).mono fun z hz => ⟨hz.1, subset_closure hz.2⟩)
      fun d hd z hz hzd => ?_
    refine (h1 (fun j => x j) (fun _ => x k) d hd ((z.1, ()), z.2)
      ⟨(Problem.isSolution_change_iff (z := ((z.1, ()), z.2)) (.prodUnique ℝ Λ Unit)
        (.refl ℝ (Φ × ℝ))).2 hz.1, ?_, hzd⟩ ⟨subset_closure hz.2.2, subset_closure trivial⟩).1
    refine (congrArg (withLimits (W₁ (ψ n)).toEnd) ?_).subset
      ((withLimits_of_hasOuterEnds (hW₁ (ψ n))).symm.subset hz.2.1)
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  · have hC : S.theory.IsCondition fun l v => (C l v, W.clock f ρ (R + (2 * ψ n + 8)) v - a) :=
      hU.hasRegularEnds.isCondition.prodMk ((W.isCondition_clock hf (by
        have h4 : 0 < (ψ n : ℝ) := (ψ n).2
        linarith) Λ).comp (f := fun y => y.2 - a) (by fun_prop))
    have h4 := (number_outerSigns (U := U) ho.isInvariant hC (.prodUnique ℝ Λ Unit)
      (.refl ℝ (Φ × ℝ)) (hsh (ψ n)) x (V := U ×ˢ univ) (by ext; simp)).symm.trans h2
    rw [basisSign_prodUnique, basisSign_refl, mul_one, gluedSign,
      finrank_zero_of_subsingleton (M := Unit), finrank_self, zero_add, mul_one] at h4
    refine eq_of_mul_eq productSign_mul_self h4 fun t => ?_
    have h5 := number_splitSigns (P := P) (C := C) (U := U) (o := o)
      (x := Sum.rec t fun j : {j // j ≠ k} => x j)
        (joinAt_eq_update (X := fun j => (N j).CriticalClass) (t ()) x)
    exact term_eq h5 (hn₀ (t ()) (x k)).2

open Classical in
/-- **Lost trajectories** are pairs of a monopole and a trajectory. -/
theorem IsCoherent.hasLoss (ho : W.IsCoherent r d o₀ P o) (hU : P.IsRegularOver W C U 1)
    (hE : finrank ℝ E = 4) (hi : ∀ x, (o₀ k x).IsInvariant)
    {n : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℤ} (hn : (N k).IsCount (o₀ k) (n k))
    (hn₀ : ∀ s, n k s s = 0) (x : ∀ k, (N k).CriticalClass) :
    W.HasLoss x (P.problem C) U ((o x).sgn (Ψ := Φ × ℝ)) k
      ((if 0 < ε k then (-1) ^ finrank ℝ Φ * productSign Φ ℝ
        else -(-1) ^ finrank ℝ Λ * productSign Φ ℝ) * W.lossNumber r d n (fun y =>
          (P.problem C).number {z | z.2 ∈ withLimits W.toEnd y ∧ z.1 ∈ U} (o y).sgn) x k) := by
  obtain ⟨R, hR, hP⟩ := hU.hasRegularEnds.hasEnds.isAdapted.exists_isCylindricalAfter
  have h1 := W.isShift_late hR
  refine HasLoss.of_late (hR := hR) ?_
  have h2 : (h1.signs o x).sgn (Ψ := Φ × ℝ) = (o x).sgn := sgn_mono_eq (h1.withLimits_eq x)
  rw [← h2]
  intro f hf hfx
  have hZ : (N k).IsIndicator f {x k}ᶜ := by
    obtain ⟨δ, hδ, h2⟩ := hfx
    refine ⟨δ, hδ, fun y hy s hs => ?_⟩
    by_cases hsx : s = x k
    · rw [(h2 y hy).1 (hsx ▸ hs), indicator_of_notMem (not_not.2 hsx)]
    · rw [(h2 y hy).2 s hsx hs, indicator_of_mem hsx, Pi.one_apply]
  filter_upwards [hn.outgoing hf hZ, hn.incoming hf hZ] with ρ h4 h5
  have h6 : ρ ∈ Icc (ρ - 1) (ρ + 1) := ⟨by linarith, by linarith⟩
  refine (eventually_level ((hP R le_rfl).late hR) (hU.of_withLimits le_rfl
    (h1.hasRegularEnds hU.hasRegularEnds) fun x => ⟨x, h1.withLimits_eq x⟩) (ho.late hR) hE hi hf
      (lt_add_one ρ) x (n := fun s t => if 0 < ε k then
        (({x k}ᶜ : Set _).indicator 1 s - ({x k}ᶜ : Set _).indicator 1 t) * n k s t else
        (({x k}ᶜ : Set _).indicator 1 t - ({x k}ᶜ : Set _).indicator 1 s) * n k t s)
      (fun h s t => ?_) fun h s t => ?_).mono fun R' h7 => ⟨h7.1, h7.2.trans ?_⟩
  · rw [if_pos h]
    exact h4 ρ h6 _ (by linarith) s t
  · rw [if_neg h]
    exact h5 ρ h6 _ (by linarith) t s
  · exact mul_finsum_eq fun s => loss_eq (count_eq hn₀ s (x k))
      (Family.number_mono (h1.withLimits_eq (update x k s)))

end SpincBundle.Ends

end FurtherProofs.MonopoleKnot
