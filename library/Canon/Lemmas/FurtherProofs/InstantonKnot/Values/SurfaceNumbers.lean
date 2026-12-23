/-
The numbers of surfaces which cross the neck of a closed sum.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.CrossingSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.PointLimits

/-!
# Surfaces on closed sums

A surface crosses the neck of a closed sum.  For long necks the number of two copies of it, divided
by the number of a point, is almost the sum of a number of the left half and one of the right half.
So the quotients of the four closed sums of two left halves and two right halves have a relation.

## Main definitions

* `FurtherProofs.InstantonKnot.Half.surfaceForm`: the form of the surface on a half.
* `FurtherProofs.InstantonKnot.Half.surfaceNumber`: the number of a half.

## Main results

* `FurtherProofs.InstantonKnot.ClosedSum.HasNumbers.exists_norm_div_sub_le`: **the quotient of the
  numbers** of two copies of the surface and of a point.
* `FurtherProofs.InstantonKnot.ClosedSum.HasNumbers.tendsto_div`: the four closed sums.
-/

open scoped Manifold ContDiff Topology Real
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace halfCut)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

/-- Quotients of numbers which are sums for two halves, up to signs. -/
private theorem eventually_norm_div_sub_le {p q χ A B : ℕ → ℂ} {a b x y : ℂ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ n in atTop, c ≤ ‖p n‖) (hχ : ∀ n, ‖χ n‖ = 1)
    (hx : Tendsto (fun n => p n - χ n * (x * b)) atTop (𝓝 0))
    (hy : Tendsto (fun n => p n - χ n * (a * y)) atTop (𝓝 0))
    (hq : ∀ δ > 0, ∀ᶠ t in atTop, ∀ᶠ n in atTop, ‖q n - χ n * (A t * b + a * B t)‖ ≤ δ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∀ᶠ n in atTop, ‖q n / p n - (A t / x + B t / y)‖ ≤ δ := by
  have h1 (n : ℕ) (z : ℂ) : ‖χ n * z‖ = ‖z‖ := by rw [norm_mul, hχ, one_mul]
  have h2 : x * b = a * y := by
    have h := (hy.sub hx).norm
    simp only [sub_sub_sub_cancel_left, ← mul_sub, h1, sub_zero, norm_zero] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h))
  have h0 : x * b ≠ 0 := fun h => by
    simp only [h, mul_zero, sub_zero] at hx
    obtain ⟨n, h3, h4⟩ := (hp.and (hx.norm.eventually_lt_const (norm_zero.trans_lt hc))).exists
    exact h4.not_ge h3
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h0
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (h2 ▸ h0)
  filter_upwards [hq (δ * c / 2) (by positivity)] with t h5
  have h6 : A t / x + B t / y = (A t * b + a * B t) / (x * b) := by
    rw [add_div, mul_div_mul_right _ _ hb0, h2, mul_div_mul_left _ _ ha0]
  set z := A t * b + a * B t
  have h7 := hx.norm.const_mul ‖z / (x * b)‖
  rw [norm_zero, mul_zero] at h7
  filter_upwards [hp, h5, h7.eventually_le_const (show 0 < δ * c / 2 by positivity)] with n hn h8 h9
  have hp0 : p n ≠ 0 := norm_pos_iff.1 (hc.trans_le hn)
  have h10 : q n / p n - z / (x * b) =
      ((q n - χ n * z) - z / (x * b) * (p n - χ n * (x * b))) / p n := by
    field_simp
    ring
  rw [h6, h10, norm_div, div_le_iff₀ (hc.trans_le hn)]
  have h11 := norm_sub_le (q n - χ n * z) (z / (x * b) * (p n - χ n * (x * b)))
  rw [norm_mul] at h11
  linarith [mul_le_mul_of_nonneg_left hn hδ.le]

/-- There is only one time on the ends. -/
private theorem IsEndTime.eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H₁ X] [IsManifold I₁ ∞ X]
    {T : MetricFrame I₁ X 4} {κ : Type*} {Φ : κ → T.End J} {s s' : X → ℝ} (h : IsEndTime Φ s)
    (h' : IsEndTime Φ s') : s = s' := by
  funext x
  by_cases hx : x ∈ ⋃ k, (Φ k).map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    rw [← (Φ k).map.right_inv hk]
    exact (h.apply_map k _ ((Φ k).map.map_target hk)).trans
      (h'.apply_map k _ ((Φ k).map.map_target hk)).symm
  · exact (h.eq_neg_one x hx).trans (h'.eq_neg_one x hx).symm

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {K : SliceDatum J} {E₁ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁]
  [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {X : Type*} [TopologicalSpace X] [ChartedSpace H₁ X] [IsManifold I₁ ∞ X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X] {x y : K.CriticalClass}
  {m m' : ℕ}

section Half

variable {ε : ℝ} (L : Half I₁ X K ε)

/-- The connections on a half which are irreducible on the slices at the times in `Z`. -/
private def Half.irreducibles (Z : Set ℝ) : Set (X → FormSpace) :=
  {A | L.bundle.IsConnection A ∧ A ∈ L.ends.irreducibleOn Z}

omit [SigmaCompactSpace X] in
variable {L} in
/-- Far out all slices of anti-self-dual connections are irreducible. -/
private theorem Half.HasFlatNumber.exists_irreducibles (hL : L.HasFlatNumber x m) :
    ∃ a₀ : ℝ, ∀ Z : Set ℝ, IsCompact Z → Z ⊆ Ioi a₀ →
      (∀ A ∈ L.irreducibles Z, ∀ u ∈ L.bundle.gaugeGroup,
        L.bundle.gaugeTransform u A ∈ L.irreducibles Z) ∧
      ∀ A ∈ L.ends.solutions 0, L.bundle.IsNeighbourhood (L.irreducibles Z) A := by
  obtain ⟨a₀, h⟩ := (hL.isRegularUpTo 4).exists_isNeighbourhood
  refine ⟨max a₀ 0, fun Z hZ hZa => ⟨fun A hA u hu => ⟨hA.1.gaugeTransform hu,
    L.ends.gaugeTransform_mem_irreducibleOn (fun t ht => (le_max_right _ _).trans_lt (hZa ht))
      hA.2 hu⟩, fun A hA => (h Z hZ (hZa.trans (Ioi_subset_Ioi (le_max_left _ _))) A hA).mono
        fun B hB hB' => ⟨hB, hB'⟩⟩⟩

/-- The two-form of the surface on the half `L`, cut off on the end.  The cut moves to infinity with
`t`. -/
def Half.surfaceForm (s : X → ℝ) {a b : ℝ} (θ : L.ends.SliceFields a b)
    (t : ℕ) : SectionForm X FormSpace 2 :=
  θ.surfaceForm (fun x => surfaceBivector (1 / π * halfCut (s x - ((⌈b⌉₊ + t : ℕ) - 5 / 4))))
    (D := (⌈b⌉₊ + t : ℕ) - 5 / 4 + 5) (by
      push_cast
      linarith [Nat.le_ceil b, (t.cast_nonneg : (0 : ℝ) ≤ t)])

/-- The forms of surfaces on a half can be integrated. -/
theorem Half.exists_isIntegrand_surfaceForm {s : X → ℝ}
    (hs : IsEndTime (fun k => (L.ends.toEnd (.inl k)).toEnd) s) {a b : ℝ} (ha : 3 < a)
    (hab : a ≤ b) (θ : L.ends.SliceFields a b) (t : ℕ) {S : Set (X → FormSpace)}
    (hS : ∀ A ∈ S, L.bundle.IsNeighbourhood
      (L.ends.irreducibleOn (Icc a ((⌈b⌉₊ + t : ℕ) - 5 / 4 + 5))) A) :
    ∃ Ω', L.bundle.IsIntegrand S (L.surfaceForm s θ t) Ω' := by
  obtain ⟨κ₁, hT⟩ := L.exists_hasPlaneFactor
  refine hs.exists_isIntegrand hT θ (by linarith) ?_ _ hS _
  push_cast
  linarith [Nat.le_ceil b, (t.cast_nonneg : (0 : ℝ) ≤ t)]

variable [ConnectedSpace X] [ConnectedSpace K.Slice]

/-- The number of two copies of the surface on the half `L`, divided by the number of a point. -/
def Half.surfaceNumber (s : X → ℝ) {a b : ℝ} (θ : L.ends.SliceFields a b)
    (u : K.CriticalClass) (t : ℕ) : ℂ :=
  (1 / (4 * π ^ 2)) ^ 2 * L.ends.integral (L.signs (singleLimit u))
    ((L.surfaceForm s θ t).wedge (L.surfaceForm s θ t)) / (-(1 / (2 * π ^ 2)) *
      L.ends.integral (L.signs (singleLimit u)) (K.pointForm.comap
        (sliceForm (L.ends.endAt (.inl ())).map (ε * a))))

omit [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace X] [BorelSpace X] in
/-- There are fields of connections on a half which are those of the slices far out. -/
private theorem Half.exists_sliceFields {a : ℝ} (ha : 0 ≤ a) :
    ∃ b₀, ∀ b ≥ b₀, Nonempty (L.ends.SliceFields a b) := by
  obtain ⟨t₀⟩ : Nonempty K.Slice := ConnectedSpace.toNonempty
  exact L.ends.exists_sliceFields ((L.ends.exists_mem_time_pos (k := .inl ()) t₀ isClopen_univ
    univ_nonempty).imp fun _ h => h.2) ha

end Half

variable [ConnectedSpace X] [ConnectedSpace K.Slice] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H₁ Y] [IsManifold I₁ ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
  [SigmaCompactSpace Y] [ConnectedSpace Y] {L : Half I₁ X K 1} {R : Half I₁ Y K (-1)} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- **Two copies of the surface** on a closed sum are almost those on its parts, which are cut off
late on the ends. -/
theorem ClosedSum.exists_norm_sub_le (S : ClosedSum I M L R)
    (hE : finrank ℝ E = 4) (hE₁ : finrank ℝ E₁ = 4) (hE' : finrank ℝ E' = 3)
    (hL : L.ends.IsRegularUpTo 0 4) (hR : R.ends.IsRegularUpTo 0 4)
    (hS : ∀ᶠ n in atTop, ∀ A, (S.bundle n).IsSolution 0 A →
      (0 : Perturbation (S.bundle n)).IsRegularPoint 4 A)
    (hp : ∀ᶠ n in atTop, ((0 : Perturbation (S.bundle n)).family Unit).IsProperAt ())
    {o : ∀ n, ((0 : Perturbation (S.bundle n)).family Unit).Signs univ}
    (ho : ∀ᶠ n in atTop, (o n).IsInvariant) :
    ∃ a₀ : ℝ, ∀ a > a₀, ∀ {b : ℝ}, a ≤ b → ∀ (θ' : L.ends.SliceFields a b)
      (θ'' : R.ends.SliceFields a b) {δ : ℝ}, 0 < δ →
    ∀ᶠ t : ℕ in atTop, ∀ᶠ n in atTop, ‖((0 : Perturbation (S.bundle n)).problem.integral univ
      (o n).sgn ((((S.bundle n).surfaceForm fun _ => surfaceBivector (1 / π)).wedge
        ((S.bundle n).surfaceForm fun _ => surfaceBivector (1 / π))).onPairs Unit) : ℂ) -
      ((S.ends n).integral (P := 0) (x := isEmptyElim) ((o n).mono fun _ _ => trivial)
        ((S.neck n).wedge ((L.surfaceForm S.leftTime θ' t).wedge (L.surfaceForm S.leftTime θ' t))
          fun _ => AlternatingMap.constOfIsEmpty ℝ (Y → FormSpace) (Fin 0) (1 : ℝ)) +
      2 * (S.ends n).integral (P := 0) (x := isEmptyElim) ((o n).mono fun _ _ => trivial)
        ((S.neck n).wedge (L.surfaceForm S.leftTime θ' t) (R.surfaceForm S.rightTime θ'' t)) +
      (S.ends n).integral (P := 0) (x := isEmptyElim) ((o n).mono fun _ _ => trivial)
        ((S.neck n).wedge (fun _ => AlternatingMap.constOfIsEmpty ℝ (X → FormSpace) (Fin 0) (1 : ℝ))
          ((R.surfaceForm S.rightTime θ'' t).wedge (R.surfaceForm S.rightTime θ'' t))))‖ ≤ δ := by
  obtain ⟨s₀⟩ : Nonempty K.Slice := ConnectedSpace.toNonempty
  have hX (U : Set X) (hU : IsClopen U) (hU' : U.Nonempty) :=
    L.ends.exists_mem_time_pos (k := .inl ()) s₀ hU hU'
  have hY (U : Set Y) (hU : IsClopen U) (hU' : U.Nonempty) :=
    R.ends.exists_mem_time_pos (k := .inl ()) s₀ hU hU'
  obtain ⟨a₀, h1⟩ := S.exists_abs_integral_le hX hY hE hE₁ hE' hL hR hS
  obtain ⟨a₁, h2⟩ := S.isStretching.eventually_mem_sliceIrreducibles hX hY hE hE₁ hE₁ hE' (d := 4)
    (by norm_num) hL hR
  refine ⟨max (max a₀ a₁) 3, fun a ha b hab θ' θ'' δ hδ => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at ha
  obtain ⟨⟨ha₀, ha₁⟩, ha⟩ := ha
  obtain ⟨m₀, hm⟩ := h1 a ha₀ (by linarith) θ' θ'' (1 / π) hδ
  filter_upwards [eventually_ge_atTop m₀] with t ht
  have hb : b ≤ (⌈b⌉₊ + t : ℕ) := (Nat.le_ceil b).trans (by simp)
  set m := ⌈b⌉₊ + t
  filter_upwards [hm m (ht.trans (Nat.le_add_left _ _)), hS, hp, h2 a ha₁, ho,
    eventually_ge_atTop (m + 3)] with n h2 h3 h4 h5 ho h6
  have h6 : (m : ℝ) + 3 ≤ n := by exact_mod_cast h6
  have h7 (A) (hA : (S.bundle n).IsSolution (0 : Perturbation (S.bundle n)).toFun A) :
      A ∈ (S.neck n).sliceIrreducibles (S.bundle n) L.ends a :=
    h5 isEmptyElim A (((S.ends n).solutions_ofDimension_eq (P := 0) (k := 4) h3 isEmptyElim).ge
      ⟨Perturbation.isSolution_problem_iff.2 hA, trivial⟩)
  have hX := S.isStretching.joinsEnds n
  obtain ⟨θ, hθ⟩ := hX.exists_isJointField ha hab (by linarith) θ' θ''
  obtain ⟨κ₀, hT⟩ := S.exists_hasPlaneFactor n
  obtain ⟨κ₁, hT'⟩ := L.exists_hasPlaneFactor
  obtain ⟨κ₂, hT''⟩ := R.exists_hasPlaneFactor
  have h8 := hθ.integral_eq Perturbation.hasSmoothBounds_zero.isSmoothTerm h4 ho h3 hX hT hT'
    hT'' h7 (S.ends n) isEmptyElim ha (by linarith) (D := m - 5 / 4) (by linarith) (by linarith)
    (by linarith) (1 / π)
  exact (congrArg norm (sub_eq_of_eq_add h8)).trans_le
    ((Complex.norm_real _).trans_le (h2 θ hθ (o n) ho h4))

/-- **The number of two copies of the surface**, divided by that of a point, is almost the sum of
two numbers for the halves. -/
theorem ClosedSum.HasNumbers.exists_norm_div_sub_le {S : ClosedSum I M L R} {p q : ℕ → ℝ}
    (h : S.HasNumbers p q) (hL : L.HasFlatNumber x m) (hR : R.HasFlatNumber y m')
    (hS : ∀ᶠ n in atTop, ((0 : Perturbation (S.bundle n)).family Unit).IsProperAt () ∧
      ∃ A, (S.bundle n).IsConnection A ∧
        (0 : Perturbation (S.bundle n)).problem.HasDimension ((), A) 4)
    (hE : finrank ℝ E = 4) (hE₁ : finrank ℝ E₁ = 4) (hE' : finrank ℝ E' = 3) {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ n in atTop, c ≤ |p n|) :
    ∃ a₀ : ℝ, ∀ a > a₀, ∀ {b : ℝ}, a ≤ b → ∀ (θ' : L.ends.SliceFields a b)
      (θ'' : R.ends.SliceFields a b) {δ : ℝ}, 0 < δ → ∀ᶠ t in atTop, ∀ᶠ n in atTop,
        ‖(q n / p n : ℂ) - (L.surfaceNumber S.leftTime θ' y t +
          R.surfaceNumber S.rightTime θ'' x t)‖ ≤ δ := by
  have h1 (n) : ∃ o : ((0 : Perturbation (S.bundle n)).family Unit).Signs univ,
      (S.bundle n).HasNumbers (fun _ => surfaceBivector (1 / π)) (p n) (q n) → o.IsInvariant ∧
        -(1 / (2 * π ^ 2)) * (0 : Perturbation (S.bundle n)).problem.integral univ o.sgn
          ((S.bundle n).pointClassForm.onPairs Unit) = p n * (S.frame n).volume.real univ ∧
        (1 / (4 * π ^ 2)) ^ 2 * (0 : Perturbation (S.bundle n)).problem.integral univ o.sgn
          ((((S.bundle n).surfaceForm fun _ => surfaceBivector (1 / π)).wedge
            ((S.bundle n).surfaceForm fun _ => surfaceBivector (1 / π))).onPairs Unit) = q n := by
    by_cases hn : (S.bundle n).HasNumbers (fun _ => surfaceBivector (1 / π)) (p n) (q n)
    · exact hn.exists_signs.imp fun o ho _ => ho
    · exact ⟨S.signs n univ, fun h => (hn h).elim⟩
  choose o ho using h1
  have hreg : ∀ᶠ n in atTop, ∀ A, (S.bundle n).IsSolution 0 A →
      (0 : Perturbation (S.bundle n)).IsRegularPoint 4 A :=
    h.mono fun n h A hA => h.isRegularPoint hA
  have hprop := hS.mono fun _ h => h.1
  obtain ⟨χ, hχ, key⟩ := S.tendsto_integral hL hR hE hE₁ hE' hreg hprop
    (hS.mono fun _ h => h.2) (o := o)
  obtain ⟨t₀, ht₀⟩ := S.exists_integral_pointForm_eq hL hR hE hE₁ hE' (o := o) (p := p) (by
    filter_upwards [h, hreg, hprop] with n h h' h''
    exact ⟨h', h'', (ho n h).1, (ho n h).2.1⟩)
  obtain ⟨R₁, hR₁⟩ := hL.exists_irreducibles
  obtain ⟨R₂, hR₂⟩ := hR.exists_irreducibles
  obtain ⟨a₀, ha₀⟩ := S.exists_norm_sub_le hE hE₁ hE' (hL.isRegularUpTo 4) (hR.isRegularUpTo 4) hreg
    hprop (h.mono fun n h => (ho n h).1)
  refine ⟨max (max R₁ R₂) (max (max a₀ 3) t₀), fun a ha b hab θ' θ'' δ hδ => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at ha
  obtain ⟨⟨ha₁, ha₂⟩, ⟨haa, ha3⟩, hat⟩ := ha
  -- forms on one half
  have hl {Z : Set ℝ} (hZ : IsCompact Z) (hZa : Z ⊆ Ici a) {k : ℕ} (hk : k + 0 = 4)
      {Ω : SectionForm X FormSpace k} {Ω' : SectionForm X FormSpace (k + 1)}
      (hΩ : L.bundle.IsIntegrand (L.irreducibles Z) Ω Ω') :
      Tendsto (fun n => (S.ends n).integral (P := 0) (x := isEmptyElim)
        ((o n).mono fun _ _ => trivial) ((S.neck n).wedge Ω fun _ =>
          AlternatingMap.constOfIsEmpty ℝ (Y → FormSpace) (Fin 0) (1 : ℝ)) - χ n *
            (L.ends.integral (L.signs (singleLimit y)) Ω * m')) atTop (𝓝 0) := by
    obtain ⟨h1, h2⟩ := hR₁ Z hZ (hZa.trans (Ici_subset_Ioi.2 ha₁))
    have h := key hk h1 (fun _ _ _ _ => mem_univ _) h2
      (fun A _ => ⟨∅, isCompact_empty, 0, 1, one_pos, fun _ _ _ => mem_univ _⟩) hΩ
        (isIntegrand_one univ)
    rwa [finsum_eq_single _ y fun u hu => by rw [hR.integral_eq_zero_of_ne hu, mul_zero],
      hR.integral_one hE₁] at h
  have hr {Z : Set ℝ} (hZ : IsCompact Z) (hZa : Z ⊆ Ici a) {k : ℕ} (hk : 0 + k = 4)
      {Ω : SectionForm Y FormSpace k} {Ω' : SectionForm Y FormSpace (k + 1)}
      (hΩ : R.bundle.IsIntegrand (R.irreducibles Z) Ω Ω') :
      Tendsto (fun n => (S.ends n).integral (P := 0) (x := isEmptyElim)
        ((o n).mono fun _ _ => trivial) ((S.neck n).wedge (fun _ =>
          AlternatingMap.constOfIsEmpty ℝ (X → FormSpace) (Fin 0) (1 : ℝ)) Ω) - χ n *
            (m * R.ends.integral (R.signs (singleLimit x)) Ω)) atTop (𝓝 0) := by
    obtain ⟨h1, h2⟩ := hR₂ Z hZ (hZa.trans (Ici_subset_Ioi.2 ha₂))
    have h := key hk (fun _ _ _ _ => mem_univ _) h1
      (fun A _ => ⟨∅, isCompact_empty, 0, 1, one_pos, fun _ _ _ => mem_univ _⟩) h2
        (isIntegrand_one univ) hΩ
    rwa [finsum_eq_single _ x fun u hu => by rw [hL.integral_eq_zero_of_ne hu, zero_mul],
      hL.integral_one hE₁] at h
  -- the number of a point
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h3 := (hl (Ω := K.pointForm.comap (sliceForm (L.ends.endAt (.inl ())).map (1 * a)))
    (isCompact_singleton (x := a)) (singleton_subset_iff.2 self_mem_Ici) rfl
      (L.ends.isIntegrand_pointForm (by linarith) (.inl ()))).const_mul (-(1 / (2 * π ^ 2)) : ℂ)
  have h4 := (hr (Ω := K.pointForm.comap (sliceForm (R.ends.endAt (.inl ())).map (-1 * a)))
    (isCompact_singleton (x := a)) (singleton_subset_iff.2 self_mem_Ici) rfl
      (R.ends.isIntegrand_pointForm (by linarith) (.inl ()))).const_mul (-(1 / (2 * π ^ 2)) : ℂ)
  rw [mul_zero] at h3 h4
  refine eventually_norm_div_sub_le (A := fun t => (1 / (4 * π ^ 2)) ^ 2 *
    L.ends.integral (L.signs (singleLimit y)) ((L.surfaceForm S.leftTime θ' t).wedge
      (L.surfaceForm S.leftTime θ' t))) (B := fun t => (1 / (4 * π ^ 2)) ^ 2 *
    R.ends.integral (R.signs (singleLimit x)) ((R.surfaceForm S.rightTime θ'' t).wedge
      (R.surfaceForm S.rightTime θ'' t))) (a := m) (b := m') (χ := fun n => χ n)
    (p := fun n => p n) (q := fun n => q n) hc
    (hp.mono fun n hn => hn.trans_eq (Complex.norm_real _).symm)
    (fun n => by rcases hχ n with h | h <;> simp [h]) (h3.congr' ?_) (h4.congr' ?_)
    (fun δ hδ => ?_) hδ
  · filter_upwards [ht₀ a hat] with n h
    have h := h.2
    rw [← one_mul a] at h
    rw [h]
    push_cast
    field_simp
    ring
  · filter_upwards [ht₀ a hat] with n h
    have h := h.1
    rw [← neg_one_mul a] at h
    rw [h]
    push_cast
    field_simp
    ring
  -- the number of two copies of the surface
  filter_upwards [ha₀ a haa hab θ' θ'' (half_pos hδ)] with t h5
  set Z := Icc a ((⌈b⌉₊ + t : ℕ) - 5 / 4 + 5)
  have hZ : IsCompact Z := isCompact_Icc
  have hZa : Z ⊆ Ici a := Icc_subset_Ici_self
  have hZ0 : Z ⊆ Ioi 0 := hZa.trans (Ici_subset_Ioi.2 (by linarith))
  have hX := S.isStretching.joinsEnds 0
  obtain ⟨Ω, h6⟩ := L.exists_isIntegrand_surfaceForm hX.isEndTime_left ha3 hab θ' t
    (S := L.irreducibles Z) fun A hA => Ends.isNeighbourhood_irreducibleOn hA.1 hZ hZ0 hA.2
  obtain ⟨Ω', h7⟩ := R.exists_isIntegrand_surfaceForm hX.isEndTime_right ha3 hab θ'' t
    (S := R.irreducibles Z) fun A hA => Ends.isNeighbourhood_irreducibleOn hA.1 hZ hZ0 hA.2
  have h8 := hl hZ hZa (k := 2 + 2) rfl (h6.wedge h6)
  have h9 := hr hZ hZa (k := 2 + 2) rfl (h7.wedge h7)
  have i₁ := hR₁ Z hZ (hZa.trans (Ici_subset_Ioi.2 ha₁))
  have i₂ := hR₂ Z hZ (hZa.trans (Ici_subset_Ioi.2 ha₂))
  have h10 := key (k := 2) (j := 2) rfl i₁.1 i₂.1 i₁.2 i₂.2 h6 h7
  simp only [hL.integral_eq_zero _ (show ¬ 4 ∣ 2 by decide), zero_mul, finsum_zero, mul_zero,
    sub_zero] at h10
  have h11 := ((h8.add (h10.const_mul 2)).add h9).norm
  simp only [mul_zero, add_zero, norm_zero] at h11
  filter_upwards [h5, h11.eventually_le_const (half_pos hδ), h] with n h5 h12 h
  rw [← (ho n h).2.2]
  set z := (0 : Perturbation (S.bundle n)).problem.integral univ (o n).sgn
    ((((S.bundle n).surfaceForm fun _ => surfaceBivector (1 / π)).wedge
      ((S.bundle n).surfaceForm fun _ => surfaceBivector (1 / π))).onPairs Unit)
  have h13 := (norm_add_le _ _).trans (add_le_add h5 h12)
  rw [add_halves] at h13
  have h14 : ‖(((1 / (4 * π ^ 2)) ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 ?_)
    nlinarith [Real.pi_gt_three]
  refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _) h14).trans h13)
  rw [← norm_mul]
  congr 1
  push_cast
  ring

variable {X' Y' : Type*} [TopologicalSpace X'] [ChartedSpace H₁ X'] [IsManifold I₁ ∞ X']
  [MeasurableSpace X'] [BorelSpace X'] [T2Space X'] [SigmaCompactSpace X'] [ConnectedSpace X']
  [TopologicalSpace Y'] [ChartedSpace H₁ Y'] [IsManifold I₁ ∞ Y'] [MeasurableSpace Y']
  [BorelSpace Y'] [T2Space Y'] [SigmaCompactSpace Y'] [ConnectedSpace Y']
  {L' : Half I₁ X' K 1} {R' : Half I₁ Y' K (-1)} {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {M₁ M₂ M₃ : Type*}
  [TopologicalSpace M₁] [ChartedSpace H₂ M₁] [IsManifold I₂ ∞ M₁] [MeasurableSpace M₁]
  [BorelSpace M₁] [T2Space M₁] [CompactSpace M₁] [ConnectedSpace M₁] [TopologicalSpace M₂]
  [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [MeasurableSpace M₂] [BorelSpace M₂] [T2Space M₂]
  [CompactSpace M₂] [ConnectedSpace M₂] [TopologicalSpace M₃] [ChartedSpace H₂ M₃]
  [IsManifold I₂ ∞ M₃] [MeasurableSpace M₃] [BorelSpace M₃] [T2Space M₃] [CompactSpace M₃]
  [ConnectedSpace M₃] {p q p₁ q₁ p₂ q₂ p₃ q₃ : ℕ → ℝ} {n n' : ℕ}

/-- **The numbers for surfaces which cross the neck**, divided by those for a point, are sums of one
number for each half. -/
theorem ClosedSum.HasNumbers.tendsto_div {S : ClosedSum I M L R} (h : S.HasNumbers p q)
    {S₁ : ClosedSum I₂ M₁ L' R} (h₁ : S₁.HasNumbers p₁ q₁) {S₂ : ClosedSum I₂ M₂ L R'}
    (h₂ : S₂.HasNumbers p₂ q₂) {S₃ : ClosedSum I₂ M₃ L' R'} (h₃ : S₃.HasNumbers p₃ q₃)
    (hS : ∀ᶠ n in atTop, ((0 : Perturbation (S.bundle n)).family Unit).IsProperAt () ∧
      ∃ A, (S.bundle n).IsConnection A ∧
        (0 : Perturbation (S.bundle n)).problem.HasDimension ((), A) 4)
    (hS₁ : ∀ᶠ n in atTop, ((0 : Perturbation (S₁.bundle n)).family Unit).IsProperAt () ∧
      ∃ A, (S₁.bundle n).IsConnection A ∧
        (0 : Perturbation (S₁.bundle n)).problem.HasDimension ((), A) 4)
    (hS₂ : ∀ᶠ n in atTop, ((0 : Perturbation (S₂.bundle n)).family Unit).IsProperAt () ∧
      ∃ A, (S₂.bundle n).IsConnection A ∧
        (0 : Perturbation (S₂.bundle n)).problem.HasDimension ((), A) 4)
    (hS₃ : ∀ᶠ n in atTop, ((0 : Perturbation (S₃.bundle n)).family Unit).IsProperAt () ∧
      ∃ A, (S₃.bundle n).IsConnection A ∧
        (0 : Perturbation (S₃.bundle n)).problem.HasDimension ((), A) 4)
    (hE : finrank ℝ E = 4) (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4)
    (hE' : finrank ℝ E' = 3) (hL : L.HasFlatNumber x m)
    (hL' : L'.HasFlatNumber x m') (hR : R.HasFlatNumber y n) (hR' : R'.HasFlatNumber y n') {c : ℝ}
    (hc : 0 < c) (hp : ∀ᶠ n in atTop, c ≤ |p n| ∧ c ≤ |p₁ n| ∧ c ≤ |p₂ n| ∧ c ≤ |p₃ n|) :
    Tendsto (fun n => q n / p n + q₃ n / p₃ n - (q₁ n / p₁ n + q₂ n / p₂ n)) atTop (𝓝 0) := by
  obtain ⟨a₀, h0⟩ := h.exists_norm_div_sub_le hL hR hS hE hE₁ hE' hc (hp.mono fun n h => h.1)
  obtain ⟨a₁, h1⟩ := h₁.exists_norm_div_sub_le hL' hR hS₁ hE₂ hE₁ hE' hc (hp.mono fun n h => h.2.1)
  obtain ⟨a₂, h2⟩ := h₂.exists_norm_div_sub_le hL hR' hS₂ hE₂ hE₁ hE' hc
    (hp.mono fun n h => h.2.2.1)
  obtain ⟨a₃, h3⟩ := h₃.exists_norm_div_sub_le hL' hR' hS₃ hE₂ hE₁ hE' hc
    (hp.mono fun n h => h.2.2.2)
  obtain ⟨a, ha⟩ := exists_gt (max (max 0 a₀) (max a₁ (max a₂ a₃)))
  simp only [max_lt_iff] at ha
  obtain ⟨⟨ha, ha₀⟩, ha₁, ha₂, ha₃⟩ := ha
  obtain ⟨b₀, hb₀⟩ := L.exists_sliceFields ha.le
  obtain ⟨b₁, hb₁⟩ := L'.exists_sliceFields ha.le
  obtain ⟨b₂, hb₂⟩ := R.exists_sliceFields ha.le
  obtain ⟨b₃, hb₃⟩ := R'.exists_sliceFields ha.le
  obtain ⟨b, hb⟩ := exists_gt (max (max a b₀) (max b₁ (max b₂ b₃)))
  simp only [max_lt_iff] at hb
  obtain ⟨⟨hab, h4⟩, h5, h6, h7⟩ := hb
  obtain ⟨θ⟩ := hb₀ b h4.le
  obtain ⟨θ₁⟩ := hb₁ b h5.le
  obtain ⟨θ₂⟩ := hb₂ b h6.le
  obtain ⟨θ₃⟩ := hb₃ b h7.le
  have e₁ : S₁.rightTime = S.rightTime := (S₁.isStretching.joinsEnds 0).isEndTime_right.eq
    (S.isStretching.joinsEnds 0).isEndTime_right
  have e₂ : S₂.leftTime = S.leftTime := (S₂.isStretching.joinsEnds 0).isEndTime_left.eq
    (S.isStretching.joinsEnds 0).isEndTime_left
  have e₃ : S₃.leftTime = S₁.leftTime := (S₃.isStretching.joinsEnds 0).isEndTime_left.eq
    (S₁.isStretching.joinsEnds 0).isEndTime_left
  have e₄ : S₃.rightTime = S₂.rightTime := (S₃.isStretching.joinsEnds 0).isEndTime_right.eq
    (S₂.isStretching.joinsEnds 0).isEndTime_right
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  have hδ' : 0 < δ / 5 := by positivity
  obtain ⟨t, h4, h5, h6, h7⟩ := ((h0 a ha₀ hab.le θ θ₂ hδ').and ((h1 a ha₁ hab.le θ₁ θ₂ hδ').and
    ((h2 a ha₂ hab.le θ θ₃ hδ').and (h3 a ha₃ hab.le θ₁ θ₃ hδ')))).exists
  rw [e₁] at h5
  rw [e₂] at h6
  rw [e₃, e₄] at h7
  filter_upwards [h4, h5, h6, h7] with n h4 h5 h6 h7
  have h8 := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h4 h7))
    ((norm_add_le _ _).trans (add_le_add h5 h6)))
  refine (dist_zero_right _).trans_lt ((Complex.norm_real _).symm.trans_lt
    ((h8.trans_eq' ?_).trans_lt (by linarith)))
  congr 1
  push_cast
  ring

end FurtherProofs.InstantonKnot
