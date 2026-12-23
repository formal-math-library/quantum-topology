import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation
import Canon.Lemmas.FurtherNotions.FredholmK.Flatten
import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Family

/-!
# Fredholm families that are not normalised

The squares of the operators of a family `FurtherNotions.TwistedHilbertBundle.OddFredholm` are `1` up to
compact operators.  Over a compact space all families of odd self-adjoint Fredholm operators have
the same homotopy classes.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.fredholmFamilies`: the equivariant families of odd self-adjoint
  Fredholm operators.

## Main results

* `FurtherNotions.TwistedHilbertBundle.exists_joinedIn_fredholmFamilies`
* `FurtherNotions.TwistedHilbertBundle.homotopic_iff_joinedIn_fredholmFamilies`
-/

noncomputable section

open KTheory Set Topology
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A function of an operator is compact if it vanishes away from an interval and no vector
orthogonal to a subspace of finite dimension has values of the operator in this interval. -/
lemma isCompactOperator_cfc_of_orthogonal {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] {ε : ℝ} (hε : 0 ≤ ε)
    (hV : ∀ v ∈ Vᗮ, ‖A v‖ ≤ ε * ‖v‖ → v = 0) {f : ℝ → ℝ} (hf : Continuous f)
    (hfε : ∀ t, ε ≤ |t| → f t = 0) : IsCompactOperator (cfc f A : E →L[ℂ] E) := by
  let g : ℝ → ℝ := fun t => max (-ε) (min ε t)
  have hg : Continuous g := by fun_prop
  have h : A * cfc f A = cfc g A * cfc f A := by
    conv_lhs => enter [1]; rw [← cfc_id' ℝ A]
    rw [← cfc_mul _ _ _ (by fun_prop) (by fun_prop), ← cfc_mul _ _ _ (by fun_prop) (by fun_prop)]
    refine cfc_congr fun t _ => ?_
    rcases le_or_gt ε |t| with ht | ht
    · simp [hfε t ht]
    · rw [abs_lt] at ht
      simp [g, ht.1.le, ht.2.le]
  have hR : ∀ v ∈ (cfc f A : E →L[ℂ] E).range, ‖A v‖ ≤ ε * ‖v‖ := by
    rintro _ ⟨w, rfl⟩
    have hgn : ‖cfc g A‖ ≤ ε := norm_cfc_le hε fun t _ => abs_le.2
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    calc ‖A (cfc f A w)‖ = ‖cfc g A (cfc f A w)‖ := congrArg (fun B : E →L[ℂ] E => ‖B w‖) h
      _ ≤ ε * ‖cfc f A w‖ := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have : FiniteDimensional ℂ (cfc f A : E →L[ℂ] E).range := by
    refine Module.Finite.of_injective
      (V.orthogonalProjectionOnto.toLinearMap ∘ₗ Submodule.subtype _)
      ((injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext (hV v ?_ (hR v v.2)))
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.1 hv
  have : ProperSpace (cfc f A : E →L[ℂ] E).range := FiniteDimensional.proper_rclike ℂ _
  exact (isCompactOperator_of_locallyCompactSpace_dom
    (cfc f A : E →L[ℂ] E).rangeRestrict).clm_comp (cfc f A : E →L[ℂ] E).range.subtypeL

/-- **A compact family of self-adjoint Fredholm operators has a common gap around zero up to compact
operators**: functions that vanish away from a small interval have compact values at all of them. -/
theorem exists_pos_forall_isCompactOperator_cfc {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {a : Y → E →L[ℂ] E} (hc : Continuous a) (hs : ∀ y, IsSelfAdjoint (a y))
    (hF : ∀ y, (a y).IsFredholm) :
    ∃ ε > 0, ∀ f : ℝ → ℝ, Continuous f → (∀ t, ε ≤ |t| → f t = 0) →
      ∀ y, IsCompactOperator (cfc f (a y) : E →L[ℂ] E) := by
  suffices h : ∃ ε > 0, ∀ f : ℝ → ℝ, Continuous f → (∀ t, ε ≤ |t| → f t = 0) →
      ∀ y ∈ (univ : Set Y), IsCompactOperator (cfc f (a y) : E →L[ℂ] E) by simpa using h
  refine isCompact_univ.induction_on ⟨1, one_pos, by simp⟩ ?_ ?_ fun y _ => ?_
  · rintro s t hst ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun f hf hfε y hy => h f hf hfε y (hst hy)⟩
  · rintro s t ⟨ε, hε, h⟩ ⟨δ, hδ, h'⟩
    exact ⟨min ε δ, lt_min hε hδ, fun f hf hfε y hy => hy.elim
      (h f hf (fun t ht => hfε t ((min_le_left _ _).trans ht)) y)
      (h' f hf (fun t ht => hfε t ((min_le_right _ _).trans ht)) y)⟩
  · have hV := (hF y).finite_ker
    let V := (a y).ker
    obtain ⟨K, hK⟩ := ((a y).comp Vᗮ.subtypeL).antilipschitz_of_injective_of_isClosed_range
      ((injective_iff_map_eq_zero _).2 fun v hv =>
        Subtype.ext (inner_self_eq_zero.1 (v.2 (v : E) hv))) (by
      convert (hF y).isClosed_range using 1
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        exact ⟨v, rfl⟩
      · rintro _ ⟨v, rfl⟩
        refine ⟨⟨v - V.starProjection v, V.sub_starProjection_mem_orthogonal v⟩, ?_⟩
        have : a y (V.starProjection v) = 0 := V.starProjection_apply_mem v
        exact (map_sub (a y) _ _).trans (by rw [this, sub_zero]; rfl))
    let c : ℝ := K + 1
    have hc0 : 0 < c := by positivity
    refine ⟨{z | ‖a z - a y‖ < (4 * c)⁻¹}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (hc.sub continuous_const).norm continuous_const).mem_nhds (by simp [hc0])),
      (4 * c)⁻¹, by positivity, fun f hf hfε z hz => isCompactOperator_cfc_of_orthogonal (hs z) V
        (by positivity) (fun v hv hle => ?_) hf hfε⟩
    have h₁ : ‖v‖ ≤ K * ‖a y v‖ := by
      have := hK.le_mul_dist ⟨v, hv⟩ 0
      simpa using this
    have h₂ : ‖a y v‖ ≤ ‖a z v‖ + (4 * c)⁻¹ * ‖v‖ := by
      have h := norm_sub_norm_le (a y v) (a z v)
      have h' := (a z - a y).le_opNorm v
      rw [sub_apply, norm_sub_rev] at h'
      have hz' : ‖a z - a y‖ < (4 * c)⁻¹ := hz
      nlinarith [norm_nonneg v]
    have h₃ : (K : ℝ) * ‖a y v‖ ≤ c * (2 * (4 * c)⁻¹ * ‖v‖) :=
      mul_le_mul (by simp [c]) (by linarith) (norm_nonneg _) hc0.le
    have h₄ : c * (2 * (4 * c)⁻¹ * ‖v‖) = ‖v‖ / 2 := by field_simp; ring
    exact norm_le_zero_iff.1 (by linarith)

/-- A function of an operator with a gap around zero up to compact operators is Fredholm if the
function is bounded away from zero outside of the gap. -/
lemma isFredholm_cfc {A : E →L[ℂ] E} {ε m : ℝ} (hm : 0 < m)
    (h : ∀ f : ℝ → ℝ, Continuous f → (∀ t, ε ≤ |t| → f t = 0) →
      IsCompactOperator (cfc f A : E →L[ℂ] E)) (hA : IsSelfAdjoint A) {g : ℝ → ℝ}
    (hg : Continuous g) (hgm : ∀ t, ε ≤ |t| → m ≤ |g t|) : (cfc g A : E →L[ℂ] E).IsFredholm := by
  obtain ⟨q, hq, hgq⟩ : ∃ q : ℝ → ℝ, Continuous q ∧ ∀ t, ε ≤ |t| → g t * q t - 1 = 0 := by
    refine ⟨fun t => g t / max (g t ^ 2) (m ^ 2), hg.div ((hg.pow 2).max continuous_const)
      fun t => (lt_max_of_lt_right (by positivity)).ne', fun t ht => ?_⟩
    have h₁ : m ^ 2 ≤ g t ^ 2 := sq_le_sq.2 (by rw [abs_of_pos hm]; exact hgm t ht)
    have h₂ : g t ≠ 0 := abs_pos.1 (hm.trans_le (hgm t ht))
    simp only [max_eq_left h₁]
    field_simp
    ring
  have hc := h (fun t => g t * q t - 1) (by fun_prop) hgq
  rw [cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_mul _ _ _ (by fun_prop) (by fun_prop),
    cfc_const_one ℝ A] at hc
  exact FloerAnalysis.isFredholm_of_inverse_mod_compact
    (by rwa [(cfc_commute_cfc g q A).eq] at hc) hc

/-- Odd functions of operators that are carried to each other up to a sign are carried to each other
up to this sign. -/
lemma map_cfc_of_odd {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A : E →L[ℂ] E} {B : F →L[ℂ] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {W : E →L[ℝ] F} {s : ℤˣ} (h : ∀ v, W (A v) = ((s : ℤ) : ℂ) • B (W v)) {f : ℝ → ℝ}
    (hf : Continuous f) (hodd : ∀ t, f (-t) = -f t) (v : E) :
    W (cfc f A v) = ((s : ℤ) : ℂ) • cfc f B (W v) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using map_cfc_of_intertwine hA hB (fun v => by simpa using h v) hf v
  · have hn := map_cfc_of_intertwine hA hB.neg (W := W) (fun v => by simpa using h v) hf v
    rw [← cfc_comp_neg f _ (by fun_prop) hB] at hn
    simpa [hodd, cfc_neg] using hn

end Operator

namespace TwistedHilbertBundle

variable {τ : EquivariantTwist} {H : TwistedHilbertBundle τ}
  {a b : C(τ.space, H.fiber →L[ℂ] H.fiber)}

variable (H) in
/-- The continuous equivariant families of odd self-adjoint Fredholm operators. -/
def fredholmFamilies : Set C(τ.space, H.fiber →L[ℂ] H.fiber) :=
  {a | (∀ x, IsSelfAdjoint (a x) ∧ (a x).IsFredholm) ∧
    (∀ x v, a x (H.grading x v) = -H.grading x (a x v)) ∧
    ∀ e x v, H.op e x (a x v) = ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
      a (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v)}

/-- The normalised families are families of Fredholm operators. -/
lemma toFun_mem_fredholmFamilies (F : H.OddFredholm) : F.toFun ∈ H.fredholmFamilies :=
  ⟨fun x => ⟨F.isSelfAdjoint x, FloerAnalysis.isFredholm_of_inverse_mod_compact
    (F.isCompactOperator x) (F.isCompactOperator x)⟩, F.odd, F.op_toFun⟩

/-- An odd function of the operators of a Fredholm family is a Fredholm family if its values are
Fredholm. -/
lemma mem_fredholmFamilies_of_cfc (ha : a ∈ H.fredholmFamilies) {g : ℝ → ℝ} (hg : Continuous g)
    (hodd : ∀ t, g (-t) = -g t) (hb : ∀ x, b x = cfc g (a x)) (hF : ∀ x, (b x).IsFredholm) :
    b ∈ H.fredholmFamilies := by
  have hs := fun x => (ha.1 x).1
  refine ⟨fun x => ⟨hb x ▸ cfc_predicate _ _, hF x⟩, fun x v => ?_, fun e x v => ?_⟩
  · have h := map_cfc_of_odd (hs x) (hs x) (W := (H.grading x).restrictScalars ℝ) (s := -1)
      (fun v => by simp [ha.2.1]) hg hodd v
    rw [hb]
    simpa using (congrArg (- ·) h).symm
  · rw [hb, hb]
    exact map_cfc_of_odd (hs x) (hs _) (ha.2.2 e x) hg hodd v

/-- Fredholm families with squares `1` up to compact operators are normalised. -/
lemma mem_family_of_isCompactOperator (ha : a ∈ H.fredholmFamilies)
    (hc : ∀ x, IsCompactOperator (a x * a x - 1 : H.fiber →L[ℂ] H.fiber)) : a ∈ H.family :=
  ⟨⟨a, fun x => (ha.1 x).1, ha.2.1, hc, ha.2.2⟩, rfl⟩

/-- A function that is the sign outside of an interval. -/
def gapSign (ε t : ℝ) : ℝ := clamp (t / ε)

@[fun_prop]
lemma continuous_gapSign (ε : ℝ) : Continuous (gapSign ε) :=
  continuous_clamp.comp (continuous_id.div_const ε)

lemma gapSign_neg (ε t : ℝ) : gapSign ε (-t) = -gapSign ε t := by
  rw [gapSign, neg_div, clamp_neg]
  rfl

lemma gapSign_eq_sign {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ |t|) : gapSign ε t = Real.sign t := by
  have h : 1 ≤ (t / ε) ^ 2 := by
    rw [div_pow, one_le_div (by positivity)]
    exact sq_le_sq.2 (by rwa [abs_of_pos hε])
  rw [gapSign, clamp_eq_sign (by linarith)]
  rcases lt_trichotomy t 0 with h0 | rfl | h0
  · rw [Real.sign_of_neg h0, Real.sign_of_neg (div_neg_of_neg_of_pos h0 hε)]
  · simp
  · rw [Real.sign_of_pos h0, Real.sign_of_pos (div_pos h0 hε)]

/-- The segment from the identity to the sign is bounded away from zero. -/
lemma le_abs_segment {ε t r : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (ht : ε ≤ |t|)
    (hr : r ∈ Icc (0 : ℝ) 1) : ε ≤ |t + r * (gapSign ε t - t)| := by
  rw [gapSign_eq_sign hε ht]
  rcases lt_trichotomy t 0 with h0 | rfl | h0
  · rw [abs_of_neg h0] at ht
    rw [Real.sign_of_neg h0, le_abs]
    exact Or.inr (by nlinarith [hr.1, hr.2])
  · simp only [abs_zero] at ht
    linarith
  · rw [abs_of_pos h0] at ht
    rw [Real.sign_of_pos h0, le_abs]
    exact Or.inl (by nlinarith [hr.1, hr.2])

/-- The sign of a family outside of a gap. -/
def normalise (ε : ℝ) (ha : a ∈ H.fredholmFamilies) : C(τ.space, H.fiber →L[ℂ] H.fiber) :=
  ⟨fun x => cfc (gapSign ε) (a x),
    continuous_cfc_operator a.continuous (fun x => (ha.1 x).1) (continuous_gapSign ε)⟩

/-- The segment from a family to its sign. -/
lemma segment_apply (ε : ℝ) (ha : a ∈ H.fredholmFamilies) (r : ℝ) (x : τ.space) :
    (a + r • (normalise ε ha - a)) x = cfc (fun t => t + r * (gapSign ε t - t)) (a x) := by
  have := (ha.1 x).1
  rw [cfc_add _ _ _ (by fun_prop) (by fun_prop), cfc_const_mul _ _ _ (by fun_prop),
    cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_id' ℝ (a x)]
  rfl

variable {ε : ℝ}

/-- The sign of a Fredholm family outside of a gap is normalised. -/
lemma normalise_mem_family (hε : 0 < ε) (ha : a ∈ H.fredholmFamilies)
    (h : ∀ f : ℝ → ℝ, Continuous f → (∀ t, ε ≤ |t| → f t = 0) →
      ∀ x, IsCompactOperator (cfc f (a x) : H.fiber →L[ℂ] H.fiber)) :
    normalise ε ha ∈ H.family := by
  have hsq : ∀ t, ε ≤ |t| → gapSign ε t * gapSign ε t - 1 = 0 := fun t ht => by
    rw [gapSign_eq_sign hε ht]
    rcases lt_trichotomy t 0 with h0 | rfl | h0
    · simp [Real.sign_of_neg h0]
    · simp only [abs_zero] at ht
      linarith
    · simp [Real.sign_of_pos h0]
  have hc : ∀ x, IsCompactOperator (normalise ε ha x * normalise ε ha x - 1 :
      H.fiber →L[ℂ] H.fiber) := fun x => by
    have hs := (ha.1 x).1
    have := h (fun t => gapSign ε t * gapSign ε t - 1) (by fun_prop) hsq x
    rwa [cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_mul _ _ _ (by fun_prop) (by fun_prop),
      cfc_const_one ℝ (a x)] at this
  exact mem_family_of_isCompactOperator (mem_fredholmFamilies_of_cfc ha (continuous_gapSign ε)
    (gapSign_neg ε) (fun _ => rfl) fun x =>
      FloerAnalysis.isFredholm_of_inverse_mod_compact (hc x) (hc x)) hc

/-- A Fredholm family is joined to its sign outside of a gap. -/
lemma joinedIn_normalise (hε : 0 < ε) (hε₁ : ε ≤ 1) (ha : a ∈ H.fredholmFamilies)
    (h : ∀ f : ℝ → ℝ, Continuous f → (∀ t, ε ≤ |t| → f t = 0) →
      ∀ x, IsCompactOperator (cfc f (a x) : H.fiber →L[ℂ] H.fiber)) :
    JoinedIn H.fredholmFamilies a (normalise ε ha) := by
  refine ⟨⟨⟨fun r : I => a + (r : ℝ) • (normalise ε ha - a), by fun_prop⟩, by ext x : 1; simp,
    by ext x : 1; simp⟩,
    fun r => mem_fredholmFamilies_of_cfc ha (g := fun t => t + r * (gapSign ε t - t)) (by fun_prop)
      (fun t => by rw [gapSign_neg]; ring) (segment_apply ε ha r) fun x => ?_⟩
  show ((a + (r : ℝ) • (normalise ε ha - a)) x).IsFredholm
  rw [segment_apply]
  exact isFredholm_cfc hε (fun f hf hfε => h f hf hfε x) (ha.1 x).1 (by fun_prop)
    fun t ht => le_abs_segment hε hε₁ ht r.2

/-- A normalised family is joined to its sign outside of a gap by normalised families. -/
lemma joinedIn_family_normalise (hε : 0 < ε) (hε₁ : ε ≤ 1) (ha : a ∈ H.fredholmFamilies)
    (hc : ∀ x, IsCompactOperator (a x * a x - 1 : H.fiber →L[ℂ] H.fiber)) :
    JoinedIn H.family a (normalise ε ha) := by
  refine ⟨⟨⟨fun r : I => a + (r : ℝ) • (normalise ε ha - a), by fun_prop⟩, by ext x : 1; simp,
    by ext x : 1; simp⟩,
    fun r => ?_⟩
  show a + (r : ℝ) • (normalise ε ha - a) ∈ H.family
  have hsq : ∀ x, IsCompactOperator ((a + (r : ℝ) • (normalise ε ha - a)) x *
      (a + (r : ℝ) • (normalise ε ha - a)) x - 1 : H.fiber →L[ℂ] H.fiber) := fun x => by
    have hs := (ha.1 x).1
    have e := isCompactOperator_cfc (A := a x)
      (f := fun t => (t + r * (gapSign ε t - t)) * (t + r * (gapSign ε t - t)) - 1)
      (g := fun t => t * t - 1) (by fun_prop) (by fun_prop) ?_ fun t ht => ?_
    · rwa [cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_mul _ _ _ (by fun_prop) (by fun_prop),
        cfc_const_one ℝ (a x), ← segment_apply] at e
    · rw [cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_mul _ _ _ (by fun_prop) (by fun_prop),
        cfc_const_one ℝ (a x), cfc_id' ℝ (a x)]
      exact hc x
    · rcases mul_self_eq_one_iff.1 (sub_eq_zero.1 ht) with rfl | rfl
      · simp [gapSign_eq_sign hε (t := 1) (by simpa using hε₁)]
      · simp [gapSign_eq_sign hε (t := -1) (by simpa using hε₁), Real.sign_of_neg]
  exact mem_family_of_isCompactOperator (mem_fredholmFamilies_of_cfc ha
    (g := fun t => t + r * (gapSign ε t - t)) (by fun_prop) (fun t => by rw [gapSign_neg]; ring)
      (segment_apply ε ha r) fun x =>
        FloerAnalysis.isFredholm_of_inverse_mod_compact (hsq x) (hsq x)) hsq

/-- **Every family of odd self-adjoint Fredholm operators can be normalised.**  Over a compact space
it is joined by such families to one whose squares are `1` up to compact operators. -/
theorem exists_joinedIn_fredholmFamilies [CompactSpace τ.space] (ha : a ∈ H.fredholmFamilies) :
    ∃ F : H.OddFredholm, JoinedIn H.fredholmFamilies a F.toFun := by
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_isCompactOperator_cfc a.continuous (fun x => (ha.1 x).1)
    fun x => (ha.1 x).2
  have h' : ∀ f : ℝ → ℝ, Continuous f → (∀ t, min ε 1 ≤ |t| → f t = 0) →
      ∀ x, IsCompactOperator (cfc f (a x) : H.fiber →L[ℂ] H.fiber) :=
    fun f hf hfε => h f hf fun t ht => hfε t ((min_le_left _ _).trans ht)
  obtain ⟨F, hF⟩ := normalise_mem_family (lt_min hε one_pos) ha h'
  exact ⟨F, hF ▸ joinedIn_normalise (lt_min hε one_pos) (min_le_right _ _) ha h'⟩

/-- **The normalisation does not change the homotopy classes.**  Over a compact space two normalised
families are homotopic exactly when families of odd self-adjoint Fredholm operators join them. -/
theorem homotopic_iff_joinedIn_fredholmFamilies [CompactSpace τ.space] {F F' : H.OddFredholm} :
    TwistedFredholm.Homotopic ⟨H, F⟩ ⟨H, F'⟩ ↔
      JoinedIn H.fredholmFamilies F.toFun F'.toFun := by
  rw [homotopic_iff_joinedIn]
  refine ⟨fun h => h.mono ?_, fun ⟨γ, hγ⟩ => ?_⟩
  · rintro _ ⟨G, rfl⟩
    exact toFun_mem_fredholmFamilies G
  have hγc : Continuous fun p : I × τ.space => γ p.1 p.2 := by fun_prop
  have hγs : ∀ p : I × τ.space, IsSelfAdjoint (γ p.1 p.2) := fun p => ((hγ p.1).1 p.2).1
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_isCompactOperator_cfc hγc hγs fun p => ((hγ p.1).1 p.2).2
  have hε' := lt_min hε one_pos
  have hc := continuous_cfc_operator hγc hγs (continuous_gapSign (min ε 1))
  let N (t : I) : C(τ.space, H.fiber →L[ℂ] H.fiber) := normalise (min ε 1) (hγ t)
  have h₁ : JoinedIn H.family (N 0) (N 1) :=
    ⟨⟨(⟨_, hc⟩ : C(I × τ.space, _)).curry, ContinuousMap.ext fun _ => rfl,
      ContinuousMap.ext fun _ => rfl⟩, fun t => normalise_mem_family hε' (hγ t)
        fun f hf hfε x => h f hf (fun t ht => hfε t ((min_le_left _ _).trans ht)) (t, x)⟩
  have h₀ : JoinedIn H.family (γ 0) (N 0) := joinedIn_family_normalise hε' (min_le_right _ _) (hγ 0)
    fun x => by rw [γ.source]; exact F.isCompactOperator x
  have h₂ : JoinedIn H.family (γ 1) (N 1) := joinedIn_family_normalise hε' (min_le_right _ _) (hγ 1)
    fun x => by rw [γ.target]; exact F'.isCompactOperator x
  have h₃ := h₀.trans (h₁.trans h₂.symm)
  rwa [γ.source, γ.target] at h₃

end TwistedHilbertBundle

end FurtherNotions
