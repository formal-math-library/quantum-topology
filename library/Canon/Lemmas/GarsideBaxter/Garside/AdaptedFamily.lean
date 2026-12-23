import Canon.Lemmas.GarsideBaxter.Artin.Affine.VerticalOrbit
import Canon.Lemmas.GarsideBaxter.Artin.Affine.HorizontalOrder
import Canon.Lemmas.GarsideBaxter.Artin.TriangularBasis
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Basic

/-!
# Simple systems adapted to the defect

Let `E` be the Euler form of an ordering of the indices of an irreducible affine Coxeter matrix
and let the defect of `x` be `E δ x`. A family of positive roots is *adapted* when it is
triangular and obtuse, the defects go from positive through zero to negative, a positive root of
nonzero defect divides it in two by the signs of the Euler form, and its members of defect zero
form a simple system of their span. The positive roots in the span of an adapted family then have
nonnegative coefficients, for those of defect zero provided that some positive root of nonzero
defect in the span is orthogonal to them on the left.

* `GarsideBaxter.IsAdaptedFamily`: adapted families.
* `GarsideBaxter.IsAdaptedFamily.coeff_nonneg_of_vertical`,
  `GarsideBaxter.IsAdaptedFamily.coeff_nonneg_of_horizontal`: the nonnegative coefficients.
-/

namespace GarsideBaxter

open Finset Submodule

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- A triangular obtuse family of positive roots, sorted by defect, that every positive root of
nonzero defect divides in two and whose part of defect zero is a simple system. -/
structure IsAdaptedFamily (M : CoxeterMatrix B) (l : List B) {k : ℕ} (g : Fin k → B → ℝ) :
    Prop where
  isRoot : ∀ i, IsRoot M (g i)
  nonneg : ∀ i, 0 ≤ g i
  triangular : ∀ i j, i < j → eulerForm M l (g j) (g i) = 0
  upper : ∀ i j, i < j → eulerForm M l (g i) (g j) ≤ 0
  sorted : ∀ i j, i < j →
    (0 < eulerForm M l (nullVector M) (g j) → 0 < eulerForm M l (nullVector M) (g i)) ∧
      (eulerForm M l (nullVector M) (g i) < 0 → eulerForm M l (nullVector M) (g j) < 0)
  cut : ∀ x, IsRoot M x → 0 ≤ x → eulerForm M l (nullVector M) x ≠ 0 →
    ∃ p : Fin k → Prop, (∀ i j, p i → i < j → p j) ∧
      (∀ i, p i → 0 ≤ eulerForm M l (g i) x) ∧ ∀ i, ¬p i → 0 ≤ eulerForm M l x (g i)
  horizontal : ∀ x, IsRoot M x → 0 ≤ x → eulerForm M l (nullVector M) x = 0 →
    x ∈ span ℝ (g '' {i | eulerForm M l (nullVector M) (g i) = 0}) →
      ∃ d : Fin k → ℝ, 0 ≤ d ∧ ∑ i, d i • g i = x

namespace IsAdaptedFamily

variable {M : CoxeterMatrix B} {l : List B} {k : ℕ} {g : Fin k → B → ℝ}
  (hg : IsAdaptedFamily M l g) (hM : M.IsIrreducibleAffine) (hl : l.Nodup)
  (hmem : ∀ b, b ∈ l)

include hg hmem in
/-- The members have positive square for the Euler form. -/
theorem self_pos (i : Fin k) : 0 < eulerForm M l (g i) (g i) := by
  rw [(hg.isRoot i).eulerForm_self M hmem]
  exact one_pos

include hg hmem in
/-- The coefficients are unique. -/
theorem coeff_eq_zero {c : Fin k → ℝ} (h : ∑ i, c i • g i = 0) : c = 0 :=
  funext fun j => le_antisymm
    (TriangularBasis.coeff_nonpos (E := eulerForm M l) (p := fun _ => True)
      (fun _ _ _ _ => trivial) hg.triangular (fun i _ => hg.self_pos hmem i)
      (fun i j _ => hg.upper i j) (fun i _ => by simp [h]) j trivial)
    (TriangularBasis.coeff_nonneg (E := eulerForm M l) (p := fun _ => True)
      (fun _ _ _ _ => trivial) hg.triangular (fun i _ => hg.self_pos hmem i)
      (fun i j _ => hg.upper i j) (fun i _ => by simp [h]) j trivial)

include hg hmem in
/-- Two different members are obtuse for the form, and orthogonal for the Euler form on both
sides when they are orthogonal for the form. -/
theorem cartanForm_nonpos {i j : Fin k} (hij : i ≠ j) :
    cartanForm M (g i) (g j) ≤ 0 ∧
      (cartanForm M (g i) (g j) = 0 → eulerForm M l (g i) (g j) = 0) := by
  have e := eulerForm_add_flip M hmem (l := l) (g i) (g j)
  rcases hij.lt_or_gt with h | h
  · have := hg.triangular i j h
    have := hg.upper i j h
    exact ⟨by linarith, fun h0 => by linarith⟩
  · have := hg.triangular j i h
    have := hg.upper j i h
    exact ⟨by linarith, fun h0 => by linarith⟩

include hg hmem in
/-- **Vertical roots.** A positive root of nonzero defect in the span has nonnegative
coefficients. -/
theorem coeff_nonneg_of_vertical {x : B → ℝ} (hx : IsRoot M x) (hp : 0 ≤ x)
    (hd : eulerForm M l (nullVector M) x ≠ 0) {c : Fin k → ℝ} (hc : ∑ i, c i • g i = x) :
    0 ≤ c := by
  obtain ⟨p, hup, hright, hleft⟩ := hg.cut x hx hp hd
  intro j
  by_cases hj : p j
  · exact TriangularBasis.coeff_nonneg (E := eulerForm M l) hup hg.triangular
      (fun i _ => hg.self_pos hmem i) (fun i k _ => hg.upper i k) (fun i hi => hc ▸ hright i hi)
      j hj
  · exact TriangularBasis.coeff_nonneg_of_left (E := eulerForm M l) (p := fun i => ¬p i)
      (fun i k hk hik hi => hk (hup i k hi hik)) hg.triangular
      (fun i _ => hg.self_pos hmem i) (fun i k _ => hg.upper i k) (fun i hi => hc ▸ hleft i hi)
      j hj

include hg hmem in
/-- A root of nonzero defect in the span with one positive coefficient is positive, so all its
coefficients are nonnegative. -/
theorem coeff_nonneg_of_pos {x : B → ℝ} (hx : IsRoot M x)
    (hd : eulerForm M l (nullVector M) x ≠ 0) {c : Fin k → ℝ} (hc : ∑ i, c i • g i = x)
    {j : Fin k} (hj : 0 < c j) : 0 ≤ c := by
  rcases hx.nonneg_or_nonpos with hp | hn
  · exact hg.coeff_nonneg_of_vertical hmem hx hp hd hc
  · have h := hg.coeff_nonneg_of_vertical hmem hx.neg (neg_nonneg.2 hn) (by simpa using hd)
      (c := -c) (by simp [← hc, sum_neg_distrib])
    have := h j
    simp only [Pi.zero_apply, Pi.neg_apply] at this
    linarith

include hg hM hl hmem in
/-- A positive root of defect zero in the span has nonnegative coefficients at the members of
nonzero defect. -/
theorem coeff_nonneg_at_vertical {x : B → ℝ} (hx : IsRoot M x) (hp : 0 ≤ x)
    (hd : eulerForm M l (nullVector M) x = 0) {c : Fin k → ℝ} (hc : ∑ i, c i • g i = x)
    {j : Fin k} (hj : eulerForm M l (nullVector M) (g j) ≠ 0) : 0 ≤ c j := by
  rcases hj.lt_or_gt with hneg | hpos
  · refine TriangularBasis.coeff_nonneg (E := eulerForm M l)
      (p := fun i => eulerForm M l (nullVector M) (g i) < 0)
      (fun i i' hi hii' => (hg.sorted i i' hii').2 hi) hg.triangular
      (fun i _ => hg.self_pos hmem i) (fun i i' _ => hg.upper i i') (fun i hi => ?_) j hneg
    rw [hc]
    obtain ⟨m, s, hms⟩ := exists_orbitRoot_eq hM hl hmem (hg.isRoot i).neg (by simpa using hi)
    have := (eulerForm_orbitRoot_of_horizontal hM hl hmem hx hp hd m s).1
    rw [hms, map_neg, LinearMap.neg_apply] at this
    linarith
  · refine TriangularBasis.coeff_nonneg_of_left (E := eulerForm M l)
      (p := fun i => 0 < eulerForm M l (nullVector M) (g i))
      (fun i i' hi' hii' => (hg.sorted i i' hii').1 hi') hg.triangular
      (fun i _ => hg.self_pos hmem i) (fun i i' _ => hg.upper i i') (fun i hi => ?_) j hpos
    rw [hc]
    obtain ⟨m, s, hms⟩ := exists_orbitRoot_eq hM hl hmem (hg.isRoot i) hi
    exact hms ▸ (eulerForm_orbitRoot_of_horizontal hM hl hmem hx hp hd m s).2

include hg hmem in
/-- A vector `δ`-proportional combination with nonnegative coefficients is orthogonal to the
members outside its support, and so are the members of its support. -/
theorem eulerForm_eq_zero_of_support {e : Fin k → ℝ} (he : 0 ≤ e) {μ : ℝ}
    (hμ : ∑ i, e i • g i = μ • nullVector M) {i j : Fin k} (hi : e i ≠ 0) (hj : e j = 0) :
    cartanForm M (g i) (g j) = 0 ∧ eulerForm M l (g i) (g j) = 0 ∧
      eulerForm M l (g j) (g i) = 0 := by
  have h : ∑ t, e t * cartanForm M (g t) (g j) = 0 := by
    have := congrArg (fun v => cartanForm M v (g j)) hμ
    simpa [map_sum] using this
  have h0 := (sum_eq_zero_iff_of_nonpos (fun t _ => ?_)).1 h i (mem_univ i)
  · have hA : cartanForm M (g i) (g j) = 0 := (mul_eq_zero.1 h0).resolve_left hi
    have hij : i ≠ j := fun e' => hi (e' ▸ hj)
    exact ⟨hA, (hg.cartanForm_nonpos hmem hij).2 hA,
      (hg.cartanForm_nonpos hmem hij.symm).2 (by rwa [cartanForm_comm])⟩
  · by_cases ht : t = j
    · simp [ht, hj]
    · exact mul_nonpos_of_nonneg_of_nonpos (he t) (hg.cartanForm_nonpos hmem ht).1

/-- The coefficient vectors of roots that agree with `c` at the members of nonzero defect. -/
def sameVertical (M : CoxeterMatrix B) (l : List B) (g : Fin k → B → ℝ) (c : Fin k → ℝ) :
    Set (Fin k → ℝ) :=
  {c' | IsRoot M (∑ i, c' i • g i) ∧
    ∀ i, eulerForm M l (nullVector M) (g i) ≠ 0 → c' i = c i}

include hg hM hmem in
/-- There are only finitely many roots with prescribed coefficients of nonzero defect. -/
theorem finite_sameVertical (c : Fin k → ℝ) : (sameVertical M l g c).Finite := by
  refine Set.Finite.of_finite_image (f := fun c' : Fin k → ℝ =>
    (span ℝ {nullVector M}).mkQ (∑ i, c' i • g i))
    ((finite_image_mkQ_isRoot hM).subset ?_) fun a ha b hb h => ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact Set.mem_image_of_mem _ ha.1
  simp only [mkQ_apply, Submodule.Quotient.eq, mem_span_singleton] at h
  obtain ⟨r, hr⟩ := h
  let ι := {i : Fin k // eulerForm M l (nullVector M) (g i) = 0}
  have hsum : ∑ i, (a i - b i) • g i = r • nullVector M := by
    simp [sub_smul, sum_sub_distrib, hr]
  have hmem' : r • nullVector M ∈ span ℝ (Set.range fun i : ι => g i) := by
    rw [← hsum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : eulerForm M l (nullVector M) (g i) = 0
    · exact Submodule.smul_mem _ _ (subset_span ⟨⟨i, hi⟩, rfl⟩)
    · simp [ha.2 i hi, hb.2 i hi]
  have h0 : r • nullVector M = 0 := TriangularBasis.eq_zero_of_apply_eq_zero (E := eulerForm M l)
    (g := fun i : ι => g i.1) (fun i j hij => hg.triangular i.1 j.1 hij)
    (fun j => hg.self_pos hmem j.1) hmem'
    fun j => by rw [map_smul, eulerForm_nullVector_right hmem, j.2, neg_zero, smul_zero]
  exact funext fun i => sub_eq_zero.1 (congrFun (hg.coeff_eq_zero hmem (c := a - b)
    (by simpa [h0] using hsum)) i)

include hg hM hl hmem in
/-- A positive root of defect zero that uses a member of nonzero defect has nonnegative
coefficients, unless it agrees with a positive multiple of `δ` on the support of that multiple. -/
theorem coeff_nonneg_or_exceptional {x : B → ℝ} (hx : IsRoot M x) (hp : 0 ≤ x)
    (hd : eulerForm M l (nullVector M) x = 0) {c : Fin k → ℝ} (hc : ∑ i, c i • g i = x)
    (hv : ∃ j, eulerForm M l (nullVector M) (g j) ≠ 0 ∧ c j ≠ 0) :
    0 ≤ c ∨ ∃ (e : Fin k → ℝ) (μ : ℝ), 0 ≤ e ∧ 0 < μ ∧
      ∑ i, e i • g i = μ • nullVector M ∧ ∀ i, e i ≠ 0 → c i = e i := by
  by_contra hbad
  set Good : (Fin k → ℝ) → Prop := fun c' => 0 ≤ c' ∨ ∃ (e : Fin k → ℝ) (μ : ℝ), 0 ≤ e ∧ 0 < μ ∧
    ∑ i, e i • g i = μ • nullVector M ∧ ∀ i, e i ≠ 0 → c' i = e i
  obtain ⟨c₀, ⟨⟨hroot, hsame⟩, hc₀⟩, hmin⟩ :=
    Set.exists_min_image {c' | c' ∈ sameVertical M l g c ∧ ¬Good c'}
      (fun c' => ∑ b, (∑ i, c' i • g i) b)
      ((hg.finite_sameVertical hM hmem c).subset fun _ h => h.1)
      ⟨c, ⟨hc ▸ hx, fun _ _ => rfl⟩, hbad⟩
  have hnn : ∀ i, eulerForm M l (nullVector M) (g i) ≠ 0 → 0 ≤ c i := fun i =>
    hg.coeff_nonneg_at_vertical hM hl hmem hx hp hd hc
  have hdefect : ∑ i, c i * eulerForm M l (nullVector M) (g i) = 0 := by
    simpa [← hc, map_sum] using hd
  obtain ⟨j₀, hj₀, hcj₀⟩ := hv
  have hcpos : 0 < c j₀ := lt_of_le_of_ne (hnn j₀ hj₀) (Ne.symm hcj₀)
  -- besides any member there is another one of nonzero defect with positive coefficient
  have hother : ∀ j, ∃ i, i ≠ j ∧ eulerForm M l (nullVector M) (g i) ≠ 0 ∧ 0 < c i := fun j => by
    by_contra h
    push Not at h
    have hrest : ∀ i, i ≠ j → c i * eulerForm M l (nullVector M) (g i) = 0 := fun i hi => by
      by_cases hi' : eulerForm M l (nullVector M) (g i) = 0
      · simp [hi']
      · simp [le_antisymm (h i hi hi') (hnn i hi')]
    have hj : j₀ = j := by
      by_contra hne
      exact absurd (hrest j₀ hne) (mul_ne_zero hcj₀ hj₀)
    subst hj
    rw [sum_eq_single j₀ (fun i _ hi => hrest i hi) (by simp)] at hdefect
    exact mul_ne_zero hcj₀ hj₀ hdefect
  set y := ∑ i, c₀ i • g i
  have hdy : eulerForm M l (nullVector M) y = 0 := by
    refine Eq.trans ?_ hdefect
    simp only [y, map_sum, map_smul, smul_eq_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : eulerForm M l (nullVector M) (g i) = 0
    · simp [hi]
    · rw [hsame i hi]
  by_cases hA : ∃ j, 0 < cartanForm M (g j) y
  · obtain ⟨j, hj⟩ := hA
    set A := cartanForm M (g j) y
    set c' := c₀ - Pi.single j A with hc'
    have hsum : ∑ i, c' i • g i = y - A • g j := by
      simp [c', y, sub_smul, sum_sub_distrib, Pi.single_apply, ite_smul]
    have hroot' : IsRoot M (∑ i, c' i • g i) := by
      have := hroot.apply (reflectionOf M (g j))
      rwa [titsRepresentation_reflectionOf (hg.isRoot j), rootReflection_apply, ← hsum] at this
    have hne : ∀ i, i ≠ j → c' i = c₀ i := fun i hi => by simp [c', hi]
    have hcone : 0 ≤ c' → Good c₀ := fun h => Or.inl fun i => by
      by_cases hi : i = j
      · subst hi
        have := h i
        simp only [c', Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply] at this
        change 0 ≤ c₀ i
        linarith
      · exact hne i hi ▸ h i
    by_cases hjd : eulerForm M l (nullVector M) (g j) = 0
    · have hmem' : c' ∈ sameVertical M l g c := ⟨hroot', fun i hi => by
        rw [hne i fun e => hi (e ▸ hjd), hsame i hi]⟩
      have hgood : Good c' := by
        by_contra hb
        have h := hmin c' ⟨hmem', hb⟩
        have hpos : 0 < ∑ b, g j b := by
          obtain ⟨b, hb'⟩ := Function.ne_iff.1 (hg.isRoot j).ne_zero
          exact sum_pos' (fun b _ => hg.nonneg j b)
            ⟨b, mem_univ b, lt_of_le_of_ne (hg.nonneg j b) (Ne.symm hb')⟩
        simp only [hsum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum]
          at h
        nlinarith
      rcases hgood with h | ⟨e, μ, he, hμ, hsumE, hagree⟩
      · exact hc₀ (hcone h)
      by_cases hej : e j = 0
      · exact hc₀ (Or.inr ⟨e, μ, he, hμ, hsumE, fun i hi =>
          (hne i fun e' => hi (e' ▸ hej)) ▸ hagree i hi⟩)
      · -- the member is in the support, so it is orthogonal to the reflected root
        have h0 : cartanForm M (g j) (y - A • g j) = 0 := by
          rw [← hsum, show (∑ i, c' i • g i) =
            ∑ i, (c' i - e i) • g i + μ • nullVector M by simp [← hsumE, sub_smul]]
          simp only [map_add, map_sum, map_smul, cartanForm_nullVector_right, smul_zero, add_zero]
          refine sum_eq_zero fun i _ => ?_
          by_cases hi : e i = 0
          · rw [(hg.eulerForm_eq_zero_of_support hmem he hsumE hej hi).1, smul_zero]
          · rw [hagree i hi, sub_self, zero_smul]
        rw [map_sub, map_smul, (hg.isRoot j).cartanForm_self, smul_eq_mul] at h0
        linarith
    · -- a member of nonzero defect: the reflected root has nonzero defect
      obtain ⟨i, hij, hid, hci⟩ := hother j
      refine hc₀ (hcone (hg.coeff_nonneg_of_pos hmem hroot' ?_ rfl (j := i) ?_))
      · rw [hsum, map_sub, map_smul, hdy, smul_eq_mul, zero_sub, neg_ne_zero]
        exact mul_ne_zero hj.ne' hjd
      · rw [hne i hij, hsame i hid]
        exact hci
  · push Not at hA
    -- the positive part of the coefficients is then a multiple of `δ`
    set cp : Fin k → ℝ := fun i => max (c₀ i) 0
    have hcp : 0 ≤ cp := fun i => le_max_right _ _
    set P := ∑ i, cp i • g i with hP
    have hPy : cartanForm M P y ≤ 0 := by
      simp only [P, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hcp i) (hA i)
    have hN : cartanForm M P (P - y) ≤ 0 := by
      have e : P - y = ∑ i, (cp i - c₀ i) • g i := by simp [P, y, sub_smul]
      rw [e]
      simp only [P, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine sum_nonpos fun i _ => ?_
      rw [mul_sum]
      refine sum_nonpos fun t _ => ?_
      by_cases hit : t = i
      · subst hit
        rcases le_total (c₀ t) 0 with h | h <;> simp [cp, h]
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (le_max_left _ _))
          (mul_nonpos_of_nonneg_of_nonpos (hcp t) (hg.cartanForm_nonpos hmem hit).1)
    rw [map_sub] at hN
    obtain ⟨μ, hμ⟩ := (cartanForm_self_eq_zero_iff hM (x := P)).1
      (le_antisymm (by linarith) (cartanForm_self_nonneg hM P))
    obtain ⟨s⟩ := hM.1.nonempty
    have hμpos : 0 < μ := by
      by_contra hle
      have hPle : P ≤ 0 := fun b => by
        rw [hμ]
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) (nullVector_pos hM b).le
      have hP0 : P = 0 := le_antisymm hPle (sum_nonneg fun i _ => smul_nonneg (hcp i) (hg.nonneg i))
      have := congrFun (hg.coeff_eq_zero hmem (hP.symm.trans hP0)) j₀
      simp only [cp, Pi.zero_apply] at this
      rw [hsame j₀ hj₀] at this
      linarith [le_max_left (c j₀) 0]
    exact hc₀ (Or.inr ⟨cp, μ, hcp, hμpos, hμ, fun i hi => by
      rcases le_total (c₀ i) 0 with h | h
      · exact absurd (max_eq_right h) hi
      · exact (max_eq_left h).symm⟩)

include hM hl hmem in
/-- The opposite of a root of nonzero defect becomes positive after adding a multiple of `δ`
that leaves it a root. -/
theorem exists_isRoot_neg_add_nullVector {p : B → ℝ} (hp : IsRoot M p)
    (hd : eulerForm M l (nullVector M) p ≠ 0) :
    ∃ K : ℝ, IsRoot M (-p + K • nullVector M) ∧ 0 ≤ -p + K • nullVector M := by
  obtain ⟨q, κ, -, hκ, ht⟩ := exists_transvection hM hl hmem
  obtain ⟨s⟩ := hM.1.nonempty
  have hδ := nullVector_pos hM s
  set a := κ * -eulerForm M l (nullVector M) p * nullVector M s
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero hκ.ne' (neg_ne_zero.2 hd)) hδ.ne'
  obtain ⟨n, hn⟩ : ∃ n : ℤ, p s < n * a := by
    rcases ha.lt_or_gt with ha | ha
    · obtain ⟨n, hn⟩ := exists_int_lt (p s / a)
      exact ⟨n, by rw [lt_div_iff_of_neg ha] at hn; linarith⟩
    · obtain ⟨n, hn⟩ := exists_int_gt (p s / a)
      exact ⟨n, by rwa [div_lt_iff₀ ha] at hn⟩
  have hroot := hp.neg.apply (M.toCoxeterSystem.wordProd l ^ ((q : ℤ) * n))
  rw [ht] at hroot
  refine ⟨_, hroot, hroot.nonneg_or_nonpos.resolve_right fun h => ?_⟩
  have := h s
  simp only [map_neg, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    at this
  simp only [a] at hn
  linarith

include hg hM hl hmem in
/-- **Horizontal roots.** A positive root of defect zero in the span has nonnegative coefficients
when a root of nonzero defect in the span is orthogonal to it on the left. -/
theorem coeff_nonneg_of_horizontal {x : B → ℝ} (hx : IsRoot M x) (hp : 0 ≤ x)
    (hd : eulerForm M l (nullVector M) x = 0) {c : Fin k → ℝ} (hc : ∑ i, c i • g i = x)
    {p : B → ℝ} (hproot : IsRoot M p) (hpp : 0 ≤ p)
    (hpd : eulerForm M l (nullVector M) p ≠ 0) {d : Fin k → ℝ} (hpc : ∑ i, d i • g i = p)
    (horth : eulerForm M l p x = 0) : 0 ≤ c := by
  by_cases hv : ∃ j, eulerForm M l (nullVector M) (g j) ≠ 0 ∧ c j ≠ 0
  · rcases hg.coeff_nonneg_or_exceptional hM hl hmem hx hp hd hc hv with
      h | ⟨e, μ, he, hμ, hsum, hagree⟩
    · exact h
    exfalso
    -- outside the support of `δ` the root of nonzero defect has no coefficient
    obtain ⟨K, hq, hq0⟩ := exists_isRoot_neg_add_nullVector hM hl hmem hproot hpd
    have hd0 : ∀ i, e i = 0 → d i = 0 := fun i hi => by
      have h1 := hg.coeff_nonneg_of_vertical hmem hproot hpp hpd hpc i
      have h2 := hg.coeff_nonneg_of_vertical hmem hq hq0
        (by simpa [eulerForm_nullVector_self hmem] using hpd) (c := -d + (K / μ) • e)
        (by
          simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, add_smul, neg_smul,
            mul_smul, sum_add_distrib, sum_neg_distrib, hpc, ← smul_sum, hsum]
          rw [smul_smul, div_mul_cancel₀ K hμ.ne']) i
      simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hi,
        mul_zero, add_zero] at h1 h2
      linarith
    have hx' : x = ∑ i, (c i - e i) • g i + μ • nullVector M := by simp [← hsum, sub_smul, hc]
    have hzero : eulerForm M l p (∑ i, (c i - e i) • g i) = 0 := by
      rw [map_sum]
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : e j = 0
      · rw [map_smul, ← hpc, map_sum, LinearMap.sum_apply, sum_eq_zero (fun i _ => ?_), smul_zero]
        by_cases hi : e i = 0
        · simp [hd0 i hi]
        · simp [(hg.eulerForm_eq_zero_of_support hmem he hsum hi hj).2.1]
      · rw [hagree j hj, sub_self, zero_smul, map_zero]
    rw [hx', map_add, hzero, map_smul, eulerForm_nullVector_right hmem, smul_eq_mul, zero_add,
      mul_neg, neg_eq_zero] at horth
    exact mul_ne_zero hμ.ne' hpd horth
  · push Not at hv
    obtain ⟨d', hd', hsum'⟩ := hg.horizontal x hx hp hd (by
      rw [← hc]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : eulerForm M l (nullVector M) (g i) = 0
      · exact Submodule.smul_mem _ _ (subset_span ⟨i, hi, rfl⟩)
      · simp [hv i hi])
    have := hg.coeff_eq_zero hmem (c := d' - c) (by simp [sub_smul, hsum', hc])
    rwa [sub_eq_zero.1 this] at hd'

end IsAdaptedFamily

end GarsideBaxter
