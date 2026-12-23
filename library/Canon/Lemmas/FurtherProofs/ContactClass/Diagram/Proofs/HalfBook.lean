/-
The two halves of an open book are balls with pairs of discs identified.
-/
import Canon.HeegaardFloer.Contact
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.PageProduct

/-!
# The halves of an open book

A page turn makes each half of an open book, between the pages of angle `0` and `π`, the product
of the closed page of angle `π` with an interval, collapsed along the binding.  So a cut of that
page by arcs into a disc gives a cut of each half into a ball: the curves are the arcs with their
copies on the page of angle `0`.

## Main results

* `FurtherProofs.ContactClass.exists_isBallCut_upper`,
  `FurtherProofs.ContactClass.exists_isBallCut_lower`: the two cut balls.
-/

open Set Metric Function Topology FarFloer.Contact BorderedFloer.Gluing
open scoped Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {H : ℝ → M ≃ₜ M}

open HeegaardFloer.IsContactDiagram (IsPageTurn)

/-- On the upper half of the circle the angle is determined. -/
theorem eq_of_exp_pi_mul_eq {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : (Circle.exp (Real.pi * t) : ℂ) = Circle.exp (Real.pi * t')) : t = t' := by
  have hp := Real.pi_pos
  have hmem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → Real.pi * s ∈ Icc 0 Real.pi := fun hs =>
    ⟨mul_nonneg hp.le hs.1, mul_le_of_le_one_right hp.le hs.2⟩
  have hre := congrArg Complex.re h
  rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_re] at hre
  exact mul_left_cancel₀ hp.ne' (Real.injOn_cos (hmem ht) (hmem ht') hre)

/-- A point of the circle on one side of the real axis is a turn of the point of the real axis
that starts that side. -/
theorem exists_exp_pi_mul_eq {c : ℝ} (hc : c = 1 ∨ c = -1) {z : ℂ} (hz : ‖z‖ = 1)
    (him : 0 ≤ c * z.im) : ∃ t ∈ Icc (0 : ℝ) 1, (Circle.exp (Real.pi * t) : ℂ) * c = z := by
  have hcc : (c : ℂ) * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hcz : ‖(c : ℂ) * z‖ = 1 := by
    rw [norm_mul, hz, mul_one]
    rcases hc with rfl | rfl <;> simp
  have him' : 0 ≤ ((c : ℂ) * z).im := by simpa using him
  refine ⟨Complex.arg (c * z) / Real.pi, ⟨div_nonneg (Complex.arg_nonneg_iff.2 him') Real.pi_pos.le,
    div_le_one_of_le₀ (Complex.arg_le_pi _) Real.pi_pos.le⟩, ?_⟩
  rw [mul_div_cancel₀ _ Real.pi_pos.ne', Circle.coe_exp]
  have := Complex.norm_mul_exp_arg_mul_I (c * z)
  rw [hcz, Complex.ofReal_one, one_mul] at this
  rw [this, mul_comm, ← mul_assoc, hcc, one_mul]

/-- **A half of the book as a product.**  After a first homeomorphism that carries the page of
angle `π` to that of angle `0` or to itself the half turn sweeps out a half of the book. -/
theorem isPageProduct_turn (hH : IsPageTurn L π H) (h1 : ∀ q ∉ ⋃ i, range (L i), ‖π q‖ = 1)
    {c : ℝ} (hc : c = 1 ∨ c = -1) (K : M ≃ₜ M) (hK : ∀ q ∈ ⋃ i, range (L i), K q = q)
    (hKπ : ∀ q ∉ ⋃ i, range (L i), π (K q) = -c * π q) :
    IsPageProduct (⋃ i, range (L i)) ((⋃ i, range (L i)) ∪ {q | π q = -1})
      (fun p => H (Real.pi * p.2) (K p.1)) ∧
    (fun p : M × ℝ => H (Real.pi * p.2) (K p.1)) ''
        (((⋃ i, range (L i)) ∪ {q | π q = -1}) ×ˢ Icc 0 1) =
      {q | q ∈ (⋃ i, range (L i)) ∨ 0 ≤ c * (π q).im} := by
  obtain ⟨hHc, hH0, hHB, hHπ⟩ := hH
  set B := ⋃ i, range (L i)
  have hKB : ∀ q ∉ B, K q ∉ B := fun q hq hKq => hq (by
    rwa [← K.injective (hK _ hKq)])
  have hHoff : ∀ t, ∀ q ∉ B, H t q ∉ B := fun t q hq hHq => hq (by
    rwa [← (H t).injective (hHB t _ hHq)])
  have hcc : (c : ℂ) * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hcc' : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hangle : ∀ y ∉ B, π y = -1 → ∀ t : ℝ, π (H t (K y)) = Circle.exp t * c := by
    intro y hy hy1 t
    rw [hHπ t _ (hKB y hy), hKπ y hy, hy1]
    push_cast
    ring
  refine ⟨⟨subset_union_left, ?_, fun y hy t _ => ?_, fun y hy t _ => hHoff _ _ (hKB y hy.2), ?_⟩,
    ?_⟩
  · exact (hHc.comp ((continuous_const.mul continuous_snd).prodMk
      (K.continuous.comp continuous_fst))).continuousOn
  · show H _ (K y) = y
    rw [hK y hy, hHB _ y hy]
  · rintro ⟨y, t⟩ ⟨⟨hy, hyB⟩, ht⟩ ⟨y', t'⟩ ⟨⟨hy', hyB'⟩, ht'⟩ he
    replace he : H (Real.pi * t) (K y) = H (Real.pi * t') (K y') := he
    have h2 := congrArg π he
    rw [hangle y hyB (hy.resolve_left hyB), hangle y' hyB' (hy'.resolve_left hyB')] at h2
    have h3 := congrArg (· * (c : ℂ)) h2
    simp only [mul_assoc, hcc, mul_one] at h3
    obtain rfl := eq_of_exp_pi_mul_eq ht ht' h3
    rw [K.injective ((H _).injective he)]
  · refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      by_cases hyB : y ∈ B
      · left
        show H _ (K y) ∈ B
        rwa [hK y hyB, hHB _ y hyB]
      · right
        show 0 ≤ c * (π (H (Real.pi * t) (K y))).im
        rw [hangle y hyB (hy.resolve_left hyB), Circle.coe_exp, Complex.im_mul_ofReal,
          Complex.exp_ofReal_mul_I_im, mul_comm, mul_assoc, hcc', mul_one]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
          (mul_le_of_le_one_right Real.pi_pos.le ht.2)
    · by_cases hqB : q ∈ B
      · refine ⟨(q, 0), ⟨Or.inl hqB, by norm_num⟩, ?_⟩
        show H _ (K q) = q
        rw [hK q hqB, hHB _ q hqB]
      · obtain ⟨t, ht, he⟩ := exists_exp_pi_mul_eq hc (h1 q hqB) (hq.resolve_left hqB)
        set x := (H (Real.pi * t)).symm q with hx
        have hxq : H (Real.pi * t) x = q := (H _).apply_symm_apply q
        have hxB : x ∉ B := fun h => hqB (by rwa [← hxq, hHB _ x h])
        set y := K.symm x with hy
        have hyx : K y = x := K.apply_symm_apply x
        have hyB : y ∉ B := fun h => hxB (by rwa [← hyx, hK y h])
        refine ⟨(y, t), ⟨Or.inr ?_, ht⟩, ?_⟩
        · have h2 := hHπ (Real.pi * t) x hxB
          rw [hxq, ← he] at h2
          have h3 := mul_left_cancel₀ (Circle.coe_ne_zero _) h2
          rw [← hyx, hKπ y hyB] at h3
          have h4 := congrArg (· * (-c : ℂ)) h3
          simp only [mul_neg, hcc] at h4
          show π y = -1
          rw [h4, neg_mul, neg_mul, neg_neg, mul_right_comm, hcc, one_mul]
        · show H _ (K y) = q
          rw [hyx, hxq]

/-- The half turn changes the sign of the angle. -/
theorem angle_halfTurn (hH : IsPageTurn L π H) {q : M} (hq : q ∉ ⋃ i, range (L i)) :
    π (H Real.pi q) = -π q := by
  rw [hH.2.2.2 Real.pi q hq, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]

/-- The half turn carries the closed page of angle `0` onto that of angle `π`. -/
theorem halfTurn_preimage (hH : IsPageTurn L π H) :
    H Real.pi ⁻¹' ((⋃ i, range (L i)) ∪ {q | π q = -1}) = (⋃ i, range (L i)) ∪ {q | π q = 1} := by
  ext q
  by_cases hq : q ∈ ⋃ i, range (L i)
  · exact iff_of_true (Or.inl (by rwa [hH.2.2.1 _ q hq])) (Or.inl hq)
  · have hq' : H Real.pi q ∉ ⋃ i, range (L i) := fun h => hq (by
      rwa [← (H Real.pi).injective (hH.2.2.1 _ _ h)])
    rw [mem_preimage, mem_union, mem_union, or_iff_right hq', or_iff_right hq]
    show π (H Real.pi q) = -1 ↔ π q = 1
    rw [angle_halfTurn hH hq, neg_inj]

/-- The half turn carries the closed page of angle `π` onto that of angle `0`. -/
theorem halfTurn_image (hH : IsPageTurn L π H) :
    H Real.pi '' ((⋃ i, range (L i)) ∪ {q | π q = -1}) = (⋃ i, range (L i)) ∪ {q | π q = 1} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hxB : x ∈ ⋃ i, range (L i)
    · exact Or.inl (by rwa [hH.2.2.1 _ x hxB])
    · refine Or.inr ?_
      show π (H Real.pi x) = 1
      rw [angle_halfTurn hH hxB, show π x = -1 from hx.resolve_left hxB, neg_neg]
  · intro hq
    refine ⟨(H Real.pi).symm q, ?_, (H Real.pi).apply_symm_apply q⟩
    set x := (H Real.pi).symm q with hx
    have hxq : H Real.pi x = q := (H Real.pi).apply_symm_apply q
    by_cases hxB : x ∈ ⋃ i, range (L i)
    · exact Or.inl hxB
    · have hqB : q ∉ ⋃ i, range (L i) := fun h => hxB (by
        have := (H Real.pi).injective (hxq.trans (hH.2.2.1 Real.pi q h).symm)
        rwa [this])
      refine Or.inr ?_
      have := angle_halfTurn hH hxB
      rw [hxq, show π q = 1 from hq.resolve_left hqB] at this
      show π x = -1
      rw [← neg_eq_iff_eq_neg, ← this]

variable {κ : Type*} {Q : ℂ → M} {a : κ × Bool → ℝ → ℂ} {α : κ → ℝ → M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The binding with the two pages. -/
theorem union_closedPages (B : Set M) (π : M → ℂ) :
    (B ∪ {q | π q = -1}) ∪ (B ∪ {q | π q = 1}) = {q | q ∈ B ∨ π q = 1 ∨ π q = -1} := by
  ext q
  simp only [mem_union, mem_ofPred_eq]
  tauto

/-- **The upper half of an open book is a cut ball.** -/
theorem exists_isBallCut_upper (hH : IsPageTurn L π H) (h1 : ∀ q ∉ ⋃ i, range (L i), ‖π q‖ = 1)
    (hB : IsClosed (⋃ i, range (L i))) (hne : (⋃ i, range (L i)).Nonempty)
    (hQ : IsPageCut (⋃ i, range (L i)) π Q a α) :
    ∃ G d, IsBallCut {q | q ∈ (⋃ i, range (L i)) ∨ 0 ≤ (π q).im}
      {q | q ∈ (⋃ i, range (L i)) ∨ π q = 1 ∨ π q = -1}
      (fun i => α i '' Icc (-1) 1 ∪ H Real.pi ⁻¹' (α i '' Icc (-1) 1)) G d := by
  obtain ⟨hP, hU⟩ := isPageProduct_turn hH h1 (Or.inl rfl) (H Real.pi).symm
    (fun q hq => (H Real.pi).symm_apply_eq.2 (hH.2.2.1 _ q hq).symm) fun q hq => by
      have hq' : (H Real.pi).symm q ∉ ⋃ i, range (L i) := fun h => hq (by
        have := hH.2.2.1 Real.pi _ h
        rw [Homeomorph.apply_symm_apply] at this
        rwa [this])
      have := angle_halfTurn hH hq'
      rw [Homeomorph.apply_symm_apply] at this
      rw [this]
      simp
  obtain ⟨G, d, hG⟩ := hP.exists_isBallCut hQ hB hne
  have himage : ∀ A : Set M, (fun p : M × ℝ => H (Real.pi * p.2) ((H Real.pi).symm p.1)) ''
      (A ×ˢ {0, 1}) = A ∪ H Real.pi ⁻¹' A := fun A => by
    ext q
    constructor
    · rintro ⟨⟨y, t⟩, ⟨hy, rfl | rfl⟩, rfl⟩
      · right
        show H Real.pi (H (Real.pi * 0) ((H Real.pi).symm y)) ∈ A
        rwa [mul_zero, hH.2.1, Homeomorph.apply_symm_apply]
      · left
        show H (Real.pi * 1) ((H Real.pi).symm y) ∈ A
        rwa [mul_one, Homeomorph.apply_symm_apply]
    · rintro (hq | hq)
      · exact ⟨(q, 1), ⟨hq, Or.inr rfl⟩, by simp⟩
      · exact ⟨(H Real.pi q, 0), ⟨hq, Or.inl rfl⟩, by simp [hH.2.1]⟩
  rw [hU, himage, halfTurn_preimage hH, union_closedPages] at hG
  simp only [himage, one_mul] at hG
  exact ⟨G, d, hG⟩

/-- **The lower half of an open book is a cut ball.** -/
theorem exists_isBallCut_lower (hH : IsPageTurn L π H) (h1 : ∀ q ∉ ⋃ i, range (L i), ‖π q‖ = 1)
    (hB : IsClosed (⋃ i, range (L i))) (hne : (⋃ i, range (L i)).Nonempty)
    (hQ : IsPageCut (⋃ i, range (L i)) π Q a α) :
    ∃ G d, IsBallCut {q | q ∈ (⋃ i, range (L i)) ∨ (π q).im ≤ 0}
      {q | q ∈ (⋃ i, range (L i)) ∨ π q = 1 ∨ π q = -1}
      (fun i => α i '' Icc (-1) 1 ∪ H Real.pi '' (α i '' Icc (-1) 1)) G d := by
  obtain ⟨hP, hU⟩ := isPageProduct_turn hH h1 (Or.inr rfl) (Homeomorph.refl M)
    (fun q _ => rfl) fun q _ => by simp
  obtain ⟨G, d, hG⟩ := hP.exists_isBallCut hQ hB hne
  have himage : ∀ A : Set M, (fun p : M × ℝ => H (Real.pi * p.2) (Homeomorph.refl M p.1)) ''
      (A ×ˢ {0, 1}) = A ∪ H Real.pi '' A := fun A => by
    ext q
    constructor
    · rintro ⟨⟨y, t⟩, ⟨hy, rfl | rfl⟩, rfl⟩
      · left
        show H (Real.pi * 0) y ∈ A
        rwa [mul_zero, hH.2.1]
      · exact Or.inr ⟨y, hy, by simp⟩
    · rintro (hq | ⟨y, hy, rfl⟩)
      · exact ⟨(q, 0), ⟨hq, Or.inl rfl⟩, by simp [hH.2.1]⟩
      · exact ⟨(y, 1), ⟨hy, Or.inr rfl⟩, by simp⟩
  rw [hU, himage, halfTurn_image hH, union_closedPages] at hG
  simp only [himage, neg_one_mul, Left.nonneg_neg_iff] at hG
  exact ⟨G, d, hG⟩

end FurtherProofs.ContactClass
