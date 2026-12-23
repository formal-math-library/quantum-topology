/-
Exact levels whose two sides one entry joins at each index, and retraction onto the lowest level.
-/
import Canon.Lemmas.FloerLinks.Detection.LayerCount.LevelExact
import Mathlib.Tactic.LinearCombination

/-!
# Retraction onto the lowest level

A set divided in two so that every index of the first side has exactly one nonzero entry into the
second and every index of the second exactly one from the first is exact, whatever the other
entries (`FloerLinks.Detection.isExactOn_of_split`).  If all levels of a key but the lowest are
exact, every cycle is one on the lowest level up to a boundary, and one that bounds bounds there;
so the whole is exact exactly if the lowest level is.

## Main results

* `FloerLinks.Detection.isExactOn_of_split`
* `FloerLinks.Detection.exists_lowest_add_boundary`,
  `FloerLinks.Detection.exists_lowest_boundary`,
  `FloerLinks.Detection.isExactOn_iff_lowest`.
* `FloerLinks.Detection.isExactOn_image_iff`,
  `FloerLinks.Detection.isExactOn_iff_of_units`,
  `FloerLinks.Detection.isExactOn_iff_fibres`.
-/

open Matrix Function

namespace FloerLinks.Detection

variable {α β γ K : Type*} [Fintype α] [Fintype β] [Fintype γ] [Field K] {M : Matrix α α K}
  {s : Set α}

/-- **A split set is exact.**  The entries from the side `P` of the set to the other are one
matching; all other entries are free, provided the square vanishes on the set. -/
theorem isExactOn_of_split {P : α → Prop}
    (hsq : ∀ x ∈ s, ∀ y ∈ s, ∀ z, z ∉ s → M x z * M z y = 0) (hzero : M * M = 0)
    (hout : ∀ x ∈ s, P x → ∃! y, y ∈ s ∧ ¬ P y ∧ M x y ≠ 0)
    (hin : ∀ y ∈ s, ¬ P y → ∃! x, x ∈ s ∧ P x ∧ M x y ≠ 0) : IsExactOn M s := by
  classical
  intro z hz hcyc
  -- the entry of each matched pair
  let w : α → K := fun x => if h : x ∈ s ∧ P x then
    z (hout x h.1 h.2).choose / M x (hout x h.1 h.2).choose else 0
  have hws : ∀ x, w x ≠ 0 → x ∈ s ∧ P x := fun x hx => by
    by_contra h
    exact hx (dif_neg h)
  have hC : ∀ y ∈ s, ¬ P y → (w ᵥ* M) y = z y := fun y hy hPy => by
    obtain ⟨x, ⟨hx, hPx, hxy⟩, huniq⟩ := hin y hy hPy
    refine (Fintype.sum_eq_single (f := fun x => w x * M x y) x fun x' hne => ?_).trans ?_
    · by_contra h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
      exact hne (huniq x' ⟨(hws x' h1).1, (hws x' h1).2, h2⟩)
    · have h : x ∈ s ∧ P x := ⟨hx, hPx⟩
      have he : (hout x h.1 h.2).choose = y :=
        ((hout x h.1 h.2).choose_spec.2 y ⟨hy, hPy, hxy⟩).symm
      show (dite _ _ _) * M x y = z y
      rw [dif_pos h, he, div_mul_cancel₀ _ hxy]
  refine ⟨w, fun x hx => (hws x hx).1, fun y hy => ?_⟩
  set u : α → K := fun x => z x - s.indicator (w ᵥ* M) x with hu
  have husupp : ∀ x, u x ≠ 0 → x ∈ s ∧ P x := fun x hx => by
    have hxs : x ∈ s := by
      by_contra h
      refine hx ?_
      rw [hu]
      simp only [Set.indicator_of_notMem h, sub_zero]
      exact by_contra fun h' => h (hz h')
    refine ⟨hxs, by_contra fun hP => hx ?_⟩
    rw [hu]
    simp only [Set.indicator_of_mem hxs, hC x hxs hP, sub_self]
  have hucyc : ∀ b ∈ s, (u ᵥ* M) b = 0 := fun b hb => by
    have h1 : (s.indicator (w ᵥ* M) ᵥ* M) b = 0 := by
      have h2 : ((w ᵥ* M) ᵥ* M) b = 0 := by rw [vecMul_vecMul, hzero, vecMul_zero]; rfl
      rw [← h2]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
      rw [Set.indicator_of_notMem hx, zero_mul]
      show 0 = (∑ a, w a * M a x) * M x b
      rw [Finset.sum_mul]
      refine (Finset.sum_eq_zero fun a _ => ?_).symm
      by_cases ha : w a = 0
      · rw [ha, zero_mul, zero_mul]
      · rw [mul_assoc, hsq a (hws a ha).1 b hb x hx, mul_zero]
    have h3 : u ᵥ* M = z ᵥ* M - s.indicator (w ᵥ* M) ᵥ* M := by
      rw [← sub_vecMul]
      rfl
    rw [h3, Pi.sub_apply, h1, sub_zero, hcyc b hb]
  by_cases hPy : P y
  · have huy : u y = 0 := by
      obtain ⟨b, ⟨hb, hPb, hyb⟩, -⟩ := hout y hy hPy
      have := hucyc b hb
      rw [show (u ᵥ* M) b = u y * M y b from Fintype.sum_eq_single
        (f := fun x => u x * M x b) y fun x hne => by
          by_contra h
          obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
          exact hne ((hin b hb hPb).unique ⟨(husupp x h1).1, (husupp x h1).2, h2⟩
            ⟨hy, hPy, hyb⟩)] at this
      exact (mul_eq_zero.1 this).resolve_right hyb
    rw [hu] at huy
    simp only [Set.indicator_of_mem hy, sub_eq_zero] at huy
    exact huy.symm
  · exact hC y hy hPy

section Lowest

variable (hsq : M * M = 0) (hcl : ∀ x y, M x y ≠ 0 → (x ∈ s ↔ y ∈ s)) {κ : α → ℕ}
  (hκ : ∀ x ∈ s, ∀ y ∈ s, M x y ≠ 0 → κ y ≤ κ x)
  (hlev : ∀ c, c ≠ 0 → IsExactOn M {x | x ∈ s ∧ κ x = c})

include hsq hcl hκ hlev in
/-- Up to a boundary a cycle lies on the lowest level. -/
theorem exists_lowest_add_boundary {z : α → K} (hz : support z ⊆ s)
    (hcyc : ∀ y ∈ s, (z ᵥ* M) y = 0) :
    ∃ w, support w ⊆ s ∧ support (z - w ᵥ* M) ⊆ {x | x ∈ s ∧ κ x = 0} := by
  obtain ⟨w, hw, hres⟩ := exists_strip hcl hκ hsq (D := Set.univ) (R := Set.Ioi 0) isLowerSet_univ
    (fun a ha b _ hab => lt_of_lt_of_le ha hab) (fun c hc => hlev c (ne_of_gt hc)) z
    (fun x hx => ⟨hz hx, trivial⟩) fun y hy _ => hcyc y hy
  exact ⟨w, fun x hx => (hw hx).1,
    fun x hx => ⟨(hres hx).1, Nat.eq_zero_of_not_pos (hres hx).2.2⟩⟩

include hsq hcl hκ hlev in
/-- What bounds on the lowest level bounds there. -/
theorem exists_lowest_boundary {z w : α → K} (hz : support z ⊆ {x | x ∈ s ∧ κ x = 0})
    (hw : support w ⊆ s) (hwz : ∀ y ∈ s, (w ᵥ* M) y = z y) :
    ∃ w', support w' ⊆ {x | x ∈ s ∧ κ x = 0} ∧ ∀ y ∈ s, (w' ᵥ* M) y = z y := by
  obtain ⟨v, -, hres⟩ := exists_strip hcl hκ hsq (D := Set.univ) (R := Set.Ioi 0) isLowerSet_univ
    (fun a ha b _ hab => lt_of_lt_of_le ha hab) (fun c hc => hlev c (ne_of_gt hc)) w
    (fun x hx => ⟨hw hx, trivial⟩) fun y hy hy' => by
      rw [hwz y hy]
      by_contra h
      exact absurd (hz h).2 (ne_of_gt hy')
  refine ⟨w - v ᵥ* M, fun x hx => ⟨(hres hx).1, Nat.eq_zero_of_not_pos (hres hx).2.2⟩,
    fun y hy => ?_⟩
  rw [sub_vecMul, vecMul_vecMul, hsq, vecMul_zero, sub_zero]
  exact hwz y hy

include hsq hcl hκ hlev in
/-- **The whole is exact exactly if the lowest level is.** -/
theorem isExactOn_iff_lowest : IsExactOn M s ↔ IsExactOn M {x | x ∈ s ∧ κ x = 0} := by
  -- nothing leaves the lowest level
  have hout : ∀ {v : α → K}, support v ⊆ {x | x ∈ s ∧ κ x = 0} → ∀ y ∈ s, κ y ≠ 0 →
      (v ᵥ* M) y = 0 := fun hv y hy hy' => vecMul_eq_zero_of_forall fun x hx =>
    by_contra fun hM => hy' (Nat.le_zero.1 ((hv hx).2 ▸ hκ x (hv hx).1 y hy hM))
  constructor
  · intro hex z hz hcyc
    obtain ⟨w, hw, hwz⟩ := hex z (fun x hx => (hz hx).1) fun y hy => by
      by_cases h : κ y = 0
      · exact hcyc y ⟨hy, h⟩
      · exact hout hz y hy h
    obtain ⟨w', hw', hwz'⟩ := exists_lowest_boundary hsq hcl hκ hlev hz hw hwz
    exact ⟨w', hw', fun y hy => hwz' y hy.1⟩
  · intro hex z hz hcyc
    obtain ⟨w, hw, hres⟩ := exists_lowest_add_boundary hsq hcl hκ hlev hz hcyc
    obtain ⟨v, hv, hvz⟩ := hex (z - w ᵥ* M) hres fun y hy => by
      rw [sub_vecMul, vecMul_vecMul, hsq, vecMul_zero, sub_zero]
      exact hcyc y hy.1
    refine ⟨w + v, fun x hx => ?_, fun y hy => ?_⟩
    · by_cases h : w x = 0
      · exact (hv fun h' => hx (by simp [h, h'])).1
      · exact hw h
    · rw [add_vecMul, Pi.add_apply]
      by_cases h : κ y = 0
      · rw [hvz y ⟨hy, h⟩, Pi.sub_apply, add_sub_cancel]
      · rw [hout hv y hy h, add_zero]
        by_contra hne
        exact h (hres fun h' => hne (sub_eq_zero.1 h').symm).2

end Lowest

/-- Exactness read through an injective map. -/
theorem isExactOn_image_iff {e : β → α} (he : Injective e) (S : Set β) :
    IsExactOn M (e '' S) ↔ IsExactOn (M.submatrix e e) S := by
  classical
  have hsum : ∀ (z : α → K) (b : β), support z ⊆ e '' S →
      (z ᵥ* M) (e b) = ((z ∘ e) ᵥ* M.submatrix e e) b := fun z b hz => by
    show ∑ x, z x * M x (e b) = ∑ a, z (e a) * M (e a) (e b)
    refine ((Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun x _ hx => ?_).symm
      |>.trans (Finset.sum_image fun a _ a' _ h => he h))
    by_cases h : z x = 0
    · rw [h, zero_mul]
    · obtain ⟨a, -, rfl⟩ := hz h
      exact absurd (Finset.mem_image_of_mem e (Finset.mem_univ a)) hx
  have hext : ∀ v : β → K, support v ⊆ S →
      support (extend e v 0) ⊆ e '' S ∧ (extend e v 0) ∘ e = v := fun v hv => by
    refine ⟨fun x hx => ?_, funext fun a => he.extend_apply v 0 a⟩
    by_cases h : ∃ a, e a = x
    · obtain ⟨a, rfl⟩ := h
      rw [mem_support, he.extend_apply] at hx
      exact ⟨a, hv hx, rfl⟩
    · refine absurd ?_ hx
      rw [extend_apply' _ _ _ h]
      rfl
  constructor
  · intro hex v hv hcyc
    obtain ⟨h1, h2⟩ := hext v hv
    obtain ⟨w, hw, hwz⟩ := hex _ h1 (by
      rintro _ ⟨b, hb, rfl⟩
      rw [hsum _ b h1, h2]
      exact hcyc b hb)
    refine ⟨w ∘ e, fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨b', hb', he'⟩ := hw hb
      exact he he' ▸ hb'
    · rw [← hsum w b hw, hwz _ ⟨b, hb, rfl⟩, he.extend_apply]
  · intro hex z hz hcyc
    obtain ⟨v, hv, hvz⟩ := hex (z ∘ e) (fun b hb => by
      obtain ⟨b', hb', he'⟩ := hz hb
      exact he he' ▸ hb') fun b hb => by rw [← hsum z b hz]; exact hcyc _ ⟨b, hb, rfl⟩
    obtain ⟨h1, h2⟩ := hext v hv
    refine ⟨extend e v 0, h1, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    rw [hsum _ b h1, h2, hvz b hb]
    rfl

/-- Units on the indices do not change exactness. -/
theorem isExactOn_iff_of_units {M' : Matrix α α K} (g : α → Kˣ) (c : Kˣ)
    (h : ∀ x y, M' x y = (c : K) * g x * g y * M x y) (hg : ∀ x, (g x : K) * g x = 1) :
    IsExactOn M' s ↔ IsExactOn M s := by
  have key : ∀ (A B : Matrix α α K) (c : Kˣ), (∀ x y, B x y = (c : K) * g x * g y * A x y) →
      IsExactOn A s → IsExactOn B s := fun A B c hAB hex z hz hcyc => by
    have hv : ∀ (z : α → K) y, (z ᵥ* B) y = c * g y * ((fun x => z x * g x) ᵥ* A) y := fun z y => by
      show ∑ x, z x * B x y = c * g y * ∑ x, z x * g x * A x y
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hAB]; ring
    obtain ⟨w, hw, hwz⟩ := hex (fun x => z x * g x) (fun x hx => hz (left_ne_zero_of_mul hx))
      fun y hy => by
        have := hcyc y hy
        rw [hv] at this
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero c.ne_zero (g y).ne_zero)
    refine ⟨fun x => (↑c⁻¹ : K) * g x * w x, fun x hx => hw (right_ne_zero_of_mul hx),
      fun y hy => ?_⟩
    rw [hv, show (fun x => (↑c⁻¹ : K) * g x * w x * g x) = fun x => (↑c⁻¹ : K) * w x from
      funext fun x => by linear_combination ((↑c⁻¹ : K) * w x) * hg x]
    rw [show ((fun x => (↑c⁻¹ : K) * w x) ᵥ* A) y = (↑c⁻¹ : K) * (w ᵥ* A) y by
      show ∑ x, _ * w x * A x y = _ * ∑ x, w x * A x y
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring, hwz y hy]
    linear_combination (g y : K) * z y * g y * c.mul_inv + z y * hg y
  refine ⟨key M' M c⁻¹ fun x y => ?_, key M M' c h⟩
  rw [h]
  linear_combination -(g x : K) * g x * g y * g y * M x y * c.inv_mul -
    M x y * (g y : K) * g y * hg x - M x y * hg y

/-- **Exactness fibre by fibre**, when no entry joins two fibres. -/
theorem isExactOn_iff_fibres {N : Matrix (β × γ) (β × γ) K} (S : Set (β × γ))
    (h : ∀ a b, a ∈ S → b ∈ S → N a b ≠ 0 → a.1 = b.1) :
    IsExactOn N S ↔
      ∀ f, IsExactOn (fun u u' => N (f, u) (f, u')) {u | (f, u) ∈ S} := by
  classical
  have hsum : ∀ (z : β × γ → K) f u, (f, u) ∈ S → support z ⊆ S →
      (z ᵥ* N) (f, u) = ∑ v, z (f, v) * N (f, v) (f, u) := fun z f u hu hz => by
    show ∑ a, z a * N a (f, u) = _
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single f fun f' hne => Finset.sum_eq_zero fun v _ =>
      by_contra fun hn => hne ?_]
    exact h _ _ (hz (left_ne_zero_of_mul hn)) hu (right_ne_zero_of_mul hn)
  constructor
  · intro hex f v hv hcyc
    let z : β × γ → K := fun a => if a.1 = f then v a.2 else 0
    have hz : support z ⊆ S := fun a ha => by
      obtain ⟨f', u⟩ := a
      have ha : (if f' = f then v u else 0) ≠ 0 := ha
      split_ifs at ha with e
      · exact e ▸ hv ha
      · exact absurd rfl ha
    obtain ⟨w, hw, hwz⟩ := hex z hz fun ⟨f', u⟩ hu => by
      rw [hsum z f' u hu hz]
      rcases eq_or_ne f' f with rfl | hne
      · simp only [z, if_true]
        exact hcyc u hu
      · simp [z, hne]
    exact ⟨fun u => w (f, u), fun u hu => hw hu, fun u hu => by
      have := hwz (f, u) hu
      rw [hsum w f u hu hw] at this
      exact this.trans (if_pos rfl)⟩
  · intro hex z hz hcyc
    choose w hw hwz using fun f => hex f (fun u => z (f, u)) (fun u hu => hz hu) fun u hu => by
      have := hcyc (f, u) hu
      rwa [hsum z f u hu hz] at this
    have hw' : support (fun a : β × γ => w a.1 a.2) ⊆ S := fun a ha => hw a.1 ha
    refine ⟨fun a => w a.1 a.2, hw', fun ⟨f, u⟩ hu => ?_⟩
    rw [hsum _ f u hu hw']
    exact hwz f u hu

end FloerLinks.Detection
