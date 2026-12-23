/-
Series supported by half lines.
-/
import Canon.Lemmas.GroupRing.ConeSeries.Expansion

/-!
# The series of a half line

A family indexed by the natural numbers whose classes are the points `t + n g` of a half line,
all of one weight `σ`, has a series which `g - 1` carries to the monomial `-σ` at `t`.  For the
half line in the direction of `-g` the result is `σ` at `t + g`.

## Main results

* `GroupRing.seriesAction_mapSeries_halfLine`,
  `GroupRing.seriesAction_mapSeries_halfLine_neg`: the two identities.
-/

open AddMonoidAlgebra Function

namespace GroupRing

variable {R G Z : Type*} [CommRing R] [AddCommGroup G] {g t : G} {cls : Z → G} {f : Z → R}
  {σ : R} {p : ℕ → Z}

/-- **The series of a half line in the direction of `g`** is killed by `g - 1` to its start. -/
theorem seriesAction_mapSeries_halfLine (hg : ∀ n : ℕ, n • g = 0 → n = 0) (hp : Bijective p)
    (hcls : ∀ n, cls (p n) = t + n • g) (hf : ∀ z, f z = σ) :
    seriesAction (single g 1 - 1) (mapSeries cls f) = ⇑(single t (-σ)).coeff := by
  classical
  have hinj : ∀ m n : ℕ, t + m • g = t + n • g → m = n := fun m n h => by
    have h' : m • g = n • g := add_left_cancel h
    rcases le_total m n with hle | hle
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [add_nsmul, left_eq_add] at h'
      simp [hg k h']
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [add_nsmul, add_eq_left] at h'
      simp [hg k h']
  have hon : ∀ n : ℕ, mapSeries cls f (t + n • g) = σ := fun n => by
    rw [← hcls n, mapSeries_eq_apply (a₀ := p n) fun z _ hz => ?_, hf]
    obtain ⟨m, rfl⟩ := hp.2 z
    rw [hcls, hcls] at hz
    rw [hinj m n hz]
  have hoff : ∀ h, (∀ n : ℕ, h ≠ t + n • g) → mapSeries cls f h = 0 := fun h hh => by
    by_contra hne
    obtain ⟨z, -, hz⟩ := exists_of_mapSeries_ne_zero hne
    obtain ⟨m, rfl⟩ := hp.2 z
    exact hh m (hz.symm.trans (hcls m))
  funext h
  rw [seriesAction_single_sub_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hh : ∃ n : ℕ, h = t + n • g
  · obtain ⟨n, rfl⟩ := hh
    rcases n with _ | n
    · have h0 : mapSeries cls f (t + 0 • g - g) = 0 := hoff _ fun m hm => by
        refine Nat.succ_ne_zero m (hinj _ 0 ?_)
        rw [succ_nsmul, ← add_assoc, ← hm, sub_add_cancel]
      rw [h0, hon, if_pos (by simp), zero_sub]
    · have h1 : t + (n + 1) • g - g = t + n • g := by
        rw [succ_nsmul]
        abel
      rw [h1, hon, hon, sub_self, if_neg fun h => Nat.succ_ne_zero n (hinj _ 0 (by simp [← h]))]
  · push Not at hh
    rw [hoff h hh, hoff (h - g) fun m hm => hh (m + 1) ?_, sub_self,
      if_neg fun h0 => hh 0 (by simp [← h0])]
    rw [succ_nsmul, ← add_assoc, ← hm, sub_add_cancel]

/-- **The series of a half line in the direction of `-g`.** -/
theorem seriesAction_mapSeries_halfLine_neg (hg : ∀ n : ℕ, n • g = 0 → n = 0) (hp : Bijective p)
    (hcls : ∀ n, cls (p n) = t + n • -g) (hf : ∀ z, f z = σ) :
    seriesAction (single g 1 - 1) (mapSeries cls f) = ⇑(single (t + g) σ).coeff := by
  have h := seriesAction_mapSeries_halfLine (g := -g)
    (fun n hn => hg n (by simpa using hn)) hp hcls hf
  have hd : (single g 1 - 1 : AddMonoidAlgebra R G) = -single g 1 * (single (-g) 1 - 1) := by
    rw [mul_sub, mul_one, neg_mul, single_mul_single, add_neg_cancel, one_mul, ← one_def]
    abel
  rw [hd, map_mul, Module.End.mul_apply, h, seriesAction_coeff, neg_mul, single_mul_single,
    add_comm g t]
  simp

end GroupRing
