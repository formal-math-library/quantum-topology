import Canon.Lemmas.GarsideBaxter.Garside.GluedAspherical
import Canon.Lemmas.GarsideBaxter.Garside.GluedMeet

/-!
# Meets of complements in one component

In a component of a horizontal splitting, two complements whose complemented elements `g`, `g'`
have no common multiple there have a greatest common divisor inside the component, as soon as
two elements `b`, `b'` that can both follow `g` and `g'` always have a common multiple. For the
reflection length of a Coxeter group, left and right divisibility in an interval agree.

* `GarsideBaxter.PreGerm.Horizontal.exists_comp_meet`: the greatest common divisor.
* `GarsideBaxter.pre_iff_exists_isMul_coxeterBalanced`: left and right divisibility agree.
-/

namespace GarsideBaxter

namespace PreGerm

namespace Horizontal

variable {P : Type*} {G : PreGerm P} {ι : Type*} {H : G.Horizontal ι}

/-- Two elements of a component have a common multiple in it when their conjugates do. -/
theorem exists_bound_of_conj {i : ι} {b b' j : P} (hj : H.Fixed i j) (h : G.Pre (G.conj b) j)
    (h' : G.Pre (G.conj b') j) : ∃ j', H.Fixed i j' ∧ G.Pre b j' ∧ G.Pre b' j' := by
  have key : ∀ {a}, G.Pre (G.conj a) j → G.Pre a (G.lc (G.lc j)) := fun {a} ⟨x, hx⟩ =>
    ⟨G.lc (G.lc x), by simpa [PreGerm.conj, lc_rc] using conj_symm_mul hx⟩
  exact ⟨_, hj.conj_symm, key h, key h'⟩

/-- In a component, two complements have a greatest common divisor when the elements that can
follow both complemented elements are directed. -/
theorem exists_comp_meet (hA : ∀ a : P, G.rc a ∉ H.carrier → ∀ b, ∃ d, G.Pre d a ∧ G.Pre d b ∧
      ∀ e, G.Pre e a → G.Pre e b → G.Pre e d)
    (hcross : ∀ i g g' b b', H.Fixed i g → H.Fixed i g' → H.Fixed i b → H.Fixed i b' →
      (∃ c, G.IsMul g b c) → (∃ c, G.IsMul g b' c) → (∃ c, G.IsMul g' b c) →
      (∃ c, G.IsMul g' b' c) →
      (∀ j, H.Fixed i j → G.Pre g j → ¬G.Pre g' j) →
      ∃ j, H.Fixed i j ∧ G.Pre b j ∧ G.Pre b' j)
    (i : ι) (g g' : P) (hg : H.Fixed i g) (hg' : H.Fixed i g')
    (hno : ∀ j, H.Fixed i j → G.Pre g j → ¬G.Pre g' j) :
    ∃ a, H.Fixed i a ∧ G.Pre a (G.lc g) ∧ G.Pre a (G.lc g') ∧
      ∀ b, H.Fixed i b → G.Pre b (G.lc g) → G.Pre b (G.lc g') → G.Pre b a := by
  have hbdd : BddAbove (G.len '' {b | H.Fixed i b ∧ G.Pre b (G.lc g) ∧ G.Pre b (G.lc g')}) :=
    ⟨G.len G.top, by rintro _ ⟨b, -, rfl⟩; exact (G.pre_top b).len_le⟩
  obtain ⟨a, ⟨ha, hag, hag'⟩, hmax⟩ :=
    Nat.sSup_mem
      (⟨_, G.one, ⟨fixed_one i, G.one_pre _, G.one_pre _⟩, rfl⟩ :
        (G.len '' {b | H.Fixed i b ∧ G.Pre b (G.lc g) ∧ G.Pre b (G.lc g')}).Nonempty) hbdd
  refine ⟨a, ha, hag, hag', fun b hb hbg hbg' => ?_⟩
  obtain ⟨j, hj, hbj, haj⟩ := hcross i g g' _ _ hg hg' hb.conj ha.conj
    (pre_lc_iff_exists_mul.1 hbg) (pre_lc_iff_exists_mul.1 hag) (pre_lc_iff_exists_mul.1 hbg')
    (pre_lc_iff_exists_mul.1 hag') hno
  obtain ⟨j', hj', hbj', haj'⟩ := exists_bound_of_conj hj hbj haj
  obtain ⟨d, ⟨x, hx⟩, hdg, hd⟩ := hA j' (H.rc_not_mem hj'.1) (G.lc g)
  have hdf : H.Fixed i d := hj'.left hx
  obtain ⟨d', ⟨x', hx'⟩, hdg', hd'⟩ := hA d (H.rc_not_mem hdf.1) (G.lc g')
  have hd'f : H.Fixed i d' := hdf.left hx'
  have hle : G.len d' ≤ G.len a := hmax ▸ le_csSup hbdd
    ⟨d', ⟨hd'f, (show G.Pre d' d from ⟨x', hx'⟩).trans hdg, hdg'⟩, rfl⟩
  rw [(hd' a (hd a haj' hag) hag').eq_of_len_le hle]
  exact hd' b (hd b hbj' hbg) hbg'

end Horizontal

end PreGerm

variable {B W : Type*} [_root_.Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W)

/-- In an interval for the reflection length, left and right divisibility agree. -/
theorem pre_iff_exists_isMul_coxeterBalanced (a c : (coxeterBalanced cs w).belowSet) :
    (coxeterBalanced cs w).toPreGerm.Pre a c ↔
      ∃ x, (coxeterBalanced cs w).toPreGerm.IsMul x a c := by
  constructor
  · rintro ⟨x, hx, hl⟩
    have hx' : (a : W) * x * (a : W)⁻¹ * a = c := by rw [inv_mul_cancel_right]; exact hx
    refine ⟨⟨(a : W) * x * (a : W)⁻¹, BalancedInterval.mem_belowSet_of_left c.2 ?_⟩, hx', ?_⟩
    · change reflectionLength cs _ + reflectionLength cs _ = reflectionLength cs (c : W)
      rw [← hx', inv_mul_cancel_left, reflectionLength_conj, hx']
      exact (add_comm _ _).trans hl
    · change reflectionLength cs _ + reflectionLength cs (a : W) = reflectionLength cs (c : W)
      rw [reflectionLength_conj]
      exact (add_comm _ _).trans hl
  · rintro ⟨x, hx, hl⟩
    have hx' : (a : W) * ((a : W)⁻¹ * x * a) = c := by rw [← hx]; group
    have hy : reflectionLength cs ((a : W)⁻¹ * x * a) = reflectionLength cs (x : W) := by
      simpa using reflectionLength_conj cs (a : W)⁻¹ (x : W)
    refine ⟨⟨(a : W)⁻¹ * x * a,
      BalancedInterval.mem_belowSet_of_right (a := (a : W)) (hx'.symm ▸ c.2) ?_⟩, hx', ?_⟩
    · change reflectionLength cs (a : W) + reflectionLength cs _ = reflectionLength cs _
      rw [hx', hy, add_comm]
      exact hl
    · change reflectionLength cs (a : W) + reflectionLength cs _ = reflectionLength cs (c : W)
      rw [hy, add_comm]
      exact hl

end GarsideBaxter
