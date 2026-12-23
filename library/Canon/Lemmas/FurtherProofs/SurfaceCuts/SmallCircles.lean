/-
Small circles between two parallel circles of the torus.
-/
import Canon.Surface.Curve
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Small circles on the torus

Two parallel circles cut the torus into two annuli. Two small circles may lie in one of them or one
in each. These are different families of disjoint curves, though each curve of the one can be moved
to a curve of the other.

* `pairwise_disjoint_together`, `pairwise_disjoint_apart`: the curves of each family are disjoint.
* `image_together_ne_apart`: no homeomorphism carries the one family to the other.
-/

open Set Topology Real

namespace FurtherProofs.SurfaceCuts

/-- The circle of angular radius `1 / 2` round the point of the torus with angles `a` and `b`. -/
def smallCircle (a b : ℝ) : Set (Circle × Circle) :=
  range fun z : Circle => (Circle.exp (a + (z : ℂ).re / 2), Circle.exp (b + (z : ℂ).im / 2))

/-- The circle of all points with the second coordinate `u`. -/
def level (u : Circle) : Set (Circle × Circle) := {p | p.2 = u}

/-- The coordinates of a point of the unit circle. -/
theorem abs_re_im_le (z : Circle) : (-1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1) ∧
    (-1 ≤ (z : ℂ).im ∧ (z : ℂ).im ≤ 1) :=
  ⟨abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z)),
    abs_le.1 ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe z))⟩

/-- An arc of length one is traversed once. -/
theorem exp_half_injective (a : ℝ) {x y : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1)
    (h : Circle.exp (a + x / 2) = Circle.exp (a + y / 2)) : x = y := by
  have := Circle.exp_injOn_Icc (a := a - 1) (b := a + 1) (by linarith [pi_gt_three])
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ h
  linarith

/-- It is a simple closed curve. -/
theorem isSimpleClosedCurve_smallCircle (a b : ℝ) :
    Surface.IsSimpleClosedCurve (smallCircle a b) := by
  refine ⟨_, (Continuous.isClosedEmbedding ?_ fun z w h => ?_).isEmbedding, rfl⟩
  · fun_prop
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Circle.ext (Complex.ext
      (exp_half_injective a (abs_re_im_le z).1 (abs_re_im_le w).1 h1)
      (exp_half_injective b (abs_re_im_le z).2 (abs_re_im_le w).2 h2))

/-- The sign of the imaginary part of the second coordinate on a circle round a point over `i`. -/
theorem im_pos_of_mem_smallCircle {a : ℝ} {p : Circle × Circle} (h : p ∈ smallCircle a (π / 2)) :
    0 < (p.2 : ℂ).im := by
  obtain ⟨z, rfl⟩ := h
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, add_comm, sin_add_pi_div_two]
  have := abs_re_im_le z
  exact cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩

/-- The sign of the imaginary part of the second coordinate on a circle round a point over `-i`. -/
theorem im_neg_of_mem_smallCircle {a : ℝ} {p : Circle × Circle}
    (h : p ∈ smallCircle a (-(π / 2))) : (p.2 : ℂ).im < 0 := by
  obtain ⟨z, rfl⟩ := h
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, neg_add_eq_sub, sin_sub_pi_div_two]
  have := abs_re_im_le z
  exact neg_neg_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩)

/-- A point whose second coordinate is real lies on the circle over `1` or over `-1`. -/
theorem mem_level_of_im_eq_zero {p : Circle × Circle} (h : (p.2 : ℂ).im = 0) :
    p ∈ level 1 ∨ p ∈ level (-1) := by
  have h1 : (p.2 : ℂ).re * (p.2 : ℂ).re = 1 := by
    have := Complex.normSq_apply (p.2 : ℂ)
    rw [Circle.normSq_coe, h, mul_zero, add_zero] at this
    exact this.symm
  rcases mul_self_eq_one_iff.1 h1 with h2 | h2
  · exact .inl (Circle.ext (Complex.ext (by simpa using h2) (by simpa using h)))
  · exact .inr (Circle.ext (Complex.ext (by simpa using h2) (by simpa using h)))

/-- The two circles over real points and two disjoint sets off them. -/
theorem pairwise_disjoint {s t : Set (Circle × Circle)} (hs : ∀ p ∈ s, (p.2 : ℂ).im ≠ 0)
    (ht : ∀ p ∈ t, (p.2 : ℂ).im ≠ 0) (h : Disjoint s t) :
    ({level 1, level (-1), s, t} : Set (Set (Circle × Circle))).Pairwise Disjoint := by
  have hl : ∀ u : Circle, (u : ℂ).im = 0 → ∀ r : Set (Circle × Circle),
      (∀ p ∈ r, (p.2 : ℂ).im ≠ 0) → Disjoint (level u) r := fun u hu r hr =>
    disjoint_left.2 fun p hp hpr => hr p hpr (by rw [show p.2 = u from hp, hu])
  have h1 : Disjoint (level 1) (level (-1)) := disjoint_left.2 fun p hp hq =>
    Circle.neg_ne_self 1 ((show p.2 = -1 from hq).symm.trans hp)
  have hs1 := hl 1 (by simp) s hs
  have hs2 := hl (-1) (by simp) s hs
  have ht1 := hl 1 (by simp) t ht
  have ht2 := hl (-1) (by simp) t ht
  simp only [pairwise_insert_of_symm, pairwise_singleton, mem_insert_iff, mem_singleton_iff]
  refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩
  · rintro b rfl -
    exact h
  · rintro b (rfl | rfl) -
    exacts [hs2, ht2]
  · rintro b (rfl | rfl | rfl) -
    exacts [h1, hs1, ht1]

/-- The circles over the two real points and two small circles between them, on one side. -/
def together : Set (Set (Circle × Circle)) :=
  {level 1, level (-1), smallCircle (-1) (π / 2), smallCircle 1 (π / 2)}

/-- The same with the second small circle on the other side. -/
def apart : Set (Set (Circle × Circle)) :=
  {level 1, level (-1), smallCircle (-1) (π / 2), smallCircle 1 (-(π / 2))}

/-- The curves of `together` are disjoint. -/
theorem pairwise_disjoint_together : together.Pairwise Disjoint := by
  refine pairwise_disjoint (fun _ h => (im_pos_of_mem_smallCircle h).ne')
    (fun _ h => (im_pos_of_mem_smallCircle h).ne') (disjoint_left.2 ?_)
  rintro _ ⟨z, rfl⟩ ⟨w, h⟩
  have hz := (abs_re_im_le z).1
  have hw := (abs_re_im_le w).1
  have := Circle.exp_injOn_Icc (a := -2) (b := 2) (by linarith [pi_gt_three])
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (Prod.mk.inj h).1
  linarith

/-- The curves of `apart` are disjoint. -/
theorem pairwise_disjoint_apart : apart.Pairwise Disjoint :=
  pairwise_disjoint (fun _ h => (im_pos_of_mem_smallCircle h).ne')
    (fun _ h => (im_neg_of_mem_smallCircle h).ne)
    (disjoint_left.2 fun _ h h' =>
      (im_pos_of_mem_smallCircle h).not_gt (im_neg_of_mem_smallCircle h'))

/-- A connected set off the curves of `together` whose closure meets each of them. -/
theorem exists_isPreconnected : ∃ K : Set (Circle × Circle), IsPreconnected K ∧
    Disjoint K (⋃₀ together) ∧ ∀ c ∈ together, (closure K ∩ c).Nonempty := by
  let f : ℝ × ℝ → Circle × Circle := fun q => (Circle.exp q.1, Circle.exp q.2)
  have hf : Continuous f := by fun_prop
  have hcl : ∀ x y, x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → y ∈ Icc 0 π →
      f (x, y) ∈ closure (f '' (Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioo 0 π)) := fun x y hx hy =>
    image_closure_subset_closure_image hf ⟨(x, y), by
      rw [closure_prod_eq, closure_Ioo (by norm_num), closure_Ioo pi_pos.ne]
      exact ⟨hx, hy⟩, rfl⟩
  refine ⟨f '' (Ioo (-(1 / 2)) (1 / 2) ×ˢ Ioo 0 π),
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image f hf.continuousOn, ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ ⟨c, hc, hm⟩
    have him : 0 < ((f (x, y)).2 : ℂ).im := by
      simpa [f, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using sin_pos_of_mem_Ioo hy
    have key : ∀ a : ℝ, |a| = 1 → f (x, y) ∉ smallCircle a (π / 2) := by
      rintro a ha ⟨z, hz⟩
      have hz1 := (abs_re_im_le z).1
      simp only [mem_Ioo] at hx
      have ha' := abs_le.1 ha.le
      have := Circle.exp_injOn_Icc (a := -2) (b := 2) (by linarith [pi_gt_three])
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (Prod.mk.inj hz).1
      rcases eq_or_eq_neg_of_abs_eq ha with rfl | rfl <;> linarith
    rcases hc with rfl | rfl | rfl | rfl
    · exact him.ne' (by rw [show (f (x, y)).2 = 1 from hm]; simp)
    · exact him.ne' (by rw [show (f (x, y)).2 = -1 from hm]; simp)
    · exact key _ (by simp) hm
    · exact key _ (by simp) hm
  · rintro c (rfl | rfl | rfl | rfl)
    · exact ⟨f (0, 0), hcl _ _ (by norm_num) ⟨le_rfl, pi_pos.le⟩, by simp [f, level]⟩
    · exact ⟨f (0, π), hcl _ _ (by norm_num) ⟨pi_pos.le, le_rfl⟩,
        Circle.ext (by simp [f, Complex.exp_pi_mul_I])⟩
    · exact ⟨f (-(1 / 2), π / 2), hcl _ _ (by norm_num) ⟨by positivity, by linarith [pi_pos]⟩, 1, by
        norm_num [f]⟩
    · exact ⟨f (1 / 2, π / 2), hcl _ _ (by norm_num) ⟨by positivity, by linarith [pi_pos]⟩, -1, by
        norm_num [f]⟩

/-- No homeomorphism of the torus carries the curves of `together` to those of `apart`. -/
theorem image_together_ne_apart (g : Circle × Circle ≃ₜ Circle × Circle) :
    (fun c => g '' c) '' together ≠ apart := by
  intro h
  obtain ⟨K, hK, hd, hm⟩ := exists_isPreconnected
  have hmeet : ∀ d ∈ apart, (closure (g '' K) ∩ d).Nonempty := by
    intro d hd
    rw [← h] at hd
    obtain ⟨c, hc, rfl⟩ := hd
    obtain ⟨x, hx, hxc⟩ := hm c hc
    exact ⟨g x, g.image_closure K ▸ mem_image_of_mem _ hx, mem_image_of_mem _ hxc⟩
  have hoff : ∀ p ∈ g '' K, (p.2 : ℂ).im ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩ h0
    have hu : g x ∈ ⋃₀ apart := by
      rcases mem_level_of_im_eq_zero h0 with h1 | h1
      · exact ⟨_, .inl rfl, h1⟩
      · exact ⟨_, .inr (.inl rfl), h1⟩
    rw [← h, ← image_sUnion] at hu
    obtain ⟨y, hy, e⟩ := hu
    exact disjoint_left.1 hd hx (g.injective e ▸ hy)
  have hcont : Continuous fun p : Circle × Circle => (p.2 : ℂ).im := by fun_prop
  have himg : IsPreconnected ((fun p : Circle × Circle => (p.2 : ℂ).im) '' (g '' K)) :=
    (hK.image g g.continuous.continuousOn).image _ hcont.continuousOn
  obtain ⟨x, hx, hx1⟩ := hmeet (smallCircle (-1) (π / 2)) (.inr (.inr (.inl rfl)))
  obtain ⟨y, hy, hy1⟩ := hmeet (smallCircle 1 (-(π / 2))) (.inr (.inr (.inr rfl)))
  obtain ⟨x', hx', hxpos⟩ := mem_closure_iff.1 hx _ (isOpen_lt continuous_const hcont)
    (im_pos_of_mem_smallCircle hx1)
  obtain ⟨y', hy', hyneg⟩ := mem_closure_iff.1 hy _ (isOpen_lt hcont continuous_const)
    (im_neg_of_mem_smallCircle hy1)
  obtain ⟨p, hp, hp0⟩ := himg.Icc_subset (mem_image_of_mem _ hyneg) (mem_image_of_mem _ hxpos)
    ⟨le_of_lt hy', le_of_lt hx'⟩
  exact hoff p hp hp0

end FurtherProofs.SurfaceCuts
