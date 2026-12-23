import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Manifold3.SphereHandleslide
import Canon.Published3.Heegaard.HandleslideAlongArc

/-!
# Arcs in a pair of pants

Any two boundary circles of a pair of pants are joined by an arc in it. So three curves on a surface
that bound a pair of pants are the curves of a handleslide along some arc.

## Main results

* `Published3.Heegaard.exists_arc_pantsCircle`: arcs between the boundary circles of the disc with
  two holes.
* `Published3.Heegaard.exists_isHandleslideAlong_of_pants`: handleslides from pairs of pants.
-/

open Set Topology Manifold3

namespace Published3.Heegaard

/-- The boundary circles of the disc with two holes: the outer one, the one about `0` and the one
about `1`. -/
def pantsCircle : Fin 3 → Set (discWithHoles 2) :=
  ![{z | ‖(z : ℂ)‖ = 3}, {z | ‖(z : ℂ)‖ = 1 / 4}, {z | ‖(z : ℂ) - 1‖ = 1 / 4}]

/-- **Arcs in a pair of pants.**  Two boundary circles of the disc with two holes are joined by a
segment of the real axis that meets the boundary in its ends only. -/
theorem exists_arc_pantsCircle {m m' : Fin 3} (hm : m ≠ m') :
    ∃ c : C(unitInterval, discWithHoles 2), IsEmbedding c ∧ c 0 ∈ pantsCircle m ∧
      c 1 ∈ pantsCircle m' ∧ ∀ t ∈ Ioo (0 : unitInterval) 1, ∀ k, c t ∉ pantsCircle k := by
  -- the point of the circle `m` that faces the circle `m'`
  let p : Fin 3 → Fin 3 → ℝ := ![![0, -3, 3], ![-1 / 4, 0, 1 / 4], ![5 / 4, 3 / 4, 0]]
  let x (t : ℝ) : ℝ := p m m' + t * (p m' m - p m m')
  have hne : p m' m - p m m' ≠ 0 := by
    fin_cases m <;> fin_cases m' <;> first | exact absurd rfl hm | norm_num [p]
  have hx (t : ℝ) (h0 : 0 < t) (h1 : t < 1) : |x t| < 3 ∧ 1 / 4 < |x t| ∧ 1 / 4 < |x t - 1| := by
    fin_cases m <;> fin_cases m' <;> first | exact absurd rfl hm | skip
    all_goals
      norm_num [x, p]
      refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, lt_abs.2 ?_, lt_abs.2 ?_⟩ <;>
        first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  have hnorm (t : ℝ) : ‖(x t : ℂ)‖ = |x t| ∧ ‖(x t : ℂ) - 1‖ = |x t - 1| :=
    ⟨Complex.norm_real _, by rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]⟩
  have hmem (t : unitInterval) : (x t : ℂ) ∈ discWithHoles 2 :=
    closure_minimal (s := Ioo 0 1) (t := {t : ℝ | (x t : ℂ) ∈ discWithHoles 2}) (fun t ht => by
      obtain ⟨h3, h0, h1⟩ := hx t ht.1 ht.2
      exact SphereSlide.mem_discWithHoles_two ((hnorm t).1.trans_le h3.le) ((hnorm t).1 ▸ h0.le)
        ((hnorm t).2 ▸ h1.le))
      ((isClosed_discWithHoles 2).preimage (by fun_prop))
      (closure_Ioo (zero_ne_one' ℝ) ▸ t.2)
  have hend {m m' : Fin 3} (h : m ≠ m') (z : discWithHoles 2) (hz : (z : ℂ) = p m m') :
      z ∈ pantsCircle m := by
    fin_cases m <;> fin_cases m' <;> first | exact absurd rfl h | skip
    all_goals simp [pantsCircle, hz, p] <;> norm_num
  let c : C(unitInterval, discWithHoles 2) := ⟨fun t => ⟨x t, hmem t⟩, by fun_prop⟩
  have hinj : Function.Injective c := fun s t h => Subtype.ext (mul_right_cancel₀ hne
    (add_left_cancel (Complex.ofReal_injective (congrArg Subtype.val h))))
  refine ⟨c, (c.continuous.isClosedEmbedding hinj).isEmbedding, ?_, ?_, fun t ht k => ?_⟩
  · exact hend hm _ (by simp [c, x])
  · exact hend hm.symm _ (by simp [c, x])
  · obtain ⟨h3, h0, h1⟩ := hx t ht.1 ht.2
    fin_cases k
    exacts [fun h => h3.ne ((hnorm t).1.symm.trans h), fun h => h0.ne' ((hnorm t).1.symm.trans h),
      fun h => h1.ne' ((hnorm t).2.symm.trans h)]

/-- **Handleslides from pairs of pants.** Three simple closed curves that bound an embedded pair of
pants off the set `avoid`: the third one arises by sliding the first over the second along an arc.
-/
theorem exists_isHandleslideAlong_of_pants {S : Type*} [TopologicalSpace S] {avoid : Set S}
    {δ₁ δ₂ δ₁' : Circle → S} (h₁ : IsEmbedding δ₁) (h₂ : IsEmbedding δ₂) (h₃ : IsEmbedding δ₁')
    {P : C(discWithHoles 2, S)} (hP : IsEmbedding P) (hd : Disjoint (range P) avoid)
    (h : ({P '' {z | ‖(z : ℂ)‖ = 3}, P '' {z | ‖(z : ℂ)‖ = 1 / 4},
      P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4}} : Set (Set S)) = {range δ₁, range δ₂, range δ₁'}) :
    ∃ a, IsHandleslideAlong avoid δ₁ δ₂ a δ₁' := by
  have hex (X : Set S) (hX : X ∈ ({range δ₁, range δ₂, range δ₁'} : Set (Set S))) :
      ∃ m, P '' pantsCircle m = X := by
    rw [← h] at hX
    rcases hX with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  obtain ⟨m, hm⟩ := hex (range δ₁) (by simp)
  obtain ⟨m', hm'⟩ := hex (range δ₂) (by simp)
  obtain ⟨m'', hm''⟩ := hex (range δ₁') (by simp)
  have hne : m ≠ m' := by
    rintro rfl
    exact (range_nonempty δ₁).ne_empty (disjoint_self.1
      ((hm.symm.trans hm') ▸ (SphereSlide.disjoint_of_boundary_eq hP.injective h).1))
  obtain ⟨c, hc, h0, h1, hb⟩ := exists_arc_pantsCircle hne
  refine ⟨P ∘ c, h₁, h₂, h₃, hP.comp hc, hm ▸ mem_image_of_mem P h0, hm' ▸ mem_image_of_mem P h1,
    P, hP, hd, h, fun t ht => ⟨mem_range_self _, ?_⟩⟩
  rw [← hm, ← hm', ← hm'']
  rintro ((hx | hx) | hx) <;> exact hb t ht _ (hP.injective.mem_set_image.1 hx)

end Published3.Heegaard
