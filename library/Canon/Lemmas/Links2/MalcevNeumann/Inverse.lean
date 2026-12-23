import Canon.Lemmas.Links2.MalcevNeumann.Coeff

/-!
# Inverses of Malcev–Neumann series

With coefficients in a division ring every nonzero Malcev–Neumann series has an inverse. The least
term is a unit; after division by it the series is `1 - y`, where `y` is supported in elements
above `1`, and the equation `z = 1 + y * z` is solved by recursion along the submonoid which they
generate, because that submonoid is well-ordered.
-/

namespace Published2.MalcevNeumann

open Function

variable {G : Type*} [Group G] {r : G → G → Prop} {h : Group.IsBiOrdering r} {k : Type*}

private theorem exists_eq_one_add_mul [Ring k] (y : Series h k)
    (hy : ∀ a, y.coeff a ≠ 0 → r 1 a) : ∃ z : Series h k, z = 1 + y * z := by
  classical
  set S := Submonoid.closure (support y.coeff) with hS
  have wfS : (S : Set G).WellFoundedOn r := wellFoundedOn_closure h y.wellFoundedOn_support hy
  have wf : WellFounded fun a b : S => r a b := wfS
  have lt (a g : G) (ha : y.coeff a ≠ 0) : r (a⁻¹ * g) g := by
    simpa using h.2 g (a⁻¹ * 1) (a⁻¹ * a) (h.1.2 a⁻¹ 1 a (hy a ha))
  let F (g : S) (z : ∀ g' : S, r g' g → k) : k := (1 : Series h k).coeff g + ∑ᶠ a : G,
    if ha : a⁻¹ * g ∈ S ∧ r (a⁻¹ * g) g then y.coeff a * z ⟨a⁻¹ * g, ha.1⟩ ha.2 else 0
  let Z (g : G) : k := if hg : g ∈ S then wf.fix F ⟨g, hg⟩ else 0
  have hZ (g : G) (hg : g ∉ S) : Z g = 0 := dif_neg hg
  refine ⟨⟨Z, wfS.subset fun g hg => by_contra fun hg' => hg (hZ g hg')⟩, ?_⟩
  ext g
  change Z g = (1 : Series h k).coeff g + ∑ᶠ a, y.coeff a * Z (a⁻¹ * g)
  by_cases hg : g ∈ S
  · rw [show Z g = _ from dif_pos hg, WellFounded.fix_eq]
    refine congrArg _ (finsum_congr fun a => ?_)
    split_ifs with ha
    · rw [show Z (a⁻¹ * g) = _ from dif_pos ha.1]
    · rcases not_and_or.1 ha with ha | ha
      · rw [hZ _ ha, mul_zero]
      · rw [not_not.1 (mt (lt a g) ha), zero_mul]
  · rw [hZ g hg, finsum_eq_zero_of_forall_eq_zero, add_zero]
    · exact (Set.indicator_of_notMem (fun e : g = 1 => hg (e ▸ S.one_mem)) (1 : G → k)).symm
    · intro a
      by_contra ha
      refine hg ?_
      rw [← mul_inv_cancel_left a g]
      exact S.mul_mem (Submonoid.subset_closure (left_ne_zero_of_mul ha))
        (not_not.1 (mt (hZ _) (right_ne_zero_of_mul ha)))

variable [DivisionRing k]

private theorem exists_mul_eq_one (x : Series h k) (hx : x ≠ 0) : ∃ z, x * z = 1 := by
  have := h.1.1
  have hne : (support x.coeff).Nonempty :=
    Function.support_nonempty_iff.2 fun e => hx (Series.ext e)
  obtain ⟨⟨g, hg⟩, -, hmin⟩ := x.wellFoundedOn_support.has_min Set.univ
    ⟨⟨_, hne.some_mem⟩, trivial⟩
  set v : (Series h k)ˣ := ofGroup h k g⁻¹ *
    Units.map (constant h k) (Units.mk0 (x.coeff g)⁻¹ (inv_ne_zero hg)) with hv
  have hu (a : G) : (v * x : Series h k).coeff a = (x.coeff g)⁻¹ * x.coeff (g * a) := by
    rw [hv, Units.val_mul, mul_assoc, coeff_ofGroup_mul, inv_inv]
    exact coeff_constant_mul _ _ _
  obtain ⟨z, hz⟩ := exists_eq_one_add_mul (1 - (v : Series h k) * x) fun a ha => by
    replace ha : (Set.indicator {1} 1 a : k) - (v * x : Series h k).coeff a ≠ 0 := ha
    have h₁ : a ≠ 1 := by
      rintro rfl
      simp [hu, inv_mul_cancel₀ hg] at ha
    have h₂ : x.coeff (g * a) ≠ 0 := fun e => by simp [hu, e, h₁] at ha
    rcases trichotomous_of r (1 : G) a with h₃ | h₃ | h₃
    · exact h₃
    · exact absurd h₃.symm h₁
    · exact absurd (by simpa using h.1.2 g a 1 h₃) (hmin ⟨g * a, h₂⟩ trivial)
  have hvxz : (v : Series h k) * (x * z) = 1 := by
    rw [sub_mul, one_mul] at hz
    rwa [add_sub_left_comm, left_eq_add, sub_eq_zero, eq_comm, mul_assoc] at hz
  exact ⟨z * v, by rw [← mul_assoc, ← Units.inv_eq_of_mul_eq_one_right hvxz, Units.inv_mul]⟩

/-- Every nonzero Malcev–Neumann series with coefficients in a division ring is a unit. -/
theorem isUnit_of_ne_zero (x : Series h k) (hx : x ≠ 0) : IsUnit x := by
  obtain ⟨z, hz⟩ := exists_mul_eq_one x hx
  have : Nontrivial (Series h k) := ⟨⟨x, 0, hx⟩⟩
  obtain ⟨w, hw⟩ := exists_mul_eq_one z fun e => by simp [e] at hz
  have : x = w := by rw [← mul_one x, ← hw, ← mul_assoc, hz, one_mul]
  exact ⟨⟨x, z, hz, this ▸ hw⟩, rfl⟩

end Published2.MalcevNeumann
