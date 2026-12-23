/-
Lemmas only: copies of a family of finitely generated groups cancel.
-/
import Canon.Lemmas.FloerApplications.Signs.Levels.Proofs.LevelGroups
import Canon.Lemmas.StatementNotions.SuturedFloer.Cancellation

/-!
# Copies cancel

A family of abelian groups, one for each integer, is tensored with `n` copies of the group that has
one generator in each of the levels `0` and `1`.  If the groups are finitely generated and vanish
far below, the result determines the family.

## Main results

* `FurtherNotions.SignedKnotFloer.nonempty_addEquiv_of_prod_sub_one`: one copy.
* `FurtherNotions.SignedKnotFloer.nonempty_addEquiv_of_copiedGroup`: all copies.
* `FurtherNotions.SignedKnotFloer.nonempty_pi_compl_addEquiv`: copies that go up.
-/

open FarFloer.Signs

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {M N : ℤ → Type} [∀ b, AddCommGroup (M b)] [∀ b, AddCommGroup (N b)]

/-- **One copy cancels**, by induction on the level. -/
theorem nonempty_addEquiv_of_prod_sub_one (hfg : ∀ b, AddGroup.FG (M b)) {a : ℤ}
    (hM : ∀ b < a, Subsingleton (M b)) (hN : ∀ b < a, Subsingleton (N b))
    (h : ∀ b, Nonempty (M b × M (b - 1) ≃+ N b × N (b - 1))) (b : ℤ) :
    Nonempty (M b ≃+ N b) := by
  have hlow : ∀ b < a, Nonempty (M b ≃+ N b) := fun b hb =>
    have := hM b hb
    have := hN b hb
    let _ : Unique (M b) := uniqueOfSubsingleton 0
    let _ : Unique (N b) := uniqueOfSubsingleton 0
    ⟨AddEquiv.ofUnique⟩
  have key : ∀ k : ℕ, Nonempty (M (a - 1 + k) ≃+ N (a - 1 + k)) := fun k => by
    induction k with
    | zero => exact hlow _ (by simp)
    | succ k ih =>
      obtain ⟨e⟩ := ih
      obtain ⟨f⟩ := h (a - 1 + (k + 1 : ℕ))
      rw [show a - 1 + ((k + 1 : ℕ) : ℤ) - 1 = a - 1 + k by push_cast; ring] at f
      exact StatementNotions.SuturedFloer.nonempty_addEquiv_of_prod
        (f.trans ((AddEquiv.refl _).prodCongr e.symm))
  rcases lt_or_ge b a with hb | hb
  · exact hlow b hb
  · obtain ⟨k, hk⟩ := Int.le.dest (show a - 1 ≤ b by omega)
    exact hk ▸ key k

/-- **All copies cancel.** -/
theorem nonempty_addEquiv_of_copiedGroup (hM : ∀ b, AddGroup.FG (M b)) {a : ℤ}
    (hMa : ∀ b < a, Subsingleton (M b)) {n : ℕ}
    (h : ∀ b, Nonempty (copiedGroup M n b ≃+ copiedGroup N n b)) (b : ℤ) :
    Nonempty (M b ≃+ N b) := by
  have hNa : ∀ b < a, Subsingleton (N b) := fun b hb => by
    have : ∀ s : Finset (Fin n), Subsingleton (M (b - s.card)) := fun s => hMa _ (by omega)
    have := (h b).some.symm.injective.subsingleton
    refine ⟨fun x y => ?_⟩
    have hxy := congrFun (Subsingleton.elim (α := copiedGroup N n b)
      (Function.update 0 ∅ (levelCongr N (by simp) x))
      (Function.update 0 ∅ (levelCongr N (by simp) y))) ∅
    rw [Function.update_self, Function.update_self] at hxy
    exact (levelCongr N _).injective hxy
  induction n with
  | zero =>
    exact ⟨(nonempty_copiedGroup_zero M b).some.symm.trans
      ((h b).some.trans (nonempty_copiedGroup_zero N b).some)⟩
  | succ n ih =>
    refine ih fun b => nonempty_addEquiv_of_prod_sub_one (a := a) (fun b => ?_) (fun b hb => ?_)
      (fun b hb => ?_) (fun b => ⟨(nonempty_copiedGroup_succ M n b).some.symm.trans
        ((h b).some.trans (nonempty_copiedGroup_succ N n b).some)⟩) b
    · have : ∀ b, Module.Finite ℤ (M b) := fun b => Module.Finite.iff_addGroup_fg.2 (hM b)
      exact Module.Finite.iff_addGroup_fg.1 (inferInstance : Module.Finite ℤ (copiedGroup M n b))
    · have : ∀ s : Finset (Fin n), Subsingleton (M (b - s.card)) := fun s => hMa _ (by omega)
      infer_instance
    · have : ∀ s : Finset (Fin n), Subsingleton (N (b - s.card)) := fun s => hNa _ (by omega)
      infer_instance

/-- **Copies that go up**, one for each set of columns other than `i`, are copies that go down from
the top. -/
theorem nonempty_pi_compl_addEquiv {m : ℕ} (i : Fin (m + 1)) (b : ℤ) :
    Nonempty ((∀ T : {T : Finset (Fin (m + 1)) // T ⊆ ({i} : Finset (Fin (m + 1)))ᶜ},
      M (b + T.1.card)) ≃+ copiedGroup (fun b => M (b + m)) m b) := by
  classical
  have hi : (Finset.univ : Finset (Fin m)).map i.succAboveEmb = {i}ᶜ := by
    rw [Finset.map_eq_image]
    exact Fin.image_succAbove_univ i
  let e : Finset (Fin m) → {T : Finset (Fin (m + 1)) // T ⊆ ({i} : Finset (Fin (m + 1)))ᶜ} :=
    fun s => ⟨sᶜ.map i.succAboveEmb, hi ▸ Finset.map_subset_map.2 (Finset.subset_univ _)⟩
  have he : Function.Bijective e := by
    refine ⟨fun s t h => compl_injective (Finset.map_injective _ (congrArg Subtype.val h)),
      fun ⟨T, hT⟩ => ?_⟩
    obtain ⟨u, -, rfl⟩ := Finset.subset_map_iff.1 (hi ▸ hT)
    exact ⟨uᶜ, Subtype.ext (by simp [e])⟩
  refine ⟨(LinearEquiv.piCongrLeft ℤ (fun T => M (b + T.1.card))
    (Equiv.ofBijective e he)).symm.toAddEquiv.trans
      (AddEquiv.piCongrRight fun s => levelCongr M ?_)⟩
  have h : s.card ≤ m := by simpa using s.card_le_univ
  simp only [Equiv.ofBijective_apply, e, Finset.card_map, Finset.card_compl, Fintype.card_fin]
  omega

end FurtherNotions.SignedKnotFloer

end
