import Canon.Lemmas.Links2.LieSuper.DualForm
import Canon.Lemmas.LieSuper.Kac.CartanDerivation
import Canon.Lemmas.LieSuper.Kac.RootLaws
import Canon.Published2.LieSuper.Roots

/-!
# Weight spaces, Cartan subalgebras and roots of a Lie superalgebra

The classification of the simple Lie superalgebras with a nondegenerate Killing form works with the
weight spaces `LieSuperalgebraB.weightSpace`, the Cartan subspaces
`LieSuperalgebraB.IsCartanSubspace` and the roots `LieSuperalgebraB.rootSet` of a Lie superalgebra.
They are compared with the official notions of `Canon.Published2.LieSuper.Roots`.

## Main results

* `Published2.Links.LieSuper.weightSpace_eq`, `rootSet_eq`: the weight spaces and the roots are the
  official ones.
* `Published2.Links.LieSuper.isCartanSubspace_iff`: the Cartan subspaces are the split Cartan
  subalgebras that commute with no odd element but zero.
* `Published2.Links.LieSuper.isCartanSubspace_iff_isSplitCartan`: they are all the split Cartan
  subalgebras when the Killing form is nondegenerate.
* `Published2.Links.LieSuper.superRootDatum_eq`: the root datum consists of the official form and
  the official even and odd roots.
-/

namespace Published2.Links.LieSuper

open LieSuperalgebraB (weightSpace_le_inf_part_sup_inf_part)

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] {g : LieSuperalgebraB K L}
  {H : Submodule K L}

/-- The weight spaces of the proofs are the official weight spaces, for every subspace and every
linear function on it. -/
theorem weightSpace_eq (g : LieSuperalgebraB K L) (H : Submodule K L) (α : Module.Dual K H) :
    g.weightSpace H α = Published2.LieSuper.weightSpace g H α := by
  ext v
  simp [LieSuperalgebraB.mem_weightSpace, Published2.LieSuper.weightSpace, Submodule.mem_iInf]

/-- The roots of the proofs are the official roots, for every subspace and both degrees. -/
theorem rootSet_eq (g : LieSuperalgebraB K L) (H : Submodule K L) (i : ZMod 2) :
    g.rootSet H i = Published2.LieSuper.roots g H i := by
  simp only [LieSuperalgebraB.rootSet, Published2.LieSuper.roots, weightSpace_eq]

/-- **The Cartan subspaces of the proofs are the official split Cartan subalgebras with which no odd
element but zero commutes.** -/
theorem isCartanSubspace_iff : g.IsCartanSubspace H ↔ Published2.LieSuper.IsSplitCartan g H ∧
    Published2.LieSuper.weightSpace g H 0 ⊓ g.part 1 = ⊥ := by
  simp only [Published2.LieSuper.IsSplitCartan, ← weightSpace_eq]
  refine ⟨fun h => ⟨⟨?_, h.iSup_weightSpace⟩, ?_⟩, fun ⟨⟨h0, h1⟩, h2⟩ => ?_⟩
  · rw [h.weightSpace_zero, inf_eq_left.2 h.le_part_zero]
  · rw [h.weightSpace_zero]
    exact le_bot_iff.1 ((inf_le_inf_right _ h.le_part_zero).trans g.isCompl.inf_eq_bot.le)
  · have hH : H ≤ g.part 0 := h0 ▸ inf_le_right
    have hw : H ≤ g.weightSpace H 0 := h0.ge.trans inf_le_left
    refine ⟨hH, fun x hx y hy => ?_, h1, le_antisymm ?_ hw⟩
    · simpa using hw hy ⟨x, hx⟩
    · have h3 := weightSpace_le_inf_part_sup_inf_part hH 0
      rwa [h0, h2, sup_bot_eq] at h3

/-- **When the Killing form is nondegenerate, the Cartan subspaces of the proofs are the official
split Cartan subalgebras**, in every finite dimension and over every field in which `2` is not
zero. -/
theorem isCartanSubspace_iff_isSplitCartan [FiniteDimensional K L] (h2 : (2 : K) ≠ 0)
    (hκ : ∀ x : L, (∀ y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) → x = 0) :
    g.IsCartanSubspace H ↔ Published2.LieSuper.IsSplitCartan g H := by
  refine isCartanSubspace_iff.trans (and_iff_left_of_imp fun hs => ?_)
  simp only [Published2.LieSuper.IsSplitCartan, ← weightSpace_eq] at hs ⊢
  obtain ⟨h0, h1⟩ := hs
  have hH : H ≤ g.part 0 := h0 ▸ inf_le_right
  set B : LinearMap.BilinForm K L :=
    ((LinearMap.mul K (Module.End K L)).compl₁₂ g.bracket g.bracket).compr₂ g.supertrace
  have hB : ∀ x y : L, B x y = g.supertrace (g.bracket x ∘ₗ g.bracket y) := fun x y => rfl
  have hev := LieSuperalgebraB.isEvenForm_of_eq_supertrace hB
  have hinv := LieSuperalgebraB.isInvariantForm_of_eq_supertrace hB
  have hcomm : ∀ u ∈ g.weightSpace H 0, ∀ h ∈ H, g.bracket u h = 0 := fun u hu h hh => by
    have h3 := g.bracket_eq_neg_of_mem_part_zero (hH hh) u
    have h4 : g.bracket h u = 0 := by simpa using hu ⟨h, hh⟩
    rw [h4] at h3
    exact neg_eq_zero.1 h3.symm
  -- the Killing form is nondegenerate on the elements of weight zero
  have hnd : ∀ u ∈ g.weightSpace H 0, (∀ y ∈ g.weightSpace H 0, B u y = 0) → u = 0 := by
    refine fun u hu hy => hκ u fun y => ?_
    have hy' : y ∈ ⨆ β : Module.Dual K H, g.weightSpace H β := h1 ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun y => B u y = 0) hy' (fun β w hw => ?_)
      (map_zero _) fun y z hy hz => by rw [map_add, hy, hz, add_zero]
    by_cases hβ : β = 0
    · exact hy w (hβ ▸ hw)
    · obtain ⟨h, hh⟩ : ∃ h : H, β h ≠ 0 := by
        by_contra! hcon
        exact hβ (LinearMap.ext hcon)
      have h3 := hinv u h w
      rw [hcomm u hu h h.2, map_zero, LinearMap.zero_apply, hw h, map_smul, smul_eq_mul] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_left hh
  have hsplit : ∀ y ∈ g.weightSpace H 0, ∃ u ∈ H, ∃ v ∈ g.weightSpace H 0 ⊓ g.part 1, u + v = y :=
    fun y hy => by
      have h3 := weightSpace_le_inf_part_sup_inf_part hH 0
      rw [h0] at h3
      exact Submodule.mem_sup.1 (h3 hy)
  -- odd elements of weight zero have bracket zero
  have hbr : ∀ u ∈ g.weightSpace H 0 ⊓ g.part 1, ∀ v ∈ g.weightSpace H 0 ⊓ g.part 1,
      g.bracket u v = 0 := by
    intro u hu v hv
    have h3 : g.bracket u v ∈ g.weightSpace H 0 := by
      simpa using g.bracket_mem_weightSpace hH hu.1 hv.1
    have h4 : g.bracket u v ∈ g.part 0 := by
      simpa [show (1 : ZMod 2) + 1 = 0 by decide] using g.bracket_mem 1 1 u v hu.2 hv.2
    refine hnd _ h3 fun y hy => ?_
    obtain ⟨h, hh, w, hw, rfl⟩ := hsplit y hy
    rw [map_add, hinv, hcomm v hv.1 h hh, map_zero, zero_add]
    exact (hev _ h4 _ hw.2).1
  refine (Submodule.eq_bot_iff _).2 fun u hu => hnd u hu.1 fun y hy => ?_
  obtain ⟨h, hh, w, hw, rfl⟩ := hsplit y hy
  rw [map_add, (hev h (hH hh) u hu.2).2, zero_add, hB]
  exact LieSuperalgebraB.supertrace_bracket_comp_bracket_eq_zero_of_bracket_eq_zero h2 hu.2 hw.2
    (hbr u hu u hu) (hbr w hw w hw) (hbr u hu w hw)

/-- **The root datum of the proofs consists of the official notions**: the form on the dual of the
Cartan subalgebra, the even roots and the odd roots. -/
theorem superRootDatum_eq [CharZero K] [FiniteDimensional K L] {B : LinearMap.BilinForm K L}
    (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) (hs : g.IsSimple) {c : K} (hc : c ≠ 0)
    (hκ : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y) :
    (hH.superRootDatum h hs hc hκ).form = Published2.LieSuper.rootForm H B ∧
      (hH.superRootDatum h hs hc hκ).even = Published2.LieSuper.roots g H 0 ∧
      (hH.superRootDatum h hs hc hκ).odd = Published2.LieSuper.roots g H 1 := by
  refine ⟨LinearMap.ext₂ fun α β => ?_, rootSet_eq g H 0, rootSet_eq g H 1⟩
  have hco : ∀ α : Module.Dual K H, B.restrict H (LieSuperalgebraB.coweight B H α) = α := fun α =>
    LinearMap.ext fun x => hH.form_coweight h α x
  have hbij : Function.Bijective (B.restrict H) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => Subtype.ext ?_, fun α => ⟨_, hco α⟩⟩
    exact hH.eq_zero_of_forall_form_eq_zero h t.2 fun y hy => LinearMap.congr_fun ht ⟨y, hy⟩
  have h1 := Published2.LieSuper.dualForm_apply hbij (LieSuperalgebraB.coweight B H α)
    (LieSuperalgebraB.coweight B H β)
  rw [hco, hco] at h1
  exact (hH.weightForm_comm h α β).trans h1.symm

end Published2.Links.LieSuper
