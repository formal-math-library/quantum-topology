import Canon.InfinityCat.CompositeAlgebra

/-!
# Sections of the cellular parts of factorisations

Let an active morphism from the corolla to an object with all lengths positive be factored into
an active and a cellular morphism.  The cellular morphism preserves the ends and so is onto in
every coordinate.  It has a section that preserves the ends, and this section is a morphism of
factorisations: the factorisation through the object itself maps to every other one.

## Main results

* `InfinityCat.IsCellularMap.exists_section`: a cellular map that preserves the ends has a
  section that preserves the ends.
* `InfinityCat.DeltaN.ActCell.exists_section`: the same for the factorisations of an active
  morphism from the corolla.
-/

universe u

open CategoryTheory Simplicial

namespace InfinityCat

/-- A cellular map that preserves the ends, onto an object with different ends, has a section
that preserves the ends. -/
theorem IsCellularMap.exists_section {a b : SimplexCategory} {c : a ⟶ b} (hc : IsCellularMap c)
    (hc' : IsActiveMap c) (hb : 0 < b.len) : ∃ s : b ⟶ a, IsActiveMap s ∧ s ≫ c = 𝟙 b := by
  let m : Fin (b.len + 1) → Fin (a.len + 1) := fun j => sInf {i | j ≤ c.toOrderHom i}
  have hm : ∀ j, j ≤ c.toOrderHom (m j) := fun j =>
    csInf_mem (s := {i | j ≤ c.toOrderHom i}) ⟨Fin.last _, (Fin.le_last j).trans hc'.2.ge⟩
  have hm' : ∀ j, c.toOrderHom (m j) = j := by
    refine fun j => le_antisymm ?_ (hm j)
    obtain h | ⟨i, h⟩ := Fin.eq_zero_or_eq_succ (m j)
    · rw [h, hc'.1]
      exact Fin.zero_le j
    · have h₁ : ¬ j ≤ c.toOrderHom i.castSucc := fun hj =>
        absurd (h ▸ sInf_le hj : i.succ ≤ i.castSucc) (by simp)
      have h₂ := hc i
      rw [h, Fin.le_def]
      rw [Fin.le_def] at h₁
      omega
  have hb' : (0 : Fin (b.len + 1)) ≠ Fin.last _ := fun h => hb.ne (congrArg Fin.val h)
  refine ⟨SimplexCategory.Hom.mk ⟨fun j => if j = Fin.last _ then Fin.last _ else m j,
    fun j j' h => ?_⟩, ⟨?_, if_pos rfl⟩, ?_⟩
  · dsimp only
    split_ifs with h₁ h₂
    · rfl
    · exact absurd (le_antisymm (Fin.le_last _) (h₁.ge.trans h)) h₂
    · exact Fin.le_last _
    · exact sInf_le_sInf fun i hi => h.trans hi
  · exact (if_neg hb').trans (le_antisymm (sInf_le (Fin.zero_le _)) (Fin.zero_le _))
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    change c.toOrderHom (if j = Fin.last _ then Fin.last _ else m j) = j
    split_ifs with h
    · rw [hc'.2, h]
    · exact hm' j

/-- Two active maps from `[1]` are equal. -/
theorem IsActiveMap.eq_of_one {a : SimplexCategory} {f g : ⦋1⦌ ⟶ a} (hf : IsActiveMap f)
    (hg : IsActiveMap g) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (Fin.forall_fin_two.2
    ⟨hf.1.trans hg.1.symm, hf.2.trans hg.2.symm⟩)))

/-- Let an active morphism from the corolla to an object with all lengths positive be factored
into an active and a cellular morphism.  The factorisation through the object itself maps to it
by a section of the cellular morphism. -/
theorem DeltaN.ActCell.exists_section {n : ℕ} {I : Fin n → SimplexCategory}
    (hI : ∀ k, 0 < (I k).len) {ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I} (hξ : DeltaN.IsActive ξ)
    (a : DeltaN.ActCell ξ) : ∃ s : DeltaN.of I ⟶ a.mid, s ≫ a.cell = 𝟙 _ ∧ ξ ≫ s = a.act := by
  have h (k) (i) : (a.cell k).toOrderHom ((a.act k).toOrderHom i) = (ξ k).toOrderHom i :=
    congrArg (fun f : DeltaN.corolla.{u} n ⟶ DeltaN.of I => (f k).toOrderHom i) a.fac
  have hc (k) : IsActiveMap (a.cell k) :=
    ⟨(congrArg (a.cell k).toOrderHom (a.2.1 k).1).symm.trans ((h k 0).trans (hξ k).1),
      (congrArg (a.cell k).toOrderHom (a.2.1 k).2).symm.trans ((h k (Fin.last _)).trans (hξ k).2)⟩
  choose s hs hs' using fun k => (a.2.2.1 k).exists_section (hc k) (hI k)
  refine ⟨s, funext hs', funext fun k => IsActiveMap.eq_of_one ⟨?_, ?_⟩ (a.2.1 k)⟩
  · exact (congrArg (s k).toOrderHom (hξ k).1).trans (hs k).1
  · exact (congrArg (s k).toOrderHom (hξ k).2).trans (hs k).2

end InfinityCat
