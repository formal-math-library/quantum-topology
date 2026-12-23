import Canon.AlgebraicGeometry.CharacterVariety.Basic

/-!
# The generators of some consecutive handles

* `Published2.SurfaceWord.handles h`: the generators of the handles `p, …, p + k - 1`.
* `Published2.SurfaceWord.exists_relator_eq`: the surface word contains that of these handles.
-/

open FreeGroup (of map)
open commutatorElement

namespace Published2.SurfaceWord

variable {p k g : ℕ} (h : p + k ≤ g)

/-- The generators of the handles `p, …, p + k - 1` of a surface of genus `g`. -/
def handles : Fin k ⊕ Fin k ↪ Fin g ⊕ Fin g :=
  ((Fin.natAddEmb p).trans (Fin.castLEEmb h)).sumMap ((Fin.natAddEmb p).trans (Fin.castLEEmb h))

@[simp]
theorem handles_inl (i : Fin k) : handles h (.inl i) = .inl ⟨p + i, by omega⟩ :=
  rfl

@[simp]
theorem handles_inr (i : Fin k) : handles h (.inr i) = .inr ⟨p + i, by omega⟩ :=
  rfl

/-- The handles of the whole surface. -/
theorem handles_self : ⇑(handles (Nat.zero_add g).le) = id := by
  funext x
  rcases x with i | i
  · exact congrArg Sum.inl (Fin.ext (Nat.zero_add _))
  · exact congrArg Sum.inr (Fin.ext (Nat.zero_add _))

theorem inl_notMem_range_handles {i : Fin g} (hi : i.1 < p ∨ p + k ≤ i.1) :
    Sum.inl i ∉ Set.range (handles h) := by
  rintro ⟨j | j, hj⟩
  · have : p + j.1 = i.1 := congrArg Fin.val (Sum.inl_injective hj)
    omega
  · exact Sum.inr_ne_inl hj

theorem inr_notMem_range_handles {i : Fin g} (hi : i.1 < p ∨ p + k ≤ i.1) :
    Sum.inr i ∉ Set.range (handles h) := by
  rintro ⟨j | j, hj⟩
  · exact Sum.inl_ne_inr hj
  · have : p + j.1 = i.1 := congrArg Fin.val (Sum.inr_injective hj)
    omega

private theorem map_prod_eq {f : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)}
    (hf : ∀ y ∉ Set.range (handles h), f (of y) = of y) {n : ℕ} (e : Fin n → Fin g)
    (he : ∀ i, (e i).1 < p ∨ p + k ≤ (e i).1) :
    let w := (List.ofFn fun i =>
      ⁅(of (.inl (e i)) : FreeGroup (Fin g ⊕ Fin g)), of (.inr (e i))⁆).prod
    f w = w := by
  intro w
  rw [map_list_prod, List.map_ofFn]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  rw [Function.comp_apply, map_commutatorElement, hf _ (inl_notMem_range_handles h (he i)),
    hf _ (inr_notMem_range_handles h (he i))]

/-- The surface word is the product of the words of the handles before `p`, of the handles
`p, …, p + k - 1`, and of the handles from `p + k` on. -/
theorem exists_relator_eq : ∃ u v : FreeGroup (Fin g ⊕ Fin g),
    SurfaceGroup.relator g = u * map (handles h) (SurfaceGroup.relator k) * v ∧
      ∀ f : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g),
        (∀ y ∉ Set.range (handles h), f (of y) = of y) → f u = u ∧ f v = v := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨_, _, ?_, fun f hf => ⟨map_prod_eq h hf (fun i : Fin p => Fin.castAdd q (Fin.castAdd k i))
    fun i => Or.inl i.2, map_prod_eq h hf (fun i : Fin q => Fin.natAdd (p + k) i)
    fun i => Or.inr (Nat.le_add_right _ _)⟩⟩
  rw [SurfaceGroup.relator, List.ofFn_add, List.prod_append, List.ofFn_add, List.prod_append,
    SurfaceGroup.relator, map_list_prod, List.map_ofFn]
  refine congrArg₂ _ (congrArg₂ _ rfl (congrArg _ (congrArg _ (funext fun i => ?_)))) rfl
  rw [Function.comp_apply, map_commutatorElement, FreeGroup.map.of, FreeGroup.map.of]
  rfl

end Published2.SurfaceWord
