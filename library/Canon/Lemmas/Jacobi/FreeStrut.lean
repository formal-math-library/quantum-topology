import Canon.Lemmas.Jacobi.SmallDiagrams

/-!
# Struts with free legs beside a skeleton

The strut with both legs free and the strut with one leg on a component of a skeleton, as
diagrams on the sites `X ⊕ Unit`: the sites of `X` are the components of the skeleton, and the
free legs stand at the last site. They serve as test objects for operations on the free legs.
-/

namespace Jacobi

namespace SmallDiagram

/-- The strut with both legs free: no leg on the skeleton `X`, the two legs at the last site. -/
def freeStrut (X : Type) : TangleDiagram (X ⊕ Unit) where
  V := Empty
  L := Fin 2
  graph := strut.graph
  legs := Sum.elim (fun _ => []) fun _ => [0, 1]
  legs_nodup := by
    rintro (x | u)
    · exact List.nodup_nil
    · exact (by decide : ([0, 1] : List (Fin 2)).Nodup)
  legs_disjoint := by
    rintro (x | u) (x' | u') h a ha ha'
    · exact List.not_mem_nil ha
    · exact List.not_mem_nil ha
    · exact List.not_mem_nil ha'
    · exact h rfl
  legs_cover := fun l => ⟨Sum.inr (), by fin_cases l <;> simp⟩
  linked_leg := fun v => v.elim

/-- The strut with its leg `0` on the one component of a skeleton and its leg `1` free. -/
def hookStrut : TangleDiagram (Unit ⊕ Unit) where
  V := Empty
  L := Fin 2
  graph := strut.graph
  legs := Sum.elim (fun _ => [0]) fun _ => [1]
  legs_nodup := by
    rintro (x | u) <;> exact List.nodup_singleton _
  legs_disjoint := by
    rintro (x | u) (x' | u') h a ha ha'
    · exact h rfl
    · rw [Sum.elim_inl, List.mem_singleton] at ha
      rw [Sum.elim_inr, List.mem_singleton] at ha'
      exact absurd (ha.symm.trans ha') (by decide)
    · rw [Sum.elim_inr, List.mem_singleton] at ha
      rw [Sum.elim_inl, List.mem_singleton] at ha'
      exact absurd (ha.symm.trans ha') (by decide)
    · exact h rfl
  legs_cover := fun l => by
    fin_cases l
    · exact ⟨Sum.inl (), by simp⟩
    · exact ⟨Sum.inr (), by simp⟩
  linked_leg := fun v => v.elim

/-- The two free legs of the free strut, numbered. -/
def freeStrutLegEquiv (X : Type) :
    {ℓ : (freeStrut X).L // ℓ ∈ (freeStrut X).legs (Sum.inr ())} ≃ Fin 2 :=
  Equiv.subtypeUnivEquiv (by decide : ∀ m : Fin 2, m ∈ ([0, 1] : List (Fin 2)))

/-- The one free leg of the strut with a leg on the skeleton. -/
def hookStrutLegEquiv : {ℓ : hookStrut.L // ℓ ∈ hookStrut.legs (Sum.inr ())} ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => ⟨(1 : Fin 2), List.mem_singleton.mpr rfl⟩
  left_inv := fun ℓ => Subtype.ext (List.mem_singleton.mp ℓ.2).symm
  right_inv := fun _ => rfl

end SmallDiagram

end Jacobi
