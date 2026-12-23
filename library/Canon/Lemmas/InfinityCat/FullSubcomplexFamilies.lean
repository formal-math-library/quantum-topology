import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Families of arrows in a full simplicial subset

Families of arrows in a quasicategory between objects of a full simplicial subset lie in it, and
so do the homotopies and composites of such families.

See more: Lurie, *Higher topos theory*, Remark 1.2.2.5.

## Main results

* `InfinityCat.exists_family_comp_ι`
* `InfinityCat.MapEdge.cls_comp_cls_of_comp_ι`, `InfinityCat.MapEdge.cls_eq_of_comp_ι`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite

namespace InfinityCat

variable {X M : SSet.{u}} {P : Set (X _⦋0⦌)}

/-- The vertices of an interval product with `M` are at one of its ends. -/
theorem eq_ι₀_app_or_eq_ι₁_app {S : SSet.{u}} (v : (S ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    v = ι₀.app _ v.1 ∨ v = ι₁.app _ v.1 := by
  obtain ⟨m, t⟩ := v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- An ambient family of arrows between objects of a full simplicial subset comes from one in
it. -/
theorem exists_family_comp_ι {a b : (fullSubcomplex X P : SSet.{u}) _⦋0⦌}
    (φ : M ⟶ SSet.mapSpace X a.1 b.1) :
    ∃ ψ : M ⟶ SSet.mapSpace (fullSubcomplex X P : SSet.{u}) a b,
      MapSpace.family ψ ≫ (fullSubcomplex X P).ι = MapSpace.family φ := by
  have hP : ∀ v, (MapSpace.family φ).app _ v ∈ P := fun v => by
    rcases eq_ι₀_app_or_eq_ι₁_app v with h | h <;> rw [h]
    · have e : (ι₀ ≫ MapSpace.family φ).app _ v.1 = a.1 := by
        rw [MapSpace.ι₀_family, InfinityCat.const_app_vertex]
      exact Eq.mpr (congrArg (· ∈ P) e) ((vertex_mem_fullSubcomplex_iff a.1).1 a.2)
    · have e : (ι₁ ≫ MapSpace.family φ).app _ v.1 = b.1 := by
        rw [MapSpace.ι₁_family, InfinityCat.const_app_vertex]
      exact Eq.mpr (congrArg (· ∈ P) e) ((vertex_mem_fullSubcomplex_iff b.1).1 b.2)
  obtain ⟨ψ, hψ⟩ := MapSpace.exists_family_eq (a := a) (b := b)
    (Subcomplex.lift (MapSpace.family φ) (range_le_fullSubcomplex _ hP))
    (by
      rw [← cancel_mono (fullSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι,
        MapSpace.ι₀_family, const_comp]
      rfl)
    (by
      rw [← cancel_mono (fullSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι,
        MapSpace.ι₁_family, const_comp]
      rfl)
  exact ⟨ψ, by rw [hψ, Subcomplex.lift_ι]⟩

namespace MapEdge

variable [Quasicategory X] [Quasicategory (fullSubcomplex X P : SSet.{u})]

/-- Composites of classes may be formed in the whole quasicategory. -/
theorem cls_comp_cls_of_comp_ι {f g k : M ⟶ (fullSubcomplex X P : SSet.{u})}
    {a b c : M ⊗ Δ[1] ⟶ (fullSubcomplex X P : SSet.{u})}
    (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = k)
    (c₀ : ι₀ ≫ c = f) (c₁ : ι₁ ≫ c = k) {f' g' k' : M ⟶ X} {a' b' c' : M ⊗ Δ[1] ⟶ X}
    (ha : a ≫ (fullSubcomplex X P).ι = a') (hb : b ≫ (fullSubcomplex X P).ι = b')
    (hc : c ≫ (fullSubcomplex X P).ι = c')
    (a₀' : ι₀ ≫ a' = f') (a₁' : ι₁ ≫ a' = g') (b₀' : ι₀ ≫ b' = g') (b₁' : ι₁ ≫ b' = k')
    (c₀' : ι₀ ≫ c' = f') (c₁' : ι₁ ≫ c' = k')
    (h : cls a' a₀' a₁' ≫ cls b' b₀' b₁' = cls c' c₀' c₁') :
    cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁ := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h
  have hP : ∀ v, σ.app _ v ∈ P := by
    rintro ⟨m, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have key : ∀ (j : Fin 3) (l : Fin 2) (e : M ⊗ Δ[1] ⟶ (fullSubcomplex X P : SSet.{u})),
        (M ◁ stdSimplex.δ j) ≫ σ = e ≫ (fullSubcomplex X P).ι →
          σ.app _ (m, stdSimplex.obj₀Equiv.symm (j.succAbove l)) ∈ P := fun j l e he => by
      have := congrArg (fun φ : M ⊗ Δ[1] ⟶ X =>
        φ.app _ (m, stdSimplex.obj₀Equiv.symm l)) he
      have hpt : (M ◁ stdSimplex.δ (n := 1) j).app _ (m, stdSimplex.obj₀Equiv.symm l) =
          (m, stdSimplex.obj₀Equiv.symm (j.succAbove l)) :=
        Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl)
      rw [← hpt]
      exact Eq.mpr (congrArg (· ∈ P) this) ((vertex_mem_fullSubcomplex_iff _).1 (e.app _ _).2)
    fin_cases i
    · exact key 2 0 a (h₂.trans ha.symm)
    · exact key 2 1 a (h₂.trans ha.symm)
    · exact key 0 1 b (h₀.trans hb.symm)
  refine (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
    ⟨Subcomplex.lift σ (range_le_fullSubcomplex σ hP), ?_, ?_, ?_⟩
  all_goals rw [← cancel_mono (fullSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι]
  · rw [h₂, ha]
  · rw [h₀, hb]
  · rw [h₁, hc]

/-- Classes may be compared in the whole quasicategory. -/
theorem cls_eq_of_comp_ι {f g : M ⟶ (fullSubcomplex X P : SSet.{u})}
    {a c : M ⊗ Δ[1] ⟶ (fullSubcomplex X P : SSet.{u})}
    (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (c₀ : ι₀ ≫ c = f) (c₁ : ι₁ ≫ c = g)
    {f' g' : M ⟶ X} {a' c' : M ⊗ Δ[1] ⟶ X}
    (ha : a ≫ (fullSubcomplex X P).ι = a') (hc : c ≫ (fullSubcomplex X P).ι = c')
    (a₀' : ι₀ ≫ a' = f') (a₁' : ι₁ ≫ a' = g') (c₀' : ι₀ ≫ c' = f') (c₁' : ι₁ ≫ c' = g')
    (h : cls a' a₀' a₁' = cls c' c₀' c₁') : cls a a₀ a₁ = cls c c₀ c₁ := by
  have hid : (fst M Δ[1] ≫ g) ≫ (fullSubcomplex X P).ι = fst M Δ[1] ≫ g' := by
    rw [← a₁, ← a₁', ← ha]
    simp only [Category.assoc]
  have := cls_comp_cls_of_comp_ι a₀ a₁ (ι₀_fst_assoc (X := M) g) (ι₁_fst_assoc (X := M) g) c₀ c₁
    ha hid hc
    a₀' a₁' (ι₀_fst_assoc (X := M) g') (ι₁_fst_assoc (X := M) g') c₀' c₁'
    (by rw [cls_fst g' (ι₀_fst_assoc (X := M) g') (ι₁_fst_assoc (X := M) g'),
      Category.comp_id]; exact h)
  rwa [cls_fst g (ι₀_fst_assoc (X := M) g) (ι₁_fst_assoc (X := M) g), Category.comp_id] at this

end MapEdge

end InfinityCat
