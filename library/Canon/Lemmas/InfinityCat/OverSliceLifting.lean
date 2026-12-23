import Canon.InfinityCat.AltSlice
import Canon.Lemmas.InfinityCat.OverSliceCocone

/-!
# Maps into the fat slice over a diagram

A map `X ⟶ W // t` is the same as a map `(X ⊗ Y) ⊗ Δ[1] ⟶ W` and a map `X ⟶ W` with the
prescribed ends.

* `InfinityCat.altSliceOver.lift`: the map given by such a pair.
* `InfinityCat.altSliceOver.hom_ext`: a map is determined by the pair it gives.
* `InfinityCat.altSliceOver.hom_ext_cocone`: a map to the fat slice over a vertex is determined by
  its cocone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace altSliceOver

variable {Y W X : SSet.{u}} {t : Y ⟶ W}

/-- The map to the fat slice given by a cylinder and a map to the ambient simplicial set. -/
noncomputable def lift (E : (X ⊗ Y) ⊗ Δ[1] ⟶ W) (e : X ⟶ W) (h₀ : ι₀ ≫ E = fst X Y ≫ e)
    (h₁ : ι₁ ≫ E = snd X Y ≫ t) : X ⟶ altSliceOver t where
  app n := ↾fun z ↦ ⟨⟨(((yonedaEquiv (n := n.unop)).symm z) ▷ Y ▷ Δ[1]) ≫ E,
    (yonedaEquiv (n := n.unop)).symm z ≫ e⟩, by
      constructor
      · rw [ι₀_comp_assoc, h₀, whiskerRight_fst_assoc]
      · rw [ι₁_comp_assoc, h₁, whiskerRight_snd_assoc]⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (Prod.ext ?_ ?_)
    · change ((yonedaEquiv (n := m.unop)).symm (X.map φ z) ▷ Y ▷ Δ[1]) ≫ E =
        ((stdSimplex.map φ.unop ▷ Y) ▷ Δ[1]) ≫ ((yonedaEquiv (n := n.unop)).symm z ▷ Y ▷ Δ[1]) ≫ E
      rw [← comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight,
        yonedaEquiv_symm_naturality_left]
      rfl
    · change (yonedaEquiv (n := m.unop)).symm (X.map φ z) ≫ e =
        stdSimplex.map φ.unop ≫ (yonedaEquiv (n := n.unop)).symm z ≫ e
      rw [← Category.assoc, yonedaEquiv_symm_naturality_left]
      rfl

/-- The cylinder of the map given by a pair is the given one. -/
theorem lift_eval (E : (X ⊗ Y) ⊗ Δ[1] ⟶ W) (e : X ⟶ W) (h₀ : ι₀ ≫ E = fst X Y ≫ e)
    (h₁ : ι₁ ≫ E = snd X Y ≫ t) : (lift E e h₀ h₁ ▷ Y ▷ Δ[1]) ≫ eval t = E := by
  ext d ⟨⟨z, y⟩, s⟩
  change E.app d ((((yonedaEquiv (n := d.unop)).symm z).app d
    (stdSimplex.objEquiv.symm (𝟙 d.unop)), y), s) = _
  rw [yonedaEquiv_symm_app_objEquiv_symm]
  exact congrArg (fun w ↦ E.app d ((w, y), s)) (Functor.map_id_apply X _ z)

/-- The projection of the map given by a pair is the given map. -/
theorem lift_forget (E : (X ⊗ Y) ⊗ Δ[1] ⟶ W) (e : X ⟶ W) (h₀ : ι₀ ≫ E = fst X Y ≫ e)
    (h₁ : ι₁ ≫ E = snd X Y ≫ t) : lift E e h₀ h₁ ≫ forget t = e := by
  ext d z
  change yonedaEquiv ((yonedaEquiv (n := d.unop)).symm z ≫ e) = _
  exact congrArg (e.app d) ((yonedaEquiv (n := d.unop)).apply_symm_apply z)

/-- A map to the fat slice is determined by its cylinder and its projection. -/
theorem hom_ext {f g : X ⟶ altSliceOver t}
    (h : (f ▷ Y ▷ Δ[1]) ≫ eval t = (g ▷ Y ▷ Δ[1]) ≫ eval t)
    (h' : f ≫ forget t = g ≫ forget t) : f = g := by
  ext d x
  refine Subtype.ext (Prod.ext ?_ ?_)
  · ext d' ⟨⟨s, y⟩, e⟩
    obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
    have key : ∀ k : X ⟶ altSliceOver t,
        ((k ▷ Y ▷ Δ[1]) ≫ eval t).app d' ((X.map φ.op x, y), e) =
          (k.app d x).1.1.app d' ((stdSimplex.objEquiv.symm φ, y), e) := by
      intro k
      change (k.app d' (X.map φ.op x)).1.1.app d' ((stdSimplex.objEquiv.symm (𝟙 _), y), e) = _
      rw [NatTrans.naturality_apply k]
      exact congrArg (fun s ↦ (k.app d x).1.1.app d' ((s, y), e))
        (congrArg stdSimplex.objEquiv.symm (Category.id_comp φ))
    exact (key f).symm.trans
      ((congrArg (fun φ' ↦ φ'.app d' ((X.map φ.op x, y), e)) h).trans (key g))
  · exact (yonedaEquiv (n := d.unop)).injective
      (congrArg (fun φ : X ⟶ W ↦ φ.app d x) h')

/-- The cylinder of a map to the fat slice over a vertex is given by its cocone. -/
theorem whiskerRight_comp_cocone {K : SSet.{u}} {x : W _⦋0⦌} (f : K ⟶ altSliceOver (yonedaEquiv.symm x)) :
    (fst K Δ[0] ▷ Δ[1]) ≫ (f ▷ Δ[1]) ≫ cocone x = (f ▷ Δ[0] ▷ Δ[1]) ≫ eval _ := by
  unfold cocone
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  congr 2
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A map to the fat slice over a vertex is determined by its cocone. -/
theorem hom_ext_cocone {K : SSet.{u}} {x : W _⦋0⦌} {f g : K ⟶ altSliceOver (yonedaEquiv.symm x)}
    (h : (f ▷ Δ[1]) ≫ cocone x = (g ▷ Δ[1]) ≫ cocone x) : f = g := by
  refine altSliceOver.hom_ext ?_ ?_
  · rw [← whiskerRight_comp_cocone, ← whiskerRight_comp_cocone, h]
  · have h' := congrArg (ι₀ ≫ ·) h
    simp only [ι₀_comp_assoc, ι₀_cocone] at h'
    exact h'

end altSliceOver

end InfinityCat
