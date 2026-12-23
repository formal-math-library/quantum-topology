import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.DeformationAnodyne

/-!
# Coreflective subcategories and left anodyne maps

If `T : I ⥤ E` has a retraction `R` with a transformation `ε : R ⋙ T ⟶ 𝟭 E` that is the identity
on the image of `T`, the nerve of `T` is left anodyne: restriction along it identifies the
sections of left fibrations, so `T` is initial in the homotopical sense.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {I E : Type u} [SmallCategory I] [SmallCategory E] {T : I ⥤ E} {R : E ⥤ I}

/-- The homotopy of an equality of functors is stationary. -/
theorem nerveHomotopy_eqToHom {J D : Type u} [Category.{v} J] [Category.{v} D] {F G : J ⥤ D}
    (h : F = G) : nerveHomotopy (eqToHom h) = fst (nerve J) Δ[1] ≫ nerveMap F := by
  subst h
  ext d ⟨x, t⟩
  refine CategoryTheory.Functor.hext (fun l => ?_) fun l l' φ => ?_
  · change ((ComposableArrows.mk₁ (𝟙 F)).obj ((stdSimplex.objEquiv t).toOrderHom l)).obj (x.obj l) =
      F.obj (x.obj l)
    generalize (stdSimplex.objEquiv t).toOrderHom l = b
    fin_cases b <;> rfl
  · have key : ∀ (b b' : Fin 2) (g : b ⟶ b') (i i' : J) (f : i ⟶ i'),
        HEq (((ComposableArrows.mk₁ (𝟙 F)).map g).app i ≫
          ((ComposableArrows.mk₁ (𝟙 F)).obj b').map f) (F.map f) := by
      intro b b' g i i' f
      have hle := leOfHom g
      obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
      fin_cases b <;> fin_cases b'
      · exact heq_of_eq (Category.id_comp _)
      · exact heq_of_eq (Category.id_comp _)
      · exact absurd hle (by decide)
      · exact heq_of_eq (Category.id_comp _)
    exact key _ _ _ _ _ _

/-- The homotopy of a whiskered transformation is the restricted homotopy. -/
theorem nerveHomotopy_whiskerLeft {J J' D : Type u} [SmallCategory J] [SmallCategory J']
    [SmallCategory D] (S : J' ⥤ J) {F G : J ⥤ D} (α : F ⟶ G) :
    (nerveMap S ▷ Δ[1]) ≫ nerveHomotopy α = nerveHomotopy (Functor.whiskerLeft S α) := by
  ext d ⟨x, t⟩
  refine CategoryTheory.Functor.hext (fun l => ?_) fun l l' φ => ?_
  · change ((ComposableArrows.mk₁ α).obj ((stdSimplex.objEquiv t).toOrderHom l)).obj
      (S.obj (x.obj l)) = ((ComposableArrows.mk₁ (Functor.whiskerLeft S α)).obj
        ((stdSimplex.objEquiv t).toOrderHom l)).obj (x.obj l)
    generalize (stdSimplex.objEquiv t).toOrderHom l = b
    fin_cases b <;> rfl
  · have key : ∀ (b b' : Fin 2) (g : b ⟶ b') (i i' : J') (f : i ⟶ i'),
        HEq (((ComposableArrows.mk₁ α).map g).app (S.obj i) ≫
          ((ComposableArrows.mk₁ α).obj b').map (S.map f))
          (((ComposableArrows.mk₁ (Functor.whiskerLeft S α)).map g).app i ≫
          ((ComposableArrows.mk₁ (Functor.whiskerLeft S α)).obj b').map f) := by
      intro b b' g i i' f
      have hle := leOfHom g
      obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
      fin_cases b <;> fin_cases b'
      · exact HEq.rfl
      · exact HEq.rfl
      · exact absurd hle (by decide)
      · exact HEq.rfl
    exact key _ _ _ _ _ _

/-- A functor with a retraction is injective on simplices of nerves. -/
theorem mono_nerveMap_of_retraction (h : T ⋙ R = 𝟭 I) : Mono (nerveMap T) := by
  have : nerveMap T ≫ nerveMap R = 𝟙 (nerve I) := by
    change nerveMap (T ⋙ R) = _
    rw [h]
    rfl
  exact mono_of_mono_fac this

/-- A coreflective inclusion is left anodyne on nerves. -/
theorem leftAnodyne_nerveMap_of_coreflection (h : T ⋙ R = 𝟭 I) (ε : R ⋙ T ⟶ 𝟭 E)
    (hε : ∀ i, ε.app (T.obj i) = eqToHom (congrArg T.obj (CategoryTheory.Functor.congr_obj h i))) :
    SSet.leftAnodyne (nerveMap T) := by
  have := mono_nerveMap_of_retraction h
  refine SSet.leftAnodyne_of_deformation (nerveMap T) (nerveMap R) (nerveHomotopy ε)
    (fst _ _) (ι₀_nerveHomotopy ε) ((ι₁_nerveHomotopy ε).trans rfl) ?_
  have hFG : T ⋙ R ⋙ T = T := (congrArg (· ⋙ T) h).trans (Functor.id_comp T)
  have hwh : Functor.whiskerLeft T ε = eqToHom hFG ≫ eqToHom (Functor.comp_id T).symm := by
    ext i
    simp [hε]
  rw [nerveHomotopy_whiskerLeft, hwh, eqToHom_trans, nerveHomotopy_eqToHom]
  change fst _ _ ≫ nerveMap T = fst _ _ ≫ nerveMap (T ⋙ R ⋙ T)
  rw [hFG]

end InfinityCat
