import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.ElementsPullback
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# The fibres of a map to a product over one of the factors

For a map `q : X ⟶ S ⊗ T` and a vertex `s` of `S`, the fibre of `q ≫ fst` over `s` is the
pullback of `q` along the slice `T ⟶ S ⊗ T` at `s`.

## Main results

* `InfinityCat.isPullback_fibre_slice`: this pullback square.
* `InfinityCat.isSymmetricMonoidal_of_isPullback_iff`: two pullbacks of one cospan over
  `N(Fin_*)` are symmetric monoidal infinity-categories at the same time.
* `InfinityCat.isPullback_snd_whiskerLeft`: the product of a map with an identity is a base
  change of it.
* `InfinityCat.nerveMap_pairing`: the nerve of the slice of a product of categories is a slice.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

/-- The fibre over `s` of `q` followed by the first projection is the pullback of `q` along the
slice at `s`. -/
theorem isPullback_fibre_slice {X S T : SSet.{u}} (q : X ⟶ S ⊗ T) (s : S _⦋0⦌) :
    IsPullback (fibre (q ≫ fst S T) s).ι ((fibre (q ≫ fst S T) s).ι ≫ q ≫ snd S T) q
      (lift (const s) (𝟙 T)) := by
  have w : (fibre (q ≫ fst S T) s).ι ≫ q =
      ((fibre (q ≫ fst S T) s).ι ≫ q ≫ snd S T) ≫ lift (const s) (𝟙 T) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, fibre_ι_comp, Category.assoc, lift_fst, comp_const]
    · simp
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun c => Subcomplex.lift c.fst (range_le_fibre (q ≫ fst S T) s _ ?_)) ?_ ?_ ?_)
  · rw [← Category.assoc, c.condition, Category.assoc, lift_fst, comp_const]
  · intro c
    exact Subcomplex.lift_ι _ _
  · intro c
    rw [← Category.assoc, Subcomplex.lift_ι, ← Category.assoc, c.condition, Category.assoc,
      lift_snd, Category.comp_id]
  · intro c m h _
    rw [← cancel_mono (fibre (q ≫ fst S T) s).ι, Subcomplex.lift_ι]
    exact h

/-- A pullback of a symmetric monoidal infinity-category along the identity of `N(Fin_*)` is
one. -/
theorem IsSymmetricMonoidal.of_isPullback {C C' : SSet.{u}} {t : C' ⟶ C} {p : C ⟶ NFin.{u}}
    {p' : C' ⟶ NFin.{u}} (sq : IsPullback t p' p (𝟙 NFin.{u})) (h : IsSymmetricMonoidal p) :
    IsSymmetricMonoidal p' where
  isCoCartesianFibration := IsCoCartesianFibration.of_isPullback sq h.isCoCartesianFibration
  segal n := by
    obtain ⟨F, hF, hE⟩ := h.segal n
    exact exists_isAssociatedFunctor_of_isPullback_of_eq sq (fun i => NFin.rho n i)
      (fun i => NFin.rho n i) (fun _ => rfl) rfl (fun _ => rfl) F hF hE

/-- Two pullbacks of one cospan over `N(Fin_*)` are symmetric monoidal infinity-categories at
the same time. -/
theorem isSymmetricMonoidal_of_isPullback_iff {X Z C C' : SSet.{u}} {q : X ⟶ Z}
    {g : NFin.{u} ⟶ Z} {t : C ⟶ X} {t' : C' ⟶ X} {p : C ⟶ NFin.{u}} {p' : C' ⟶ NFin.{u}}
    (sq : IsPullback t p q g) (sq' : IsPullback t' p' q g) :
    IsSymmetricMonoidal p ↔ IsSymmetricMonoidal p' :=
  ⟨fun h => h.of_isPullback (t := (sq'.isoIsPullback _ _ sq).hom)
      (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, IsPullback.isoIsPullback_hom_snd]⟩),
    fun h => h.of_isPullback (t := (sq.isoIsPullback _ _ sq').hom)
      (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, IsPullback.isoIsPullback_hom_snd]⟩)⟩

/-- The product of a map with the identity of another simplicial set is a base change of it
along the projection. -/
theorem isPullback_snd_whiskerLeft (S : SSet.{u}) {C T : SSet.{u}} (p : C ⟶ T) :
    IsPullback (snd S C) (S ◁ p) p (snd S T) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp)
    (fun c => lift (c.snd ≫ fst S T) c.fst) ?_ ?_ ?_)
  · intro c
    simp
  · intro c
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    simpa using c.condition
  · intro c m h₁ h₂
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simpa using h₁)
    simpa using congrArg (· ≫ fst S T) h₂

/-- The product of a map with the identity of another simplicial set, on the other side, is a
base change of it along the projection. -/
theorem isPullback_fst_whiskerRight {C T : SSet.{u}} (f : C ⟶ T) (S : SSet.{u}) :
    IsPullback (fst C S) (f ▷ S) f (fst T S) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp)
    (fun c => lift c.fst (c.snd ≫ snd T S)) ?_ ?_ ?_)
  · intro c
    simp
  · intro c
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    simpa using c.condition
  · intro c m h₁ h₂
    refine CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁) ?_
    simpa using congrArg (· ≫ snd T S) h₂

/-- The slice of the product of a monomorphism with an identity at a vertex in the image is the
whole other factor. -/
theorem isPullback_slice_whiskerRight {C T : SSet.{u}} (f : C ⟶ T) [Mono f] (S : SSet.{u})
    (d : C _⦋0⦌) :
    IsPullback (lift (const d) (𝟙 S)) (𝟙 S) (f ▷ S) (lift (const (f.app _ d)) (𝟙 S)) := by
  have hm : Mono (f ▷ S) := (isPullback_fst_whiskerRight f S).mono_snd_of_mono
  have w : lift (const d) (𝟙 S) ≫ (f ▷ S) = 𝟙 S ≫ lift (const (f.app _ d)) (𝟙 S) := by
    rw [lift_whiskerRight, const_comp, Category.id_comp]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w (fun c => c.snd) ?_ ?_ ?_)
  · intro c
    rw [← cancel_mono (f ▷ S), Category.assoc, w, Category.id_comp, ← c.condition]
  · intro c
    exact Category.comp_id _
  · intro c m _ h
    exact (Category.comp_id m).symm.trans h

/-- The nerve of a functor to a product of categories, read in the product of the nerves, is
the pair of the nerves of its components. -/
theorem nerveMap_pairing {B J K : Type u} [Category.{v} B] [Category.{v} J] [Category.{v} K]
    (Φ : B ⥤ J × K) :
    nerveMap Φ ≫ lift (nerveMap (CategoryTheory.Prod.fst J K))
        (nerveMap (CategoryTheory.Prod.snd J K)) =
      lift (nerveMap (Φ ⋙ CategoryTheory.Prod.fst J K))
        (nerveMap (Φ ⋙ CategoryTheory.Prod.snd J K)) := by
  rw [comp_lift]
  rfl

/-- The nerve of a product of two categories maps isomorphically to the product of their
nerves. -/
theorem isIso_nerveMap_pairing (J K : Type u) [Category.{v} J] [Category.{v} K] :
    IsIso (lift (nerveMap (CategoryTheory.Prod.fst J K))
      (nerveMap (CategoryTheory.Prod.snd J K))) :=
  ⟨⟨{ app := fun _ => ↾fun xy => Functor.prod' xy.1 xy.2
      naturality := fun _ _ _ => rfl }, rfl, rfl⟩⟩

/-- For a functor `F` on a product `J × FinPtd` of categories, the nerve of its category of
elements over the product of the nerves has as pullback along the slice at an object `j` the
nerve of the category of elements of the restriction of `F` to `{j} × FinPtd`. -/
theorem isPullback_elements_slice {J : Type u} [Category.{0} J] (F : J × FinPtd.{u} ⥤ Type u)
    (j : J) :
    IsPullback (nerveMap (Functor.Elements.precomp (Functor.prod' ((Functor.const _).obj j) (𝟭 _)) F))
      (nerveMap (CategoryOfElements.π (Functor.prod' ((Functor.const _).obj j) (𝟭 _) ⋙ F)))
      (nerveMap (CategoryOfElements.π F) ≫ lift (nerveMap (CategoryTheory.Prod.fst J FinPtd.{u}))
        (nerveMap (CategoryTheory.Prod.snd J FinPtd.{u})))
      (lift (const (nerveEquiv.symm j)) (𝟙 (nerve FinPtd.{u}))) := by
  have := isIso_nerveMap_pairing J FinPtd.{u}
  have h : nerveMap (Functor.prod' ((Functor.const FinPtd.{u}).obj j) (𝟭 _)) ≫
      lift (nerveMap (CategoryTheory.Prod.fst J FinPtd.{u}))
        (nerveMap (CategoryTheory.Prod.snd J FinPtd.{u})) =
      lift (const (nerveEquiv.symm j)) (𝟙 (nerve FinPtd.{u})) := by
    rw [nerveMap_pairing]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by rw [lift_snd, lift_snd]; rfl)
    rw [lift_fst, lift_fst]
    ext n x
    rfl
  rw [← h]
  have sq := (isPullback_nerveMap_elements_precomp
    (Functor.prod' ((Functor.const FinPtd.{u}).obj j) (𝟭 _)) F).paste_vert
    (h₃₁ := nerveMap (Functor.prod' ((Functor.const FinPtd.{u}).obj j) (𝟭 _)) ≫
      lift (nerveMap (CategoryTheory.Prod.fst J FinPtd.{u}))
        (nerveMap (CategoryTheory.Prod.snd J FinPtd.{u})))
    (v₂₁ := 𝟙 (nerve FinPtd.{u}))
    (v₂₂ := lift (nerveMap (CategoryTheory.Prod.fst J FinPtd.{u}))
      (nerveMap (CategoryTheory.Prod.snd J FinPtd.{u})))
    (IsPullback.of_vert_isIso ⟨by rw [Category.id_comp]⟩)
  rwa [Category.comp_id] at sq

end InfinityCat
