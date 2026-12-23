/-
The bar family of a family of sections.
-/
import Canon.InfinityCat.LeftModuleFamily
import Canon.Lemmas.InfinityCat.BarResolution.Wedge
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# The bar family of a family of sections

Let `r : M ⟶ A` be an inner fibration and `ev : N(Δᵒᵖ) ⊗ L ⟶ M` a family of maps, for instance a
family of modules.  If the image in `A` of every inclusion of an interval into a wedge has
coCartesian lifts, the values of the family at the wedges are pushed along them to a family over
`N(Δᵒᵖ) ⊗ (N(Δ₊ᵒᵖ) ⊗ L)` with the same image in `A`, which is `ev` itself at the augmentation.
At a fixed interval and parameter the family extends to all maps that keep the least element, so
there it is a split augmented simplicial object (compare Lurie, *Higher algebra*, Example
4.7.3.5).

## Main definitions and results

* `InfinityCat.BarWedge.IsBarLift r ev l`: the pushing homotopy.
* `InfinityCat.BarWedge.exists_isBarLift`: it exists.
* `InfinityCat.BarWedge.IsBarLift.exists_split`: at a fixed interval it extends.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- The nerve of a faithful functor that is injective on objects is a monomorphism. -/
theorem mono_nerveMap_of_faithful {C D : Type u} [Category.{0} C] [Category.{0} D] (F : C ⥤ D)
    [F.Faithful] (hF : Function.Injective F.obj) : Mono (nerveMap F) := by
  have inj : ∀ d, Function.Injective ((nerveMap F).app d) := fun d σ τ h => by
    have h' : σ ⋙ F = τ ⋙ F := h
    have hobj : ∀ i, σ.obj i = τ.obj i := fun i => hF (Functor.congr_obj h' i)
    refine CategoryTheory.Functor.ext hobj fun i j f => F.map_injective ?_
    rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h' f
  have : ∀ d, Mono ((nerveMap F).app d) := fun d => (mono_iff_injective _).2 (inj d)
  exact NatTrans.mono_of_mono_app _

/-- The inclusion of the augmented simplex category is a monomorphism on nerves. -/
instance AugBotDelta.mono_nerveMap_toBot_op : Mono (nerveMap AugBotDelta.toBot.{u}.op) := by
  refine mono_nerveMap_of_faithful _ fun X Y h => ?_
  exact congrArg op (WideSubcategory.ext (congrArg unop h))

namespace BarWedge

variable (L : SSet.{u})

/-- The indices of a bar family: an interval, an index of the augmented simplicial object and a
parameter. -/
abbrev Shape : SSet.{u} := NDelta.{u} 1 ⊗ (nerve AugBotDelta.{u}ᵒᵖ ⊗ L)

/-- The wedge, on nerves, with the parameter. -/
def shift : Shape L ⟶ NDelta.{u} 1 ⊗ L :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ nervePair _ _ ≫ nerveMap functor)
    (snd _ _ ≫ snd _ _)

/-- The inclusions of intervals into wedges, as a homotopy from the wedge to the interval. -/
def inclusion : Δ[1] ⊗ Shape L ⟶ NDelta.{u} 1 ⊗ L :=
  lift (lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫ nervePair _ _) (fst _ _) ≫
      nerveHomotopy toFst)
    (snd _ _ ≫ snd _ _ ≫ snd _ _)

/-- The augmentation, with an interval and a parameter. -/
def atAugmentation : NDelta.{u} 1 ⊗ L ⟶ Shape L :=
  NDelta.{u} 1 ◁ lift (SSet.const (nerveEquiv.symm (op AugBotDelta.augmentation))) (𝟙 L)

variable {L}

/-- At the start the homotopy is the wedge. -/
theorem ι_inclusion : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Shape L)) ≫ inclusion L =
    shift L := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · ext d ⟨x, y, ℓ⟩
    exact congrArg (fun φ : nerve _ ⟶ nerve _ => φ.app d (x.prod' y))
      (ι₀_nerveHomotopy toFst.{u})
  · rfl

/-- At the end the homotopy forgets the index of the simplicial object. -/
theorem end_inclusion :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Shape L)) ≫ inclusion L =
    NDelta.{u} 1 ◁ snd _ _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · ext d ⟨x, y, ℓ⟩
    exact congrArg (fun φ : nerve _ ⟶ nerve _ => φ.app d (x.prod' y))
      (ι₁_nerveHomotopy toFst.{u})
  · rfl

/-- The functor of an interval with the augmentation, as functors out of `Δᵒᵖ`. -/
abbrev withAugmentation : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ × AugBotDelta.{u}ᵒᵖ :=
  CategoryTheory.Prod.sectL _ (op AugBotDelta.augmentation)

/-- At the augmentation the homotopy is constant. -/
theorem atAugmentation_inclusion : Δ[1] ◁ atAugmentation L ≫ inclusion L = snd _ _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · have h : nerveHomotopy (Functor.whiskerLeft withAugmentation.{u} toFst) = fst _ _ := by
      have key : ∀ {F : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ}
          (β : F ⟶ 𝟭 _) (hF : F = 𝟭 _), β ≍ 𝟙 (𝟭 (DeltaN.{u} 1)ᵒᵖ) →
          nerveHomotopy β = fst _ _ := by
        intro F β hF hβ
        subst hF
        rw [eq_of_heq hβ, nerveHomotopy_id]
        exact Category.comp_id _
      refine key _ sectL_comp_functor ?_
      have hc : ∀ {F : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ} (β : F ⟶ 𝟭 _) (hF : F = 𝟭 _),
          (∀ X, β.app X ≍ 𝟙 X) → β ≍ 𝟙 (𝟭 (DeltaN.{u} 1)ᵒᵖ) := by
        intro F β hF hβ
        subst hF
        exact heq_of_eq (NatTrans.ext (funext fun X => eq_of_heq (hβ X)))
      exact hc _ sectL_comp_functor fun X => heq_of_eq (toFst_app_augmentation X)
    have h' := (whiskerRight_nerveMap_comp_nerveHomotopy withAugmentation.{u} toFst).trans h
    ext d ⟨t, x, ℓ⟩
    exact congrArg (fun φ : NDelta.{u} 1 ⊗ Δ[1] ⟶ NDelta.{u} 1 => φ.app d (x, t)) h'
  · rfl

/-- At the augmentation the wedge is the interval. -/
theorem atAugmentation_shift : atAugmentation L ≫ shift L = 𝟙 _ := by
  rw [← ι_inclusion, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
  refine Eq.trans ?_ ((congrArg
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (NDelta.{u} 1 ⊗ L)) ≫ ·)
    atAugmentation_inclusion).trans (lift_snd _ _))
  rw [lift_whiskerLeft_assoc, Category.id_comp]

variable {A M : SSet.{u}}

/-- A *bar lift* of a family `ev`: a homotopy over the inclusions of intervals into wedges that
starts at the family at the wedges, has coCartesian components and is constant at the
augmentation. -/
structure IsBarLift (r : M ⟶ A) (ev : NDelta.{u} 1 ⊗ L ⟶ M) (l : Δ[1] ⊗ Shape L ⟶ M) : Prop where
  /-- It lies over the inclusions. -/
  comp_map : l ≫ r = inclusion L ≫ ev ≫ r
  /-- It starts at the values at the wedges. -/
  at_zero : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Shape L)) ≫ l = shift L ≫ ev
  /-- It is constant at the augmentation. -/
  at_augmentation : Δ[1] ◁ atAugmentation L ≫ l = snd _ _ ≫ ev
  /-- Its components are coCartesian. -/
  isCoCartesianEdge : ∀ k : (Shape L) _⦋0⦌,
    IsCoCartesianEdge r (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l))

/-- The hypothesis for bar lifts: the images in `A` of the inclusions of intervals into wedges
have coCartesian lifts at the values of the family. -/
def HasBarLifts (r : M ⟶ A) (ev : NDelta.{u} 1 ⊗ L ⟶ M) : Prop :=
  ∀ k : (Shape L) _⦋0⦌, ∃ e : M _⦋1⦌, M.δ 1 e = (shift L ≫ ev).app _ k ∧ IsCoCartesianEdge r e ∧
    r.app _ e = SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ inclusion L ≫ ev ≫ r)

instance mono_atAugmentation : Mono (atAugmentation L) :=
  mono_of_mono_fac (show atAugmentation L ≫ (NDelta.{u} 1 ◁ snd _ L) = 𝟙 _ by
    rw [atAugmentation, ← MonoidalCategory.whiskerLeft_comp, lift_snd,
      MonoidalCategory.whiskerLeft_id])

/-- Bar lifts exist. -/
theorem exists_isBarLift [Quasicategory A] [Quasicategory M] {r : M ⟶ A} [InnerFibration r]
    {ev : NDelta.{u} 1 ⊗ L ⟶ M} (h : HasBarLifts r ev) : ∃ l, IsBarLift r ev l := by
  obtain ⟨l, hlr, hlA, hl₀, hle⟩ := exists_coCartesian_lift_homotopy_of_mono (p := r)
    (atAugmentation L) (shift L ≫ ev) (inclusion L ≫ ev ≫ r) (snd _ _ ≫ ev)
    (by rw [← Category.assoc, ι_inclusion, Category.assoc])
    (by rw [reassoc_of% atAugmentation_inclusion, Category.assoc])
    (by rw [lift_snd_assoc, Category.id_comp, reassoc_of% atAugmentation_shift])
    (fun k => by
      rw [lift_snd_assoc]
      rw [SSet.const_comp]
      exact (congrArg (IsCoCartesianEdge r) (yonedaEquiv_const_one _)).mpr
        (isCoCartesianEdge_σ ‹_› _))
    (fun k _ => h k)
  exact ⟨l, ⟨hlr, hl₀, hlA, hle⟩⟩

/-- The indices over a fixed interval and parameter. -/
def atPoint (x : (DeltaN.{u} 1)ᵒᵖ) (ℓ : L _⦋0⦌) : nerve AugBotDelta.{u}ᵒᵖ ⟶ Shape L :=
  lift (SSet.const (nerveEquiv.symm x)) (lift (𝟙 _) (SSet.const ℓ))

/-- The inclusions of a fixed interval, over all maps that keep the least element. -/
def splitInclusion (x : (DeltaN.{u} 1)ᵒᵖ) (ℓ : L _⦋0⦌) :
    Δ[1] ⊗ nerve BotDelta.{u}ᵒᵖ ⟶ NDelta.{u} 1 ⊗ L :=
  lift (lift (snd _ _) (fst _ _) ≫ nerveHomotopy (atFstTo x)) (SSet.const ℓ)

/-- Restricted to the augmented simplex category these are the inclusions at the point. -/
theorem toBot_splitInclusion (x : (DeltaN.{u} 1)ᵒᵖ) (ℓ : L _⦋0⦌) :
    Δ[1] ◁ nerveMap AugBotDelta.toBot.{u}.op ≫ splitInclusion x ℓ =
      Δ[1] ◁ atPoint x ℓ ≫ inclusion L := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · let J : AugBotDelta.{u}ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ × AugBotDelta.{u}ᵒᵖ :=
    CategoryTheory.Prod.sectR x _
    have hJ : lift (SSet.const (nerveEquiv.symm x)) (𝟙 _) ≫ nervePair _ _ = nerveMap J := by
      ext d σ
      exact Functor.hext (fun _ => rfl) fun i j f => HEq.rfl
    have h : nerveMap AugBotDelta.toBot.{u}.op ▷ Δ[1] ≫ nerveHomotopy (atFstTo x) =
        nerveMap J ▷ Δ[1] ≫ nerveHomotopy toFst := by
      rw [whiskerRight_nerveMap_comp_nerveHomotopy, whiskerRight_nerveMap_comp_nerveHomotopy]
      rfl
    rw [← hJ] at h
    ext d ⟨t, σ⟩
    exact congrArg (fun φ : nerve AugBotDelta.{u}ᵒᵖ ⊗ Δ[1] ⟶ NDelta.{u} 1 => φ.app d (σ, t)) h
  · rw [splitInclusion, inclusion, Category.assoc, Category.assoc, lift_snd, lift_snd,
      SSet.comp_const, whiskerLeft_snd_assoc, atPoint, lift_snd_assoc, lift_snd, SSet.comp_const]

/-- At a fixed interval and parameter a bar lift extends to all maps that keep the least element:
its end is a split augmented simplicial object in one fibre. -/
theorem IsBarLift.exists_split [Quasicategory A] [Quasicategory M] {r : M ⟶ A} [InnerFibration r]
    {ev : NDelta.{u} 1 ⊗ L ⟶ M} {l : Δ[1] ⊗ Shape L ⟶ M} (hl : IsBarLift r ev l)
    (x : (DeltaN.{u} 1)ᵒᵖ) (ℓ : L _⦋0⦌) :
    ∃ D : nerve BotDelta.{u}ᵒᵖ ⟶ M,
      D ≫ r = SSet.const ((ev ≫ r).app _ (nerveEquiv.symm x, ℓ)) ∧
      nerveMap AugBotDelta.toBot.{u}.op ≫ D =
        atPoint x ℓ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l := by
  obtain ⟨l', hl'r, hl'A, -, -⟩ := exists_coCartesian_lift_homotopy_of_mono (p := r)
    (nerveMap AugBotDelta.toBot.{u}.op)
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ splitInclusion x ℓ ≫ ev)
    (splitInclusion x ℓ ≫ ev ≫ r) (Δ[1] ◁ atPoint x ℓ ≫ l)
    (by simp only [Category.assoc])
    (by rw [Category.assoc, hl.comp_map, reassoc_of% toBot_splitInclusion])
    (by
      have h := reassoc_of% toBot_splitInclusion x ℓ
      rw [lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc (nerveMap _), comp_lift,
        comp_const, Category.comp_id, ← Category.id_comp (nerveMap AugBotDelta.toBot.{u}.op),
        ← lift_whiskerLeft_assoc, h, lift_whiskerLeft_assoc, Category.id_comp,
        ← Category.comp_id (atPoint x ℓ), ← SSet.comp_const (atPoint x ℓ)
          (stdSimplex.obj₀Equiv.symm (0 : Fin 2)), ← comp_lift_assoc, hl.at_zero, ← ι_inclusion]
      simp only [Category.assoc]
      rw [comp_lift_assoc])
    (fun k => by
      rw [lift_whiskerLeft_assoc, SSet.const_comp]
      exact hl.isCoCartesianEdge _)
    (fun k hk => absurd ⟨nerveEquiv.symm (op ⟨(nerveEquiv k).unop⟩),
      (nerveEquiv (C := BotDelta.{u}ᵒᵖ)).injective rfl⟩ hk)
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l', ?_, ?_⟩
  · rw [Category.assoc, hl'r, ← Category.assoc]
    refine Eq.trans ?_ (SSet.const_comp
      ((nerveEquiv.symm x, ℓ) : (NDelta.{u} 1 ⊗ L) _⦋0⦌) (ev ≫ r))
    refine congrArg (· ≫ ev ≫ r) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · have h := ι₁_nerveHomotopy (atFstTo x)
      rw [nerveMap_const] at h
      ext d σ
      exact congrArg (fun φ : nerve BotDelta.{u}ᵒᵖ ⟶ NDelta.{u} 1 => φ.app d σ) h
    · ext d σ
      rfl
  · rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, ← Category.assoc (atPoint x ℓ),
      comp_lift, comp_const, Category.comp_id,
      ← Category.id_comp (nerveMap AugBotDelta.toBot.{u}.op), ← lift_whiskerLeft_assoc, hl'A,
      lift_whiskerLeft_assoc, Category.id_comp]

end BarWedge

end InfinityCat
