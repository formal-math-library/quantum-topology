import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.InfinityCat.CoCartesianDescent
import Canon.Lemmas.InfinityCat.CoCartesianMarkedFibrewise
import Canon.Lemmas.InfinityCat.Operators.Pointwise
import Canon.Lemmas.InfinityCat.Segal.PointsLift
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.InfinityCat.Segal.SectionsExtendable
import Canon.Lemmas.InfinityCat.Thickening

/-!
# CoCartesian sections of a family of symmetric monoidal infinity-categories

For a coCartesian family `q : X ⟶ S × N(Fin_*)` of symmetric monoidal infinity-categories and a
map `f : P ⟶ S`, the coCartesian sections along `P` form a symmetric monoidal infinity-category:
the pointwise tensor product.  Restriction along a map into `P` is a symmetric monoidal functor.

## Main results

* `InfinityCat.IsCoCartesianFamily.isSymmetricMonoidal_sections`
* `InfinityCat.IsCoCartesianFamily.isSymMonFunctor_restrict`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S P P' : SSet.{u}} [Quasicategory S] {q : X ⟶ S ⊗ NFin.{u}}

/-- The product of a quasicategory with pointed finite sets is a quasicategory. -/
theorem quasicategory_tensor_NFin (S : SSet.{u}) [Quasicategory S] :
    Quasicategory (S ⊗ NFin.{u}) :=
  have := innerFibration_fst S NFin.{u}
  quasicategory_of_innerFibration (fst S NFin.{u})

/-- The map of the star to pointed finite sets given by the maps `ρ^i`. -/
noncomputable def Star.rhoMap (n : ℕ) : Star.{u} n ⟶ NFin.{u} where
  app _ := ↾fun x => (x : ComposableArrows _ _) ⋙
    WidePushoutShape.wideSpan (FinPtd.of.{u} n) (fun _ => FinPtd.of 1)
      fun i : ULift.{u} (Fin n) => FinPtd.rho.{u} n i.down

/-- The centre goes to `{*, 1, …, n}`. -/
theorem Star.rhoMap_centre (n : ℕ) : (Star.rhoMap n).app _ (Star.centre n) = NFin.pt n :=
  ComposableArrows.ext₀ rfl

/-- A leaf goes to `{*, 1}`. -/
theorem Star.rhoMap_leaf {n : ℕ} (i : Fin n) : (Star.rhoMap n).app _ (Star.leaf i) = NFin.pt 1 :=
  ComposableArrows.ext₀ rfl

/-- A ray goes to the edge `ρ^i`. -/
theorem Star.rhoMap_rayEdge {n : ℕ} (i : Fin n) :
    ((Star.rayEdge i).map (Star.rhoMap n)).edge = (NFin.rho.{u} n i).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (WidePushoutShape.wideSpan (FinPtd.of.{u} n) (fun _ => FinPtd.of 1)
    fun j : ULift.{u} (Fin n) => FinPtd.rho.{u} n j.down).map
      ((Star.rayEdge i).edge : ComposableArrows _ 1).hom = _
  rw [Subsingleton.elim ((Star.rayEdge i).edge : ComposableArrows _ 1).hom
    (WidePushoutShape.Hom.init (⟨i⟩ : ULift.{u} (Fin n)))]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The Segal equivalence, between named vertices. -/
theorem IsSymmetricMonoidal.exists_segal {C : SSet.{u}} {p : C ⟶ NFin.{u}}
    (h : IsSymmetricMonoidal p) {n : ℕ} {v : NFin.{u} _⦋0⦌} {c : Fin n → NFin.{u} _⦋0⦌}
    (e : ∀ i, Edge v (c i)) (hv : v = NFin.pt n) (hc : ∀ i, c i = NFin.pt 1)
    (he : ∀ i, (e i).edge = (NFin.rho n i).edge) :
    ∃ F : ∀ i, (fibre p v : SSet.{u}) ⟶ fibre p (c i),
      (∀ i, IsAssociatedFunctor p (e i) (F i)) ∧ IsEquivalence (Pi.lift F) := by
  subst hv
  obtain rfl : c = fun _ => NFin.pt 1 := funext hc
  obtain rfl : e = NFin.rho n := funext fun i => Edge.ext (he i)
  exact h.segal n

/-- A product of maps conjugated by isomorphisms is an equivalence if the product of the maps
is one. -/
theorem IsEquivalence.piLift_conj {I : Type} {A A' : SSet.{u}} {B B' : I → SSet.{u}}
    {F : ∀ i, A ⟶ B i} (h : IsEquivalence (Pi.lift F)) (a : A' ≅ A) (b : ∀ i, B i ≅ B' i) :
    IsEquivalence (Pi.lift fun i => a.hom ≫ F i ≫ (b i).hom) := by
  have key : (Pi.lift fun i => a.hom ≫ F i ≫ (b i).hom) =
      a.hom ≫ Pi.lift F ≫ (Pi.mapIso b).hom :=
    Pi.hom_ext _ _ fun i => by simp
  exact key ▸ h.iso_comp_iso _ _

omit [Quasicategory S] in
/-- The fibre of a family over a vertex of the parameters is a base change. -/
theorem isPullback_familyFibre (q : X ⟶ S ⊗ NFin.{u}) (s : S _⦋0⦌) :
    IsPullback (fibre (q ≫ fst S NFin.{u}) s).ι (familyFibreProj q s) q
      (lift (SSet.const s) (𝟙 NFin.{u})) := by
  have hw : (fibre (q ≫ fst S NFin.{u}) s).ι ≫ q =
      familyFibreProj q s ≫ lift (SSet.const s) (𝟙 NFin.{u}) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, comp_const]
      exact fibre_ι_comp _ s
    · rw [Category.assoc, Category.assoc, lift_snd, Category.comp_id]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw) (PullbackCone.IsLimit.mk _
    (fun c => Subcomplex.lift c.fst (range_le_fibre _ _ _ (by
      rw [← Category.assoc, c.condition, Category.assoc, lift_fst, comp_const])))
    (fun c => Subcomplex.lift_ι _ _) (fun c => ?_) fun c m h₁ _ => ?_)
  · have := c.condition =≫ snd _ _
    rw [Category.assoc, Category.assoc, lift_snd, Category.comp_id] at this
    rw [familyFibreProj, Subcomplex.lift_ι_assoc]
    exact this
  · rw [← cancel_mono (fibre (q ≫ fst S NFin.{u}) s).ι, Subcomplex.lift_ι]
    exact h₁

/-- The Segal condition of a base change gives stable extendability from the leaves of a star
below. -/
theorem Star.isStablyExtendable_leaves_of_isPullback {X' X S' S : SSet.{u}} [Quasicategory S]
    [Quasicategory S'] {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (sq : IsPullback t p' p g) (hp : IsCoCartesianFibration p) {n : ℕ} (w : Star.{u} n ⟶ S')
    (F : ∀ i, (fibre p' (w.app _ (centre n)) : SSet.{u}) ⟶ fibre p' (w.app _ (leaf i)))
    (hF : ∀ i, IsAssociatedFunctor p' ((rayEdge i).map w) (F i))
    (hE : IsEquivalence (Pi.lift F)) :
    IsStablyExtendable p (points leaf) Set.univ (w ≫ g) :=
  isStablyExtendable_leaves (w := w ≫ g) hp
    (fun i => (fibreIsoOfIsPullback sq _).inv ≫ F i ≫ (fibreIsoOfIsPullback sq _).hom)
    (fun i => IsAssociatedFunctor.of_isPullback_of_forall sq
      (fun _ he => hp.isCoCartesianEdge_app_of_isPullback sq he) _ (hF i))
    (hE.piLift_conj (fibreIsoOfIsPullback sq _).symm fun _ => fibreIsoOfIsPullback sq _)

/-- In a family, marked maps extend stably from the leaves of the stars given by the `ρ^i`. -/
theorem IsCoCartesianFamily.isStablyExtendable_leaves (hq : IsCoCartesianFamily q) (n : ℕ)
    (s : S _⦋0⦌) :
    IsStablyExtendable q (Star.points Star.leaf) Set.univ
      (lift (SSet.const s) (Star.rhoMap n)) := by
  have := quasicategory_tensor_NFin S
  let g := lift (SSet.const s) (𝟙 NFin.{u})
  have hw : Star.rhoMap n ≫ g = lift (SSet.const s) (Star.rhoMap n) := by
    rw [comp_lift, comp_const, Category.comp_id]
  rw [← hw]
  have sq := isPullback_familyFibre q s
  obtain ⟨F, hF, hE⟩ := (hq.2 s).exists_segal
    (fun i => (Star.rayEdge i).map (Star.rhoMap n)) (Star.rhoMap_centre n) Star.rhoMap_leaf
    Star.rhoMap_rayEdge
  exact Star.isStablyExtendable_leaves_of_isPullback sq hq.1 (Star.rhoMap n) F hF hE

/-- The coCartesian sections of a coCartesian family of symmetric monoidal infinity-categories
form a symmetric monoidal infinity-category. -/
theorem IsCoCartesianFamily.isSymmetricMonoidal_sections (hq : IsCoCartesianFamily q)
    (f : P ⟶ S) : IsSymmetricMonoidal (coCartesianSectionsProj q (f ▷ NFin.{u})) := by
  have := quasicategory_tensor_NFin S
  let p := coCartesianSectionsProj q (f ▷ NFin.{u})
  have hp : IsCoCartesianFibration p := hq.1.isCoCartesianFibration_familiesProj
  refine ⟨hp, fun n => ?_⟩
  let w := Star.rhoMap.{u} n
  let G : Star.{u} n ⊗ P ⟶ S ⊗ NFin.{u} := lift (snd _ _ ≫ f) (fst _ _ ≫ w)
  have hG : lift (snd (Star.{u} n) P) (fst _ _ ≫ w) ≫ f ▷ NFin.{u} = G := by
    rw [lift_whiskerRight]
  have hGy : ∀ y : P _⦋0⦌, lift (𝟙 (Star.{u} n)) (SSet.const y) ≫ G =
      lift (SSet.const (f.app _ y)) w := fun y => by
    rw [comp_lift, lift_snd_assoc, lift_fst_assoc, const_comp, Category.id_comp]
  have hleaf : IsStablyExtendable p (Star.points Star.leaf) Set.univ w :=
    IsStablyExtendable.coCartesianSections hq.1 hG (IsStablyExtendable.of_forall_vertex hq.1
      fun y => hGy y ▸ hq.isStablyExtendable_leaves n (f.app _ y))
  have hl := Star.trivialFibrations_evalLeaves_of_isStablyExtendable hp.1 hleaf
  have hc := Star.trivialFibrations_evalVertex_centre (w := w) hp
  have := hp.1
  let s := trivialFibrationSection hc
  have hs : s ≫ Star.evalVertex p w (Star.centre n) = 𝟙 _ := trivialFibrationSection_comp hc
  let F₀ (i : Fin n) := s ≫ Star.evalVertex p w (Star.leaf i)
  have hF₀ : ∀ i, IsAssociatedFunctor p ((Star.rayEdge i).map w) (F₀ i) := fun i => by
    refine ⟨Star.alongRay (Star.family s) i,
      ⟨?_, Star.isCoCartesianEdge_component_family s i⟩, ?_, ?_⟩
    · rw [Category.assoc, Star.family_comp, lift_fst_assoc, Category.assoc]
      congr 1
    · rw [Star.ι₀_alongRay, ← Star.comp_evalVertex_ι, reassoc_of% hs]
    · rw [Star.ι₁_alongRay, ← Star.comp_evalVertex_ι, Category.assoc]
  have hE₀ : IsEquivalence (Pi.lift F₀) := by
    have h : s ≫ Star.evalLeaves p w = Pi.lift F₀ :=
      Pi.hom_ext _ _ fun i => by rw [Star.evalLeaves, Category.assoc, Pi.lift_π, Pi.lift_π]
    exact h ▸ isEquivalence_spanMap hc hl
  clear_value F₀
  revert F₀
  suffices H : ∀ {v : NFin.{u} _⦋0⦌} {c : Fin n → NFin.{u} _⦋0⦌} (e : ∀ i, Edge v (c i))
      (F₀ : ∀ i, (fibre p v : SSet.{u}) ⟶ fibre p (c i)),
      v = NFin.pt n → (∀ i, c i = NFin.pt 1) → (∀ i, (e i).edge = (NFin.rho n i).edge) →
      (∀ i, IsAssociatedFunctor p (e i) (F₀ i)) → IsEquivalence (Pi.lift F₀) →
      ∃ F : Fin n → ((fibre p (NFin.pt n) : SSet.{u}) ⟶ fibre p (NFin.pt 1)),
        (∀ i, IsAssociatedFunctor p (NFin.rho n i) (F i)) ∧ IsEquivalence (Pi.lift F) by
    intro F₀ hF₀ hE₀
    exact H _ F₀ (Star.rhoMap_centre n) Star.rhoMap_leaf Star.rhoMap_rayEdge hF₀ hE₀
  intro v c e F₀ hv hc' he h₁ h₂
  subst hv
  obtain rfl : c = fun _ => NFin.pt 1 := funext hc'
  obtain rfl : e = NFin.rho n := funext fun i => Edge.ext (he i)
  exact ⟨F₀, h₁, h₂⟩

/-- Restriction of coCartesian sections is a symmetric monoidal functor. -/
theorem IsCoCartesianFamily.isSymMonFunctor_restrict (hq : IsCoCartesianFamily q)
    (f : P ⟶ S) (a : P' ⟶ P) :
    IsSymMonFunctor (coCartesianSectionsProj q (f ▷ NFin.{u}))
      (coCartesianSectionsProj q (a ▷ NFin.{u} ≫ f ▷ NFin.{u}))
      (coCartesianSectionsRestrict q (f ▷ NFin.{u}) a) := by
  have := quasicategory_tensor_NFin S
  refine ⟨coCartesianSectionsRestrict_proj _ _ _, fun e he =>
    (hq.1.isCoCartesianEdge_familiesProj_iff _).2 fun k => ?_⟩
  have h := (hq.1.isCoCartesianEdge_familiesProj_iff e).1 he (a.app _ k)
  rw [← σ_naturality_apply] at h
  exact h

end InfinityCat
