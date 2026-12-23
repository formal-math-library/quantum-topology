import Canon.Lemmas.InfinityCat.LinearFunctors.FromAction.SectionsValue
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOfValues
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.TransportNaturality

/-!
# Values of the families of coCartesian sections

Let `π : D ⥤ O` be a fibration of categories and `p : E ⟶ N(D)` a coCartesian fibration.  The
infinity-categories of coCartesian sections of `p` over the fibres of `π` form a coCartesian
fibration over `N(O)`.  Its transport is that of `p` on the values of sections.  If the sections
over the fibres are given by their values at some objects, this describes the fibres and the
transport, and identifies the base change along a functor that picks such objects.

## Main definitions and results

* `InfinityCat.fibredEval`: the value at an object.
* `InfinityCat.areNaturallyEquivalent_fibredEval`: transport acts on the values.
* `InfinityCat.isEquivalence_pi_lift_fibredEval`: sections given by their values.
* `InfinityCat.exists_isEquivalenceOver_of_fibredEval`: the base change.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SatakeTheory.SectionFamily (ofFiber fiberValues_ofFiber valueMap)

noncomputable section

namespace InfinityCat

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {π : D ⥤ O} {E : SSet.{u}}
  {p : E ⟶ nerve D}

/-- The values of equal maps are equal. -/
theorem fibredValue_congr {K : SSet.{u}} {f f' : K ⟶ fibredSections π p} (e : f = f')
    {z : K ⟶ nerve D} (h) (h') : fibredValue f z h = fibredValue f' z h' := by
  subst e
  rfl

/-- The value of the coCartesian sections over an object at an object over it. -/
def fibredEval {y : (nerve D) _⦋0⦌} {t : (nerve O) _⦋0⦌} (h : (nerveMap π).app _ y = t) :
    (fibre (fibredSectionsProj π p) t : SSet.{u}) ⟶ fibre p y :=
  Subcomplex.lift (fibredValue (fibre _ t).ι (SSet.const y) (by rw [fibre_ι_comp, const_comp, h]))
    (range_le_fibre _ _ _ (fibredValue_comp _ _ _))

/-- The value as an object of the total space. -/
theorem fibredEval_ι {y : (nerve D) _⦋0⦌} {t : (nerve O) _⦋0⦌} (h : (nerveMap π).app _ y = t) :
    fibredEval (p := p) h ≫ (fibre p y).ι =
      fibredValue (fibre _ t).ι (SSet.const y) (by rw [fibre_ι_comp, const_comp, h]) :=
  Subcomplex.lift_ι _ _

/-- **Transport of coCartesian sections** is transport of their values. -/
theorem areNaturallyEquivalent_fibredEval [π.IsFibered] (hp : IsCoCartesianFibration p)
    {y y' : (nerve D) _⦋0⦌} {φ : Edge y y'} {t t' : (nerve O) _⦋0⦌} {f : Edge t t'}
    (h : (nerveMap π).app _ y = t) (h' : (nerveMap π).app _ y' = t')
    (hf : (nerveMap π).app _ φ.edge = f.edge)
    {F : (fibre (fibredSectionsProj π p) t : SSet.{u}) ⟶ fibre (fibredSectionsProj π p) t'}
    (hF : IsAssociatedFunctor (fibredSectionsProj π p) f F)
    {G : (fibre p y : SSet.{u}) ⟶ fibre p y'} (hG : IsAssociatedFunctor p φ G) :
    AreNaturallyEquivalent (F ≫ fibredEval h') (fibredEval h ≫ G) := by
  subst h h'
  obtain rfl : φ.map (nerveMap π) = f := Edge.ext hf
  have sq := isPullback_matchedPairs (fibredSectionsProj π p) (nerveMap π)
  let ev : (matchedPairs (fibredSectionsProj π p) (nerveMap π) : SSet.{u}) ⟶ E :=
    fibredValue _ _ sq.w
  have hev : ev ≫ p = (matchedPairs _ _).ι ≫ snd _ _ := fibredValue_comp _ _ _
  have key (y : (nerve D) _⦋0⦌) :
      (fibreIsoOfIsPullback sq y).inv ≫ fibreMap ev hev y = fibredEval rfl := by
    have hy : ((fibreIsoOfIsPullback sq y).inv ≫ (fibre _ y).ι) ≫ (matchedPairs _ _).ι ≫ snd _ _ =
        SSet.const y := by
      rw [Category.assoc, fibre_ι_comp, comp_const]
    have h₁ := (Category.assoc _ _ _).trans (fibreIsoOfIsPullback_inv_ι sq y)
    have h₂ : (fibre (fibredSectionsProj π p) ((nerveMap π).app _ y)).ι ≫ fibredSectionsProj π p =
      SSet.const y ≫ nerveMap π := by rw [fibre_ι_comp, const_comp]
    rw [← cancel_mono (fibre p y).ι, fibredEval_ι, Category.assoc, fibreMap, Subcomplex.lift_ι,
      ← Category.assoc]
    exact (comp_fibredValue _ _ _ hy (by rw [h₁, h₂])).trans (fibredValue_congr h₁ _ _)
  have hc (e) (he : IsCoCartesianEdge ((matchedPairs (fibredSectionsProj π p) (nerveMap π)).ι ≫
      snd _ _) e) : IsCoCartesianEdge p (ev.app _ e) :=
    hasCoCartesianValues_of_isCoCartesianEdge hp ((isCoCartesianFibration_fibredSections
      hp).isCoCartesianEdge_app_of_isPullback sq he) _ e.2.symm
  have H := (IsAssociatedFunctor.areNaturallyEquivalent_comp_fibreMap hp ev hev hc
    (hF.of_isPullback sq φ) hG).comp_left (fibreIsoOfIsPullback sq y).inv
  rw [← key, ← key]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using H

/-- Values along a map. -/
theorem comp_valueMap {K L : SSet.{u}} (c : L ⟶ K) {f : K ⟶ SatakeTheory.sectionFamily (nerveMap π) p}
    {f' : L ⟶ SatakeTheory.sectionFamily (nerveMap π) p} {y : K ⟶ nerve D} {y' : L ⟶ nerve D}
    (hf : c ≫ f = f') (hy : c ≫ y = y') (h) (h') : c ≫ valueMap f y h = valueMap f' y' h' := by
  subst hf hy
  rfl

/-- **The coCartesian sections over an object are given by their values** at discrete objects to
which they descend. -/
theorem isEquivalence_pi_lift_fibredEval {o : O} {Q : Type u} [Category.{0} Q] [IsDiscrete Q]
    {G : Q ⥤ π.Fiber o} (hp : InnerFibration p)
    (hG : MarkedPair.Descends p (nerveMap Functor.Fiber.fiberInclusion) (nerveMap G))
    {y : Q → (nerve D) _⦋0⦌} (hy : ∀ k, y k = nerveEquiv.symm (G.obj k).1)
    (h : ∀ k, (nerveMap π).app _ (y k) = nerveEquiv.symm o) :
    IsEquivalence (Pi.lift fun k => fibredEval (p := p) (h k)) := by
  obtain ⟨θ, hθ, hθF⟩ := exists_isIso_fibre_fibredSections (π := π) (p := p) o
  let v : nerve (π.Fiber o) ⟶ nerve D := nerveMap Functor.Fiber.fiberInclusion
  let x (k : Q) : (nerve (π.Fiber o)) _⦋0⦌ := (nerveMap G).app (op ⦋0⦌) (nerveEquiv.symm k)
  have hv (k : Q) : v.app _ (x k) = y k :=
    (ComposableArrows.ext₀ rfl : v.app _ (x k) = nerveEquiv.symm (G.obj k).1).trans (hy k).symm
  have key (k : Q) : θ ≫ fibredEval (p := p) (h k) = MarkedPair.sectionsValue p (hv k) := by
    refine (cancel_mono (fibre p (y k)).ι).1 ((congrArg (θ ≫ ·) (fibredEval_ι (h k))).trans
      (Eq.trans ?_ (MarkedPair.sectionsValue_ι (hv k)).symm))
    have h₁ : (ofFiber (MarkedPair.familyOver p v) (familyOver_fiberInclusion_comp o)) ≫
        SatakeTheory.SectionFamily.proj _ _ = SSet.const (y k) ≫ nerveMap π := by
      rw [const_comp, h k]
      rfl
    have h₂ := comp_valueMap (lift (SSet.const (x k)) (𝟙 (MarkedPair.sectionsOver p v)))
      (f := snd (nerve (π.Fiber o)) _ ≫ ofFiber (MarkedPair.familyOver p v)
        (familyOver_fiberInclusion_comp o)) (y := fst _ _ ≫ v)
      (by rw [lift_snd_assoc, Category.id_comp]) (by rw [lift_fst_assoc, const_comp, hv k])
      (SatakeTheory.SectionFamily.snd_comp_proj rfl) h₁
    refine (comp_valueMap θ hθF (comp_const _ _) _ h₁).trans (h₂.symm.trans ?_)
    exact congrArg (lift (SSet.const (x k)) (𝟙 _) ≫ ·)
      (fiberValues_ofFiber _ (familyOver_fiberInclusion_comp o))
  have e : θ ≫ (Pi.lift fun k => fibredEval (p := p) (h k)) =
      Pi.lift fun k => MarkedPair.sectionsValue p (hv k) := Pi.hom_ext _ _ fun k => by
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    exact key k
  have := MarkedPair.quasicategory_sectionsOver hp v
  refine .of_comp_left (isEquivalence_of_isIso θ) ?_
  rw [e]
  exact MarkedPair.isEquivalence_pi_lift_sectionsValue (v := nerveMap G ≫ v) (fun k => hv k) hp rfl
    hG hv

section Transport

variable [π.IsFibered] (hp : IsCoCartesianFibration p) {I : Type} {t : (nerve O) _⦋0⦌}

include hp

/-- **Transport of coCartesian sections** along edges is jointly an equivalence if the sections are
given by their values at objects along whose edges transport is an equivalence. -/
theorem isEquivalence_pi_lift_of_fibredEval [Fintype I] {t' : I → (nerve O) _⦋0⦌}
    {f : ∀ i, Edge t (t' i)} {y y' : I → (nerve D) _⦋0⦌} {φ : ∀ i, Edge (y i) (y' i)}
    (h : ∀ i, (nerveMap π).app _ (y i) = t) (h' : ∀ i, (nerveMap π).app _ (y' i) = t' i)
    (hf : ∀ i, (nerveMap π).app _ (φ i).edge = (f i).edge)
    {F : ∀ i, (fibre (fibredSectionsProj π p) t : SSet.{u}) ⟶ fibre (fibredSectionsProj π p) (t' i)}
    (hF : ∀ i, IsAssociatedFunctor (fibredSectionsProj π p) (f i) (F i))
    {G : ∀ i, (fibre p (y i) : SSet.{u}) ⟶ fibre p (y' i)}
    (hG : ∀ i, IsAssociatedFunctor p (φ i) (G i)) (hGe : ∀ i, IsEquivalence (G i))
    (he : IsEquivalence (Pi.lift fun i => fibredEval (p := p) (h i)))
    (he' : ∀ i, IsEquivalence (fibredEval (p := p) (h' i))) : IsEquivalence (Pi.lift F) := by
  refine .of_comp_right (isEquivalence_pi_map (fun i => fibredEval (p := p) (h' i)) he') ?_
  have e₁ : Pi.lift F ≫ (Pi.lift fun i => Pi.π _ i ≫ fibredEval (p := p) (h' i)) =
      Pi.lift fun i => F i ≫ fibredEval (h' i) := Pi.hom_ext _ _ fun i => by simp
  have e₂ : (Pi.lift fun i => fibredEval (p := p) (h i)) ≫ (Pi.lift fun i => Pi.π _ i ≫ G i) =
      Pi.lift fun i => fibredEval (h i) ≫ G i := Pi.hom_ext _ _ fun i => by simp
  have h₁ := he.comp (isEquivalence_pi_map G hGe)
  rw [e₂] at h₁
  rw [e₁]
  have := h₁.2.1
  exact h₁.of_areNaturallyEquivalent (AreNaturallyEquivalent.pi_lift fun i =>
    areNaturallyEquivalent_fibredEval hp (h i) (h' i) (hf i) (hF i) (hG i)).symm

/-- CoCartesian sections are given by the value at an object if they are given by those at the
targets of edges that split its fibre. -/
theorem isEquivalence_fibredEval_of_pi_lift {y : (nerve D) _⦋0⦌} {y' : I → (nerve D) _⦋0⦌}
    {φ : ∀ i, Edge y (y' i)} (h : (nerveMap π).app _ y = t)
    (h' : ∀ i, (nerveMap π).app _ (y' i) = t)
    (hf : ∀ i, (nerveMap π).app _ (φ i).edge = (nerve O).σ 0 t)
    {G : ∀ i, (fibre p y : SSet.{u}) ⟶ fibre p (y' i)}
    (hG : ∀ i, IsAssociatedFunctor p (φ i) (G i)) (hGe : IsEquivalence (Pi.lift G))
    (he : IsEquivalence (Pi.lift fun i => fibredEval (p := p) (h' i))) :
    IsEquivalence (fibredEval (p := p) h) := by
  refine .of_comp_right hGe (he.of_areNaturallyEquivalent ?_)
  have e : fibredEval h ≫ Pi.lift G = Pi.lift fun i => fibredEval h ≫ G i :=
    Pi.hom_ext _ _ fun i => by simp
  rw [e]
  refine AreNaturallyEquivalent.pi_lift fun i => ?_
  have := areNaturallyEquivalent_fibredEval hp h (h' i) (f := Edge.id t) (hf i)
    (isAssociatedFunctor_id (isCoCartesianFibration_fibredSections hp) t) (hG i)
  rwa [Category.id_comp] at this

end Transport

variable {J : Type u} [Category.{0} J] [π.IsFibered] {K P : SSet.{u}} {σ : J ⥤ D}
  {a : K ⟶ fibredSections π p} {b : K ⟶ nerve J} {a' : P ⟶ E} {b' : P ⟶ nerve J}

/-- **The base change of the family of coCartesian sections** along `σ ⋙ π` is that of the given
family along `σ` if the sections are given by their values at the objects `σ j`. -/
theorem exists_isEquivalenceOver_of_fibredEval (hp : IsCoCartesianFibration p)
    (sq : IsPullback a b (fibredSectionsProj π p) (nerveMap (σ ⋙ π)))
    (sq' : IsPullback a' b' p (nerveMap σ))
    (h : ∀ (j : (nerve J) _⦋0⦌) (ht : (nerveMap π).app _ ((nerveMap σ).app _ j) =
      (nerveMap (σ ⋙ π)).app _ j), IsEquivalence (fibredEval (p := p) ht)) :
    ∃ F : K ⟶ P, F ≫ a' = fibredValue a (b ≫ nerveMap σ) sq.w ∧ IsEquivalenceOver b b' F := by
  have hW := isCoCartesianFibration_fibredSections (π := π) hp
  let F : K ⟶ P := sq'.lift (fibredValue a (b ≫ nerveMap σ) sq.w) b (fibredValue_comp _ _ _)
  have hF : F ≫ a' = fibredValue a (b ≫ nerveMap σ) sq.w := sq'.lift_fst _ _ _
  have hb : F ≫ b' = b := sq'.lift_snd _ _ _
  clear_value F
  subst hb
  refine ⟨F, hF, IsEquivalence.isEquivalenceOver (isEquivalence_of_fibrewise
    (hp.of_isPullback sq') (hW.of_isPullback sq) (fun e he => ?_) fun j => ?_)
    (hW.of_isPullback sq) (hp.of_isPullback sq') rfl⟩
  · refine .of_isPullback sq' ?_
    rw [← NatTrans.comp_app_apply, hF]
    have hs := SatakeTheory.SectionFamily.app_eq_of_comp_eq (f := a ≫ (fibredSections π p).ι)
        (y := (F ≫ b') ≫ nerveMap σ) sq.w e
    have key := hasCoCartesianValues_of_isCoCartesianEdge hp
      (hW.isCoCartesianEdge_app_of_isPullback sq he) _ hs
    exact key
  · have ht : (nerveMap π).app _ ((nerveMap σ).app _ j) = (nerveMap (σ ⋙ π)).app _ j := rfl
    have e : fibreMap F (rfl : F ≫ b' = F ≫ b') j = (fibreIsoOfIsPullback sq j).hom ≫
        fibredEval ht ≫ (fibreIsoOfIsPullback sq' j).inv := by
      have hι : ((fibre (F ≫ b') j).ι ≫ a) ≫ fibredSectionsProj π p =
          SSet.const ((nerveMap σ).app _ j) ≫ nerveMap π := by
        rw [Category.assoc, sq.w, ← Category.assoc, fibre_ι_comp, const_comp, const_comp]
        rfl
      rw [← Category.assoc, Iso.eq_comp_inv, ← cancel_mono (fibre p _).ι, Category.assoc,
        Category.assoc, fibreIsoOfIsPullback_hom_ι, fibredEval_ι, fibreMap, Subcomplex.lift_ι_assoc,
        Category.assoc, hF]
      refine (comp_fibredValue _ a _ (by rw [← Category.assoc, fibre_ι_comp, const_comp]) hι).trans
        ((fibredValue_congr (fibreIsoOfIsPullback_hom_ι sq j).symm hι ?_).trans
          (comp_fibredValue (fibreIsoOfIsPullback sq j).hom _ _ (comp_const _ _) _).symm)
      rw [fibreIsoOfIsPullback_hom_ι]
      exact hι
    rw [e]
    exact (h j ht).iso_comp_iso (fibreIsoOfIsPullback sq j) (fibreIsoOfIsPullback sq' j).symm

end InfinityCat
