import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.CartesianSectionsRestriction
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverValues
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# The value at the centre of a reflective part

Let `A` be a reflective part of the index `K` of coCartesian sections, with a strongly initial
vertex `u`, as the points of a scheme in an affine open part have the open part itself.  The
sections over `A` are their values at `u`; so the value at `u` is bijective on morphisms into a
section whose values along the tracks of the reflection are Cartesian edges.

## Main results

* `InfinityCat.MarkedPair.bijective_map_sectionsOverValue_of_cartesian`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.MarkedPair

variable {E S K : SSet.{u}} [Quasicategory S] [Quasicategory K] {q : E ⟶ S}

/-- **The value at the centre of a reflective part is bijective on the morphisms into a section
extended from it.** -/
theorem bijective_map_sectionsOverValue_of_cartesian (hq : IsCoCartesianFibration q) (v : K ⟶ S)
    (A : K.Subcomplex) (r : K ⟶ (A : SSet.{u})) (H : Δ[1] ⊗ K ⟶ K)
    (h₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H = 𝟙 _)
    (h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H = r ≫ A.ι)
    (hA : Δ[1] ◁ A.ι ≫ H = snd _ _ ≫ A.ι)
    (hinv : ∀ s : K _⦋0⦌, K.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const s) ≫ H ≫ r ≫ A.ι)))
    {u : (A : SSet.{u}) _⦋0⦌} (hu : IsStronglyInitial u)
    (a b : (sectionsOver q v) _⦋0⦌)
    (hb : ∀ s : K _⦋0⦌, SSet.IsCartesianEdge q
      (SSet.yonedaEquiv (((lift (𝟙 Δ[1]) (SSet.const s) ≫ H) : (Δ[1] : SSet.{u}) ⟶ K) ≫
        sectionsAt.value q _ _ b))) :
    Function.Bijective ((Truncated.mapHomotopyCategory ((truncation 2).map
      (sectionsOverValue q v (A.ι.app _ u)))).map :
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sectionsOver q v)) a ⟶
        Truncated.HomotopyCategory.mk b) → _) := by
  have := hq.1
  let g : K ⊗ (Δ[0] : SSet.{u}) ⟶ S := fst _ _ ≫ v
  let t : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let g' : (A : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) ⟶ S := A.ι ▷ _ ≫ g
  let F := fibre q (v.app _ (A.ι.app _ u))
  have : Quasicategory (sectionsOver q v) := quasicategory_sectionsOver hq.1 v
  have : Quasicategory (sectionsAt q g' t : SSet.{u}) := quasicategory_sectionsAt hq.1
  have : Quasicategory (F : SSet.{u}) := quasicategory_fibre q _
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  have := quasicategory_coCartesianSections_of_innerFibration q g'
  -- the sections over the part are their values at the centre
  have hc : lift (SSet.const u) (𝟙 (Δ[0] : SSet.{u})) ≫ g' =
      SSet.const (v.app _ (A.ι.app _ u)) := by
    rw [show g' = fst _ _ ≫ A.ι ≫ v from whiskerRight_fst_assoc _ _ _, lift_fst_assoc, const_comp]
    rfl
  obtain ⟨e, -, he, hlift⟩ := hq.exists_evaluation_trivialFibration_of_isStronglyInitial hu
    (g := g') (t := F.ι) (π := stdSimplex.isTerminalObj₀.from (F : SSet.{u}))
    (hc.symm ▸ isPullback_fibre_point q _)
  have := isIso_fibre_ι_point (coCartesianSectionsProj q g') t
  let ev : (sectionsAt q g' t : SSet.{u}) ⟶ (F : SSet.{u}) := (sectionsAt q g' t).ι ≫ e
  have hev : IsEquivalence ev :=
    (isEquivalence_of_isIso (sectionsAt q g' t).ι).comp
      (isEquivalence_of_trivialFibration e fun n =>
        hlift _ (MorphismProperty.monomorphisms.infer_property _))
  have key : fibreMap (coCartesianSectionsRestrict q g A.ι)
      (coCartesianSectionsRestrict_proj q g A.ι) t ≫ ev =
        sectionsOverValue q v (A.ι.app _ u) := by
    refine (cancel_mono F.ι).1 ?_
    have he' : e ≫ F.ι = coCartesianSectionsEval q g' u := he
    rw [Category.assoc, Category.assoc, he', ← Category.assoc, Straightening.fibreMap_ι,
      Category.assoc, coCartesianSectionsRestrict_comp_eval]
    exact (sectionsOverValue_comp_ι _).symm
  have := (isEquivalence_hoFunctor_map hev)
  have hev' : (Truncated.mapHomotopyCategory ((truncation 2).map ev)).IsEquivalence := this
  let R := fibreMap (coCartesianSectionsRestrict q g A.ι)
    (coCartesianSectionsRestrict_proj q g A.ι) t
  rw [← key, show Truncated.mapHomotopyCategory ((truncation 2).map (R ≫ ev)) =
    Truncated.mapHomotopyCategory ((truncation 2).map R) ⋙
      Truncated.mapHomotopyCategory ((truncation 2).map ev) from
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp R ev)]
  exact ((Functor.FullyFaithful.ofFullyFaithful
    (Truncated.mapHomotopyCategory ((truncation 2).map ev))).map_bijective _ _).comp
      (LeftLocalization.bijective_map_restrict_of_cartesian A r H h₀ h₁ hA hinv hq g t a b hb)

end InfinityCat.MarkedPair
