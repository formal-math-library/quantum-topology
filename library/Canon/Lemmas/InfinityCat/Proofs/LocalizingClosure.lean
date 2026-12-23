import Canon.Lemmas.CategoryTheory.Triangulated.GenerationByCofibres
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.Generation.LegImages
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration
import Canon.Lemmas.InfinityCat.Stable.LocalizingObjects

/-!
# The colimit closure of compact objects is a localizing subcategory

Let `C` be a cocomplete stable infinity-category with triangulated homotopy category, the
distinguished triangles being those of cofibre sequences.  The small colimit closure of a small
set of compact objects closed under shifts consists of the objects in the localizing subcategory
of the homotopy category that they generate.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.11.

## Main results

* `InfinityCat.Generation.smallColimitClosure_eq_localizing`: the comparison.
-/

universe w u

open CategoryTheory Limits Pretriangulated Triangulated CompactThick MonoidalCategory
  CartesianMonoidalCategory SSet Simplicial Opposite InfinityFoundations

namespace InfinityCat

variable {C : SSet.{u}} [UnivLE.{w, u}] [HasShift (hoFunctor.obj C) ℤ]
  [Preadditive (hoFunctor.obj C)] [HasZeroObject (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)] [CategoryTheory.IsTriangulated (hoFunctor.obj C)]
  [HasCoproducts.{w} (hoFunctor.obj C)] [LocallySmall.{w} (hoFunctor.obj C)]

/-- The classes of the members of a small set of objects, indexed by a small type. -/
noncomputable def generatorFamily (G : Set (C _⦋0⦌)) [Small.{w} G] (i : Shrink.{w} G) :
    hoFunctor.obj C :=
  hoObj ((equivShrink G).symm i).1

omit [HasShift (hoFunctor.obj C) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)] [CategoryTheory.IsTriangulated (hoFunctor.obj C)]
  [HasCoproducts.{w} (hoFunctor.obj C)] [LocallySmall.{w} (hoFunctor.obj C)] in
/-- Compact objects give compact classes. -/
theorem factorsFiniteSums_generatorFamily [Quasicategory C] (hc : SSet.IsCocomplete.{w} C)
    (G : Set (C _⦋0⦌)) [Small.{w} G]
    (hG : ∀ g ∈ G, SSet.IsCardinalCompact Cardinal.aleph0.{w} g) (i : Shrink.{w} G) :
    factorsFiniteSums.{w} (hoFunctor.obj C) (generatorFamily G i) :=
  @StableGeneration.factorsFiniteSums_of_isCardinalCompact C _ _
    (inferInstanceAs (Preadditive (hoFunctor.obj C)))
    (inferInstanceAs (HasZeroObject (hoFunctor.obj C))) hc _ (hG _ ((equivShrink G).symm i).2)

namespace Generation

/-- **The small colimit closure of compact objects closed under shifts is the localizing
subcategory that they generate.** -/
theorem smallColimitClosure_eq_localizing
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (hdist : ∀ T : Triangle (hoFunctor.obj C),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (hC : IsStableCategory C) (hc : SSet.IsCocomplete.{w} C) (G : Set (C _⦋0⦌)) [Small.{w} G]
    (hG : ∀ g ∈ G, SSet.IsCardinalCompact Cardinal.aleph0.{w} g)
    (hshift : ∀ g ∈ G, ∀ n : ℤ, ∃ g' ∈ G, Nonempty ((hoObj g)⟦n⟧ ≅ hoObj g')) :
    smallColimitClosure.{w} C G = {x | localizing (generatorFamily.{w} G) (hoObj x)} := by
  have := hC.quasicategory
  let Q := smallColimitClosure.{w} C G
  have hP : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌),
      IsColimitCocone h x → (∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ Q) → x ∈ Q := fun K hK h x hh hk => by
    obtain ⟨c, hc', hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
    rw [← hc', ← hx] at hh
    exact hx ▸ isClosedUnderSmallColimits_smallColimitClosure K hK _ c hk hh.sset
  refine Set.Subset.antisymm (fun x hx => hx _ (fun g hg => ?_) (fun {a b} e he ha => ?_)
    (isClosedUnderSmallColimits_localizing φ hC _ (factorsFiniteSums_generatorFamily hc G hG)))
    fun x hx => ?_
  · have h := localizing_mem (generatorFamily.{w} G) (equivShrink G ⟨g, hg⟩)
    rw [generatorFamily, Equiv.symm_apply_apply] at h
    exact h
  · have := (isInvertibleEdge_iff_isIso_class e).1 he
    exact (localizing _).prop_of_iso (@asIso _ _ _ _ _ this) ha
  let P : ObjectProperty (hoFunctor.obj C) := fun X =>
    ∀ y : C _⦋0⦌, Nonempty (X ≅ hoObj y) → y ∈ Q
  have mkP : ∀ {X : hoFunctor.obj C} {y : C _⦋0⦌}, (X ≅ hoObj y) → y ∈ Q → P X :=
    fun e hy y' ⟨e'⟩ => StableGeneration.prop_of_iso hP (e.symm ≪≫ e') hy
  have : P.IsClosedUnderIsomorphisms := ⟨fun e hX y ⟨e'⟩ => hX y ⟨e ≪≫ e'⟩⟩
  have hsum : ∀ (J : Type w) (X : J → hoFunctor.obj C), (∀ j, P (X j)) → P (∐ X) :=
    fun J X hX => by
      obtain ⟨h, y, c, hh, ⟨L⟩, hcy, hj⟩ := DiscreteDiagram.exists_isColimitCocone_cofan hc X
      refine mkP ((colimit.isColimit _).coconePointUniqueUpToIso L ≪≫ eqToIso hcy) ?_
      refine hP _ (fun n => small_map (equivShrink J).symm) h y hh fun k => ?_
      have := hX ((equivShrink J).symm k) _ ⟨eqToIso (hj _)⟩
      rwa [Equiv.apply_symm_apply] at this
  have h0 : ∀ Z, IsZero Z → P Z := fun Z hZ => by
    have hI : IsInitial (∐ fun j : PEmpty.{w + 1} => (j.elim : hoFunctor.obj C)) :=
      IsInitial.ofUniqueHom (fun _ => Sigma.desc fun j => j.elim)
        fun _ _ => Sigma.hom_ext _ _ fun j => j.elim
    exact P.prop_of_iso (hI.uniqueUpToIso hZ.isInitial) (hsum _ _ fun j => j.elim)
  have hcof : ∀ T ∈ distTriang (hoFunctor.obj C), P T.obj₁ → P T.obj₂ → P T.obj₃ :=
    fun T hT h₁ h₂ => by
      obtain ⟨D, hD, ⟨T'⟩⟩ := (hdist T).1 hT
      have hs : ∀ a b, (cofiberShapeSquare D 2).app _ (unitSquareVertex a b) =
          D.app _ (cofiberShapeVertex a.castSucc b) := fun a b => by
        refine congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_) rfl)
        fin_cases a <;> rfl
      refine mkP (Triangle.π₃.mapIso T' ≪≫ eqToIso (congrArg hoObj (hs 1 1)).symm) ?_
      refine StableGeneration.prop_of_isPushoutSquare hP hD.isPushout_left ?_ ?_ ?_
      · exact h₁ _ ⟨Triangle.π₁.mapIso T' ≪≫ eqToIso (congrArg hoObj (hs 0 0)).symm⟩
      · exact h₂ _ ⟨Triangle.π₂.mapIso T' ≪≫ eqToIso (congrArg hoObj (hs 1 0)).symm⟩
      · have hz : IsZeroVertex C ((cofiberShapeSquare D 2).app _ (unitSquareVertex 0 1)) :=
          (hs 0 1).symm ▸ hD.isZero_lower
        exact h0 _ (isZero_hoObj_of_isZeroVertex hz) _ ⟨Iso.refl _⟩
  let R : ObjectProperty (hoFunctor.obj C) := fun X => ∀ n : ℤ, P (X⟦n⟧)
  have : R.IsTriangulated := isTriangulated_shiftCore P hcof h0
  have : R.IsClosedUnderIsomorphisms :=
    ⟨fun e hX n => P.prop_of_iso ((shiftFunctor _ n).mapIso e) (hX n)⟩
  have : ∀ J : Type w, R.IsClosedUnderColimitsOfShape (Discrete J) := fun J =>
    ⟨fun Y ⟨p⟩ n => by
      have hc' := isColimitOfPreserves (shiftFunctor (hoFunctor.obj C) n) p.isColimit
      have e : ∐ (fun j => (p.diag.obj ⟨j⟩)⟦n⟧) ≅ Y⟦n⟧ :=
        (colimit.isColimit _).coconePointUniqueUpToIso
          ((IsColimit.precomposeInvEquiv Discrete.natIsoFunctor _).symm hc')
      exact P.prop_of_iso e (hsum _ _ fun j => p.prop_diag_obj ⟨j⟩ n)⟩
  have hR : R (hoObj x) := localizing_le (generatorFamily.{w} G) R (fun i n => by
    obtain ⟨g', hg', ⟨e⟩⟩ := hshift _ ((equivShrink G).symm i).2 n
    exact mkP e (subset_smallColimitClosure hg')) _ hx
  exact hR 0 x ⟨(shiftFunctorZero (hoFunctor.obj C) ℤ).app _⟩

end Generation

end InfinityCat
