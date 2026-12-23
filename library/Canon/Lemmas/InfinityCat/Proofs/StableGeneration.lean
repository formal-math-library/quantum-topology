import Canon.Lemmas.CategoryTheory.Triangulated.GenerationByCofibres
import Canon.Lemmas.InfinityCat.Generation.ClosedClasses
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.Proofs.FiniteStages
import Canon.Lemmas.InfinityCat.GeneratedEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Compact generators generate under colimits

Let `C` be a quasicategory with small colimits whose homotopy category is triangulated, third
vertices of distinguished triangles being given by pushout squares with a zero corner.  A small
family of compact objects, closed under desuspension, which detects zero objects generates `C`
under small colimits: the objects all of whose shifts lie in a class closed under small colimits
form a localising subcategory, and the colocalisation triangle does the rest.

See more: Lurie, *Higher Algebra*, Proposition 1.4.4.1 and Section 1.4.4.

## Main results

* `InfinityCat.StableGeneration.factorsFiniteSums_of_isCardinalCompact`: compact objects are
  compact in the homotopy category.
* `InfinityCat.StableGeneration.prop_of_compact_generators`: the generation theorem, in the form
  of an induction principle.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  Pretriangulated

namespace InfinityCat.StableGeneration

open DiscreteDiagram CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

variable {C : SSet.{u}} [SSet.Quasicategory C]

/-- In a cocomplete quasicategory with preadditive homotopy category a compact object is compact
in the homotopy category: a map into a coproduct meets finitely many summands. -/
theorem factorsFiniteSums_of_isCardinalCompact [UnivLE.{w, u}]
    [Preadditive ((truncation 2).obj C).HomotopyCategory]
    [HasZeroObject ((truncation 2).obj C).HomotopyCategory] (hC : SSet.IsCocomplete.{w} C)
    {x : C _⦋0⦌} (hx : SSet.IsCardinalCompact Cardinal.aleph0.{w} x) :
    factorsFiniteSums.{w} ((truncation 2).obj C).HomotopyCategory
      (Truncated.HomotopyCategory.mk x) := by
  classical
  intro J Y _ f
  choose y hy using fun j => Truncated.HomotopyCategory.mk_surjective (Y j)
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := ((truncation 2).obj C).HomotopyCategory)
  obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
  have : Small.{w} (Shrink.{u} J) := small_map (equivShrink J).symm
  obtain ⟨h, y', hh, hp, hfac⟩ := exists_isColimitCocone_finitelySupported hC hZ
    (hom fun k => y ((equivShrink J).symm k) : sset (Shrink.{u} J) ⟶ C)
  obtain ⟨L⟩ := nonempty_isColimit_cofan hh
  have hv : ∀ k : Shrink.{u} J, Truncated.HomotopyCategory.mk ((ι₀ ≫ h).app (op ⦋0⦌) k) =
      Y ((equivShrink J).symm k) := fun k => by
    rw [hp]
    exact (congrArg Truncated.HomotopyCategory.mk (hom_app_zero _ k)).trans (hy _)
  let φ : Truncated.HomotopyCategory.mk y' ⟶ ∐ Y :=
    Cofan.IsColimit.desc L fun k => eqToHom (hv k) ≫ Sigma.ι Y ((equivShrink J).symm k)
  have hφ : ∀ k : Shrink.{u} J, Truncated.HomotopyCategory.homMk (leg hh k).toTruncated ≫ φ =
      eqToHom (hv k) ≫ Sigma.ι Y ((equivShrink J).symm k) := fun k =>
    Cofan.IsColimit.fac L (fun k => eqToHom (hv k) ≫ Sigma.ι Y ((equivShrink J).symm k)) k
  let ψ : ∐ Y ⟶ Truncated.HomotopyCategory.mk y' := Sigma.desc fun j =>
    eqToHom ((congrArg Y (Equiv.symm_apply_apply _ j)).symm.trans (hv (equivShrink J j)).symm) ≫
      Truncated.HomotopyCategory.homMk (leg hh (equivShrink J j)).toTruncated
  have hψ : ψ ≫ φ = 𝟙 _ := Sigma.hom_ext _ _ fun j => by
    rw [Sigma.ι_desc_assoc, Category.comp_id]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hφ _)).trans ?_)
    rw [eqToHom_trans_assoc]
    exact Sigma.eqToHom_comp_ι Y (Equiv.symm_apply_apply _ j).symm
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (f ≫ ψ)
  obtain ⟨s, v, g, l, hgl, hs⟩ := hfac x hx e
  refine ⟨s.image (equivShrink J).symm, ?_⟩
  have hl : l ≫ φ ≫ sigmaRestrict Y (s.image (equivShrink J).symm) = l ≫ φ :=
    hs _ _ _ fun k hk => by
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [hφ k]
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (ι_sigmaRestrict_of_mem Y (Finset.mem_image_of_mem _ hk)))
  have hf : f = g ≫ l ≫ φ := by
    rw [← Category.comp_id f, ← hψ, ← Category.assoc, ← he, ← hgl, Category.assoc]
  rw [hf, Category.assoc, Category.assoc, hl]

/-- **Compact generators generate under colimits.**  Suppose that the homotopy category of the
cocomplete quasicategory `C` is triangulated so that the third vertex of each distinguished
triangle is the apex of a pushout square with a zero corner on the first two.  If a small family
of compact objects is closed under desuspension and only zero objects receive no nonzero map from
it, then a property which holds on the family and passes to small colimits holds everywhere. -/
theorem prop_of_compact_generators [UnivLE.{w, u}]
    [HasShift ((truncation 2).obj C).HomotopyCategory ℤ]
    [HasZeroObject ((truncation 2).obj C).HomotopyCategory]
    [Preadditive ((truncation 2).obj C).HomotopyCategory]
    [∀ n : ℤ, (shiftFunctor ((truncation 2).obj C).HomotopyCategory n).Additive]
    [Pretriangulated ((truncation 2).obj C).HomotopyCategory]
    [IsTriangulated ((truncation 2).obj C).HomotopyCategory]
    [LocallySmall.{w} ((truncation 2).obj C).HomotopyCategory]
    (hC : SSet.IsCocomplete.{w} C)
    (hcof : ∀ T ∈ distTriang ((truncation 2).obj C).HomotopyCategory,
      ∃ (x'' x y'' y : C _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y) (g'' : Edge x'' x)
        (f : Edge x y) (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h)
        (τ₂ : Edge.CompStruct g'' f h), IsPushoutSquare τ₁ τ₂ ∧
          IsZero (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) y'') ∧
          Nonempty (T.obj₁ ≅ Truncated.HomotopyCategory.mk x'') ∧
          Nonempty (T.obj₂ ≅ Truncated.HomotopyCategory.mk x) ∧
          Nonempty (T.obj₃ ≅ Truncated.HomotopyCategory.mk y))
    (S : Set (C _⦋0⦌)) [Small.{w} S] (hS : ∀ s ∈ S, SSet.IsCardinalCompact Cardinal.aleph0.{w} s)
    (hshift : ∀ s ∈ S, ∃ t ∈ S, Nonempty
      ((Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) t)⟦(1 : ℤ)⟧ ≅
        Truncated.HomotopyCategory.mk s))
    (horth : ∀ Z : ((truncation 2).obj C).HomotopyCategory,
      (∀ s ∈ S, ∀ f : Truncated.HomotopyCategory.mk s ⟶ Z, f = 0) → IsZero Z)
    (P : C _⦋0⦌ → Prop) (hPS : ∀ s ∈ S, P s)
    (hP : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌),
      IsColimitCocone h x → (∀ k : K _⦋0⦌, P ((ι₀ ≫ h).app _ k)) → P x) (x : C _⦋0⦌) : P x := by
  let P' : ObjectProperty ((truncation 2).obj C).HomotopyCategory := fun X =>
    ∀ y : C _⦋0⦌, Nonempty (X ≅ Truncated.HomotopyCategory.mk y) → P y
  have mkP : ∀ {X : ((truncation 2).obj C).HomotopyCategory} {y : C _⦋0⦌},
      (X ≅ Truncated.HomotopyCategory.mk y) → P y → P' X := fun e hy y' ⟨e'⟩ =>
    prop_of_iso hP (e.symm ≪≫ e') hy
  have : P'.IsClosedUnderIsomorphisms := ⟨fun e hX y ⟨e'⟩ => hX y ⟨e ≪≫ e'⟩⟩
  have := hasCoproducts hC
  have hsum : ∀ (J : Type w) (X : J → ((truncation 2).obj C).HomotopyCategory),
      (∀ j, P' (X j)) → P' (∐ X) := fun J X hX => by
    obtain ⟨h, y, c, hh, ⟨L⟩, hcy, hj⟩ := exists_isColimitCocone_cofan hC X
    refine mkP ((colimit.isColimit _).coconePointUniqueUpToIso L ≪≫ eqToIso hcy) ?_
    refine hP _ (fun n => small_map (equivShrink J).symm) h y hh fun k => ?_
    have := hX ((equivShrink J).symm k) _ ⟨eqToIso (hj _)⟩
    rwa [Equiv.apply_symm_apply] at this
  have h0 : ∀ z : C _⦋0⦌, IsZero (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) z) →
      P z := fun z hz => by
    have hI : IsInitial (∐ fun j : PEmpty.{w + 1} =>
        (j.elim : ((truncation 2).obj C).HomotopyCategory)) :=
      IsInitial.ofUniqueHom (fun _ => Sigma.desc fun j => j.elim)
        fun _ _ => Sigma.hom_ext _ _ fun j => j.elim
    exact hsum _ _ (fun j => j.elim) z ⟨hI.uniqueUpToIso hz.isInitial⟩
  have hcof' : ∀ T ∈ distTriang ((truncation 2).obj C).HomotopyCategory,
      P' T.obj₁ → P' T.obj₂ → P' T.obj₃ := fun T hT h₁ h₂ => by
    obtain ⟨x'', x, y'', y, f'', g, g'', f, h, τ₁, τ₂, hsq, hz, e₁, e₂, ⟨e₃⟩⟩ := hcof T hT
    exact mkP e₃ (prop_of_isPushoutSquare hP hsq (h₁ _ e₁) (h₂ _ e₂) (h0 _ hz))
  refine prop_of_cofibres P' hsum hcof' (ι := Shrink.{w} S)
    (fun i => Truncated.HomotopyCategory.mk ((equivShrink S).symm i).1)
    (fun i => factorsFiniteSums_of_isCardinalCompact hC (hS _ ((equivShrink S).symm i).2))
    (fun i => mkP (Iso.refl _) (hPS _ ((equivShrink S).symm i).2)) (fun i => ?_) (fun Z hZ => ?_)
    (Truncated.HomotopyCategory.mk x) x ⟨Iso.refl _⟩
  · obtain ⟨t, ht, ⟨e⟩⟩ := hshift _ ((equivShrink S).symm i).2
    exact ⟨equivShrink S ⟨t, ht⟩, by rw [Equiv.symm_apply_apply]; exact ⟨e⟩⟩
  · exact horth Z fun s hs f => by
      have := hZ (equivShrink S ⟨s, hs⟩)
      rw [Equiv.symm_apply_apply] at this
      exact this f

end InfinityCat.StableGeneration
