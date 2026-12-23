import Canon.InfinityCat.CompactGenerators
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.InfinityCat.CompactObjects.SuspensionCompact
import Canon.Lemmas.InfinityCat.Proofs.ClosurePresentable
import Canon.Lemmas.InfinityCat.Proofs.TensorGenerated
import Canon.Lemmas.InfinityCat.Stable.ClosureStable

/-!
# A tensor product of Ind-completions is compactly generated

Let `P : A × B ⟶ T` be a tensor product of presentable stable infinity-categories, `A` and `B`
being Ind-completions of small infinity-categories, and suppose that the exterior products of
generators are compact.  Then they generate `T`: their small colimit closure contains all
exterior products, so their desuspensions, so it spans a presentable stable subcategory, which is
everything by the universal property.

See more: Gaitsgory–Rozenblyum, Chapter 1, Proposition 7.4.2 (a).

## Main results

* `InfinityCat.IsStableTensorProduct.app_mem_smallColimitClosure`: the exterior products.
* `InfinityCat.IsStableTensorProduct.forall_of_generators`: the induction principle.
* `InfinityCat.IsStableTensorProduct.isCompactlyGeneratedBy`: the generation.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

variable {C₀ D₀ : SSet.{u}} {A B T : SSet.QCat.{u}}

namespace IsStableTensorProduct

/-- A functor preserving colimits in each variable takes its values in the closure of its values
on generators. -/
theorem app_mem_smallColimitClosure {P : A.obj ⊗ B.obj ⟶ T.obj}
    (hP : PreservesColimitsInEachVariable.{w} P) {j : C₀ ⟶ A.obj} {k : D₀ ⟶ B.obj}
    (hj : IsIndCompletion.{w} j) (hk : IsIndCompletion.{w} k)
    (x : A.obj _⦋0⦌) (y : B.obj _⦋0⦌) :
    P.app _ (x, y) ∈ Generation.smallColimitClosure.{w} T.obj
        (P.app (op ⦋0⦌) '' (Set.range (j.app (op ⦋0⦌)) ×ˢ Set.range (k.app (op ⦋0⦌)))) := by
  have ev₁ : ∀ (x : A.obj _⦋0⦌) (y : B.obj _⦋0⦌),
      (CartesianMonoidalCategory.lift (𝟙 A.obj) (SSet.const y) ≫ P).app _ x = P.app _ (x, y) :=
    fun x y => congrArg (fun z => P.app (op ⦋0⦌) (x, z)) (SSet.const_app_vertex y x)
  have ev₂ : ∀ (x : A.obj _⦋0⦌) (y : B.obj _⦋0⦌),
      (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 B.obj) ≫ P).app _ y = P.app _ (x, y) :=
    fun x y => congrArg (fun z => P.app (op ⦋0⦌) (z, y)) (SSet.const_app_vertex x y)
  obtain ⟨-, -, -, -, -, hjg⟩ := hj
  obtain ⟨-, -, -, -, -, hkg⟩ := hk
  have h₁ : ∀ (x : A.obj _⦋0⦌) (d : D₀ _⦋0⦌),
      P.app _ (x, k.app _ d) ∈ Generation.smallColimitClosure.{w} T.obj
        (P.app (op ⦋0⦌) '' (Set.range (j.app (op ⦋0⦌)) ×ˢ Set.range (k.app (op ⦋0⦌)))) := by
    intro x d
    refine hjg (fun x => P.app _ (x, k.app _ d) ∈ Generation.smallColimitClosure.{w} T.obj
      (P.app (op ⦋0⦌) '' (Set.range (j.app (op ⦋0⦌)) ×ˢ Set.range (k.app (op ⦋0⦌)))))
      (fun c => Generation.subset_smallColimitClosure ⟨_, ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩, rfl⟩)
      (fun K hK p c _ hc hp => ?_) x
    obtain ⟨c', ha, -, hc'⟩ := hP.1 (k.app _ d) K hK p c hc
    rw [← ev₁, ← ha]
    exact Generation.isClosedUnderSmallColimits_smallColimitClosure K hK _ c'
      (fun i => (ev₁ _ _).symm ▸ hp i) hc'
  refine hkg (fun y => P.app _ (x, y) ∈ _) (fun d => h₁ x d) (fun K hK p c _ hc hp => ?_) y
  obtain ⟨c', ha, -, hc'⟩ := hP.2 x K hK p c hc
  rw [← ev₂, ← ha]
  exact Generation.isClosedUnderSmallColimits_smallColimitClosure K hK _ c'
    (fun i => (ev₂ _ _).symm ▸ hp i) hc'

/-- **Exterior products of generators generate a tensor product of Ind-completions.**  A property
of objects that they have and that passes to small colimits holds of all objects. -/
theorem forall_of_generators {P : TwoCells.timesQCat A B ⟶ T}
    (hP : IsStableTensorProduct.{w} (C := A.obj) (D := B.obj) P.hom)
    (hA : IsStableCategory A.obj) {j : C₀ ⟶ A.obj} {k : D₀ ⟶ B.obj}
    [Small.{w} (C₀ _⦋0⦌)] [Small.{w} (D₀ _⦋0⦌)]
    (hj : IsIndCompletion.{w} j) (hk : IsIndCompletion.{w} k) {Q : T.obj _⦋0⦌ → Prop}
    (hQG : ∀ c d, Q (P.hom.app _ (j.app _ c, k.app _ d)))
    (hQcol : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ T.obj)
      (c : (coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c → (∀ i, Q (p.app _ i)) →
        Q (coconeApex c))
    (x : T.obj _⦋0⦌) : Q x := by
  obtain ⟨⟨_, hTp⟩, hTs, hPc, -⟩ := id hP
  let G := P.hom.app (op ⦋0⦌) '' (Set.range (j.app (op ⦋0⦌)) ×ˢ Set.range (k.app (op ⦋0⦌)))
  have : Small.{w} G := small_of_surjective (α := C₀ _⦋0⦌ × D₀ _⦋0⦌)
    (f := fun q => (⟨P.hom.app _ (j.app _ q.1, k.app _ q.2),
      ⟨_, ⟨⟨q.1, rfl⟩, ⟨q.2, rfl⟩⟩, rfl⟩⟩ : G))
    (by
      rintro ⟨_, ⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨(c, d), Subtype.ext (congrArg₂ (fun a b => P.hom.app (op ⦋0⦌) (a, b)) hc hd)⟩)
  have hval := app_mem_smallColimitClosure hPc hj hk
  -- the desuspension of an exterior product is one
  have hdes : ∀ g ∈ G, ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ T.obj,
      diagramVertex s ∈ (suspensionDiagrams T.obj).obj (op ⦋0⦌) ∧
      s.app _ (unitSquareVertex 0 0) ∈ Generation.smallColimitClosure.{w} T.obj G ∧
      Nonempty (hoObj (s.app _ (unitSquareVertex 1 1)) ≅ hoObj g) := by
    rintro _ ⟨⟨a, b⟩, -, rfl⟩
    obtain ⟨z, hz, ha⟩ := (exists_suspensionSquare_corner hA a).2
    refine ⟨z ≫ CartesianMonoidalCategory.lift (𝟙 A.obj) (SSet.const b) ≫ P.hom,
      comp_mem_suspensionDiagrams hA hTs (hPc.1 b) hz, ?_, ⟨eqToIso (congrArg hoObj ?_)⟩⟩
    · refine Set.mem_of_eq_of_mem ?_ (hval (z.app _ (unitSquareVertex 0 0)) b)
      exact congrArg (fun w => P.hom.app (op ⦋0⦌) (z.app _ (unitSquareVertex 0 0), w))
        (SSet.const_app_vertex b _)
    · rw [← ha]
      exact congrArg (fun w => P.hom.app (op ⦋0⦌) (z.app _ (unitSquareVertex 1 1), w))
        (SSet.const_app_vertex b _)
  have hx := forall_mem hP Generation.isReplete_smallColimitClosure
    Generation.isClosedUnderSmallColimits_smallColimitClosure (fun v => hval v.1 v.2)
    (Generation.isPresentable_fullSubcomplex_of_isPresentable hTp G)
    (Generation.isStableCategory_fullSubcomplex hTs hdes) x
  refine Generation.forall_smallColimitClosure (P := {x | Q x}) ?_ (fun {a b} e he ha => ?_)
    (fun K hK p c hp hc => hQcol K hK p c hc hp) hx
  · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact congrArg₂ (fun a b => P.hom.app (op ⦋0⦌) (a, b)) hc hd ▸ hQG c d
  refine StableGeneration.prop_of_iso (P := Q) (fun K hK h y hh hy => ?_)
    (@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk e.toTruncated)
      ((isInvertibleEdge_iff_isIso_class e).1 he)) ha
  obtain ⟨c, hc, hc'⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h y rfl hh.1
  rw [← hc, ← hc'] at hh
  exact hc' ▸ hQcol K hK _ c hh.sset hy

/-- **A tensor product of Ind-completions is generated by exterior products.**  If the exterior
products of the values of two Ind-completions of small infinity-categories, stable themselves,
are compact, they are compact generators of the tensor product. -/
theorem isCompactlyGeneratedBy {P : TwoCells.timesQCat A B ⟶ T}
    (hP : IsStableTensorProduct.{w} (C := A.obj) (D := B.obj) P.hom)
    (hA : IsStableCategory A.obj) {j : C₀ ⟶ A.obj} {k : D₀ ⟶ B.obj}
    [Small.{w} (C₀ _⦋0⦌)] [Small.{w} (D₀ _⦋0⦌)]
    (hj : IsIndCompletion.{w} j) (hk : IsIndCompletion.{w} k)
    (hcpt : ∀ c d, SSet.IsCardinalCompact.{w} ℵ₀ (P.hom.app _ (j.app _ c, k.app _ d))) :
    IsCompactlyGeneratedBy.{w} T.obj
      (P.hom.app (op ⦋0⦌) '' (Set.range (j.app (op ⦋0⦌)) ×ˢ Set.range (k.app (op ⦋0⦌)))) := by
  obtain ⟨⟨_, hTp⟩, hTs, -⟩ := id hP
  refine ⟨hTs, ⟨inferInstance, hTp⟩, small_of_surjective (α := C₀ _⦋0⦌ × D₀ _⦋0⦌)
    (f := fun q => ⟨P.hom.app _ (j.app _ q.1, k.app _ q.2),
      ⟨_, ⟨⟨q.1, rfl⟩, ⟨q.2, rfl⟩⟩, rfl⟩⟩) ?_, ?_,
    fun Q hQG hQcol _ => forall_of_generators hP hA hj hk
      (fun c d => hQG _ ⟨_, ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩, rfl⟩) hQcol⟩
  · rintro ⟨_, ⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨(c, d), Subtype.ext (congrArg₂ (fun a b => P.hom.app (op ⦋0⦌) (a, b)) hc hd)⟩
  · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact congrArg₂ (fun a b => P.hom.app (op ⦋0⦌) (a, b)) hc hd ▸ hcpt c d

end IsStableTensorProduct

end InfinityCat
