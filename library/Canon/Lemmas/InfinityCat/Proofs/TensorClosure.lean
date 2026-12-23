import Canon.Lemmas.InfinityCat.CompactObjects.SuspensionCompact
import Canon.Lemmas.InfinityCat.Generation.ClosureImage
import Canon.Lemmas.InfinityCat.Proofs.ClosurePresentable
import Canon.Lemmas.InfinityCat.Proofs.TensorGenerated
import Canon.Lemmas.InfinityCat.Stable.ClosureStable

/-!
# Generators of a tensor product

If sets `S` and `S'` generate presentable stable infinity-categories `A` and `B` under small
colimits and their exterior products in a tensor product `T` are compact, then these exterior
products generate `T` under small colimits and so detect invertible edges.

See more: Gaitsgory–Rozenblyum, Chapter 1, Proposition 7.4.2 (a).

## Main results

* `InfinityCat.IsStableTensorProduct.forall_mem_smallColimitClosure`: the generation.
* `InfinityCat.IsCompactlyGenerated.exists_generators`: compact objects generate.
* `InfinityCat.DetectsInvertible.of_smallColimitClosure`: generators detect invertible edges.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

/-- A compactly generated infinity-category has a small set of compact objects whose colimit
closure is everything. -/
theorem IsCompactlyGenerated.exists_generators {C : SSet.{u}} (hC : IsCompactlyGenerated.{w} C) :
    ∃ S : Set (C _⦋0⦌), Small.{w} S ∧ (∀ s ∈ S, SSet.IsCardinalCompact.{w} ℵ₀ s) ∧
      ∀ x, x ∈ Generation.smallColimitClosure.{w} C S := by
  obtain ⟨-, -, -, S, hS, hSc, hgen⟩ := hC
  refine ⟨S, hS, hSc, fun x => ?_⟩
  obtain ⟨K, hK, p, c, -, hp, hc, rfl⟩ := hgen x
  exact Generation.isClosedUnderSmallColimits_smallColimitClosure K hK p c
    (fun k => Generation.subset_smallColimitClosure (hp k)) hc

/-- A set whose small colimit closure is everything detects invertible edges. -/
theorem DetectsInvertible.of_smallColimitClosure {C : SSet.{u}} [Quasicategory C]
    {S : Set (C _⦋0⦌)} (hS : ∀ x, x ∈ Generation.smallColimitClosure.{w} C S) :
    DetectsInvertible S := by
  refine DetectsInvertible.of_closure (fun K => ∀ n, Small.{w} (K.obj n)) fun P hP hcol x => ?_
  have hcol' : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌),
      IsColimitCocone h x → (∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ P) → x ∈ P :=
    fun K hK h x hh hk => hcol K hK h x hh hk
  refine Generation.forall_smallColimitClosure hP (fun {a b} e he ha => ?_)
    (fun K hK p c hp hc => ?_) (hS x)
  · exact StableGeneration.prop_of_iso hcol'
      (@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk e.toTruncated)
        ((isInvertibleEdge_iff_isIso_class e).1 he)) ha
  · exact hcol' K hK _ _ (isColimitCocone_of_sset hc) fun k => by
      rw [ι₀_coconeCylinder]
      exact hp k

namespace IsStableTensorProduct

/-- **Exterior products of generators generate a tensor product.** -/
theorem forall_mem_smallColimitClosure {A B T : SSet.QCat.{u}} {P : TwoCells.timesQCat A B ⟶ T}
    (hP : IsStableTensorProduct.{w} (C := A.obj) (D := B.obj) P.hom)
    (hA : IsStableCategory A.obj) {S : Set (A.obj _⦋0⦌)} {S' : Set (B.obj _⦋0⦌)}
    [Small.{w} S] [Small.{w} S']
    (hS : ∀ x, x ∈ Generation.smallColimitClosure.{w} A.obj S)
    (hS' : ∀ y, y ∈ Generation.smallColimitClosure.{w} B.obj S')
    (hcpt : ∀ a ∈ S, ∀ b ∈ S', SSet.IsCardinalCompact.{w} ℵ₀ (P.hom.app _ (a, b)))
    (x : T.obj _⦋0⦌) :
    x ∈ Generation.smallColimitClosure.{w} T.obj (P.hom.app (op ⦋0⦌) '' (S ×ˢ S')) := by
  obtain ⟨⟨_, hTp⟩, hTs, hPc, -⟩ := id hP
  let G := P.hom.app (op ⦋0⦌) '' (S ×ˢ S')
  have : Small.{w} G := small_of_surjective (α := S × S')
    (f := fun q => (⟨P.hom.app _ (q.1.1, q.2.1), ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩, rfl⟩⟩ : G))
    (by
      rintro ⟨_, ⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)
  have ev₁ : ∀ (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌),
      (lift (𝟙 A.obj) (SSet.const b) ≫ P.hom).app _ a = P.hom.app _ (a, b) :=
    fun a b => congrArg (fun z => P.hom.app (op ⦋0⦌) (a, z)) (SSet.const_app_vertex b a)
  have ev₂ : ∀ (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌),
      (lift (SSet.const a) (𝟙 B.obj) ≫ P.hom).app _ b = P.hom.app _ (a, b) :=
    fun a b => congrArg (fun z => P.hom.app (op ⦋0⦌) (z, b)) (SSet.const_app_vertex a b)
  have hval : ∀ a b, P.hom.app _ (a, b) ∈ Generation.smallColimitClosure.{w} T.obj G := by
    intro a b
    rw [← ev₁]
    refine Generation.app_mem_smallColimitClosure (hPc.1 b) (fun a' ha' => ?_) (hS a)
    rw [ev₁, ← ev₂]
    refine Generation.app_mem_smallColimitClosure (hPc.2 a') (fun b' hb' => ?_) (hS' b)
    rw [ev₂]
    exact Generation.subset_smallColimitClosure ⟨(a', b'), ⟨ha', hb'⟩, rfl⟩
  have hG : ∀ g ∈ G, SSet.IsCardinalCompact.{w} ℵ₀ g := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact hcpt a ha b hb
  -- the desuspension of an exterior product is one
  have hdes : ∀ g ∈ G, ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ T.obj,
      diagramVertex s ∈ (suspensionDiagrams T.obj).obj (op ⦋0⦌) ∧
      s.app _ (unitSquareVertex 0 0) ∈ Generation.smallColimitClosure.{w} T.obj G ∧
      Nonempty (hoObj (s.app _ (unitSquareVertex 1 1)) ≅ hoObj g) := by
    rintro _ ⟨⟨a, b⟩, -, rfl⟩
    obtain ⟨z, hz, ha⟩ := (exists_suspensionSquare_corner hA a).2
    refine ⟨z ≫ lift (𝟙 A.obj) (SSet.const b) ≫ P.hom,
      comp_mem_suspensionDiagrams hA hTs (hPc.1 b) hz, ?_, ⟨eqToIso (congrArg hoObj ?_)⟩⟩
    · exact Set.mem_of_eq_of_mem (ev₁ _ b) (hval (z.app _ (unitSquareVertex 0 0)) b)
    · rw [← ha]
      exact ev₁ _ b
  exact forall_mem hP Generation.isReplete_smallColimitClosure
    Generation.isClosedUnderSmallColimits_smallColimitClosure (fun v => hval v.1 v.2)
    (Generation.isPresentable_fullSubcomplex hTp.1 hTp.2.1 G hG)
    (Generation.isStableCategory_fullSubcomplex hTs hdes) x

end IsStableTensorProduct

end InfinityCat
