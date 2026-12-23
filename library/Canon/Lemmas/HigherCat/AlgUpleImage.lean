import Canon.HigherCat.AlgUple

/-!
# Uple spaces of composite algebras inside a larger simplicial set

When the total space of `q` is a simplicial subset `S` of a simplicial set `P`, an uple space
that embeds in the uple space of all maps to `P`, with image the spaces of chains of composite
algebras of `q`, is the uple space of composite algebras of `q`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace HigherCat

variable {n : ℕ}

/-- The internal hom out of a simplicial set preserves monomorphisms. -/
theorem mono_ihom_map (A : SSet.{u}) {X Z : SSet.{u}} (f : X ⟶ Z) [Mono f] :
    Mono ((ihom A).map f) := by
  have : Limits.PreservesLimitsOfSize.{0, 0} (ihom A) :=
    (ihom.adjunction A).rightAdjoint_preservesLimits
  infer_instance

/-- The map between the uple spaces of all maps induced by a monomorphism of simplicial sets
is a monomorphism at every level. -/
theorem mono_algAmbient_map_app {P Q : SSet.{u}} (f : P ⟶ Q) [Mono f]
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : Mono (((algAmbient n).map f).app K) := by
  have := mono_ihom_map (NDelta.over.{u} ((initFunctor n).obj K.unop)) f
  exact mono_ihom_map (stdSimplex.{u}.obj (K.unop (Fin.last n))) _

/-- Two simplicial subsets with the same image under a monomorphism are equal. -/
theorem Subcomplex.eq_of_image_eq {X Z : SSet.{u}} (f : X ⟶ Z) [Mono f] {A B : X.Subcomplex}
    (h : A.image f = B.image f) : A = B := by
  have key : ∀ A B : X.Subcomplex, A.image f = B.image f → A ≤ B := by
    intro A B h Δ x hx
    have hx' : f.app Δ x ∈ (B.image f).obj Δ := h ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hx'
    have hinj : Function.Injective (f.app Δ) :=
      (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance Δ)
    rwa [← hinj hxy]
  exact le_antisymm (key A B h) (key B A h.symm)

/-- Let `S` be a simplicial subset of `P` and `q` a map from `S` to the base.  A map from an
uple space `Y` to the uple space of all maps to `P` that is injective at every level, and
whose image at each level is the image of the space of chains of composite algebras of `q`,
exhibits `Y` as the uple space of composite algebras of `q`. -/
theorem isAlgUple_of_range_eq_image {P : SSet.{u}} (S : P.Subcomplex)
    (q : (S : SSet.{u}) ⟶ NDelta.{u} n) {Y : NUpleSimplicialSpace.{u} (n + 1)}
    (ι : Y ⟶ (algAmbient n).obj P)
    (h : ∀ K : Fin (n + 1) → SimplexCategory, Mono (ι.app (op K)) ∧
      Subcomplex.range (ι.app (op K)) =
        (algLevel q ((initFunctor n).obj K) (K (Fin.last n))).image
          (((algAmbient n).map S.ι).app (op K))) :
    IsAlgUple q Y := by
  have hm : ∀ K, Mono (((algAmbient n).map S.ι).app K) := fun K =>
    mono_algAmbient_map_app S.ι K
  have hle : ∀ K : (Fin (n + 1) → SimplexCategory)ᵒᵖ, Subcomplex.range (ι.app K) ≤
      Subcomplex.range (((algAmbient n).map S.ι).app K) := by
    rintro ⟨K⟩
    rw [(h K).2]
    exact Subcomplex.image_le_range _ _
  have key : ∀ K, ∃ g : Y.obj K ⟶ ((algAmbient n).obj (S : SSet.{u})).obj K,
      g ≫ ((algAmbient n).map S.ι).app K = ι.app K := by
    intro K
    have h1 : inv (Subcomplex.toRange (((algAmbient n).map S.ι).app K)) ≫
        ((algAmbient n).map S.ι).app K = (Subcomplex.range _).ι := by
      rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
    exact ⟨Subcomplex.lift (ι.app K) (hle K) ≫
      inv (Subcomplex.toRange (((algAmbient n).map S.ι).app K)),
      by rw [Category.assoc, h1, Subcomplex.lift_ι]⟩
  choose ι' hι' using key
  refine ⟨{ app := ι', naturality := ?_ }, fun K => ⟨?_, ?_⟩⟩
  · intro K K' f
    have := hm K'
    rw [← cancel_mono (((algAmbient n).map S.ι).app K'), Category.assoc, Category.assoc, hι',
      ((algAmbient n).map S.ι).naturality f, ← Category.assoc, hι', ι.naturality]
  · have := (h K).1
    exact mono_of_mono_fac (hι' (op K))
  · have := hm (op K)
    refine Subcomplex.eq_of_image_eq (((algAmbient n).map S.ι).app (op K)) ?_
    rw [← Subcomplex.range_comp]
    exact (congrArg Subcomplex.range (hι' (op K))).trans (h K).2

end HigherCat
