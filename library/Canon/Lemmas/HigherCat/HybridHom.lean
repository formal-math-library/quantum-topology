import Canon.HigherCat.ArrowSpace
import Canon.HigherCat.Hybrid
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.HybridDiscrete
import Canon.Lemmas.HigherCat.PathArrow

/-!
# The discreteness condition for spaces of arrows

The homotopy fibre, over a point, of a map from a constant diagram of discrete spaces to a
constant diagram of spaces with only constant paths is a constant diagram of discrete spaces.
Homotopy fibres of Kan complexes are invariant under weak homotopy equivalences, so the
homotopy fibre of a map between diagrams of Kan complexes that are levelwise weakly equivalent
to constant diagrams of discrete spaces is again of this kind. Hence the discreteness condition
at a place of an (n+1)-uple simplicial space with Kan levels passes to its spaces of arrows, at
the place before.

## Main results

* `HigherCat.exists_hoPullbackFunctor_iso_const_discrete`: homotopy fibres of constant discrete
  diagrams.
* `HigherCat.SatisfiesSC.hoPullbackFunctor`: the discreteness condition for levelwise homotopy
  fibres.
* `HigherCat.SatisfiesSC.homSpace`: the discreteness condition for spaces of arrows.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {n : ℕ}

/-- All components of a map between constant n-uple simplicial spaces are equal. -/
theorem const_natTrans_app_eq {A B : SSet.{u}}
    (α : NUpleSimplicialSpace.const n A ⟶ NUpleSimplicialSpace.const n B)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : α.app K = α.app (op (zeroIndex n)) := by
  have h := α.naturality (toZero K.unop).op
  exact ((Category.id_comp _).symm.trans h).trans (Category.comp_id _)

/-- Homotopy fibres of constant discrete diagrams. Let `f : F ⟶ H` be a map of n-uple simplicial
spaces and `g` a map from the constant diagram on the point to `H`. If `F` is isomorphic to a
constant diagram at a discrete simplicial set and `H` to a constant diagram at a simplicial set
with only constant paths, then the levelwise homotopy fibre of `f` over `g` is isomorphic to a
constant diagram at a discrete simplicial set. -/
theorem exists_hoPullbackFunctor_iso_const_discrete {F H : NUpleSimplicialSpace.{u} n}
    (f : F ⟶ H) (g : NUpleSimplicialSpace.const n (Δ[0] : SSet.{u}) ⟶ H) {S : Type u}
    {Z : SSet.{u}} (hZ : HasConstantPaths Z)
    (eF : F ≅ NUpleSimplicialSpace.const n (discrete.obj S))
    (eH : H ≅ NUpleSimplicialSpace.const n Z) :
    ∃ T : Type u, Nonempty
      (hoPullbackFunctor f g ≅ NUpleSimplicialSpace.const n (discrete.obj T)) := by
  let α : NUpleSimplicialSpace.const n (discrete.obj S) ⟶ NUpleSimplicialSpace.const n Z :=
    eF.inv ≫ f ≫ eH.hom
  let β : NUpleSimplicialSpace.const n (Δ[0] : SSet.{u}) ⟶ NUpleSimplicialSpace.const n Z :=
    g ≫ eH.hom
  have hα : ∀ K, f.app K ≫ eH.hom.app K =
      eF.hom.app K ≫ α.app (op (zeroIndex n)) := fun K => by
    rw [← const_natTrans_app_eq α K]
    simp [α]
  have hβ : ∀ K, g.app K ≫ eH.hom.app K = 𝟙 _ ≫ β.app (op (zeroIndex n)) := fun K => by
    rw [← const_natTrans_app_eq β K]
    simp [β]
  have hi : ∀ K, IsIso (hoPullback.map (eF.hom.app K) (𝟙 _) (eH.hom.app K) (hα K) (hβ K)) :=
    fun K => hoPullback.isIso_map _ _ _ _ _
  refine ⟨discreteFibre (α.app (op (zeroIndex n))) (β.app (op (zeroIndex n))),
    ⟨NatIso.ofComponents (fun K => @asIso _ _ _ _ _ (hi K) ≪≫
      discreteFibreIso hZ (α.app (op (zeroIndex n))) (β.app (op (zeroIndex n)))) ?_⟩⟩
  intro K K' φ
  have e : hoPullback.map (F.map φ) (𝟙 _) (H.map φ) (f.naturality φ).symm
        (g.naturality φ).symm ≫
      hoPullback.map (eF.hom.app K') (𝟙 _) (eH.hom.app K') (hα K') (hβ K') =
      hoPullback.map (eF.hom.app K) (𝟙 _) (eH.hom.app K) (hα K) (hβ K) := by
    rw [hoPullback.map_comp]
    congr 1
    · exact (eF.hom.naturality φ).trans (Category.comp_id _)
    · exact (eH.hom.naturality φ).trans (Category.comp_id _)
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans (Category.comp_id _).symm

/-- The product of two discrete simplicial sets is the discrete simplicial set on the product. -/
def discreteTensorIso (S T : Type u) : discrete.obj S ⊗ discrete.obj T ≅ discrete.obj (S × T) :=
  NatIso.ofComponents fun _ => Iso.refl _

/-- The discreteness condition at a place passes to levelwise products of diagrams of Kan
complexes. -/
theorem SatisfiesSC.tensor {A B : NUpleSimplicialSpace.{u} n} {j : Fin n}
    (hAK : ∀ x, SSet.KanComplex (A.obj x)) (hBK : ∀ x, SSet.KanComplex (B.obj x))
    (hA : SatisfiesSC A j) (hB : SatisfiesSC B j) : SatisfiesSC (A ⊗ B) j := by
  intro k
  obtain ⟨S, αA, hαA⟩ := hA k
  obtain ⟨T, αB, hαB⟩ := hB k
  refine ⟨S × T, ⟨fun K => (αA.app K ⊗ₘ αB.app K) ≫ (discreteTensorIso S T).hom, fun K K' φ => ?_⟩,
    fun K => ?_⟩
  · have h₁ := αA.naturality φ
    have h₂ := αB.naturality φ
    refine Eq.trans ?_ (Category.comp_id _).symm
    change (A.map _ ⊗ₘ B.map _) ≫ (αA.app _ ⊗ₘ αB.app _) ≫ _ = (αA.app _ ⊗ₘ αB.app _) ≫ _
    rw [← Category.assoc, tensorHom_comp_tensorHom]
    exact congrArg₂ (fun a b => (a ⊗ₘ b) ≫ (discreteTensorIso S T).hom)
      (h₁.trans (Category.comp_id _)) (h₂.trans (Category.comp_id _))
  · have : SSet.KanComplex (((freezeFunctor j k).op ⋙ A).obj K) :=
      hAK ((freezeFunctor j k).op.obj K)
    have : SSet.KanComplex (((freezeFunctor j k).op ⋙ B).obj K) :=
      hBK ((freezeFunctor j k).op.obj K)
    have : SSet.KanComplex ((NUpleSimplicialSpace.const n (discrete.obj S)).obj K) :=
      discrete_kanComplex S
    have : SSet.KanComplex ((NUpleSimplicialSpace.const n (discrete.obj T)).obj K) :=
      discrete_kanComplex T
    exact (isWeakEquivalence_tensorHom_of_kanComplex (hαA K) (hαB K)).comp
      (isWeakEquivalence_of_isIso _)

/-- The discreteness condition for levelwise homotopy fibres: if two n-uple simplicial spaces
`F` and `H` with Kan levels satisfy the discreteness condition at the place `j`, then so does
the levelwise homotopy fibre of a map `f : F ⟶ H` over a map `g` from the constant diagram on
the point. -/
theorem SatisfiesSC.hoPullbackFunctor {F H : NUpleSimplicialSpace.{u} n} {j : Fin n}
    (f : F ⟶ H) (g : NUpleSimplicialSpace.const n (Δ[0] : SSet.{u}) ⟶ H)
    (hFK : ∀ x, SSet.KanComplex (F.obj x)) (hHK : ∀ x, SSet.KanComplex (H.obj x))
    (hF : SatisfiesSC F j) (hH : SatisfiesSC H j) :
    SatisfiesSC (hoPullbackFunctor f g) j := by
  intro k
  obtain ⟨S, αF, hαF⟩ := hF k
  obtain ⟨T, αH, hαH⟩ := hH k
  let f' : (freezeFunctor j k).op ⋙ F ⟶ (freezeFunctor j k).op ⋙ H :=
    Functor.whiskerLeft (freezeFunctor j k).op f
  let g' : NUpleSimplicialSpace.const n (Δ[0] : SSet.{u}) ⟶ (freezeFunctor j k).op ⋙ H :=
    Functor.whiskerLeft (freezeFunctor j k).op g
  obtain ⟨c, hc⟩ := exists_comp_eq_discrete (hαF (op (zeroIndex n)))
    (f'.app (op (zeroIndex n)) ≫ αH.app (op (zeroIndex n)))
  let c' : NUpleSimplicialSpace.const n (discrete.obj S) ⟶
      NUpleSimplicialSpace.const n (discrete.obj T) := (Functor.const _).map c
  have h₁ : f' ≫ αH = αF ≫ c' := by
    ext K : 2
    induction K using Opposite.rec with | _ K
    have hd : IsWeakEquivalence (((freezeFunctor j k).op ⋙ F).map (toZero K).op) :=
      hF.isWeakEquivalence_map k (toZero K)
    refine discrete_hom_ext_of_surjective (T := T) hd.bijective_mapπ₀.2 ?_
    have e₁ : ((freezeFunctor j k).op ⋙ F).map (toZero K).op ≫ αF.app (op K) =
        αF.app (op (zeroIndex n)) := (αF.naturality (toZero K).op).trans (Category.comp_id _)
    have e₂ : ((freezeFunctor j k).op ⋙ H).map (toZero K).op ≫ αH.app (op K) =
        αH.app (op (zeroIndex n)) := (αH.naturality (toZero K).op).trans (Category.comp_id _)
    have e₃ : ((freezeFunctor j k).op ⋙ F).map (toZero K).op ≫ f'.app (op K) =
        f'.app (op (zeroIndex n)) ≫ ((freezeFunctor j k).op ⋙ H).map (toZero K).op :=
      f'.naturality (toZero K).op
    change ((freezeFunctor j k).op ⋙ F).map (toZero K).op ≫ f'.app (op K) ≫ αH.app (op K) =
      ((freezeFunctor j k).op ⋙ F).map (toZero K).op ≫ αF.app (op K) ≫ c
    rw [← Category.assoc, e₃, Category.assoc, e₂, ← Category.assoc, e₁, hc]
  obtain ⟨T', ⟨e⟩⟩ := exists_hoPullbackFunctor_iso_const_discrete c' (g' ≫ αH)
    (hasConstantPaths_discrete T) (Iso.refl _) (Iso.refl _)
  refine ⟨T', hoPullbackFunctor.map (f := f') (g := g') (f' := c') (g' := g' ≫ αH) αF (𝟙 _) αH
    h₁ (Category.id_comp _).symm ≫ e.hom, fun K => ?_⟩
  have : SSet.KanComplex (((freezeFunctor j k).op ⋙ F).obj K) :=
    hFK ((freezeFunctor j k).op.obj K)
  have : SSet.KanComplex (((freezeFunctor j k).op ⋙ H).obj K) :=
    hHK ((freezeFunctor j k).op.obj K)
  have : SSet.KanComplex ((NUpleSimplicialSpace.const n (discrete.obj S)).obj K) :=
    discrete_kanComplex S
  have : SSet.KanComplex ((NUpleSimplicialSpace.const n (discrete.obj T)).obj K) :=
    discrete_kanComplex T
  have : SSet.KanComplex ((NUpleSimplicialSpace.const n (Δ[0] : SSet.{u})).obj K) :=
    kanComplex_stdSimplex_zero
  have hw : IsWeakEquivalence (hoPullback.map (f := f'.app K) (g := g'.app K) (f' := c'.app K)
      (g' := (g' ≫ αH).app K) (αF.app K) (𝟙 _) (αH.app K)
      (by rw [← NatTrans.comp_app, h₁, NatTrans.comp_app])
      (by rw [NatTrans.comp_app]; exact (Category.id_comp _).symm)) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hαF K) (isWeakEquivalence_id _)
      (hαH K) _ _
  exact hw.comp (isWeakEquivalence_of_isIso (e.app K).hom)

end HigherCat
