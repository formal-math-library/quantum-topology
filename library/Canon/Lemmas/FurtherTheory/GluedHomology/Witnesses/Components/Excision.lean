import Canon.Lemmas.FurtherTheory.GluedHomology.DiscLike
import Canon.Lemmas.FurtherTheory.GluedHomology.Model.OpenDisks
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.Components.Functor
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.Components.LabelledPoints
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.DiscLike

/-!
# Excision for the functor of a commutative monoid

For a commutative monoid `A` and a collar-gluing of a manifold `M` of a class, the sets of finitely
supported functions to `A` on the components of the preimages of the disc-like sets have the set
`π₀ M →₀ A` for colimit.  This is the relative tensor product of the commutative monoids of the two
pieces over that of the collar.

## Main results

* `FurtherTheory.GluedHomology.nonempty_isColimit_components`: a cocone of embeddings that the
  functor of a commutative monoid sends to a colimit cocone of sets.
* `FurtherTheory.GluedHomology.isExcisive_ofMonoid`: ⊗-excision.
-/

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat Topology FactorizationHomology Set

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{0} n} (A : Type) [AddCommMonoid A]

section Cocone

variable {J : Type 1} [Category.{0} J] {G : J ⥤ Mfld P} (c : Limits.Cocone G)

/-- Let a diagram of embeddings in a manifold `M` be such that every finite set of points of `M`
lies in one of the images, and, if it lies in two of them, in that of an object with a morphism to
both.  Then the values of the functor of a commutative monoid on the diagram have its value at `M`
for colimit. -/
theorem nonempty_isColimit_components
    (hM : ∀ S : Set c.pt, S.Finite → ∃ j, S ⊆ range (c.ι.app j).1)
    (hJ : ∀ (i j : J) (S : Set c.pt), S.Finite → S ⊆ range (c.ι.app i).1 →
      S ⊆ range (c.ι.app j).1 → ∃ k, Nonempty (k ⟶ i) ∧ Nonempty (k ⟶ j) ∧
        S ⊆ range (c.ι.app k).1) :
    Nonempty (Limits.IsColimit ((Mfld.components P ⋙ finsuppFunctor A).mapCocone c)) := by
  refine ⟨Limits.IsColimit.ofExistsUnique fun s => ?_⟩
  have hw : ∀ {k i : J} (a : k ⟶ i) (x : G.obj k), (c.ι.app i).1 ((G.map a).1 x) =
      (c.ι.app k).1 x := fun a x => congrArg (fun g => g.1 x) (c.w a)
  have hs : ∀ {k i : J} (a : k ⟶ i) (t : ConnectedComponents (G.obj k) →₀ A),
      s.ι.app i (Finsupp.mapDomain (G.map a).1.continuous.connectedComponentsMap t) =
        s.ι.app k t := fun a t => congrArg (fun g => g t) (s.w a)
  have hφ : ∀ j, IsOpenEmbedding (c.ι.app j).1 := fun j => Mfld.Hom.isOpenEmbedding (c.ι.app j)
  obtain ⟨F, hF, huniq⟩ := existsUnique_components_desc hφ
    (fun j => Mfld.exists_isPreconnected_mem_nhds (G.obj j)) hM
    (fun j => s.ι.app j) (fun i j S hS hi hj => by
      obtain ⟨k, ⟨a⟩, ⟨b⟩, hk⟩ := hJ i j S hS hi hj
      exact ⟨k, (G.map a).1, (G.map b).1, hk, hw a, hw b, hs a, hs b⟩)
  refine ⟨↾F, fun j => ConcreteCategory.hom_ext _ _ fun t => hF j t, fun F' hF' => ?_⟩
  refine ConcreteCategory.hom_ext _ _ fun t => congrFun (huniq (fun t => F' t) fun j t => ?_) t
  exact congrArg (fun g => g t) (hF' j)

/-- A colimit of the values of the functor of a commutative monoid is a colimit in the underlying
∞-category of sets with the cartesian product. -/
theorem exists_isColimitCocone_ofMonoid
    (hc : Nonempty (Limits.IsColimit ((Mfld.components P ⋙ finsuppFunctor A).mapCocone c))) :
    ∃ (h : nerve J ⊗ Δ[1] ⟶ (underlying TypeProd.proj : SSet.{1}))
      (x : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌),
      h ≫ (underlying TypeProd.proj).ι = nerveCocone c ≫ MfldOp.ofNerve P ≫ ofMonoid P A ∧
        IsColimitCocone h x := by
  refine ⟨nerveCocone ((Mfld.components P ⋙ finsuppFunctor A).mapCocone c) ≫
    TypeProd.underlyingIso.hom, _, ?_,
    ((isColimitCocone_nerveCocone_iff _).2 hc).comp_iso TypeProd.underlyingIso⟩
  rw [ofNerve_comp_ofMonoid, Category.assoc, TypeProd.underlyingIso_hom_ι,
    nerveCocone_comp_nerveMap, nerveCocone_comp_nerveMap]
  rfl

end Cocone

variable (P) in
/-- **Excision for a commutative monoid.**  The functor `M ↦ (π₀ M →₀ A)` of a commutative monoid
`A` satisfies ⊗-excision, with values in sets with the cartesian product. -/
theorem isExcisive_ofMonoid : IsExcisive P TypeProd.proj (ofMonoid P A) := by
  refine ⟨isSymMonFunctor_ofMonoid P A, fun M f hf h₁ h₂ h₀ =>
    exists_isColimitCocone_ofMonoid A _ (nonempty_isColimit_components A _ (fun S hS => ?_)
      fun U V S _ hU hV => ?_)⟩
  · obtain ⟨U, hU, hSU⟩ := exists_isDiscLike_of_finite hf.2.1 hS
    exact ⟨⟨U, hU, P.preimage_discLike hf h₁ h₂ h₀ hU⟩, fun x hx => ⟨⟨x, hSU hx⟩, rfl⟩⟩
  · have hUV := isDiscLike_inter U.down.2.1 V.down.2.1
    refine ⟨⟨_, hUV, P.preimage_discLike hf h₁ h₂ h₀ hUV⟩, ⟨⟨⟨inter_subset_left⟩⟩⟩,
      ⟨⟨⟨inter_subset_right⟩⟩⟩, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := hU hx
    obtain ⟨z, hz⟩ := hV hx
    exact ⟨⟨y.1, y.2, by rw [show y.1 = z.1 from hz.symm]; exact z.2⟩, rfl⟩

end FurtherTheory.GluedHomology
