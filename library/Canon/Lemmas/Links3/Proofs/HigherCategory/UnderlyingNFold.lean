/-
Underlying n-fold Segal spaces by their universal property.
-/
import Canon.Bridge.Proofs.HigherCat.Completion.UnderlyingComparison
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent
import Canon.Other.Proofs.HigherCategory.SegalSpace.UnderlyingNFold
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Replacement

/-!
# Underlying n-fold Segal spaces by their universal property

The proofs describe the underlying `n`-fold Segal space of an `n`-uple Segal space `X` by its
universal property: a map `U ⟶ X` exhibits it when `U` is an `n`-fold Segal space and composition
with the map is a weak equivalence on maps out of every `n`-fold Segal space.  The official notion
is a construction, with a natural map to `X`.  For injectively fibrant diagrams a map out of an
`n`-fold Segal space has the universal property exactly when the construction takes it to a
levelwise weak equivalence, and so it does for diagrams over finite pointed sets.

## Main results

* `Published3.Links.UnderlyingFold.isUnderlyingNFold_iff`: the comparison for one space.
* `Published3.Links.UnderlyingFold.gammaIsUnderlyingNFold_iff`: the comparison for diagrams.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon (mapSpace IsInjectivelyFibrant)

namespace Published3.Links.UnderlyingFold

variable {n : ℕ} {U X : NUpleSimplicialSpace.{u} n} {ι : U ⟶ X}

/-- The construction takes the ends of a homotopy into an injectively fibrant diagram to levelwise
weak equivalences together. -/
theorem isWeakEquivalence_map_of_π₀_eq {A : NUpleSimplicialSpace.{u} n}
    (hX : IsInjectivelyFibrant X) {f g : A ⟶ X}
    (h : SSet.π₀.mk (mapSpace.ofHom f) = SSet.π₀.mk (mapSpace.ofHom g))
    (hg : ∀ K, HigherCat.IsWeakEquivalence (((underlyingSegal n).map g).app K))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((underlyingSegal n).map f).app K) := by
  obtain ⟨q, rfl, rfl⟩ := Canon.pathDiagram.exists_eval_eq_of_π₀_eq hX h
  have hev (e : Fin 2) := isWeakEquivalence_underlyingSegal_map_app n _ _
    (Canon.pathDiagram.eval X e) (Canon.pathDiagram.isInjectivelyFibrant hX).kanComplex_obj
    hX.kanComplex_obj (fun K => (isWeakEquivalence_iff _).1
      (Canon.pathDiagram.isLevelwiseWeakEquivalence_eval hX.kanComplex_obj e K)) K
  have h := hg K
  rw [Functor.map_comp, NatTrans.comp_app] at h ⊢
  exact (HigherCat.IsWeakEquivalence.of_comp_right (hev 1) h).comp (hev 0)

/-- The construction takes a map with the universal property to a levelwise weak equivalence. -/
theorem isWeakEquivalence_map_app (hι : Canon.MultiSimplicialSpace.IsUnderlyingNFold ι)
    (hX : IsNUpleSegal X) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((underlyingSegal n).map ι).app K) := by
  have kX := hι.fibrant_target.kanComplex_obj
  have kU := hι.fibrant_source.kanComplex_obj
  have sU : IsNFoldSegal U := isNFoldSegal_of_canon hι.isNFold
  obtain ⟨c', hc'⟩ := (hι.universal _ (canon_isNFoldSegalSpace
    (isNFoldSegal_underlyingSegal n X kX hX)
    (kanComplex_underlyingSegal_obj n X kX))).bijective_mapπ₀.2
      (SSet.π₀.mk (mapSpace.ofHom ((underlyingSegalCounit n).app X)))
  obtain ⟨φ, rfl⟩ := c'.mk_surjective
  obtain ⟨c, rfl⟩ := mapSpace.ofHom_surjective φ
  rw [SSet.mapπ₀_mk, mapSpace.postcomp_ofHom] at hc'
  have hb : SSet.π₀.mk (mapSpace.ofHom ((underlyingSegal n).map ι ≫ c)) =
      SSet.π₀.mk (mapSpace.ofHom ((underlyingSegalCounit n).app U)) := by
    refine (hι.universal _ (canon_isNFoldSegalSpace (isNFoldSegal_underlyingSegal n U kU sU.1)
      (kanComplex_underlyingSegal_obj n U kU))).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.postcomp_ofHom, mapSpace.postcomp_ofHom,
      Category.assoc, mapSpace.π₀_mk_ofHom_comp_left _ hc']
    exact congrArg (fun f => SSet.π₀.mk (mapSpace.ofHom f))
      ((underlyingSegalCounit n).naturality ι)
  have hU : HigherCat.IsWeakEquivalence (((underlyingSegal n).map ι).app K ≫ c.app K) :=
    forall_isWeakEquivalence_of_π₀_eq hι.fibrant_source hb.symm
      (isWeakEquivalence_underlyingSegalCounit_app_app n U kU sU.2) K
  have hc : HigherCat.IsWeakEquivalence
      (((underlyingSegal n).map c).app K ≫ ((underlyingSegal n).map ι).app K) := by
    rw [← NatTrans.comp_app, ← Functor.map_comp]
    exact isWeakEquivalence_map_of_π₀_eq hι.fibrant_target hc'
      (isWeakEquivalence_underlyingSegal_map_counit_app n X kX) K
  exact HigherCat.IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_comp_of_comp hc hU) hc

/-- **Underlying `n`-fold Segal spaces.** A map `ι : U ⟶ X` to an `n`-uple Segal space exhibits `U`
as its underlying `n`-fold Segal space exactly when `U` is an `n`-fold Segal space, the two are
injectively fibrant and the official construction takes `ι` to a levelwise weak equivalence. -/
theorem isUnderlyingNFold_iff (hX : IsNUpleSegal X) :
    Canon.MultiSimplicialSpace.IsUnderlyingNFold ι ↔
      IsNFoldSegal U ∧ IsInjectivelyFibrant U ∧ IsInjectivelyFibrant X ∧
        ∀ K, HigherCat.IsWeakEquivalence (((underlyingSegal n).map ι).app K) := by
  refine ⟨fun h => ⟨isNFoldSegal_of_canon h.isNFold, h.fibrant_source, h.fibrant_target,
    isWeakEquivalence_map_app h hX⟩, fun ⟨sU, fU, fX, h⟩ => ?_⟩
  have cU := canon_isNFoldSegalSpace sU fU.kanComplex_obj
  obtain ⟨V, κ, hκ⟩ := Canon.MultiSimplicialSpace.exists_underlying X fX
    ⟨fX.kanComplex_obj, fun i k => canon_isSegalSpace (hX i k)⟩
  obtain ⟨c', hc'⟩ := (hκ.universal U cU).bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom ι))
  obtain ⟨φ, rfl⟩ := c'.mk_surjective
  obtain ⟨c, rfl⟩ := mapSpace.ofHom_surjective φ
  rw [SSet.mapπ₀_mk, mapSpace.postcomp_ofHom] at hc'
  -- the comparison with a universal map is a levelwise weak equivalence
  have hc : Canon.IsLevelwiseWeakEquivalence c := fun K => by
    have h₁ := isWeakEquivalence_map_of_π₀_eq fX hc' h K
    rw [Functor.map_comp, NatTrans.comp_app] at h₁
    have hn := congrArg (fun t => NatTrans.app t K) ((underlyingSegalCounit n).naturality c)
    simp only [NatTrans.comp_app, Functor.id_map] at hn
    refine (isWeakEquivalence_iff _).2 (HigherCat.IsWeakEquivalence.of_comp_left
      (isWeakEquivalence_underlyingSegalCounit_app_app n U fU.kanComplex_obj sU.2 K) ?_)
    rw [← hn]
    exact (HigherCat.IsWeakEquivalence.of_comp_right (isWeakEquivalence_map_app hκ hX K) h₁).comp
      (isWeakEquivalence_underlyingSegalCounit_app_app n V hκ.fibrant_source.kanComplex_obj
        (isNFoldSegal_of_canon hκ.isNFold).2 K)
  refine ⟨cU, fU, fX, fun W hW => ?_⟩
  refine Canon.IsWeakEquivalence.congr_isHomotopic ?_
    (mapSpace.isHomotopic_postcomp_of_π₀_eq fX hc')
  rw [mapSpace.postcomp_comp]
  exact (mapSpace.isWeakEquivalence_postcomp_of_levelwise hc fU hκ.fibrant_source W).comp
    (hκ.universal W hW)

/-- **Underlying diagrams of `n`-fold Segal spaces.** A map of diagrams over finite pointed sets
exhibits the underlying diagram exactly when at each level its target is an `n`-uple Segal space,
its source an `n`-fold Segal space, the two are injectively fibrant and the official construction
takes it to a levelwise weak equivalence. -/
theorem gammaIsUnderlyingNFold_iff {U X : Canon.GammaSpace.{u} n} (ι : U ⟶ X) :
    Canon.GammaSpace.IsUnderlyingNFold ι ↔ ∀ m : ℕ, IsNUpleSegal (X.level m) ∧
      IsNFoldSegal (U.level m) ∧ IsInjectivelyFibrant (U.level m) ∧
      IsInjectivelyFibrant (X.level m) ∧ ∀ K, HigherCat.IsWeakEquivalence
        (((underlyingSegal n).map (Functor.whiskerLeft (Prod.sectR (Canon.SegalGamma.mk m)
          (Canon.MultiSimplex n)ᵒᵖ) ι)).app K) := by
  refine ⟨fun h m => ?_, fun h => ⟨fun m => ?_, fun m => ?_⟩⟩
  · have hX := isNUpleSegal_of_canon (h.isNUple m)
    exact ⟨hX, (isUnderlyingNFold_iff hX).1 (h.level m)⟩
  · obtain ⟨hX, -, -, fX, -⟩ := h m
    exact ⟨fX.kanComplex_obj, fun i k => canon_isSegalSpace (hX i k)⟩
  · exact (isUnderlyingNFold_iff (h m).1).2 (h m).2

end Published3.Links.UnderlyingFold
