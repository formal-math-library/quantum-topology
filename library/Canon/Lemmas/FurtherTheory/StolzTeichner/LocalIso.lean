import Canon.Lemmas.FurtherTheory.StolzTeichner.Quotient

/-!
# Open subsets of supermanifolds with complex functions

A space with a sheaf of superalgebras that is locally isomorphic to a supermanifold is locally
trivial.  In particular the open subsets of a supermanifold are supermanifolds.

## Main definitions

* `FurtherTheory.CSManifold.sub M U`: the open subset `U` of `M`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open Supermanifold (chartPreimage chartPreimage_mono)

/-- An open subset of an open subset. -/
def subImage {X : Type*} [TopologicalSpace X] {U : Opens X} (V : Opens U) : Opens X :=
  ⟨Subtype.val '' (V : Set U), U.2.isOpenMap_subtype_val _ V.2⟩

theorem subImage_mono {X : Type*} [TopologicalSpace X] {U : Opens X} {V V' : Opens U} (h : V ≤ V') :
    subImage V ≤ subImage V' :=
  Set.image_mono h

/-- Restriction between equal open sets is an isomorphism. -/
def CSManifold.restrictEquiv (M : CSManifold.{u}) {U V : Opens M.space} (h : U = V) :
    M.functions V ≃ₐ[ℂ] M.functions U :=
  AlgEquiv.ofAlgHom (M.restrict h.le).toAlgHom (M.restrict h.ge).toAlgHom
    (AlgHom.ext fun a => (M.restrict_restrict _ _ a).trans (M.restrict_refl _ a))
    (AlgHom.ext fun a => (M.restrict_restrict _ _ a).trans (M.restrict_refl _ a))

/-- A trivialisation is carried over by an isomorphism of the functions on open sets. -/
theorem SuperTrivialization.exists_of_isOpenEmbedding {M : CSManifold.{u}} {p q : ℕ}
    (t : M.Trivialization p q) {X : Type u} [TopologicalSpace X]
    {functions : Opens X → ComplexSuperalgebra.{u}}
    {restrict : ∀ {U V : Opens X}, U ≤ V → ComplexSuperalgebra.Hom (functions V) (functions U)}
    {D : Opens M.space} {e : D → X} (he : Topology.IsOpenEmbedding e)
    (φ : ∀ V : Opens X, (V : Set X) ⊆ range e →
      functions V ≃ₐ[ℂ] M.functions (subImage (Opens.comap ⟨e, he.continuous⟩ V)))
    (hφ : ∀ V hV a, φ V hV ((functions V).parity a) = (M.functions _).parity (φ V hV a))
    (hφ' : ∀ V V' (h : V ≤ V') hV' a, φ V (subset_trans h hV') (restrict h a) =
      M.restrict (subImage_mono fun _ hx => h hx) (φ V' hV' a))
    {m : M.space} (hm : m ∈ t.domain) (hm' : m ∈ D) :
    ∃ t' : SuperTrivialization functions restrict p q, e ⟨m, hm'⟩ ∈ t'.domain := by
  let f : (t.domain ⊓ D : Opens M.space) → X := fun x => e ⟨x.1, x.2.2⟩
  let g : (t.domain ⊓ D : Opens M.space) → EuclideanSpace ℝ (Fin p) := fun x =>
    (t.chart ⟨x.1, x.2.1⟩).1
  have hf : Topology.IsOpenEmbedding f := he.comp (Opens.isOpenEmbedding_of_le inf_le_right)
  have hg : Topology.IsOpenEmbedding g := t.image.isOpenEmbedding'.comp
    (t.chart.isOpenEmbedding.comp (Opens.isOpenEmbedding_of_le inf_le_left))
  let W : Opens X := ⟨range f, hf.isOpen_range⟩
  let I : Opens (EuclideanSpace ℝ (Fin p)) := ⟨range g, hg.isOpen_range⟩
  let c : W ≃ₜ I := hf.toIsEmbedding.toHomeomorph.symm.trans hg.toIsEmbedding.toHomeomorph
  have hc : ∀ x, c ⟨f x, x, rfl⟩ = ⟨g x, x, rfl⟩ := fun x =>
    congrArg hg.toIsEmbedding.toHomeomorph (hf.toIsEmbedding.toHomeomorph.symm_apply_apply x)
  have hW : ∀ V, (chartPreimage c V : Set X) ⊆ range e := by
    rintro V _ ⟨⟨_, x, rfl⟩, -, rfl⟩
    exact mem_range_self _
  have hV : ∀ V ≤ I, chartPreimage t.chart V =
      subImage (Opens.comap ⟨e, he.continuous⟩ (chartPreimage c V)) := fun V hV => by
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx⟩ := hV hy
      obtain rfl : (⟨x.1, x.2.1⟩ : t.domain) = y := t.chart.injective (Subtype.ext hx)
      exact ⟨⟨x.1, x.2.2⟩, ⟨⟨f x, x, rfl⟩, by rw [mem_preimage, hc]; exact hy, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨⟨_, x, rfl⟩, hx, hxy⟩, rfl⟩
      obtain rfl : (⟨x.1, x.2.2⟩ : D) = y := he.injective hxy
      rw [mem_preimage, hc] at hx
      exact ⟨⟨x.1, x.2.1⟩, hx, rfl⟩
  have hI : ∀ V ≤ I, V ≤ t.image := fun V hV y hy => by
    obtain ⟨x, rfl⟩ := hV hy
    exact (t.chart ⟨x.1, x.2.1⟩).2
  exact ⟨{
    domain := W
    image := I
    chart := c
    triv := fun V h => (φ _ (hW V)).trans ((M.restrictEquiv (hV V h)).trans (t.triv V (hI V h)))
    triv_parity := fun V h a x => by
      refine Eq.trans ?_ (t.triv_parity V (hI V h) _ x)
      exact congrArg (fun b => (t.triv V (hI V h) b).1 x) ((congrArg (M.restrict (hV V h).le)
        (hφ _ (hW V) a)).trans ((M.restrict (hV V h).le).map_parity _))
    triv_restrict := fun V V' h h' a x => by
      refine Eq.trans ?_ (t.triv_restrict V V' h (hI V' h') _ x)
      refine congrArg (fun b => (t.triv V (hI V (h.trans h')) b).1 x) ?_
      refine (congrArg (M.restrict (hV V (h.trans h')).le)
        (hφ' _ _ (chartPreimage_mono c h) (hW V') a)).trans ?_
      exact (M.restrict_restrict _ _ _).trans (M.restrict_restrict _ _ _).symm }, ⟨m, hm, hm'⟩, rfl⟩

theorem subImage_inf_le {X : Type*} [TopologicalSpace X] {U : Opens X} (V V' : Opens U) :
    subImage V ⊓ subImage V' ≤ subImage (V ⊓ V') := by
  rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, h⟩⟩
  obtain rfl := Subtype.ext h
  exact ⟨y, ⟨hx, hy⟩, rfl⟩

namespace CSManifold

/-- An open subset of a supermanifold. -/
abbrev sub (M : CSManifold.{u}) (U : Opens M.space) : CSManifold.{u} where
  space := U
  functions V := M.functions (subImage V)
  restrict h := M.restrict (subImage_mono h)
  restrict_refl _ a := M.restrict_refl _ a
  restrict_restrict _ _ a := M.restrict_restrict _ _ a
  glue V s hs := existsUnique_glue (fun i => subImage_mono (le_iSup V i))
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact (Opens.mem_iSup.1 hx).imp fun i hi => ⟨x, hi, rfl⟩) s fun i j => by
        have h := congrArg (M.restrict (subImage_inf_le (V i) (V j))) (hs i j)
        rwa [M.restrict_restrict, M.restrict_restrict] at h
  t2Space := inferInstanceAs (T2Space U)
  secondCountable := inferInstanceAs (SecondCountableTopology U)
  evenDim := M.evenDim
  oddDim := M.oddDim
  locallyTrivial x := by
    obtain ⟨t, ht⟩ := M.locallyTrivial x.1
    exact t.exists_of_isOpenEmbedding (D := U) .id
      (fun V _ => AlgEquiv.refl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ht x.2

end CSManifold

end FurtherTheory

end
