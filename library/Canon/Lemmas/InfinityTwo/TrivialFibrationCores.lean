import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityTwo.CoreCompleteness
import Canon.Lemmas.SSet.Anodyne
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CommaGroupoid

/-!
# Isofibrations that are trivial fibrations on cores

A map of quasicategories is an equivalence when composition with it is a trivial fibration on the
cores of the maps from every simplicial set. For an isofibration to a space it is enough to know
this for the maps from the point and from the arrow.

## Main results

* `AdditionalLemmas.InfinityTwo.isEquivalence_of_rlp_coreMap`
* `AdditionalLemmas.InfinityTwo.rlp_of_rlp_coreMap`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory HigherCat
open InfinityCat (core coreMap IsEquivalence AreNaturallyEquivalent homVertexEquiv)

namespace AdditionalLemmas.InfinityTwo

variable {X Y : SSet.{u}} {p : X ⟶ Y}

/-- Two vertices with the same image under a trivial fibration of cores are equivalent. -/
theorem vertexIso_of_rlp_coreMap [Quasicategory X]
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp (coreMap p)) {a b : X _⦋0⦌}
    (h : p.app _ a = p.app _ b) : X.VertexIso a b := by
  let a' : (core X : SSet.{u}) _⦋0⦌ := ⟨a, vertex_mem_core _ _⟩
  let b' : (core X : SSet.{u}) _⦋0⦌ := ⟨b, vertex_mem_core _ _⟩
  have h' : (coreMap p).app _ a' = (coreMap p).app _ b' := Subtype.ext h
  obtain ⟨e⟩ := SSet.KanHomotopy.nonempty_edge_of_rlp _ hp (e₀ := a') (e₁ := b')
    ((Edge.id _).ofEq rfl h')
  exact (vertexIso_iff a' b').2 (SSet.π₀.sound e)

/-- A map of quasicategories is an equivalence when composition with it is a trivial fibration on
the cores of the maps out of every simplicial set. -/
theorem isEquivalence_of_rlp_coreMap [Quasicategory X] [Quasicategory Y]
    (h : ∀ A : SSet.{u}, (MorphismProperty.monomorphisms SSet.{u}).rlp (coreMap ((ihom A).map p))) :
    IsEquivalence p := by
  obtain ⟨s, hs⟩ := InfinityCat.exists_vertex_app_eq_of_rlp (h Y)
    ⟨homVertexEquiv Y Y (𝟙 Y), vertex_mem_core _ _⟩
  obtain ⟨s, rfl⟩ : ∃ t : Y ⟶ X, ⟨homVertexEquiv Y X t, vertex_mem_core _ _⟩ = s :=
    ⟨(homVertexEquiv Y X).symm s.1, Subtype.ext (Equiv.apply_symm_apply _ _)⟩
  have hs : s ≫ p = 𝟙 Y := (homVertexEquiv Y Y).injective (congrArg Subtype.val hs)
  refine ⟨inferInstance, inferInstance, s, ?_, hs ▸ InfinityCat.areNaturallyEquivalent_refl _⟩
  refine InfinityCat.areNaturallyEquivalent_iff_vertexIso.2 (vertexIso_of_rlp_coreMap (h X) ?_)
  change homVertexEquiv X Y (𝟙 X ≫ p) = homVertexEquiv X Y ((p ≫ s) ≫ p)
  rw [Category.assoc, hs, Category.comp_id, Category.id_comp]

/-- A map that is naturally equivalent to one that sends an edge to an invertible edge does so
too. -/
theorem isInvertibleEdge_of_areNaturallyEquivalent {K : SSet.{u}} [Quasicategory X] {f g : K ⟶ X}
    (h : AreNaturallyEquivalent f g) {e : K _⦋1⦌} (he : X.IsInvertibleEdge (f.app _ e)) :
    X.IsInvertibleEdge (g.app _ e) := by
  obtain ⟨H, H₀, H₁, hH⟩ := h
  have key := InfinityCat.MapEdge.edgeClass_component_natural H H₀ H₁ (Edge.mk' e)
  have hc : ∀ k, IsIso (SSet.edgeClass (InfinityCat.MapEdge.component H H₀ H₁ k)) := fun k => by
    refine (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ?_
    obtain ⟨I⟩ := (hH k).nonempty_invStruct
    exact ⟨I.ofEq rfl⟩
  have := hc (K.δ 1 e)
  have := hc (K.δ 0 e)
  have hf : IsIso (SSet.edgeClass ((Edge.mk' e).map f)) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 he
  refine (SSet.isInvertibleEdge_iff_isIso_homMk ((Edge.mk' e).map g)).2 ?_
  exact IsIso.of_isIso_fac_left key.symm

/-- An isofibration to a space is a trivial fibration when it is one on the cores and on the cores
of the arrows. -/
theorem rlp_of_rlp_coreMap (hp : InfinityCat.IsIsofibration p) [Y.KanComplex]
    (h₀ : (MorphismProperty.monomorphisms SSet.{u}).rlp (coreMap p))
    (h₁ : (MorphismProperty.monomorphisms SSet.{u}).rlp (coreMap ((ihom Δ[1]).map p))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
  have := hp.1
  have hX : ∀ e : X _⦋1⦌, X.IsInvertibleEdge e := fun e => by
    obtain ⟨x', e', ⟨I⟩, he'⟩ := hp.2.2.2 (X.δ 1 e) _ ((Edge.mk' e).map p)
      (InfinityCat.isInvertibleEdge_of_kanComplex _).nonempty_invStruct
    have h : AreNaturallyEquivalent (SSet.yonedaEquiv.symm e'.edge : Δ[1] ⟶ X)
        (SSet.yonedaEquiv.symm e) := by
      refine InfinityCat.areNaturallyEquivalent_iff_vertexIso.2 (vertexIso_of_rlp_coreMap h₁ ?_)
      change homVertexEquiv Δ[1] Y (SSet.yonedaEquiv.symm e'.edge ≫ p) =
        homVertexEquiv Δ[1] Y (SSet.yonedaEquiv.symm e ≫ p)
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, he']
      rfl
    have hv : ∀ e : X _⦋1⦌, (SSet.yonedaEquiv.symm e).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) = e :=
      fun e => (SSet.yonedaEquiv_comp _ _).symm.trans (by
        rw [Category.id_comp, Equiv.apply_symm_apply])
    have := isInvertibleEdge_of_areNaturallyEquivalent h (e := SSet.yonedaEquiv (𝟙 _))
    rw [hv, hv] at this
    exact this ⟨I.ofEq rfl⟩
  have : X.KanComplex := FieldTheoryResults.DefectTriple.kanComplex_of_core_eq_top fun _ s e =>
    (InfinityCat.isInvertibleEdge_iff_edge (Edge.mk' _)).2 (hX _)
  exact (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk (coreSelfIso X) (coreSelfIso Y))).2 h₀

end AdditionalLemmas.InfinityTwo
