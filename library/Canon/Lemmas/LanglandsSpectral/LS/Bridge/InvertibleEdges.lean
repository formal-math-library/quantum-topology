import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.LanglandsSpectral.LS.ModelLifts

/-!
# Edges over invertible edges

In a left fibration an edge over an invertible edge is invertible, so conjugation by two such
edges carries the edges over an edge to the edges over its conjugate, on classes.

## Main results

* `LanglandsSpectral.isIso_edgeClass_of_map`;
* `LanglandsSpectral.exists_edge_conj`, `LanglandsSpectral.exists_edge_conj_left`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

variable {X B : SSet.{u}} {p : X ⟶ B} [Quasicategory X] [Quasicategory B]
  (hp : SSet.leftFibrations p)

include hp

/-- An edge over an edge with invertible class has invertible class. -/
theorem isIso_edgeClass_of_map {x y : X _⦋0⦌} {u v : B _⦋0⦌} (g : Edge x y) (b : Edge u v)
    (hg : p.app _ g.edge = b.edge) (hb : IsIso (edgeClass b)) : IsIso (edgeClass g) := by
  refine (isInvertibleEdge_iff_isIso_class g).1 ((isInvertibleEdge_iff_edge g).2
    (hp.isInvertibleEdge_of_map ?_))
  rw [hg]
  exact (isInvertibleEdge_iff_edge b).1 ((isInvertibleEdge_iff_isIso_class b).2 hb)

variable {x y x' y' : X _⦋0⦌} {u v u' v' : B _⦋0⦌}
  (g : Edge x y) (g' : Edge x' y') (b : Edge u v) (b' : Edge u' v')
  (hg : p.app _ g.edge = b.edge) (hg' : p.app _ g'.edge = b'.edge)

include hg hg'

/-- **Conjugation**: an edge between the starts gives one between the ends. -/
theorem exists_edge_conj (hb : IsIso (edgeClass b)) (f : Edge x x') (a : Edge u u')
    (a' : Edge v v') (hf : p.app _ f.edge = a.edge)
    (h : edgeClass b ≫ edgeClass a' = edgeClass a ≫ edgeClass b') :
    ∃ f' : Edge y y', p.app _ f'.edge = a'.edge ∧
      edgeClass g ≫ edgeClass f' = edgeClass f ≫ edgeClass g' := by
  obtain rfl : p.app _ x = u := (g.map p).src_eq.symm.trans
    ((congrArg (B.δ 1) hg).trans b.src_eq)
  obtain rfl : p.app _ y = v := (g.map p).tgt_eq.symm.trans
    ((congrArg (B.δ 0) hg).trans b.tgt_eq)
  obtain rfl : p.app _ x' = u' := (g'.map p).src_eq.symm.trans
    ((congrArg (B.δ 1) hg').trans b'.src_eq)
  obtain rfl : p.app _ y' = v' := (g'.map p).tgt_eq.symm.trans
    ((congrArg (B.δ 0) hg').trans b'.tgt_eq)
  obtain rfl : g.map p = b := Edge.ext hg
  obtain rfl : g'.map p = b' := Edge.ext hg'
  obtain rfl : f.map p = a := Edge.ext hf
  obtain ⟨i, hi₁, hi₂⟩ := (isIso_edgeClass_of_map hp g (g.map p) rfl hb).out
  obtain ⟨f', hf', hc⟩ := exists_edge_of_imageClass hp
    (i ≫ edgeClass f ≫ edgeClass g') a' (by
      refine (cancel_epi (edgeClass (g.map p))).1 (Eq.trans ?_ h.symm)
      show imageClass p (edgeClass g) ≫ _ = imageClass p (edgeClass f) ≫ imageClass p (edgeClass g')
      refine (imageClass_comp p _ _).symm.trans ((congrArg (imageClass p) ?_).trans
        (imageClass_comp p _ _))
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hi₁)).trans (Category.id_comp _))
  exact ⟨f', hf', (congrArg (edgeClass g ≫ ·) hc).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hi₁)).trans (Category.id_comp _))⟩

/-- **Conjugation**: an edge between the ends gives one between the starts. -/
theorem exists_edge_conj_left (hb' : IsIso (edgeClass b')) (f' : Edge y y') (a : Edge u u')
    (a' : Edge v v') (hf' : p.app _ f'.edge = a'.edge)
    (h : edgeClass b ≫ edgeClass a' = edgeClass a ≫ edgeClass b') :
    ∃ f : Edge x x', p.app _ f.edge = a.edge ∧
      edgeClass g ≫ edgeClass f' = edgeClass f ≫ edgeClass g' := by
  obtain rfl : p.app _ x = u := (g.map p).src_eq.symm.trans
    ((congrArg (B.δ 1) hg).trans b.src_eq)
  obtain rfl : p.app _ y = v := (g.map p).tgt_eq.symm.trans
    ((congrArg (B.δ 0) hg).trans b.tgt_eq)
  obtain rfl : p.app _ x' = u' := (g'.map p).src_eq.symm.trans
    ((congrArg (B.δ 1) hg').trans b'.src_eq)
  obtain rfl : p.app _ y' = v' := (g'.map p).tgt_eq.symm.trans
    ((congrArg (B.δ 0) hg').trans b'.tgt_eq)
  obtain rfl : g.map p = b := Edge.ext hg
  obtain rfl : g'.map p = b' := Edge.ext hg'
  obtain rfl : f'.map p = a' := Edge.ext hf'
  obtain ⟨i, hi₁, hi₂⟩ := (isIso_edgeClass_of_map hp g' (g'.map p) rfl hb').out
  obtain ⟨f, hf, hc⟩ := exists_edge_of_imageClass hp
    (edgeClass g ≫ edgeClass f' ≫ i) a (by
      refine (cancel_mono (edgeClass (g'.map p))).1 (Eq.trans ?_ h)
      show _ ≫ imageClass p (edgeClass g') = imageClass p (edgeClass g) ≫
          imageClass p (edgeClass f')
      refine (imageClass_comp p _ _).symm.trans ((congrArg (imageClass p) ?_).trans
        (imageClass_comp p _ _))
      exact (Category.assoc _ _ _).trans (congrArg (edgeClass g ≫ ·)
        (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hi₂)).trans (Category.comp_id _))))
  exact ⟨f, hf, ((congrArg (· ≫ edgeClass g') hc).trans ((Category.assoc _ _ _).trans
    (congrArg (edgeClass g ≫ ·) (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hi₂)).trans
      (Category.comp_id _))))).symm⟩

end LanglandsSpectral

end
