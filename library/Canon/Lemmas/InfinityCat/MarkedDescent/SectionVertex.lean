import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Sections from sections over a diagram along which they descend

If coCartesian sections over `v : K ⟶ S` descend along `r : C ⟶ K`, every coCartesian section over
`r ≫ v` is, up to invertible edges at the vertices of `C` over degenerate edges, the restriction of one
over `v`.

## Main results

* `InfinityCat.MarkedPair.Descends.exists_section`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.MarkedPair

variable {X S T C K : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {r : C ⟶ K}

/-- A family after a map of parameters, at a pair of vertices. -/
theorem whiskerLeft_comp_app_vertex {A B : SSet.{u}} (f : A ⟶ B) (φ : C ⊗ B ⟶ X) (c : C _⦋0⦌)
    (a : A _⦋0⦌) : (C ◁ f ≫ φ).app (op ⦋0⦌) (c, a) = φ.app _ (c, f.app _ a) :=
  rfl

/-- A family after a map of the index, at a pair of vertices. -/
theorem whiskerRight_comp_app_vertex {A : SSet.{u}} (r : C ⟶ K) (φ : K ⊗ A ⟶ X) (c : C _⦋0⦌)
    (a : A _⦋0⦌) : (r ▷ A ≫ φ).app (op ⦋0⦌) (c, a) = φ.app _ (r.app _ c, a) :=
  rfl

/-- The values of an edge of sections at a vertex lie over a degenerate edge of the base. -/
theorem app_sectionFamily_edge {g : C ⊗ T ⟶ S} {t : T _⦋0⦌} (c : C _⦋0⦌)
    (f : (sectionsAt q g t : SSet.{u}) _⦋1⦌) :
    q.app _ ((lift (SSet.const c) (𝟙 _) ≫ sectionFamily q g t).app _ f) =
      S.σ 0 ((baseAt g t).app _ c) := by
  have h : (lift (SSet.const c) (𝟙 _) ≫ sectionFamily q g t) ≫ q =
      SSet.const ((baseAt g t).app _ c) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sectionFamily_comp).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ baseAt g t) (lift_fst _ _)).trans
        (const_comp _ _))))
  have key : ∀ {A : SSet.{u}} (l : A ⟶ X) (a : S _⦋0⦌) (x : A _⦋1⦌), l ≫ q = SSet.const a →
      q.app _ (l.app _ x) = S.σ 0 a := fun l a x hl =>
    (NatTrans.comp_app_apply l q _ x).symm.trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋1⦌)) x).trans (const_app_one a x))
  exact key _ _ f h

/-- **A section over a diagram along which sections descend comes from the whole**, up to
invertible edges over degenerate edges of the base. -/
theorem Descends.exists_section (h : Descends q v r) (hq : InnerFibration q) {g : K ⊗ T ⟶ S}
    {t : T _⦋0⦌} (hg : baseAt g t = v) (σ : C ⟶ X) (hσ : σ ≫ q = r ≫ v)
    (he : ∀ e : C _⦋1⦌, IsCoCartesianEdge q (σ.app _ e)) :
    ∃ s : (sectionsAt q g t : SSet.{u}) _⦋0⦌, ∀ c : C _⦋0⦌,
      ∃ e : Edge ((sectionFamily q g t).app _ (r.app _ c, s)) (σ.app _ c),
        IsInvertibleEdge e ∧ q.app _ e.edge = S.σ 0 (q.app _ (σ.app _ c)) := by
  let g' := fst C (Δ[0] : SSet.{u}) ≫ r ≫ v
  let t' : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨F, hF⟩ := exists_restrict (q := q) (g := g) (t := t) (g' := g') (t' := t') r
    (by rw [hg, baseAt_fst])
  obtain ⟨-, -, G, -, hG⟩ := (Descends.iff_isEquivalence hq hg (baseAt_fst _) hF).2 h
  obtain ⟨l, hl⟩ := exists_hom_sectionsAt (q := q) (g := g') (t := t') (fst C (Δ[0] : SSet.{u}) ≫ σ)
    (by rw [Category.assoc, hσ, baseAt_fst]) (fun e y => he e)
  let p : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨i, hi⟩ := hG.exists_edge (l.app _ p)
  refine ⟨G.app _ (l.app _ p), fun c => ?_⟩
  let ev : (sectionsAt q g' t' : SSet.{u}) ⟶ X :=
    lift (SSet.const c) (𝟙 _) ≫ sectionFamily q g' t'
  have hev : ∀ z : (sectionsAt q g' t' : SSet.{u}) _⦋0⦌,
      ev.app _ z = (sectionFamily q g' t').app _ (c, z) := fun z =>
    congrArg (fun w => (sectionFamily q g' t').app _ w) (Prod.ext (const_app_zero c z) rfl)
  have h₁ : ev.app _ ((G ≫ F).app _ (l.app _ p)) =
      (sectionFamily q g t).app _ (r.app _ c, G.app _ (l.app _ p)) := by
    rw [hev, NatTrans.comp_app_apply, ← whiskerLeft_comp_app_vertex, hF,
      whiskerRight_comp_app_vertex]
  have h₀ : ev.app _ ((𝟙 _ : (sectionsAt q g' t' : SSet.{u}) ⟶ _).app _ (l.app _ p)) =
      σ.app _ c := by
    rw [hev, NatTrans.id_app, id_apply, ← whiskerLeft_comp_app_vertex, hl]
    rfl
  refine ⟨Edge.mk (i.map ev).edge (by rw [(i.map ev).src_eq, h₁]) (by rw [(i.map ev).tgt_eq, h₀]),
    isInvertibleEdge_of_edge_eq (f := i.map ev) rfl (hi.map ev), ?_⟩
  refine (app_sectionFamily_edge (q := q) (g := g') (t := t') c i.edge).trans ?_
  exact congrArg (S.σ 0) (((ConcreteCategory.congr_hom (NatTrans.congr_app (baseAt_fst _)
    (op ⦋0⦌)) c)).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌)) c).symm)

end InfinityCat.MarkedPair
