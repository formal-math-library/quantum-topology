import Canon.InfinityCat.Conservative
import Canon.InfinityCat.PreservedRealization
import Canon.Lemmas.InfinityCat.ColimitFamilyUnique
import Canon.Lemmas.InfinityCat.Monadicity.EquivalenceCriterion
import Canon.Lemmas.InfinityCat.Monadicity.SplitInvariance

/-!
# The comparison step of the monadicity theorem

Let `q : D ⟶ M` be an inner fibration of quasicategories over `C` by `U : M ⟶ C`.  Suppose that
`q ≫ U` is conservative and that the simplicial objects it splits have colimits it preserves (an
equivalent object with the same values will do), that `U` reflects the colimits of those it splits, and that every vertex of `M` is the colimit of a
simplicial object split by `U` whose values are equivalent to images of vertices initial over
`q`.  Such an object lifts to `D`, its colimit there is initial over `q` and goes to a vertex
equivalent to the given one, so `q` is an equivalence.

## Main results

* `InfinityCat.isEquivalence_of_splitResolutions`.

See more: Lurie, *Higher algebra*, proof of Theorem 4.7.3.5.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D M : SSet.{u}}

/-- Vertices isomorphic in the homotopy category are joined by an invertible edge. -/
theorem exists_isInvertibleEdge_of_iso [Quasicategory C] {a b : C _⦋0⦌}
    (i : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) a ≅
      Truncated.HomotopyCategory.mk b) : ∃ e : Edge a b, IsInvertibleEdge e := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e (he ▸ i.isIso_hom)
  exact ⟨e, I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- A diagram with values at vertices initial over `q` lifts along `q`. -/
theorem exists_lift_of_isInitialOver {K : SSet.{u}} {q : D ⟶ M} (B : K ⟶ M)
    (d : K _⦋0⦌ → D _⦋0⦌) (hd : ∀ k, q.app _ (d k) = B.app _ k)
    (hgood : ∀ k, IsInitialOver q (d k)) :
    ∃ V : K ⟶ D, V ≫ q = B ∧ ∀ k, V.app _ k = d k := by
  obtain ⟨f, hf⟩ := exists_hom_vertexSubcomplex d
  obtain ⟨V, hV, hVq⟩ := IsInitialOver.exists_extension (π := q) (vertexSubcomplex K)
    mem_vertexSubcomplex f B (by
      ext l a
      obtain ⟨k, rfl⟩ := exists_eq_map_const a
      refine (NatTrans.naturality_apply (f ≫ q) _ _).trans
        ((congrArg _ ?_).trans (NatTrans.naturality_apply ((vertexSubcomplex K).ι ≫ B) _ _).symm)
      exact (congrArg (q.app _) (hf k)).trans (hd k))
    (fun _ _ _ _ => (hf _).symm ▸ hgood _)
  exact ⟨V, hVq, fun k => (congrArg
    (fun φ : (vertexSubcomplex K : SSet.{u}) ⟶ D => φ.app _ ⟨k, mem_vertexSubcomplex k⟩) hV).trans
    (hf k)⟩

/-- **The comparison step.**  An inner fibration of quasicategories `q : D ⟶ M` is an equivalence
when `q ≫ U` is conservative and gives preserved colimits of the simplicial objects it splits,
`U` reflects these, and every vertex of `M` is resolved by images of vertices initial over `q`. -/
theorem isEquivalence_of_splitResolutions [Quasicategory C] [Quasicategory D] [Quasicategory M]
    (q : D ⟶ M) [InnerFibration q] (U : M ⟶ C) (hcons : IsConservative (q ≫ U))
    (hsplit : ∀ V : SimplicialObjectIn D, IsGSplit (q ≫ U) V →
      ∃ V' : SimplicialObjectIn D, (∀ k, V'.app (op ⦋0⦌) k = V.app _ k) ∧ AreNaturallyEquivalent V' V ∧
        HasPreservedRealization (q ≫ U) V')
    (hreflect : ∀ (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ M) (m : M _⦋0⦌), IsGSplit U (ι₀ ≫ h) →
      ι₁ ≫ h = SSet.const m → IsColimitCocone (h ≫ U) (U.app _ m) → IsColimitCocone h m)
    (hres : ∀ m : M _⦋0⦌, ∃ h : NDelta.{u} 1 ⊗ Δ[1] ⟶ M, IsColimitCocone h m ∧
      IsGSplit U (ι₀ ≫ h) ∧ ∀ k, ∃ d, IsInitialOver q d ∧
        ∃ e : Edge (q.app _ d) ((ι₀ ≫ h).app _ k), IsInvertibleEdge e) :
    IsEquivalence q := by
  have key : ∀ m : M _⦋0⦌, ∃ x, IsInitialOver q x ∧
      ∃ e : Edge (q.app _ x) m, IsInvertibleEdge e := fun m => by
    obtain ⟨h, hh, hhU, hval⟩ := hres m
    choose d hd e he using hval
    obtain ⟨B, hB, hBe⟩ := exists_areNaturallyEquivalent_of_vertices _ _ e he
    obtain ⟨V, hVq, hV⟩ := exists_lift_of_isInitialOver B d (fun k => (hB k).symm) hd
    have hBU : IsSplitSimplicialObject (B ≫ U) :=
      IsSplitSimplicialObject.of_areNaturallyEquivalent hhU (hBe.comp_right U)
    obtain ⟨V', hV', hV'V, g, x, hg₀, hg, hgU⟩ := hsplit V
      (by rw [IsGSplit, ← Category.assoc, hVq]; exact hBU)
    have hBq : AreNaturallyEquivalent (V' ≫ q) B := hVq ▸ hV'V.comp_right q
    have hg₁ : ι₁ ≫ g = SSet.const x := hg.choose
    have hgq₀ : ι₀ ≫ g ≫ q = V' ≫ q := by rw [← Category.assoc, hg₀]
    have hgq : IsColimitCocone (g ≫ q) (q.app _ x) := hreflect _ _
      (by
        rw [IsGSplit, hgq₀]
        exact IsSplitSimplicialObject.of_areNaturallyEquivalent hBU (hBq.comp_right U))
      (by rw [← Category.assoc, hg₁, const_comp])
      (by rw [Category.assoc]; exact hgU)
    refine ⟨x, hg.isInitialOver hgq fun k => ?_, ?_⟩
    · rw [hg₀, hV', hV]
      exact hd k
    obtain ⟨i⟩ := areNaturallyEquivalent_iff_nonempty_iso.1 (hBq.trans hBe)
    obtain ⟨j⟩ := hgq.nonempty_iso_of_isIso hh hgq₀ rfl i
    exact exists_isInvertibleEdge_of_iso j
  refine isEquivalence_of_isInitialOver_of_essSurj q (P := {x | IsInitialOver q x})
    (fun _ hx => hx) (fun d => ?_) key
  obtain ⟨x, hx, e, he⟩ := key (q.app _ d)
  obtain ⟨σ, hσ₀, hσ₁⟩ := exists_boundary_one x d
  obtain ⟨l, hl, hlq⟩ := hx 0 σ (SSet.yonedaEquiv.symm e.edge)
    (by
      ext k ⟨t, ht⟩
      obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      have hv : ∀ j : Fin 2, q.app _ (σ.app _ (boundaryVertex 0 j)) =
          (SSet.yonedaEquiv.symm e.edge).app _ (boundaryVertex 0 j).1 := fun j => by
        fin_cases j
        · exact (congrArg (q.app _) hσ₀).trans
            ((yonedaEquiv_symm_app_zero e.edge).trans e.src_eq).symm
        · exact (congrArg (q.app _) hσ₁).trans
            ((yonedaEquiv_symm_app_one e.edge).trans e.tgt_eq).symm
      have hend : (⟨endSimplex k i, ht⟩ : (∂Δ[1] : SSet.{u}).obj k) =
          (∂Δ[1] : SSet.{u}).map (SimplexCategory.const k.unop ⦋0⦌ 0).op (boundaryVertex 0 i) :=
        Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
      rw [hend]
      refine (NatTrans.naturality_apply (σ ≫ q) _ _).trans
        ((congrArg _ ?_).trans (NatTrans.naturality_apply (∂Δ[1].ι ≫ SSet.yonedaEquiv.symm e.edge)
          _ _).symm)
      exact hv i)
    hσ₀
  let g : Edge x d := Edge.mk (SSet.yonedaEquiv l)
    ((yonedaEquiv_symm_app_zero _).symm.trans (by
      rw [Equiv.symm_apply_apply, ← hσ₀, ← hl]; rfl))
    ((yonedaEquiv_symm_app_one _).symm.trans (by
      rw [Equiv.symm_apply_apply, ← hσ₁, ← hl]; rfl))
  refine ⟨x, hx, g, hcons g (isInvertibleEdge_of_edge_eq (f := e.map U) ?_ ?_)⟩
  · change U.app _ e.edge = (q ≫ U).app _ (SSet.yonedaEquiv l)
    rw [← SSet.yonedaEquiv_comp, reassoc_of% hlq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · obtain ⟨g', l', ⟨s⟩, ⟨t⟩⟩ := he
    exact ⟨g'.map U, l'.map U,
      ⟨(s.map U).ofEq rfl rfl (congrArg Edge.edge (Edge.map_id _ _))⟩,
      ⟨(t.map U).ofEq rfl rfl (congrArg Edge.edge (Edge.map_id _ _))⟩⟩

end InfinityCat
