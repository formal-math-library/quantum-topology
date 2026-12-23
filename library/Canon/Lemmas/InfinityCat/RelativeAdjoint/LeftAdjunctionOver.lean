import Canon.Lemmas.InfinityCat.RelativeAdjoint.InitialFromFibres
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# Adjunctions over a base from universal arrows in the fibres

Let `U : M ⟶ N` be a map over `B` between coCartesian fibrations over `S` that preserves
coCartesian edges.  If every object of `N` has an arrow of its fibre over `S`, over a degenerate
edge of `B`, that is universal to the map of fibres and stays so under coCartesian transport, then
`U` has a left adjoint relative to `B`; it preserves coCartesian edges, and the components of its
unit are universal to the maps of fibres (Lurie, *Higher algebra*, Proposition 7.3.2.6).

## Main results

* `InfinityCat.vertArrows.isCoCartesianEdge_target`: a section with initial values preserves
  coCartesian edges.
* `InfinityCat.exists_adjunction_isOver_of_universalArrows`: the adjunction over `B`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

namespace vertArrows

variable {M N S : SSet.{u}} {q : N ⟶ S} {G : M ⟶ N}

/-- The vertical arrows into values of `G` are the comma object of `G`. -/
theorem exists_iso_relComma : ∃ Φ : vertArrows q (𝟙 N) G ≅ relComma q (G ≫ q) G,
    Φ.hom ≫ relComma.src q (G ≫ q) G = π₀ q (𝟙 N) G ∧ relComma.cod Φ.hom = π₁ q (𝟙 N) G := by
  obtain ⟨f, hfd, hfa⟩ := relComma.exists_lift (q := q) (p := G ≫ q) (G := G) (π₁ q (𝟙 N) G)
    (arrow (𝟙 (vertArrows q (𝟙 N) G))) (by rw [endIncl_one_arrow, Category.id_comp])
    (by rw [arrow_comp_proj, Category.id_comp, π₁_comp_eq])
  obtain ⟨g, hg₀, hg₁, hga⟩ := exists_lift (q := q) (f₀ := 𝟙 N) (f₁ := G)
    (relComma.src q (G ≫ q) G) (relComma.cod (𝟙 _)) (relComma.arrow (𝟙 _))
    (by rw [relComma.endIncl_zero_arrow, Category.id_comp, Category.comp_id])
    (relComma.endIncl_one_arrow _)
    (by rw [relComma.arrow_comp_proj, Category.id_comp, ← relComma.src_comp_proj,
      Category.id_comp])
  have hf₀ : f ≫ relComma.src q (G ≫ q) G = π₀ q (𝟙 N) G := by
    rw [← relComma.endIncl_zero_arrow, hfa, endIncl_zero_arrow, Category.id_comp,
      Category.comp_id]
  refine ⟨⟨f, g, ?_, ?_⟩, hf₀, hfd⟩
  · refine hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hg₀, hf₀, Category.id_comp]
    · rw [Category.assoc, hg₁, ← relComma.cod_comp, Category.comp_id, hfd, Category.id_comp]
    · rw [arrow_comp, hga, ← relComma.arrow_comp, Category.comp_id, hfa]
  · refine relComma.hom_ext ?_ ?_
    · rw [relComma.cod_comp, hfd, hg₁]
    · rw [relComma.arrow_comp, hfa, ← arrow_comp, Category.comp_id, hga]

/-- The objects of a section of vertical arrows with initial values send coCartesian edges to
coCartesian edges. -/
theorem isCoCartesianEdge_target [Quasicategory S] [InnerFibration q]
    (s : N ⟶ vertArrows q (𝟙 N) G) (hs : s ≫ π₀ q (𝟙 N) G = 𝟙 N)
    (hinit : ∀ n, IsInitialOver (π₀ q (𝟙 N) G) (s.app _ n)) {e : N _⦋1⦌}
    (he : IsCoCartesianEdge q e) :
    IsCoCartesianEdge (G ≫ q) ((s ≫ π₁ q (𝟙 N) G).app _ e) := by
  have := quasicategory_of_innerFibration q
  obtain ⟨Φ, hsrc, hcod⟩ := exists_iso_relComma (q := q) (G := G)
  have hinv : Φ.inv ≫ π₀ q (𝟙 N) G = relComma.src q (G ≫ q) G := by
    rw [← hsrc, Iso.inv_hom_id_assoc]
  have h := relComma.isCoCartesianEdge_cod_app rfl (s ≫ Φ.hom)
    (by rw [Category.assoc, hsrc, hs]) (fun n k σ τ hστ h0 => by
      obtain ⟨l, hl, hlπ⟩ := hinit n k (σ ≫ Φ.inv) τ (by rw [Category.assoc, hinv, hστ])
        (by
          rw [NatTrans.comp_app_apply, h0, ← NatTrans.comp_app_apply]
          simp)
      exact ⟨l ≫ Φ.hom, by rw [reassoc_of% hl, Iso.inv_hom_id, Category.comp_id],
        by rw [Category.assoc, hsrc, hlπ]⟩) he
  rwa [relComma.cod_comp, hcod] at h

end vertArrows

/-- **Adjunctions over a base from universal arrows in the fibres.**  A map over `B` of coCartesian
fibrations over `S` that preserves coCartesian edges has a left adjoint over `B`, preserving
coCartesian edges, with units universal to the maps of fibres, as soon as every object has such an
arrow over a degenerate edge of `B` that stays universal under coCartesian transport. -/
theorem exists_adjunction_isOver_of_universalArrows {M N : SSet.QCat.{u}} {B S : SSet.{u}}
    [Quasicategory B] [Quasicategory S] {r : N.obj ⟶ B} {ρ : B ⟶ S} {p : M.obj ⟶ S} (U : M ⟶ N)
    [InnerFibration r] [InnerFibration (U.hom ≫ r)] (hp' : U.hom ≫ r ≫ ρ = p)
    (hq : IsCoCartesianFibration (r ≫ ρ)) (hp : IsCoCartesianFibration p)
    (hU : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge (r ≫ ρ) (U.hom.app _ e))
    (hfree : ∀ (s : S _⦋0⦌) (n : (fibre (r ≫ ρ) s : SSet.{u}) _⦋0⦌),
      ∃ (x : (fibre p s : SSet.{u}) _⦋0⦌) (a : Edge n ((fibreMap U.hom hp' s).app _ x)),
        r.app _ a.edge.1 = B.σ 0 (r.app _ n.1) ∧ IsUniversalArrow (fibreMap U.hom hp' s) a ∧
        ∀ (s' : S _⦋0⦌) (n' : (fibre (r ≫ ρ) s' : SSet.{u}) _⦋0⦌)
          (x' : (fibre p s' : SSet.{u}) _⦋0⦌) (a' : Edge n' ((fibreMap U.hom hp' s').app _ x'))
          (e : Edge n.1 n'.1) (f : Edge x.1 x'.1),
          IsCoCartesianEdge (r ≫ ρ) e.edge → IsCoCartesianEdge p f.edge →
          HomotopyCategory.homMk e.toTruncated ≫
              HomotopyCategory.homMk (a'.map (fibre (r ≫ ρ) s').ι).toTruncated =
            HomotopyCategory.homMk (a.map (fibre (r ≫ ρ) s).ι).toTruncated ≫
              HomotopyCategory.homMk (f.map U.hom).toTruncated →
          IsUniversalArrow (fibreMap U.hom hp' s') a') :
    ∃ (F : N ⟶ M) (adj : InfinityCat.Adjunction F U), adj.IsOver r (U.hom ≫ r) ∧
      (∀ e, IsCoCartesianEdge (r ≫ ρ) e → IsCoCartesianEdge p (F.hom.app _ e)) ∧
      ∀ (s : S _⦋0⦌) (n : (fibre (r ≫ ρ) s : SSet.{u}) _⦋0⦌),
        ∃ (x : (fibre p s : SSet.{u}) _⦋0⦌) (a : Edge n ((fibreMap U.hom hp' s).app _ x)),
          F.hom.app _ n.1 = x.1 ∧
          SSet.yonedaEquiv (lift (SSet.const n.1) (𝟙 Δ[1]) ≫ adj.unit) = a.edge.1 ∧
          IsUniversalArrow (fibreMap U.hom hp' s) a := by
  obtain ⟨σ, hσπ, hinit, hinit', hσu⟩ :=
    vertArrows.exists_section_of_universal hp' hq hp hU hfree
  obtain ⟨ε, ε₀, ε₁, εq, ⟨s₂, hs₂q, hs₂a, hs₂b, hs₂c⟩, τ, hτq, hτ₂, hτ₀, hτ₁⟩ :=
    vertArrows.exists_counit_of_isInitialOver σ hσπ hinit
  let F : N ⟶ M := ObjectProperty.homMk (σ ≫ vertArrows.π₁ r (𝟙 N.obj) U.hom)
  let adj : InfinityCat.Adjunction F U :=
    { unit := vertArrows.unit σ
      counit := ε
      ι₀_unit := vertArrows.ι₀_unit hσπ
      ι₁_unit := vertArrows.ι₁_unit σ
      ι₀_counit := ε₀
      ι₁_counit := ε₁
      left_triangle := ⟨s₂, hs₂a, hs₂b, hs₂c⟩
      right_triangle := ⟨τ, hτ₂, hτ₀, hτ₁⟩ }
  refine ⟨F, adj, ⟨vertArrows.target_comp_proj hσπ, rfl, vertArrows.unit_comp_proj hσπ, εq,
    ⟨s₂, hs₂q, hs₂a, hs₂b, hs₂c⟩, τ, hτq, hτ₂, hτ₀, hτ₁⟩, fun e he => ?_, hσu⟩
  have := hq.1
  have h := vertArrows.isCoCartesianEdge_target (σ ≫ vertArrows.toBase ρ)
    (by rw [Category.assoc, vertArrows.toBase_π₀, hσπ]) hinit' he
  rwa [Category.assoc σ, vertArrows.toBase_π₁, hp'] at h

end InfinityCat
