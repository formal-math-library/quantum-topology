import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpectraLimits
import Canon.Lemmas.InfinityCat.ColimitAdjunction
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.OverSliceColimit
import Canon.Lemmas.InfinityCat.SolutionSet.CompactSolutionSet
import Canon.Lemmas.InfinityCat.SolutionSet.InitialVertex

/-!
# Colimits from small sets of cocones

Constant diagrams preserve limits.  So in a quasicategory with small limits and small fillers, a
small diagram has a colimit once all its cocones factor through those with vertex in a small set
(Lurie, *Higher topos theory*, Corollary 5.5.2.9).

## Main results

* `FurtherTheory.AnimatedColimits.exists_isColimitCocone_of_solutionSet`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  FoundationalLemmas.SigmaInfinity

namespace FurtherTheory.AnimatedColimits

variable {K D : SSet.{u}} [Quasicategory D]

/-- Constant diagrams preserve small limits. -/
theorem preservesSmallLimits_constFunctor (hD : InfinityCat.HasSmallLimits.{w} D) :
    InfinityCat.PreservesSmallLimits.{w} (constFunctor K D) := by
  refine preservesSmallLimits_of_isFinalCone fun L hL p => ?_
  obtain ⟨c, hc⟩ := hD L hL p
  have hc' := (isLimitCone_iff_isFinalCone c).1 hc
  refine ⟨_, _, ι₁_coneCylinder c, ι₀_coneCylinder c, hc', isFinalCone_of_evalAt fun k => ?_⟩
  have h : constFunctor K D ≫ SSet.evalAt D k = 𝟙 D := by
    rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_snd]
  rw [Category.assoc, h, Category.comp_id]
  exact (congrArg (fun g : D ⟶ D => g.app _ (coneApex c)) h).symm ▸ hc'

/-- **Colimits from solution sets.**  With small limits and small fillers, a small diagram has a
colimit when each cocone on it is the end of a family of squares that starts at a cocone with
vertex in a small set. -/
theorem exists_isColimitCocone_of_solutionSet (hK : ∀ n, Small.{w} (K.obj n))
    (hfill : HasSmallFillers.{w} D) (hlim : InfinityCat.HasSmallLimits.{w} D) (q : K ⟶ D)
    (M : Set (D _⦋0⦌)) [Small.{w} M]
    (hM : ∀ (c : K ⊗ Δ[1] ⟶ D) (d : D _⦋0⦌), ι₀ ≫ c = q → ι₁ ≫ c = SSet.const d →
      ∃ t ∈ M, ∃ (u : SSet.Edge t d) (φ : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ D), ι₁ ≫ φ = c ∧
        (ι₀ ▷ Δ[1]) ≫ φ = fst K Δ[1] ≫ q ∧ (ι₁ ▷ Δ[1]) ≫ φ = constEdge K u) :
    ∃ (c : K ⊗ Δ[1] ⟶ D) (d : D _⦋0⦌), ι₀ ≫ c = q ∧ IsColimitCocone c d := by
  have hC := hfill.functors hK
  obtain ⟨S, hS, hrep⟩ :=
    exists_small_underObjects_representatives hC (constFunctor K D) (MapEdge.mapVertex q) M
  have := underObjects.quasicategory (constFunctor K D) (MapEdge.mapVertex q)
  obtain ⟨i, hi⟩ := exists_iso_altSlice_underObjects (E := ⟨D, inferInstance⟩) q
  obtain ⟨v, hv⟩ := exists_isStronglyInitial_of_weaklyInitial hC hfill hlim
    (preservesSmallLimits_constFunctor hlim) S fun x => by
      obtain ⟨c, d, h₀, h₁, hc⟩ := altSlice.exists_eq_coconeVertexOf (i.inv.app _ x)
      obtain ⟨t, ht, u, φ, φ₁, φ₀, φu⟩ := hM c d h₀ h₁
      have e₀ : ι₀ ≫ ι₀ ≫ φ = q := by rw [← ι₀_comp_assoc, φ₀, ι₀_fst_assoc]
      have e₁ : ι₁ ≫ ι₀ ≫ φ = SSet.const t := by rw [← ι₀_comp_assoc, φu, ι₀_constEdge]
      obtain ⟨e, -⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq e₀ e₁ h₀ h₁ u
        ((MapEdge.cls_square φ (ι₀ ≫ φ) (constEdge K u) (fst K Δ[1] ≫ q) c e₀ e₁ (ι₀_constEdge u)
          (ι₁_constEdge u) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) h₀ h₁ rfl φu φ₀ φ₁).trans (by
            rw [MapEdge.cls_fst, Category.id_comp]))
      obtain ⟨t', g, hg⟩ := underObjects.exists_ofEdge_eq
        (i.hom.app _ (altSlice.coconeVertexOf (ι₀ ≫ φ) t e₀ e₁))
      have ht' : t' = t := by
        have h := congrArg (fun f => f.app _ (altSlice.coconeVertexOf (ι₀ ≫ φ) t e₀ e₁)) hi
        exact (underObjects.base_ofEdge g).symm.trans ((congrArg ((underObjects.base _ _).app _)
          hg).trans (h.trans (SSet.yonedaEquiv_const t)))
      obtain ⟨y, hy, ⟨b⟩⟩ := hrep t' (ht' ▸ ht) g
      refine ⟨y, hy, nonempty_edge_trans b ((e.map i.hom).ofEq hg.symm ?_)⟩
      rw [← hc]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app i.inv_hom_id (op ⦋0⦌)) x
  have hi := (isStronglyInitial_app_iff_of_isIso i.inv v).2 hv
  obtain ⟨c, x, h₀, h₁, hc⟩ := altSlice.exists_eq_coconeVertexOf (i.inv.app _ v)
  exact ⟨c, x, h₀, (isColimitCocone_iff_isStronglyInitial_coconeVertexOf c x h₀ h₁).2 (hc ▸ hi)⟩

end FurtherTheory.AnimatedColimits
