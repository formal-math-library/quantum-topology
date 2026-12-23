/-
The Euler characteristic of a graph over the rim of a sheet.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.RimBox

/-!
# Graphs near the edge

Near the rim of a sheet the points whose imaginary part is a given function of the height form a
product of the rim with an interval.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_hasEulerChar_edgeGraph`
-/

noncomputable section

open Set Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- Near the rim of a sheet a graph over the heights has Euler characteristic zero. -/
theorem exists_hasEulerChar_edgeGraph (hφ : P.IsSheet φ) :
    ∃ s > (0 : ℝ), ∀ (g : ℝ → ℝ) (a b : ℝ), ContinuousOn g (Icc a b) → 0 ≤ a → a ≤ b → b < s →
      (∀ t ∈ Icc a b, |g t| < s) →
      HasEulerChar ↥{x | 0 < (φ x).re ∧ P.height x ∈ Icc a b ∧ (φ x).im = g (P.height x)} 0 := by
  obtain ⟨s, hs, hbox⟩ := exists_rimBox hφ
  obtain ⟨e, he, -⟩ := hbox s ⟨hs, le_rfl⟩
  refine ⟨s, hs, fun g a b hg ha hab hb hgs => ?_⟩
  have hto : ∀ x ∈ {x | 0 < (φ x).re ∧ P.height x ∈ Icc a b ∧ (φ x).im = g (P.height x)},
      0 < (φ x).re ∧ |(φ x).im| < s ∧ P.height x ∈ Ico 0 s := fun x hx =>
    ⟨hx.1, by rw [hx.2.2]; exact hgs _ hx.2.1, ha.trans hx.2.1.1, hx.2.1.2.trans_lt hb⟩
  have hfrom : ∀ t ∈ Icc a b, |g t| < s ∧ t ∈ Ico 0 s := fun t ht =>
    ⟨hgs t ht, ha.trans ht.1, ht.2.trans_lt hb⟩
  have hval : ∀ w : P.rim φ × Icc a b,
      (φ (e.symm (w.1, ⟨(g w.2, w.2), hfrom _ w.2.2⟩))).im = g w.2 ∧
        P.height (e.symm (w.1, ⟨(g w.2, w.2), hfrom _ w.2.2⟩)) = w.2 := fun w => by
    have h := he (e.symm (w.1, ⟨(g w.2, w.2), hfrom _ w.2.2⟩))
    rw [e.apply_symm_apply] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have : ContractibleSpace (Icc a b) := (convex_Icc a b).contractibleSpace ⟨a, le_rfl, hab⟩
  refine (hφ.hasEulerChar_rim.prod_contractible (Y := Icc a b)).of_homeomorph {
    toFun := fun w => ⟨e.symm (w.1, ⟨(g w.2, w.2), hfrom _ w.2.2⟩), (e.symm _).2.1, ?_, ?_⟩
    invFun := fun x => ((e ⟨x, hto x x.2⟩).1, ⟨P.height x, x.2.2.1⟩)
    left_inv := fun w => Prod.ext ?_ (Subtype.ext (hval w).2)
    right_inv := fun x => Subtype.ext ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · rw [(hval w).2]
    exact w.2.2
  · rw [(hval w).1, (hval w).2]
  · show (e (e.symm _)).1 = w.1
    rw [e.apply_symm_apply]
  · have h : ((e ⟨x, hto x x.2⟩).1, ⟨(g (P.height x), P.height x), hfrom _ x.2.2.1⟩) =
        e ⟨x, hto x x.2⟩ := Prod.ext rfl (Subtype.ext
          ((congrArg (·, P.height x) x.2.2.2.symm).trans (he ⟨x, hto x x.2⟩).symm))
    show (e.symm ((e ⟨x, hto x x.2⟩).1, ⟨(g (P.height x), P.height x), _⟩)).1 = x
    rw [h, e.symm_apply_apply]
  · refine (continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_fst.prodMk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)))).subtype_mk _
    · exact hg.domRestrict.comp continuous_snd
    · exact continuous_subtype_val.comp continuous_snd
  · exact (continuous_fst.comp (e.continuous.comp
      (continuous_subtype_val.subtype_mk fun x => hto x x.2))).prodMk
        ((P.continuous_height.comp continuous_subtype_val).subtype_mk _)

end FurtherTheorems.ZeroSurgery
