/-
Smooth forms over the product cobordism as sections over the cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherNotions.ProductSolutions.LocallyBounded
import Canon.Lemmas.FurtherNotions.ProductSolutions.OrbifoldForm
import Canon.Lemmas.FurtherNotions.ProductSolutions.Roots
import Canon.Lemmas.FurtherProofs.SingularCobordism.Cylinder

/-!
# Smooth forms over the product cobordism

The product cobordism of a link with an arc is the cylinder over an orbifold.  The one-forms which
are smooth over the cobordism are the smooth sections over this cylinder.

## Main results

* `FurtherProofs.InstantonKnot.readPath_productGram`: one-forms in the frame of the slices.
* `FurtherProofs.Orbifold.IsSphere.isSmooth_toSection_of_isOrbifoldForm`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Filter Manifold SingularInstanton
open FurtherProofs.InstantonKnot (consForm readPair readPath)

noncomputable section

namespace FurtherProofs

/-- Parallel contractions do not increase covariant derivatives. -/
private theorem InstantonKnot.IsParallel.orderSize_le_of_eventually {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {n : ℕ}
    {T : InstantonKnot.MetricFrame I M n} {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {F : InstantonKnot.MetricBundle T V}
    {F' : InstantonKnot.MetricBundle T W} {L : V →ₗ[ℝ] W} (hL : InstantonKnot.IsParallel F F' L)
    (hL1 : ∀ v, ‖L v‖ ≤ ‖v‖) (m : ℕ) {u : M → V} {O : Set M} (hO : IsOpen O)
    (hu : ∀ x ∈ O, F.IsSmoothAt u x) {x : M} (hx : x ∈ O) :
    F'.orderSize m (fun y => L (u y)) x ≤ F.orderSize m u x := by
  obtain ⟨v, hv, h1⟩ := InstantonKnot.MetricBundle.exists_isSmooth_eventuallyEq
    (isClosed_singleton (x := x)) hO (singleton_subset_iff.2 hx) hu
  have h2 : (fun y => L (v y)) =ᶠ[𝓝 x] fun y => L (u y) := (h1 x rfl).fun_comp L
  rw [← InstantonKnot.MetricBundle.orderSize_congr_of_eventuallyEq m (h1 x rfl),
    ← InstantonKnot.MetricBundle.orderSize_congr_of_eventuallyEq m h2]
  exact hL.orderSize_le hL1 m hv x

/-- One-forms over a cylinder in the frame of the slices. -/
theorem InstantonKnot.readPath_productGram {N : Type*} (R : Gram) (p : N → ℍ[ℝ]) (u : PairPath)
    (q : ℝ × N) : readPath (fun _ x => productGram (R x)) (Prod.map id p) u q =
      consForm 3 ℍ[ℝ] (readPair R p (u q.1) q.2) := by
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · refine (Fin.sum_univ_succ fun ν => productGram (R (p q.2)) 0 ν • InstantonKnot.component u ν
      q.1 (p q.2)).trans ?_
    show (1 : ℝ) • (u q.1).1 (p q.2) + ∑ a : Fin 3, (0 : ℝ) • (u q.1).2 a (p q.2) =
      (u q.1).1 (p q.2)
    simp
  · refine (Fin.sum_univ_succ fun ν => productGram (R (p q.2)) i.succ ν •
      InstantonKnot.component u ν q.1 (p q.2)).trans ?_
    show (0 : ℝ) • (u q.1).1 (p q.2) + ∑ a : Fin 3, R (p q.2) i a • (u q.1).2 a (p q.2) =
      ∑ a : Fin 3, R (p q.2) i a • (u q.1).2 a (p q.2)
    simp

open Orbifold.OrbifoldSpace in
/-- **Smooth forms over the product cobordism** are smooth sections over the cylinder. -/
theorem Orbifold.IsSphere.isSmooth_toSection_of_isOrbifoldForm {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ : SimpleFunction}
    (hζ : IsDefiningFunction Γ ζ.toFun) (g : Orbifold.ConeMetric ζ)
    {T : Orbifold.MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : Orbifold.QuaternionBundle T} {M : Form}
    {R : Gram} (h : Orbifold.IsSphere Γ.complement g.gram M R F fun x => x.1) {u : PairPath}
    (h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (u p.1).1 (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ Γ.complement})
    (h2 : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (u p.1).2 a (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ Γ.complement})
    (hu : IsOrbifoldForm Γ.linkCylinder (fun _ => Γ.complement)
      (fun _ x => productGram (g.gram x)) (fun _ => (0, M)) u) :
    (F.prod F.forms).cylinder.IsSmooth fun p : ℝ × ConeSphere ζ =>
      Orbifold.toSection Γ.complement R (fun x => x.1) F (u p.1) p.2 := by
  have : CompactSpace (Cover (𝓡 3) (ConeSphere ζ)) :=
    inferInstanceAs (CompactSpace (DoubleCover ζ))
  set p : Cover (𝓡 3) (ConeSphere ζ) → ℍ[ℝ] := (fun x => x.1) ∘ proj
  have hR := h.isReading.isCobordismReading_cylinder
  have h3 (q) : (consForm 3 ℍ[ℝ]).symm (readPath (fun _ x => productGram (R x)) (Prod.map id p) u
      q) = readPair R p (u q.1) q.2 := by
    rw [InstantonKnot.readPath_productGram, LinearIsometryEquiv.symm_apply_apply]
  have h4 (q : ℝ × Cover (𝓡 3) (ConeSphere ζ)) (hq : q.2 ∉ (p ⁻¹' Γ.complement)ᶜ) :
      F.onCover.cylinder.forms.IsSmoothAt
        (readPath (fun _ x => productGram (R x)) (Prod.map id p) u) q :=
    hR.isSmoothAt_readPath (Fin.cases h1 h2) (not_not.1 hq)
  obtain ⟨v, hv, hvu⟩ := InstantonKnot.IsThin.exists_isSmooth_cylinder_of_orderSize
    (InstantonKnot.isParallelSymbol_hessianSymbol F.onCover.toMetricBundle) h.isThin
    InstantonKnot.inner_hessianMap InstantonKnot.hessianMap_hessianMap
    (u := fun t y => readPair R p (u t) y)
    (fun t y hy => InstantonKnot.IsReading.isSmoothAt_readPair_path h1 h2 h.isReading t
      (not_not.1 hy)) fun q₀ m => by
    obtain ⟨C, hC⟩ := hR.exists_orderSize_readPath_le (y := q₀) (S := Γ.linkCylinder)
      (fun _ _ hx hS => hx.2 (.inl hS)) hu
      (fun U ξ hU hξ hG => Orbifold.exists_isRootAt_cylinder hζ g hξ hG hU) m
    refine ⟨C, hC.mono fun q hq hqS => le_trans ?_ (hq (not_not.1 hqS))⟩
    simp only [← h3]
    exact F.onCover.isParallel_consForm.symm.orderSize_le_of_eventually
      (fun v => ((consForm 3 ℍ[ℝ]).symm.norm_map v).le) m
      (h.isThin.isClosed.isOpen_compl.preimage continuous_snd) h4 hqS
  exact (h.isSmooth_cylinder_of_cover hv hvu).1

end FurtherProofs
