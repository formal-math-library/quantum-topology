/-
Lemmas only: one rigid triangle at given regions, along families of any corner size.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Counts.Proofs.RegionCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.CornerUnits

/-!
# One rigid triangle along sequences

In an admissible triple let two generators of the outer pairs bound regions of small translates
through a generator of the middle pair, and let every multi-periodic domain that is non-negative
off the regions and the curves be trivial.  Then along families of one corner size that tend to
the complex structure they eventually have exactly one rigid triangle.

## Main results

* `FloerTheory.BorderedUniqueness.Slide.eventually_ncard_eq_one_of_regions`: the count.
-/

open Set Filter Function Metric Topology HeegaardFloer Manifold3 FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FarFloer.Based.Signs (awayFrom rigidTriangles_eq_of_rigid)
open scoped Manifold ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness.Slide

variable {n : ℕ} {N : FarFloer.Based.MultiDiagram n}
  (Δ : FarFloer.Based.MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include hij hjl hil in
/-- **The count.** -/
theorem eventually_ncard_eq_one_of_regions (hadm : N.IsAdmissible) {x : N.Generator i j}
    {θ : N.Generator j l} {v : N.Generator i l} (τ : Equiv.Perm (Fin N.d))
    {K E : Fin N.d → Set N.Surface} {Φ : Fin N.d → N.Surface → ℂ} {Ψ : Fin N.d → ℂ → N.Surface}
    {χ : Fin N.d → OpenPartialHomeomorph N.Surface ℂ}
    (hR : ∀ k, HS.IsTranslateRegion (circleSet (N.curve i)) (N.curve i k) (N.curve j (τ k))
      (N.curve l (τ k)) (K k) (E k) (Φ k) (Ψ k) (χ k))
    (hdisj : Pairwise (onFun Disjoint K))
    (hsecond : ∀ k, circleSet (N.curve j) ∩ K k ⊆ range (N.curve j (τ k)))
    (hthird : ∀ k, circleSet (N.curve l) ∩ K k ⊆ range (N.curve l (τ k)))
    (hx : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I))
    (hθ : θ.1 = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hv : v.1 = SymmetricProductSpace.mk fun k => Ψ k Complex.I)
    (hwK : ∀ m k, N.w m ∉ K k)
    (hzero : ∀ φ, N.IsMultiPeriodicDomain φ → (∀ q ∈ awayFrom N K, 0 ≤ φ q) →
      ∀ q ∈ awayFrom N K, φ q = 0)
    {T : ℝ} (hT : 1 ≤ T)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hJ : ∀ m k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m k))
    (hJlim : Tendsto (fun m => J m 1) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d))))
    {L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hL : ∀ m, IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J m 0) (J m 1) (J m 2) T (L m))
    (hLlim : Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace N.Surface N.d))) :
    ∀ᶠ m in atTop, (rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      N.w (L m) x.1 θ.1 v.1).ncard = 1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  set P := awayFrom N K
  have hPK : ∀ q ∈ P, ∀ k, q ∉ K k := fun q hq k h => hq.1 (mem_iUnion.2 ⟨k, h⟩)
  have hP : ∀ q ∈ P, q ∉ ⋃ a, familySet N.curve a := fun q hq => hq.2
  have hoff : ∀ q ∈ P, q ∉ circleSet (N.curve i) ∪ circleSet (N.curve j) ∪ circleSet (N.curve l) :=
    fun q hq h => hP q hq (h.elim (fun h => h.elim (fun h => mem_iUnion.2 ⟨i, h⟩)
      fun h => mem_iUnion.2 ⟨j, h⟩) fun h => mem_iUnion.2 ⟨l, h⟩)
  have hw : range N.w ⊆ P := by
    rintro _ ⟨m, rfl⟩
    exact ⟨fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hwK m k hk,
      fun h => by obtain ⟨c, hc⟩ := mem_iUnion.1 h; exact N.w_notMem m c hc⟩
  have hclosed : IsClosed (⋃ k, K k) := isClosed_iUnion_of_finite fun k =>
    ((hR k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hR k).region.inv_continuousOn).isClosed
  have hdense : (⋃ k, K k)ᶜ ⊆ closure P :=
    N.dense_compl_curves.open_subset_closure_inter hclosed.isOpen_compl
  obtain ⟨u, h, -, -, hψ₀, -⟩ := FloerAnalysis.HS.exists_translateTriangle
    (N.isCurveFamily_curve i) (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) τ hR hdisj
      (fun k q hq hm => hm.imp (fun h => hsecond k ⟨h, hq⟩) fun h => hthird k ⟨h, hq⟩)
      hx hθ hv hdense hoff hPK
  filter_upwards [eventually_ncard_regionTriangle_of_cornerSize Δ hij hjl hil hT hadm hw hP hJ hL
    hLlim (p := 4) (by norm_num) (by norm_num) hJlim τ hR hdisj hsecond hthird hx hθ hv hdense hPK]
    with m hm
  rwa [rigidTriangles_eq_of_rigid Δ hij hjl hil hw hP hψ₀ hzero (hL m)]

end FloerTheory.BorderedUniqueness.Slide

end
