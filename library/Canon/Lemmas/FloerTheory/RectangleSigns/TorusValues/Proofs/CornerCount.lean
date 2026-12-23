/-
Lemmas only: exact counts at triangular regions of three families.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.Proofs.TriangleUnit
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.TopCounts
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxQuadruple
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopRegions

/-!
# One triangle at a corner

The product of the triangular regions at the tops is regular at the complex structure, so the
triangles of index zero that vanish off the regions are eventually one, and finitely many such
counts hold for one family of every generic set.  With signs such a count is the sign of that
triangle.

## Main results

* `FloerTheory.RectangleSigns.eventually_ncard_edgeRegions`: one triangle at triangular regions.
* `FloerTheory.RectangleSigns.eventually_ncard_topRegions`: one at each corner of the tops.
* `FloerTheory.RectangleSigns.exists_nhds_forall_one_triangle`: one family for several counts.
* `FloerTheory.RectangleSigns.exists_nhds_forall_corners`: one family with one triangle at both
  corners of the tops.
-/

open Set Filter Metric Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **One triangle at the vertices** of triangular regions, at test points dense outside them and
off the three families. -/
theorem eventually_ncard_edgeRegions
    (T : EdgeRegions (M.curve i) (M.curve j) (M.curve l)) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (hdisj : Pairwise (Function.onFun Disjoint T.K)) (hadm : M.IsAdmissible)
    (hp : 2 < p) (hp' : p ≠ ⊤) (Δ : MultiAnalyticData M)
    (hfred : HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindex : HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _)
        (complexStructurePath _) (complexStructurePath _) 1 p)
    (x : M.Generator i j) (y : M.Generator j l) (v : M.Generator i l)
    (hx : x.1 = SymmetricProductSpace.mk fun k => T.Ψ k (-Complex.I))
    (hy : y.1 = SymmetricProductSpace.mk fun k => T.Ψ k (-1))
    (hv : v.1 = SymmetricProductSpace.mk fun k => T.Ψ k Complex.I) {D : Set M.Surface}
    (hw : range M.w ⊆ D) (hdense : (⋃ k, T.K k)ᶜ ⊆ closure D)
    (hoff : ∀ q ∈ D, q ∉ circleSet (M.curve i) ∧ q ∉ circleSet (M.curve j) ∧
      q ∉ circleSet (M.curve l))
    (hDK : ∀ q ∈ D, ∀ k, q ∉ T.K k)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (complexStructurePath _)))
    {L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)}
    (hL : ∀ n, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (L n))
    (hLlim : Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace M.Surface M.d))) :
    ∀ᶠ n in atTop, (trianglesVanishingAt M i j l (L n) x.1 y.1 v.1 D).ncard = 1 := by
  obtain ⟨hta, htb, htc⟩ := T.mem_torus
  obtain ⟨u, hu, huniq⟩ := setOf_smallTriangle_eq (a := range ∘ M.curve i)
    (b := range ∘ M.curve j) (c := range ∘ M.curve l) T.region hta htb htc hx hy hv hdisj hdense
    (fun q hq => (hoff q hq).1) (fun q hq => (hoff q hq).2.1) (fun q hq => (hoff q hq).2.2) hDK
  obtain ⟨-, -, h₀, -⟩ := huniq.superset rfl
  obtain ⟨hr₁, hr₂, hr₃⟩ := MultiAnalyticData.meetsEveryRegion_smallTriangles
    (D := M) (i := i) (j := j) (l := l) hjl T.region hdisj
    (fun k z h1 h2 h3 => mem_iUnion_of_mem_points (htb z h1 h2 h3)
      (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩))
    (fun k z h1 h2 h3 => mem_iUnion_of_mem_points (htc z h1 h2 h3)
      (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)) hdense
  have hsrc : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, T.Ψ k z ∈ (T.φ k).source := fun k z hz =>
    T.subset_source k ((T.region k).inv_mapsTo hz)
  have hback : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, (T.φ k).symm (T.φ k (T.Ψ k z)) = T.Ψ k z :=
    fun k z hz => (T.φ k).left_inv (hsrc k z hz)
  have he : ∀ k (s : ℝ), T.Ψ k (Complex.exp (s * Complex.I)) =
      (T.φ k).symm (T.φ k (T.Ψ k (Complex.exp (s * Complex.I)))) := fun k s =>
    (hback k _ (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le)).symm
  have himg : ∀ k, ((T.φ k).symm ∘ fun z => T.φ k (T.Ψ k z)) '' closedBall 0 1 ⊆ T.K k := fun k =>
    image_subset_iff.2 fun z hz =>
      Eq.subst (motive := fun q => q ∈ T.K k) (hback k z hz).symm ((T.region k).inv_mapsTo hz)
  exact FarFloer.Signs.eventually_ncard_immersedTriangle Δ hij hjl hil hp hp' hfred hindex h₀ hw
    (fun q hq k => ⟨fun e => (hoff q hq).1 (mem_iUnion.2 ⟨k, e⟩),
      fun e => (hoff q hq).2.1 (mem_iUnion.2 ⟨k, e⟩),
      fun e => (hoff q hq).2.2 (mem_iUnion.2 ⟨k, e⟩)⟩)
    huniq hJ hlim hL hLlim (w := fun k z => T.φ k (T.Ψ k z))
    (fun k => isImmersedChart_of_mem_maximalAtlas (T.chart_mem k))
    (fun k => (T.φ k).continuousOn.comp (T.region k).inv_continuousOn (hsrc k))
    (fun k z hz => (T.φ k).map_source (hsrc k z hz))
    (fun k k' hkk => (hdisj hkk).mono (himg k) (himg k'))
    (fun z => (hu z).trans (congrArg _ (funext fun k => (hback k z z.2).symm)))
    (Δ.hasPositiveDiscsAt_of_meetsEveryRegion hij hr₁ x)
    (Δ.hasPositiveDiscsAt_of_meetsEveryRegion hjl hr₂ y)
    (Δ.hasPositiveDiscsAt_of_meetsEveryRegion hil hr₃ v)
    (Δ.exists_bound_of_isAdmissible hadm hij hjl hil hw x y v) 1 1 1
    (σa := T.σa) (σb := T.σb) (σc := T.σc) (La := T.La) (Lb := T.Lb) (Lc := T.Lc)
    (fun s hs k => ((T.edges k).param_a s hs).trans (he k s))
    (fun s hs k => ((T.edges k).param_c s hs).trans (he k s))
    (fun s hs k => ((T.edges k).param_b s hs).trans (he k s))
    (fun k => (T.edges k).cont_a) (fun k => (T.edges k).cont_c) (fun k => (T.edges k).cont_b)
    (fun s hs k => (T.edges k).turn_a s hs) (fun s hs k => (T.edges k).turn_c s hs)
    (fun s hs k => (T.edges k).turn_b s hs) (mx := 0) (my := 0) (mv := 0)
    (fun k => by simpa using (T.edges k).vertex_x) (fun k => by simpa using (T.edges k).vertex_y)
    (fun k => by simpa using (T.edges k).vertex_v) fun k => by simp

/-- **One family for finitely many counts of one.** -/
theorem exists_nhds_forall_one_triangle (Δ : MultiAnalyticData M) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) {ι : Type*} [Finite ι] (x : M.Generator i j) (y : M.Generator j l)
    (v : M.Generator i l) (D : ι → Set M.Surface)
    (hone : ∀ k, ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ)
        (SymmetricProductSpace M.Surface M.d),
      (∀ n a, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n a)) →
      (∀ a, Tendsto (fun n => J n a) atTop (𝓝 (complexStructurePath _))) →
      ∀ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d),
        (∀ n, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (K n)) →
        Tendsto K atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace M.Surface M.d)) →
        ∀ᶠ n in atTop, (trianglesVanishingAt M i j l (K n) x.1 y.1 v.1 (D k)).ncard = 1) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
            (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ L, P L ∧ (∃ T, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
              (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L) ∧
            ∀ k, Nat.card {s : Weighted.Triangle (M.curve i) (M.curve j) (M.curve l) L x y v //
              ∀ q ∈ D k, IsTriangleMultiplicity q s.1.1 0} = 1 := by
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨O, hO, h⟩ := exists_nhds_forall_generic (hJ₀ i j).1 (hJ₀ j l).1
    (Q := fun L => ∀ k, (trianglesVanishingAt M i j l L x.1 y.1 v.1 (D k)).ncard = 1)
    fun J hJ hlim K hK hKlim => eventually_all.2 fun k => hone k J hJ hlim K hK hKlim
  refine ⟨O, hO, fun J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP => ?_⟩
  obtain ⟨L, ⟨hPL, hfam⟩, hL⟩ := h J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃
    (fun L => P L ∧ ∃ T, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L) fun T hT => by
    obtain ⟨hne, G, hG, hGd, hGP⟩ := hP T hT
    exact ⟨hne, G, hG, hGd, fun J hJ => ⟨hGP J hJ, T, J.2⟩⟩
  exact ⟨L, hPL, hfam, fun k => by rw [natCard_triangles_vanishing hij hjl hil]; exact hL k⟩

section Tops

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

/-- **One triangle at each corner of the tops**, in the auxiliary quadruple. -/
theorem eventually_ncard_topRegions {σ : ℝ} {m : ℤ} {c : ℝ}
    (T : F.TopRegions hε hε' σ m c) (hε8 : ε < 1 / 8) {hr : ε ≤ F.radius}
    (hσmc : IsCorner σ m c) {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
    {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
    (hadm : (F.auxQuadruple hε hε' hε8 hr hS hc).IsAdmissible) (hp : 2 < p) (hp' : p ≠ ⊤)
    (Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 hr hS hc))
    (hfred : HasTriangleFredholm (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindex : HasTriangleFredholmIndex (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (F.auxQuadruple hε hε' hε8 hr hS hc).d → ℂ)
      (SymmetricProductSpace (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
        (F.auxQuadruple hε hε' hε8 hr hS hc).d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (complexStructurePath _)))
    {L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (F.auxQuadruple hε hε' hε8 hr hS hc).d → ℂ)
      (SymmetricProductSpace (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
        (F.auxQuadruple hε hε' hε8 hr hS hc).d)}
    (hL : ∀ n, IsTriangleFamily (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (L n))
    (hLlim : Tendsto L atTop
      (𝓝 fun _ => complexStructure (SymmetricProductSpace
        (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
        (F.auxQuadruple hε hε' hε8 hr hS hc).d))) :
    ∀ᶠ n in atTop, (trianglesVanishingAt (F.auxQuadruple hε hε' hε8 hr hS hc) 1 2 3 (L n)
      (F.topFirst ε) (F.topSecond ε) F.topThird
      {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T.K k}).ncard = 1 := by
  have : ConnectedSpace S := hS.connectedSpace
  refine eventually_ncard_edgeRegions (M := F.auxQuadruple hε hε' hε8 hr hS hc) (i := 1) (j := 2)
    (l := 3) T.toEdgeRegions (by decide) (by decide) (by decide)
    (T.disjoint (by linarith) hr hσmc) hadm hp hp' Δ
    hfred hindex ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩ ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩
    ⟨F.topThird, F.topThird_mem ε⟩ T.top₁ T.top₂ T.top₃ ?_ (fun x hx => ?_)
    (fun q hq => ⟨fun e => hq.1 (Or.inl (Or.inl e)), fun e => hq.1 (Or.inl (Or.inr e)),
      fun e => hq.1 (Or.inr e)⟩) (fun q hq => hq.2) hJ hlim hL hLlim
  · exact range_subset_iff.2 fun _ => ⟨fun e => F.base_outside
      (F.upperSet_subset_inner hε hε8 hr e), T.base_notMem (by linarith) hr hσmc⟩
  have hKc : IsClosed (⋃ k, T.K k) := T.toEdgeRegions.isClosed_iUnion
  refine closure_mono (fun y hy => ?_) ((F.auxQuadruple hε hε' hε8 hr hS hc
    ).dense_compl_curves.open_subset_closure_inter hKc.isOpen_compl hx)
  exact ⟨fun e => hy.2 (e.elim (fun e => e.elim (fun e => mem_iUnion.2 ⟨1, e⟩)
    fun e => mem_iUnion.2 ⟨2, e⟩) fun e => mem_iUnion.2 ⟨3, e⟩),
    fun k hk => hy.1 (mem_iUnion.2 ⟨k, hk⟩)⟩

/-- **One family with one triangle at both corners.** -/
theorem exists_nhds_forall_corners {hε8 : ε < 1 / 8} {hr : ε ≤ F.radius}
    {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
    {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
    (hadm : (F.auxQuadruple hε hε' hε8 hr hS hc).IsAdmissible) (hp : 2 < p) (hp' : p ≠ ⊤)
    (Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 hr hS hc))
    (hfred : HasTriangleFredholm (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindex : HasTriangleFredholmIndex (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (T₁ : F.TopRegions hε hε' (-1) ((0 : ℤ) : ℝ) (3 / 10))
    (T₂ : F.TopRegions hε hε' 1 ((1 : ℤ) : ℝ) (7 / 10)) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace
        (F.auxQuadruple hε hε' hε8 hr hS hc).Surface (F.auxQuadruple hε hε' hε8 hr hS hc).d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
            (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
            (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
            Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ L, P L ∧ (∃ T, IsTriangleFamily (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
              (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
              (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
              Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L) ∧
            Nat.card {s : Weighted.Triangle ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
                ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
                ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 3) L
                ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
                ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ ⟨F.topThird, F.topThird_mem ε⟩ //
              ∀ q ∈ ({q | q ∉ F.upperSet hε hε' ∧ ∀ k, q ∉ T₁.K k} :
                  Set (F.auxQuadruple hε hε' hε8 hr hS hc).Surface),
                IsTriangleMultiplicity q s.1.1 0} = 1 ∧
            Nat.card {s : Weighted.Triangle ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
                ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
                ((F.auxQuadruple hε hε' hε8 hr hS hc).curve 3) L
                ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
                ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ ⟨F.topThird, F.topThird_mem ε⟩ //
              ∀ q ∈ ({q | q ∉ F.upperSet hε hε' ∧ ∀ k, q ∉ T₂.K k} :
                  Set (F.auxQuadruple hε hε' hε8 hr hS hc).Surface),
                IsTriangleMultiplicity q s.1.1 0} = 1 := by
  obtain ⟨O, hO, h⟩ := exists_nhds_forall_one_triangle Δ (i := 1) (j := 2) (l := 3)
    (by decide) (by decide) (by decide) ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
    ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ ⟨F.topThird, F.topThird_mem ε⟩
    (fun b : Bool => if b then {q | q ∉ F.upperSet hε hε' ∧ ∀ k, q ∉ T₂.K k}
      else {q | q ∉ F.upperSet hε hε' ∧ ∀ k, q ∉ T₁.K k})
    (Bool.rec
      (fun _ hJ hlim _ hL hLlim => eventually_ncard_topRegions T₁ hε8 (Or.inl ⟨rfl, rfl, rfl⟩)
        hadm hp hp' Δ hfred hindex hJ hlim hL hLlim)
      (fun _ hJ hlim _ hL hLlim => eventually_ncard_topRegions T₂ hε8 (Or.inr ⟨rfl, rfl, rfl⟩)
        hadm hp hp' Δ hfred hindex hJ hlim hL hLlim))
  refine ⟨O, hO, fun J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP => ?_⟩
  obtain ⟨L, hPL, hfam, hc⟩ := h J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP
  exact ⟨L, hPL, hfam, hc false, hc true⟩

end Tops

end FloerTheory.RectangleSigns

end
