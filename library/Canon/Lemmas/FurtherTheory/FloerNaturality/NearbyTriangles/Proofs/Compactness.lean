/-
Triangles for nearby surfaces have convergent subsequences.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Bubbling
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.ChartsConvergence
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Concentration
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Continuation
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Deficit
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Energy
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.PullbackBubbles
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.TurnIndex

/-!
# Compactness of triangles for nearby surfaces

Let families over the triangle for nearby surfaces have a limit for the surface of the data.  With
one basepoint, triangles of these families that bubble leave a composite of a triangle of the limit
and discs whose index is smaller by at least two.  So triangles of bounded multiplicities and of the
least index that triangles of the limit can have converge along a subsequence.

## Main results

* `FurtherTheory.FloerNaturality.IsTriangleFamilyLimit.exists_isBoundedChart`: the bounded charts.
* `FurtherTheory.FloerNaturality.IsTriangleFamilyLimit.exists_subseq_tendsto_triangle`: the
  convergence.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Complex Metric Set Function Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace D.Surface D.d)}

omit [NormedSpace ℝ P] in
/-- A limit of families along another filter. -/
theorem IsTriangleFamilyLimit.comp_tendsto {R : ℝ} {ι : Type*} {𝔩 : Filter ι} {τ : ι → P}
    {J : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hlim : IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R 𝔩 τ J K a₀ J₀ K₀) {κ : Type*}
    {𝔪 : Filter κ} {φ : κ → ι} (hφ : Tendsto φ 𝔪 𝔩) :
    IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R 𝔪 (fun n => τ (φ n)) (fun n => J (φ n))
      (fun n => K (φ n)) a₀ J₀ K₀ where
  base_path := hlim.base_path
  base_family := hlim.base_family
  path := hφ.eventually hlim.path
  family := hφ.eventually hlim.family
  tendsto_param := hlim.tendsto_param.comp hφ
  tendsto_path k := (hlim.tendsto_path k).comp hφ
  tendsto_family := hlim.tendsto_family.comp hφ

variable (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W)
  {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T a₀} (hσ : ∀ x, h a₀ x = σ x) (hWV : W ⊆ Δ.nearDiagonal)
  {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) [Subsingleton (Fin D.k)] (m₀ : Fin D.k)
  {R : ℝ}
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
  (hA : HasPositiveIndexOn D (J₀ 0) A) (hB : HasPositiveIndexOn D (J₀ 1) B)
  (hC : HasPositiveIndexOn D (J₀ 2) C) {M : ℕ} {μ₀ : ℤ}
  (h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ).Nonempty →
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) → ∀ μ,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → μ₀ ≤ μ)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} (hx : x ∈ A) (hy : y ∈ B)
  (hv : v ∈ C) {ψ : ℕ → D.TriClass x y v}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hM : ∀ n, ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z (ψ n) k → k ≤ (M : ℤ))

include hF hσ hWV hij hjl hil m₀ hA hB hC h0 hx hy hv hM

/-- **Bounded charts for nearby surfaces.**  With one basepoint, where discs of the limit paths have
positive index and triangles of the limit family of multiplicities at most `M` have index at least
`μ₀`, the triangles of these multiplicities, of index at most `μ₀ + 1` and of bounded energy of a
sequence of families with this limit have bounded charts. -/
theorem IsTriangleFamilyLimit.exists_isBoundedChart {τ : ℕ → P}
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hlim : IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R atTop τ J K a₀ J₀ K₀)
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) (ψ n)) {r : ℝ} (hr : ball a₀ r ⊆ U)
    (hgood : ∀ n, τ n ∈ ball a₀ r ∧
      (∀ k, IsNearlySymmetricThrough (Φ (τ n)) Δ.nearDiagonal Δ.metric (J n k)) ∧
      IsTriangleFamilyThrough (Φ (τ n)) Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) R (K n))
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) {L : ℝ≥0}
    (hL : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ L)
    (hμ : ∀ n, ∃ μ ≤ μ₀ + 1,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (ψ n) μ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : SymmetricProductSpace D.Surface D.d → E}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e) :
    ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' K K₀ (J₀ 0) u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' K K₀ (J₀ 1) u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' K K₀ (J₀ 2) u := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hU := fun n => hr (hgood n).1
  have hpath := fun k => isNearlySymmetricPathFor_of_base hF hσ (hlim.base_path k)
  have hfam := isTriangleFamily_of_base hF hσ i j l hlim.base_family
  obtain ⟨CD, hCD⟩ := exists_forall_dirichletIntegral_cornerForm_le G (he i j hij).contMDiff
  have hreg := fun n => (triangle_regularity hF (hU n) hWV hij hjl hil ((hgood n).2.1 0)
    ((hgood n).2.1 1) ((hgood n).2.1 2) (hgood n).2.2 (hu n)).1
  have hdir : ∀ (c : Circle) n,
      dirichletIntegral (e ∘ cornerForm c (diskExtension (u n))) univ ≤ ENNReal.ofReal (CD * L) :=
    fun c n => by
      refine (hCD c (u n) (hu n).choose_spec.2.1).trans ((mul_le_mul_right (hL n) _).trans_eq ?_)
      rw [← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
  -- the triangles read on the fixed surface
  choose f hf hpos using fun n => exists_isPositiveTriangle_comparison hF hWV hr (hgood n).1
    (hgood n).2.2 (hu n)
  have hfu : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (e (f n z)) (e (u n z)) < ε := fun ε hε => by
    filter_upwards [Metric.tendstoUniformly_iff.1 (hF.tendstoUniformly_comparisonMap
      (he i j hij).contMDiff.continuous hlim.tendsto_param) ε hε] with n hn z
    rw [dist_comm, hf]
    exact hn (u n z)
  obtain ⟨t, ht⟩ := MultiDiagram.exists_turn_maps hij hjl hil m₀
  by_contra hnot
  obtain ⟨φ, x', y', v', c₀, U₀, B₀, L₁, L₂, L₃, hφ, hU₀, hcore, hconc⟩ :=
    exists_bubbling_of_isTorusFamily hij hjl hil (hpath 0) (hpath 1) (hpath 2)
      (fun n => isTorusFamily_of_through hF (hU n) hWV (hgood n).2.2)
      (isTorusFamily_of_isTriangleFamily Δ hfam) hlim.tendsto_family he
      (fun n => isStripSolution_triangle (hgood n).2.2 (hu n) (hreg n)) (hdir 1) (hdir circleNegI)
      hfu (hlim.meetsAtConcentration hF hWV hij hjl hil hu hf (he i j hij).contMDiff)
      (fun n V hV => ⟨(hu n).choose.1 V hV, (hpos n).whitney.choose.1 V hV⟩)
      (fun n V hV => ⟨(hu n).choose.2.1 V hV, (hpos n).whitney.choose.2.1 V hV⟩)
      (fun n V hV => ⟨(hu n).choose.2.2.1 V hV, (hpos n).whitney.choose.2.2.1 V hV⟩) t hnot
  have hemb := (he i j hij).isClosedEmbedding.isEmbedding
  have hx' : x' ∈ A := L₁.chain.last ▸ (hA.mem_iff_of_isDiscChain L₁.chain _).2 hx
  have hy' : y' ∈ B := L₂.chain.last ▸ (hB.mem_iff_of_isDiscChain L₂.chain _).2 hy
  have hv' : v' ∈ C := (hC.mem_iff_of_isDiscChain L₃.chain _).1 (L₃.chain.last.symm ▸ hv)
  let M₁ : VertexBreaking Δ t e 1 (-1) (fun k => f (φ k)) x x' :=
    { L₁ with chain := (hA.isIndexChain hij L₁.chain hx).mono zero_le_one }
  let M₂ : VertexBreaking Δ t e (-I) (-1) (fun k => f (φ k)) y y' :=
    { L₂ with chain := (hB.isIndexChain hjl L₂.chain hy).mono zero_le_one }
  let M₃ : VertexBreaking Δ t e 1 1 (fun k => f (φ k)) v' v :=
    { L₃ with chain := (hC.isIndexChain hil L₃.chain hv').mono zero_le_one }
  obtain ⟨ν₀, hν₀, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) c₀
  have hc₀ : D.IndexAtLeast c₀ μ₀ := ⟨ν₀, hν₀, h0 x' hx' y' hy' v' hv' c₀ ⟨U₀, hU₀⟩
    (fun z hz k hk => multiplicity_le_of_limit hfam hemb (fun n => hpos (φ n)) hU₀ hcore M₁ M₂ M₃
      hz (fun n => hM (φ n) z hz) hk) ν₀ hν₀⟩
  obtain ⟨k, c, ⟨ν, hν, hν0⟩, ⟨n, a, hn, ha, hlt⟩, uc, huc, rfl, hturn⟩ :=
    exists_deficit_class hij hjl hil hfam hemb (fun n => hpos (φ n))
      (fun n m => hM (φ n) _ (Δ.w_mem m)) hU₀ hc₀ hcore M₁ M₂ M₃ hconc
  obtain ⟨μ, hle, hμk⟩ := hμ (φ k)
  obtain ⟨hfW, hfc⟩ := (hpos (φ k)).whitney
  rw [← hfc] at hμk ha
  have := ht x y v uc (f (φ k)) huc hfW ν μ (n m₀) (a m₀) hν hμk (hn m₀) (ha m₀) hturn
  rw [Fintype.sum_subsingleton _ m₀, Fintype.sum_subsingleton _ m₀] at hlt
  omega

/-- **Compactness for nearby surfaces.**  With one basepoint, where discs of the limit paths have
positive index and triangles of the limit family of multiplicities at most `M` have index at least
`μ₀`, triangles of these multiplicities and of index at most `μ₀` of families with this limit have a
subsequence of one class that converges to a triangle of the limit family of this class. -/
theorem IsTriangleFamilyLimit.exists_subseq_tendsto_triangle {ι : Type*} {𝔩 : Filter ι} {τ : ι → P}
    {J : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hlim : IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R 𝔩 τ J K a₀ J₀ K₀) {o : ℕ → ι}
    (ho : Tendsto o atTop 𝔩) (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K (o n)) (ψ n))
    (hμ : ∀ n, ∃ μ ≤ μ₀,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (ψ n) μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : D.TriClass x y v, (∀ᶠ n in atTop, ψ (φ n) = c) ∧
      ∃ w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ c, Tendsto (fun n => u (φ n)) atTop (𝓝 w) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨_, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hF.isOpen_params a₀ hF.base_mem
  obtain ⟨L, hL⟩ := hlim.exists_eventually_energy_le hF hWV G hij hjl hil
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ho.eventually (hL.and ((hlim.tendsto_param.eventually
    (ball_mem_nhds a₀ hr)).and (hlim.path.and hlim.family))))
  have hgood := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  have hpath := fun k => isNearlySymmetricPathFor_of_base hF hσ (hlim.base_path k)
  obtain ⟨T', A', h₁, h₂, h₃⟩ := IsTriangleFamilyLimit.exists_isBoundedChart hF hσ hWV hij hjl hil
    m₀ hA hB hC h0 hx hy hv (fun n => hM (n + n₀))
    (hlim.comp_tendsto (ho.comp (tendsto_add_atTop_nat n₀))) (fun n => hu (n + n₀)) hrU
    (fun n => (hgood n).2) G (L := L * M)
    (fun n => by
      rw [ENNReal.coe_mul, ENNReal.coe_natCast]
      exact (hgood n).1 x y v _ _ (hu _) M (hM _))
    (fun n => (hμ (n + n₀)).imp fun _ h => ⟨h.1.trans (by simp), h.2⟩) he
  obtain ⟨φ, hφ, c, hc, w, hw, ht⟩ := exists_subseq_tendsto_of_charts Δ hij hjl hil (hpath 0)
    (hpath 1) (hpath 2) hA hB hC (fun z hz => sq_of_mem_ball hlim.base_family hz) h0 hx hy hv
    (fun n => hu (n + n₀)) (fun n => hμ (n + n₀)) (fun n => hM (n + n₀)) he h₁ h₂ h₃
  exact ⟨fun n => φ n + n₀, fun a b h => Nat.add_lt_add_right (hφ h) _, c, hc, w, hw, ht⟩

end FurtherTheory.FloerNaturality
