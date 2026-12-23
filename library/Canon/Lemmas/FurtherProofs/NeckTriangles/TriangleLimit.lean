/-
The limit of triangles outside shrinking squares when their index is minimal.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Composite
import Canon.Lemmas.FurtherProofs.NeckTriangles.LimitCount

/-!
# The limit of triangles of minimal index

Maps of the disc that are triangles outside boundedly many squares whose sides tend to zero have a
subsequence with a holomorphic triangle and chains of holomorphic discs as limits.  When the count
of crossings with the divisors of the basepoints and the turns of maps to the circle leave no room
for an index larger than zero, there are no discs, and the triangle has the corners of the maps,
index zero and all the crossings.

## Main results

* `FurtherProofs.NeckTriangles.exists_limits_off_squares`: the limits.
* `FurtherProofs.NeckTriangles.exists_subseq_tendsto_triangle`: the limit of minimal index.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open SymmetricProductSpace (points)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FamilySpace (Family)

/-- A solution for structures that follow a path on a smaller set solves the equation of the path
there. -/
theorem isStripSolution_path {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X}
    {F : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {O O' : Set (ℝ × ℝ)}
    {v : ℝ × ℝ → X} (hv : IsStripSolution T₀ T₁ F O v) (hO' : IsOpen O')
    (hsub : O' ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ O)
    {P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hP : ∀ z ∈ O' ∩ Icc (0 : ℝ) 1 ×ˢ univ, F z = P z.1) :
    IsStripSolution T₀ T₁ (fun z => P z.1) O' v := by
  have h := hv.congr_inter hO' hsub fun _ _ => rfl
  exact ⟨h.isOpen, h.contMDiffOn, fun z hz => by
    rw [← hP z ⟨hz.1, Ioo_subset_Icc_self hz.2.1, mem_univ _⟩]
    exact h.equation z hz, h.edge_zero, h.edge_one⟩

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂] {Z₁ : ℕ → ι₁ → ℝ × ℝ} {Z₂ : ℕ → ι₂ → ℝ × ℝ} {δ : ℕ → ℝ}
  (hδ : Tendsto δ atTop (𝓝 0)) {ε c A : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε < 1)
  (hεc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ≠ 0 → dist p 0 ≤ ε → (turnCoord I p).2 < -c)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  {f : ℕ → ℂ → SymmetricProductSpace D.Surface D.d}
  (hf : ∀ n, IsTriangleOffSquares e J ε c A (δ n) (Z₁ n) (Z₂ n) x y v (f n))
  {κ : Type*} [Fintype κ] (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
  {G : ℕ → κ → C(closedBall (0 : ℂ) 1, Circle)}
  (hG₁ : ∀ n k, ∀ p ∈ ({p | ε < dist p 0} ∩ farFrom (Z₁ n) (δ n)) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
    cornerForm 1 (diskExtension (G n k)) p = h k (cornerForm 1 (f n) p))
  (hG₂ : ∀ n k, ∀ p ∈ ({p | p.2 < -c} ∩ farFrom (Z₂ n) (δ n)) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
    cornerForm (-I) (diskExtension (G n k)) p = h k (cornerForm (-I) (f n) p))
  (hG : ∀ n k, ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ) = -I → G n k z = h k x.1) ∧
    ((z : ℂ) = -1 → G n k z = h k y.1) ∧ ((z : ℂ) = I → G n k z = h k v.1))

include hij hjl hil hab hbc hac hfam he hδ hc hε hε1 hεc hf hG₁ hG₂ hG in
/-- **The limits.**  Triangles outside squares whose sides tend to zero have a subsequence that
converges in the open disc, off a finite set about whose other points there are no squares, to a
holomorphic triangle, with discs at the three vertices. -/
theorem exists_limits_off_squares :
    ∃ (φ : ℕ → ℕ) (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l)
      (c₀ : D.TriClass x' y' v')
      (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (F : Set ℂ)
      (_ : EndLimits Δ e Jab 1 (-1) (fun n => f (φ n)) (fun n => farFrom (Z₁ (φ n)) (δ (φ n))) h
        (fun n => G (φ n)) x x')
      (_ : EndLimits Δ e Jbc (-I) (-1) (fun n => f (φ n)) (fun n => farFrom (Z₂ (φ n)) (δ (φ n))) h
        (fun n => G (φ n)) y y')
      (_ : EndLimits Δ e Jac 1 1 (fun n => f (φ n)) (fun n => farFrom (Z₁ (φ n)) (δ (φ n))) h
        (fun n => G (φ n)) v' v),
      StrictMono φ ∧ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c₀ ∧ F.Finite ∧
      TendstoLocallyUniformlyOn (fun n z => e (f (φ n) z)) (fun z => e (diskExtension U z)) atTop
        (ball 0 1 \ F) ∧
      TendstoLocallyUniformlyOn (fun n => diskExtension (ContinuousMap.pi (G (φ n))))
        (diskExtension ((ContinuousMap.pi h).comp U)) atTop (ball 0 1 \ F) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ F, ∃ s > 0, ∀ᶠ n in atTop,
        closedBall z s ⊆ goodPoints ε c (δ (φ n)) (Z₁ (φ n)) (Z₂ (φ n)) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨θ, x', y', v', c₀, U, B₁, B₂, hθ, hU, hB₁, hB₂, hl₁, hl₂, hav₁, hav₂⟩ :=
    exists_subseq_triangle_off_squares Δ hij hjl hil hfam he hδ hc hε hε1 hεc
      fun n => (hf n).toIsSolutionOffSquares
  obtain ⟨hUW, -, -, -⟩ := id hU
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  -- how far out the ends begin
  set R : ℝ := |T| + c + ε + 1 with hR
  have hneg : ∀ {z : ℝ × ℝ}, R < -1 * z.2 →
      z.2 < 0 ∧ z.2 < -T ∧ z.2 < -c ∧ ε < dist z 0 := fun {z} hz => by
    have h1 := le_abs_self T
    have h2 := abs_nonneg T
    refine ⟨by linarith, by linarith, by linarith, lt_of_lt_of_le ?_ (le_max_right _ _)⟩
    rw [Real.dist_eq, Prod.snd_zero, sub_zero]
    linarith [neg_le_abs z.2]
  have hpos : ∀ {z : ℝ × ℝ}, R < 1 * z.2 → 0 < z.2 ∧ T < z.2 ∧ ε < dist z 0 := fun {z} hz => by
    have h1 := le_abs_self T
    have h2 := abs_nonneg T
    refine ⟨by linarith, by linarith, lt_of_lt_of_le ?_ (le_max_right _ _)⟩
    rw [Real.dist_eq, Prod.snd_zero, sub_zero]
    linarith [le_abs_self z.2]
  have hopen₁ : ∀ (σ : ℝ) n, IsOpen ({z : ℝ × ℝ | R < σ * z.2} ∩ farFrom (Z₁ n) (δ n)) :=
    fun σ n => (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_farFrom _ _)
  have hopen₂ : ∀ (σ : ℝ) n, IsOpen ({z : ℝ × ℝ | R < σ * z.2} ∩ farFrom (Z₂ n) (δ n)) :=
    fun σ n => (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_farFrom _ _)
  have hsub : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {u : ℕ → ℝ × ℝ → W} {g : ℝ × ℝ → W}
      {s : Set (ℝ × ℝ)}, TendstoLocallyUniformlyOn u g atTop s →
      TendstoLocallyUniformlyOn (fun n => u (φ n)) g atTop s := fun hφ _ _ _ h V hV z hz =>
    (h V hV z hz).imp fun _ ht => ⟨ht.1, hφ.tendsto_atTop.eventually ht.2⟩
  -- the three vertices, one after another
  obtain ⟨φ₁, hφ₁, ⟨L₁⟩⟩ := exists_endLimits Δ hij hab (he i j hij) norm_one (Or.inr rfl) (R := R)
    (hδ.comp hθ.tendsto_atTop) (Z := fun n => Z₁ (θ n)) (f := fun n => f (θ n))
    (fun n => isStripSolution_path (hf (θ n)).lower (hopen₁ (-1) _)
      (fun z hz => ⟨Or.inr (hneg hz.1.1).1, (hneg hz.1.1).2.2.2, hz.1.2⟩)
      fun z hz => (Δ.eq_path_of_mem_ends hfam hz.2).1 (hneg hz.1.1).2.1 (hneg hz.1.1).1)
    (fun n => (hf (θ n)).strip_le.trans' (lintegral_mono_set fun z hz =>
      ⟨hz.1, (hneg hz.2.1).2.2.2, hz.2.2⟩)) hB₁
    (hl₁.mono fun z hz => ⟨⟨(hneg hz.1.1).2.2.2, hz.1.2⟩, hz.2⟩) hav₁
    (x := x) (x' := x') (x₀ := x) (x₁ := x') (fun n => (hf (θ n)).first)
    (fun V hV => hUW.1 V (by simpa using hV)) (Or.inr ⟨rfl, rfl, rfl⟩) h (G := fun n => G (θ n))
    (fun n k z hz => hG₁ (θ n) k z ⟨⟨(hneg hz.1.1).2.2.2, hz.1.2⟩, hz.2⟩)
    fun n k V hV => (hG (θ n) k V).1 (by simpa using hV)
  obtain ⟨φ₂, hφ₂, ⟨L₂⟩⟩ := exists_endLimits Δ hjl hbc (he j l hjl) (r := -I) (by simp)
    (Or.inr rfl) (R := R) (hδ.comp (hθ.comp hφ₁).tendsto_atTop) (Z := fun n => Z₂ (θ (φ₁ n)))
    (f := fun n => f (θ (φ₁ n)))
    (fun n => isStripSolution_path (hf (θ (φ₁ n))).corner (hopen₂ (-1) _)
      (fun z hz => ⟨(hneg hz.1.1).2.2.1, hz.1.2⟩)
      fun z hz => (Δ.eq_path_of_mem_ends hfam hz.2).2.1 (hneg hz.1.1).2.1 (hneg hz.1.1).1)
    (fun n => (hf (θ (φ₁ n))).corner_le.trans' (lintegral_mono_set fun z hz =>
      ⟨hz.1, (hneg hz.2.1).2.2.1, hz.2.2⟩)) hB₂
    ((hsub hφ₁ hl₂).mono fun z hz => ⟨⟨(hneg hz.1.1).2.2.1, hz.1.2⟩, hz.2⟩)
    (fun z hz => (hav₂ z hz).imp fun s hs => ⟨hs.1, hφ₁.tendsto_atTop.eventually hs.2⟩)
    (x := y) (x' := y') (x₀ := y) (x₁ := y') (fun n => (hf (θ (φ₁ n))).second)
    (fun V hV => hUW.2.1 V (by simpa using hV)) (Or.inr ⟨rfl, rfl, rfl⟩) h
    (G := fun n => G (θ (φ₁ n)))
    (fun n k z hz => hG₂ (θ (φ₁ n)) k z ⟨⟨(hneg hz.1.1).2.2.1, hz.1.2⟩, hz.2⟩)
    fun n k V hV => (hG (θ (φ₁ n)) k V).2.1 (by simpa using hV)
  have hφ₁₂ := hφ₁.comp hφ₂
  obtain ⟨φ₃, hφ₃, ⟨L₃⟩⟩ := exists_endLimits Δ hil hac (he i l hil) norm_one (Or.inl rfl) (R := R)
    (hδ.comp (hθ.comp hφ₁₂).tendsto_atTop) (Z := fun n => Z₁ (θ (φ₁ (φ₂ n))))
    (f := fun n => f (θ (φ₁ (φ₂ n))))
    (fun n => isStripSolution_path (hf (θ (φ₁ (φ₂ n)))).upper (hopen₁ 1 _)
      (fun z hz => ⟨Or.inr (hpos hz.1.1).1, (hpos hz.1.1).2.2, hz.1.2⟩)
      fun z hz => (Δ.eq_path_of_mem_ends hfam hz.2).2.2 (hpos hz.1.1).2.1 (hpos hz.1.1).1)
    (fun n => (hf (θ (φ₁ (φ₂ n)))).strip_le.trans' (lintegral_mono_set fun z hz =>
      ⟨hz.1, (hpos hz.2.1).2.2, hz.2.2⟩)) hB₁
    ((hsub hφ₁₂ hl₁).mono fun z hz => ⟨⟨(hpos hz.1.1).2.2, hz.1.2⟩, hz.2⟩)
    (fun z hz => (hav₁ z hz).imp fun s hs => ⟨hs.1, hφ₁₂.tendsto_atTop.eventually hs.2⟩)
    (x := v) (x' := v') (x₀ := v') (x₁ := v) (fun n => (hf (θ (φ₁ (φ₂ n)))).third)
    (fun V hV => hUW.2.2.1 V (by simpa using hV)) (Or.inl ⟨rfl, rfl, rfl⟩) h
    (G := fun n => G (θ (φ₁ (φ₂ n))))
    (fun n k z hz => hG₁ (θ (φ₁ (φ₂ n))) k z ⟨⟨(hpos hz.1.1).2.2, hz.1.2⟩, hz.2⟩)
    fun n k V hV => (hG (θ (φ₁ (φ₂ n))) k V).2.2 (by simpa using hV)
  have hφ := hφ₁₂.comp hφ₃
  have hl₁' := hsub hφ hl₁
  have hl₂' := hsub hφ hl₂
  have hav₁' : ∀ z ∉ B₁, ∃ s > 0, ∀ᶠ n in atTop, closedBall z s ⊆
      farFrom (Z₁ (θ (φ₁ (φ₂ (φ₃ n))))) (δ (θ (φ₁ (φ₂ (φ₃ n))))) := fun z hz =>
    (hav₁ z hz).imp fun s hs => ⟨hs.1, hφ.tendsto_atTop.eventually hs.2⟩
  have hav₂' : ∀ z ∉ B₂, ∃ s > 0, ∀ᶠ n in atTop, closedBall z s ⊆
      farFrom (Z₂ (θ (φ₁ (φ₂ (φ₃ n))))) (δ (θ (φ₁ (φ₂ (φ₃ n))))) := fun z hz =>
    (hav₂ z hz).imp fun s hs => ⟨hs.1, hφ.tendsto_atTop.eventually hs.2⟩
  -- the maps to the circle
  have hlim : ∀ {r : ℂ} {Q B : Set (ℝ × ℝ)} {Y : ℕ → Set (ℝ × ℝ)},
      TendstoLocallyUniformlyOn (fun n => e ∘ cornerForm r (f (θ (φ₁ (φ₂ (φ₃ n))))))
        (e ∘ cornerForm r (diskExtension U)) atTop ((Q ∩ S) \ B) →
      (∀ z ∉ B, ∃ s > 0, ∀ᶠ n in atTop, closedBall z s ⊆ Y (θ (φ₁ (φ₂ (φ₃ n))))) →
      (∀ n k, ∀ p ∈ (Q ∩ Y n) ∩ S,
        cornerForm r (diskExtension (G n k)) p = h k (cornerForm r (f n) p)) →
      TendstoLocallyUniformlyOn
        (fun n => cornerForm r (diskExtension (ContinuousMap.pi (G (θ (φ₁ (φ₂ (φ₃ n))))))))
        (cornerForm r (diskExtension ((ContinuousMap.pi h).comp U))) atTop ((Q ∩ S) \ B) := by
    intro r Q B Y hl hY hGY V hV z hz
    obtain ⟨t, ht, hev⟩ := tendstoLocallyUniformlyOn_comp
      (he i j hij).isClosedEmbedding.isEmbedding (ContinuousMap.pi h).continuous hl V hV z hz
    obtain ⟨s, hs, hev'⟩ := hY z hz.2
    refine ⟨t ∩ (closedBall z s ∩ ((Q ∩ S) \ B)), inter_mem ht (inter_mem
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hs)) self_mem_nhdsWithin), ?_⟩
    filter_upwards [hev, hev'] with n h1 h2 p hp
    have hg : cornerForm r (diskExtension (ContinuousMap.pi (G (θ (φ₁ (φ₂ (φ₃ n))))))) p =
        ContinuousMap.pi h (cornerForm r (f (θ (φ₁ (φ₂ (φ₃ n))))) p) := funext fun k =>
      (MaslovTransport.diskExtension_comp (ContinuousMap.eval k) _ _).symm.trans
        (hGY _ k p ⟨⟨hp.2.2.1.1, h2 hp.2.1⟩, hp.2.2.1.2⟩)
    have hU' : cornerForm r (diskExtension ((ContinuousMap.pi h).comp U)) p =
        ContinuousMap.pi h (cornerForm r (diskExtension U) p) :=
      MaslovTransport.diskExtension_comp _ U _
    rw [hg, hU']
    exact h1 p hp.1
  refine ⟨fun n => θ (φ₁ (φ₂ (φ₃ n))), x', y', v', c₀, U, _, (L₁.compSubseq hφ₂).compSubseq hφ₃,
    L₂.compSubseq hφ₃, L₃, hθ.comp hφ, hU, (hB₁.image _).union (hB₂.image _),
    tendstoLocallyUniformlyOn_ball_of_charts hε1 hεc hl₁' hl₂',
    tendstoLocallyUniformlyOn_ball_of_charts hε1 hεc (hlim hl₁' hav₁' hG₁) (hlim hl₂' hav₂' hG₂),
    fun z hz => eventually_closedBall_subset_goodPoints hεc hav₁' hav₂' hz⟩

include hij hjl hil hab hbc hac hfam he hδ hc hε hε1 hεc hf hG₁ hG₂ hG in
/-- **The limit of minimal index.**  Let non-constant discs have positive index and triangles
non-negative index.  Let the maps meet the divisor of each point of a nonempty open set in the
region of the `m`-th basepoint at most `K m` times off the squares, and let classes of their corners
along which `h` turns as `G n` have index at most twice the excess of their multiplicities over `K`
less the number `σ n`.  Then a subsequence converges to a triangle with the corners of the maps, of
index zero and with the multiplicities `K`, and `σ` vanishes at the end of it. -/
theorem exists_subseq_tendsto_triangle (h1ab : D.HasPositiveIndex i j Jab)
    (h1bc : D.HasPositiveIndex j l Jbc) (h1ac : D.HasPositiveIndex i l Jac)
    (h0 : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v) (μ : ℤ), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ).Nonempty →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → 0 ≤ μ)
    {K : Fin D.k → ℕ} {P : Fin D.k → Set D.Surface} (hPo : ∀ m, IsOpen (P m))
    (hPne : ∀ m, (P m).Nonempty)
    (hPw : ∀ m, P m ⊆ connectedComponentIn (⋃ a, familySet D.curve a)ᶜ (D.w m))
    (hPV : ∀ m, ∀ p ∈ P m, ∀ q : Fin D.d → D.Surface, (∃ k, q k = p) →
      SymmetricProductSpace.mk q ∈ Δ.nearDiagonal)
    (hK : ∀ m, ∀ q ∈ P m, ∀ n,
      {z ∈ goodPoints ε c (δ n) (Z₁ n) (Z₂ n) | q ∈ points (f n z)}.Finite ∧
        {z ∈ goodPoints ε c (δ n) (Z₁ n) (Z₂ n) | q ∈ points (f n z)}.ncard ≤ K m)
    {σ : ℕ → ℤ} (hσ : ∀ n, 0 ≤ σ n)
    (hdeg : ∀ n (uc : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (huc : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 uc),
      (∀ k (Θc Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θc z) = h k (uc z)) →
        (∀ z, Circle.exp (Θ z) = G n k z) → ∀ z z' : closedBall (0 : ℂ) 1,
          (z : ℂ) ∈ ({-I, -1, I} : Set ℂ) → (z' : ℂ) ∈ ({-I, -1, I} : Set ℂ) →
          Θ z' - Θ z = Θc z' - Θc z) →
      ∀ (μ : ℤ) (a : Fin D.k → ℤ), IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j)
          (range ∘ D.curve l) (Quot.mk _ ⟨uc, huc⟩ : D.TriClass x y v) μ →
        (∀ m, IsTriangleMultiplicity (D.w m) (Quot.mk _ ⟨uc, huc⟩ : D.TriClass x y v) (a m)) →
        μ + 2 * ∑ m, (K m : ℤ) + σ n ≤ 2 * ∑ m, a m) :
    ∃ (φ : ℕ → ℕ) (ψ : D.TriClass x y v)
      (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (F : Set ℂ),
      StrictMono φ ∧ (∀ᶠ n in atTop, σ (φ n) = 0) ∧ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      (∀ m, IsTriangleMultiplicity (D.w m) ψ (K m)) ∧ F.Finite ∧
      TendstoLocallyUniformlyOn (fun n z => e (f (φ n) z)) (fun z => e (diskExtension U z)) atTop
        (ball 0 1 \ F) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ F, ∃ s > 0, ∀ᶠ n in atTop,
        closedBall z s ⊆ goodPoints ε c (δ (φ n)) (Z₁ (φ n)) (Z₂ (φ n)) := by
  classical
  obtain ⟨φ, x', y', v', c₀, U, F, L₁, L₂, L₃, hφ, hU, hF, hlim, hGlim, hav⟩ :=
    exists_limits_off_squares Δ hij hjl hil hab hbc hac hfam he hδ hc hε hε1 hεc hf h hG₁ hG₂ hG
  have hoff : ∀ m a k, D.w m ∉ (range ∘ D.curve a) k := fun m a => D.w_notMem_circle' m a
  choose n₀ hn₀ _ using fun m => existsUnique_isTriangleMultiplicity (hoff m i) (hoff m j)
    (hoff m l) c₀
  choose n₁ hn₁ _ using fun m k => CLS.existsUnique_hasClassMultiplicity (hoff m i) (hoff m j)
    (Quot.mk _ ⟨L₁.disc k, L₁.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (L₁.node k.castSucc) (L₁.node k.succ))
  choose n₂ hn₂ _ using fun m k => CLS.existsUnique_hasClassMultiplicity (hoff m j) (hoff m l)
    (Quot.mk _ ⟨L₂.disc k, L₂.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (L₂.node k.castSucc) (L₂.node k.succ))
  choose n₃ hn₃ _ using fun m k => CLS.existsUnique_hasClassMultiplicity (hoff m i) (hoff m l)
    (Quot.mk _ ⟨L₃.disc k, L₃.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) (L₃.node k.castSucc) (L₃.node k.succ))
  -- the count
  have hcount := fun m => add_sum_le_of_limits hfam (he i j hij).isClosedEmbedding.isInducing
    (fun n => hf (φ n)) L₁ L₂ L₃ hU hF hlim hav (hPo m) (hPne m) (hPw m) (hPV m)
    (fun q hq n => hK m q hq (φ n)) (hn₀ m) (hn₁ m) (hn₂ m) (hn₃ m)
  -- the index of the composite
  obtain ⟨ν₀, hν₀, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) c₀
  have hν₀0 := h0 _ _ _ _ _ ⟨U, hU⟩ hν₀
  obtain ⟨hUW, rfl, -, -⟩ := id hU
  obtain ⟨uc, huc, ⟨ν, hν, hνle⟩, hm, hturn⟩ := exists_composite_class hij hjl hil h1ab h1bc h1ac
    L₁ L₂ L₃ hUW ⟨ν₀, hν₀, le_rfl⟩ hoff hn₀ hn₁ hn₂ hn₃ (fun n => hG (φ n)) hF hGlim
  have hKm : ∀ m, n₀ m + ∑ k, n₁ m (L₁.place k) + ∑ k, n₂ m (L₂.place k) +
      ∑ k, n₃ m (L₃.place k) ≤ K m := fun m => by
    linarith [hcount m, L₁.sum_place_le (Δ.w_mem m) (hn₁ m),
      L₂.sum_place_le (Δ.w_mem m) (hn₂ m), L₃.sum_place_le (Δ.w_mem m) (hn₃ m)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun m (_ : m ∈ Finset.univ) => hKm m
  have hσ₀ : ∀ᶠ n in atTop, σ (φ n) = 0 := hturn.mono fun n hn => by
    have hd := hdeg (φ n) uc huc hn ν _ hν hm
    have hn0 := hσ (φ n)
    omega
  obtain ⟨n, hn⟩ := hturn.exists
  have hd := hdeg (φ n) uc huc hn ν _ hν hm
  have hn0 := hσ (φ n)
  have hlen : L₁.length = 0 ∧ L₂.length = 0 ∧ L₃.length = 0 ∧ ν₀ = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hKeq := (Finset.sum_eq_sum_iff_of_le fun m (_ : m ∈ Finset.univ) => hKm m).1
    (le_antisymm hsum (by linarith [(Nat.cast_nonneg L₁.length : (0 : ℤ) ≤ _)]))
  obtain ⟨h₁, h₂, h₃, rfl⟩ := hlen
  obtain rfl := L₁.eq_of_length_eq_zero h₁
  obtain rfl := L₂.eq_of_length_eq_zero h₂
  obtain rfl := L₃.eq_of_length_eq_zero h₃
  refine ⟨φ, Quot.mk _ ⟨U, hUW⟩, U, F, hφ, hσ₀, hU, hν₀, fun m => ?_, hF, hlim, hav⟩
  have : IsEmpty (Fin L₁.length) := by rw [h₁]; infer_instance
  have : IsEmpty (Fin L₂.length) := by rw [h₂]; infer_instance
  have : IsEmpty (Fin L₃.length) := by rw [h₃]; infer_instance
  have hm := hKeq m (Finset.mem_univ m)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hm
  exact hm ▸ hn₀ m

end FurtherProofs.NeckTriangles

end
