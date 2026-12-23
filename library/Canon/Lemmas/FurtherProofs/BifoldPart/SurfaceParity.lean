/-
Surfaces in a bifold near which a marked connection is flat and has a parallel section.
-/
import Canon.Lemmas.InstantonFloer.TransverseSurface
import Canon.Lemmas.FurtherProofs.BifoldPart.HalfTurn
import Canon.Lemmas.TopManifold.PuncturedMonodromy

/-!
# The parity of the points of a surface

Let a marked connection be flat near a closed oriented surface in a bifold of dimension three, and
let a section of its adjoint bundle be parallel and without zeros there.  Then the surface meets the
singular set in an even number of points, and if it misses the singular set it meets the curve of
the marking in an even number of points: the transport along the section is a half turn round each
of these points.

## Main results

* `FurtherProofs.BifoldPart.even_card_link`: the points on the singular set.
* `FurtherProofs.BifoldPart.even_card_curve`: the points on the curve of the marking.
-/

open scoped Manifold ContDiff Topology Quaternion Real
open Set Filter InstantonWeb TopologicalSpace FloerAnalysis GaugeAnalysis Metric Topology InstantonFloer

noncomputable section

namespace GaugeAnalysis.FlatSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {w : Set M} {c : MarkedConnection A univ w}
  {σ : FlatSection c}

/-- **Round the curve** the transport is a half turn. -/
theorem transport_curve {Θ : ∀ ⦃x y : σ.offCurve⦄, Path x y → Additive Circle}
    {χ : σ.PieceFrame → σ.offCurve → Additive Circle} (hΘ : IsPathInvariant Θ)
    (hχ : ∀ a b : σ.PieceFrame, ∀ x : σ.offCurve, (x : M) ∈ frameSet a.frame →
      (x : M) ∈ frameSet b.frame → χ b x = χ a x + change b a x)
    (hΘχ : ∀ (a : σ.PieceFrame) (x y : σ.offCurve) (p : Path x y),
      (∀ t, (p t : M) ∈ frameSet a.frame) → Θ p = χ a y - χ a x)
    {f : ℂ × ℝ → M} (hf : IsOpenEmbedding f) (hfw : ∀ q, f q ∈ w ↔ q.1 = 0)
    (hfσ : ∀ q, f q ∈ σ.support) {r a : ℝ} (hr : 0 < r) {x : σ.offCurve} (p : Path x x)
    (hp : ∀ t : unitInterval, (p t : M) = f (r * Complex.exp (2 * π * t * Complex.I), a)) :
    Θ p = Additive.ofMul (Circle.exp π) := by
  set F : OffAxis → σ.offCurve := fun q => ⟨f (q.1, q.2), hfσ _, fun h => q.1.2 ((hfw _).1 h)⟩
  have hFc : Continuous F := (hf.continuous.comp (by fun_prop)).subtype_mk _
  obtain ⟨m, hm, -⟩ := exists_monodromy (hΘ.map hFc)
  let circ (ρ : {ρ : ℝ // 0 < ρ}) (a : ℝ) (z : Circle) : OffAxis := (⟨ρ * z, by simp [ρ.2.ne']⟩, a)
  have hcirc (ρ) (a : ℝ) : Continuous (circ ρ a) := by fun_prop
  have hexp (t : ℝ) : (Circle.exp ((1 - t) * 0 + t * (2 * π)) : ℂ) =
      Complex.exp (2 * π * t * Complex.I) := by
    rw [Circle.coe_exp]
    push_cast
    ring_nf
  have hm' (ρ) (a : ℝ) : Θ (curvePath (F ∘ circ ρ a) (hFc.comp (hcirc ρ a)) 0 (2 * π)) = m := by
    rw [← hm ρ a (curvePath (circ ρ a) (hcirc ρ a) 0 (2 * π)) ρ.2 fun t =>
      ⟨congrArg (ρ.1 * · : ℂ → ℂ) (hexp t), rfl⟩]
    exact IsPathInvariant.congr Θ _ _ fun t => rfl
  -- a box in a frame
  obtain ⟨i, y, hy, hyf⟩ := A.exists_chart (f 0)
  obtain ⟨k₀, hk₀, hyk, -⟩ := exists_frame (σ := σ) hy (hyf ▸ hfσ 0) univ_mem
  let g : ℝ × ℂ → M := f ∘ Prod.swap
  have hg : IsOpenEmbedding g := hf.comp (Homeomorph.prodComm ℝ ℂ).isOpenEmbedding
  obtain ⟨δ, hδ, hδk⟩ := Metric.mem_nhds_iff.1 (hg.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_frameSet k₀).mem_nhds (show g 0 ∈ frameSet k₀ from ⟨y, hyk, by rw [hk₀, hyf]; rfl⟩)))
  have hbox : modelBox δ = ball 0 δ := by
    have h1 : Ioo (-δ) δ = ball 0 δ := by rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    rw [modelBox, h1, ball_prod_same]
    rfl
  have h1 := transport_meridian hΘ hχ hΘχ (hg.toOpenPartialHomeomorph g).symm (δ := δ)
    (k₀ := k₀) (subset_univ _) (image_subset_iff.2 fun q _ => hfσ _)
      (image_subset_iff.2 (hbox ▸ hδk)) (fun q _ => hfw q.swap) (half_pos hδ) (half_lt_self hδ)
        (cv := F ∘ circ ⟨_, half_pos hδ⟩ 0) (hFc.comp (hcirc _ _)) fun z => rfl
  rw [← h1, hm', ← hm' ⟨r, hr⟩ a]
  refine IsPathInvariant.congr Θ _ _ fun t => Subtype.ext ((hp t).trans ?_)
  rw [← hexp]
  rfl

end GaugeAnalysis.FlatSection

namespace FurtherProofs.BifoldPart

/-- **A surface with half turns** round its points in a set meets the set in an even number of
points. -/
theorem even_card_of_half_turn {M : Type} [TopologicalSpace M] [T2Space M] {Z S V : Set M}
    {F : Finset S} (hF : IsTransverseSurface Z S F) (hV : IsOpen V) (hSV : S ⊆ V) {O : Opens M}
    (hO : V \ Z ⊆ O) {Θ : ∀ ⦃x y : O⦄, Path x y → Additive Circle} (hΘ : IsPathInvariant Θ)
    (h : ∀ f : ℂ × ℝ → M, IsOpenEmbedding f → range f ⊆ V → (∀ q, f q ∈ Z ↔ q.1 = 0) →
      ∀ (x : O) (p : Path x x), (∀ t : unitInterval,
        (p t : M) = f (Complex.exp (2 * π * t * Complex.I), 0)) →
          Θ p = Additive.ofMul (Circle.exp π)) :
    Even F.card := by
  have hFZ := hF.mem_iff
  obtain ⟨hc, ho, hch, c, hce, hc0, hcF⟩ := hF
  have := isCompact_iff_compactSpace.1 hc
  -- a collar inside the open set
  have hcV : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set S), c (x, s) ∈ V :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
      (hce.continuous.comp continuous_swap).continuousAt.eventually
        (hV.mem_nhds (show c (x, 0) ∈ V from (hc0 x).symm ▸ hSV x.2))
  obtain ⟨ε, hε, hεV⟩ := Metric.eventually_nhds_iff_ball.1 hcV
  let B := OpenPartialHomeomorph.univBall (0 : ℝ) ε
  have hB : IsOpenEmbedding B := B.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hB0 : B 0 = 0 := by simp [B]
  have hBε (s : ℝ) : B s ∈ ball 0 ε := by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) hε]
    exact B.map_source (by simp [B])
  -- the transport on the surface
  let ι (z : {z : S // z ∉ F}) : O := ⟨z, hO ⟨hSV z.1.2, fun hz => z.2 ((hFZ _).2 hz)⟩⟩
  have hι : Continuous ι := by fun_prop
  have h1 : Circle.exp π ^ F.card = 1 := TopManifold.pow_card_eq_one ho hch F
    (τ := fun {x y} p => (Θ (p.map hι)).toMul)
    (fun p q => by rw [← toMul_add, ← hΘ.trans, Path.map_trans])
    (fun p q hpq => congrArg _ ((hΘ.map hι).homotopic hpq)) fun φ hφ hφ0 x p hp hφF => by
      let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
        Complex.orthonormalBasisOneI.repr.toHomeomorph
      refine congrArg Additive.toMul (h (fun q => c (φ (e q.1), B q.2)) (hce.comp
        ((hφ.comp e.isOpenEmbedding).prodMap hB)) ?_ (fun q => ?_) _ (p.map hι) fun t => ?_)
      · rintro _ ⟨q, rfl⟩
        exact hεV _ (hBε q.2) _ (mem_univ _)
      · have h2 : c (φ (e q.1), B q.2) ∈ Z ↔ φ (e q.1) ∈ F := by
          rw [← mem_preimage, hcF]
          simp
        rw [h2]
        have he0 : e 0 = 0 := map_zero Complex.orthonormalBasisOneI.repr
        exact ⟨fun h3 => e.injective ((hφF _ h3).trans he0.symm), fun h3 => by rwa [h3, he0]⟩
      · have h2 : (2 * π * t * Complex.I : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I := by
          push_cast
          rfl
        have h3 (θ : ℝ) : e (Complex.exp (θ * Complex.I)) =
            WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
          ext i
          fin_cases i <;> simp [e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        rw [hB0, hc0, h2, h3]
        exact congrArg Subtype.val (hp t)
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  simp only [Circle.coe_pow, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h2
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).1 h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {K w S V : Set M} {A : BifoldAtlas 3 I M K} {c : MarkedConnection A univ w} {u : FrameZeroForm A}

omit [T2Space M] in
/-- A section without zeros over an open part. -/
private theorem support_flatSection {O : Opens M} {hO : Disjoint (O : Set M) K}
    {hu : c.bundle.IsZeroForm u}
    {hpar : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ O → ∀ μ, covDeriv c.form u i x μ = 0}
    {hflat : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ O → ∀ μ ν, curvature c.form i x μ ν = 0}
    (h : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ O → u i x ≠ 0) :
    (flatSection hO hu hpar hflat).support = univ := by
  refine eq_univ_of_forall fun m => ?_
  obtain ⟨p, x, hx, rfl⟩ := (atlas A O hO).exists_chart m
  exact ⟨p, x, hx, rfl, fun h1 => h p.index x (p.isRegularPoint hx).1 (p.chart_mem hx)
    ((zeroForm_apply hO u hx).symm.trans h1)⟩

/-- **Across the singular set** a surface with a parallel section has an even number of points. -/
theorem even_card_link (hK : IsClosed K) (hu : c.bundle.IsZeroForm u) (hV : IsOpen V)
    (hpar : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ V → (∀ μ, covDeriv c.form u i x μ = 0) ∧
      u i x ≠ 0 ∧ ∀ μ ν, curvature c.form i x μ ν = 0) (hSV : S ⊆ V) {F : Finset S}
    (hF : IsTransverseSurface K S F) : Even F.card := by
  let O : Opens M := ⟨V \ K, hV.sdiff hK⟩
  have hO : Disjoint (O : Set M) K := disjoint_sdiff_left
  obtain ⟨Θ, χ, hΘ, hχ, hΘχ⟩ := (flatSection hO hu (fun i x hx h => (hpar i x hx h.1).1)
    fun i x hx h => (hpar i x hx h.1).2.2).exists_squareTransport
      (support_flatSection fun i x hx h => (hpar i x hx h.1).2.1)
  refine even_card_of_half_turn hF hV hSV (O := O) subset_rfl hΘ fun f hf hfV hfK x p hp => ?_
  exact transport_singular hΘ hχ hΘχ hf hfK (fun q hq => ⟨hfV ⟨q, rfl⟩, fun h => hq ((hfK q).1 h)⟩)
    (fun i x hx hxf => hpar i x hx (hfV hxf)) (a := 0) one_pos p fun t => by
      rw [hp, Complex.ofReal_one, one_mul]

/-- **Across the curve** a surface with a parallel section has an even number of points. -/
theorem even_card_curve (hu : c.bundle.IsZeroForm u) (hV : IsOpen V) (hVK : Disjoint V K)
    (hpar : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ V → (∀ μ, covDeriv c.form u i x μ = 0) ∧
      u i x ≠ 0 ∧ ∀ μ ν, curvature c.form i x μ ν = 0) (hSV : S ⊆ V) {G : Finset S}
    (hG : IsTransverseSurface w S G) : Even G.card := by
  let O : Opens M := ⟨V, hV⟩
  let σ := flatSection (O := O) hVK hu (fun i x hx h => (hpar i x hx h).1)
    fun i x hx h => (hpar i x hx h).2.2
  have hσ : σ.support = univ := support_flatSection fun i x hx h => (hpar i x hx h).2.1
  obtain ⟨Θ, χ, hΘ, hχ, hΘχ⟩ := σ.exists_transport
  have hN : IsOpen (V \ w) := by
    convert O.isOpenEmbedding'.isOpenMap _ (isOpen_compl_curve (markedConnection hVK c))
    exact Set.ext fun x => ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩⟩
  let ι (x : (⟨V \ w, hN⟩ : Opens M)) : σ.offCurve := ⟨⟨x, x.2.1⟩, hσ ▸ mem_univ _, x.2.2⟩
  have hι : Continuous ι := by fun_prop
  refine even_card_of_half_turn hG hV hSV (O := ⟨V \ w, hN⟩) subset_rfl (hΘ.map hι)
    fun f hf hfV hfw x p hp => ?_
  refine FlatSection.transport_curve hΘ hχ hΘχ (f := fun q => (⟨f q, hfV ⟨q, rfl⟩⟩ : O)) ?_ hfw
    (fun q => hσ ▸ mem_univ _) (a := 0) one_pos (p.map hι) fun t => Subtype.ext ?_
  · exact .of_comp _ O.2.isOpenEmbedding_subtypeVal hf
  · rw [Complex.ofReal_one, one_mul]
    exact hp t

end FurtherProofs.BifoldPart
