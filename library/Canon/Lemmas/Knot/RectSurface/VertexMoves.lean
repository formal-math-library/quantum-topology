/-
Embeddings of the spine that are linear at the vertices.
-/
import Canon.Lemmas.Knot.RectSurface.Cutoff
import Canon.Lemmas.Knot.RectSurface.Realise

/-!
# Moves at the vertices of the spine

An embedding of the spine is spine isotopic to one that is linear at the vertices, that is, equal
to a vertex map without mixed term on the curve near each vertex.  Composed with the supported
transvections about the image of a vertex it takes any independent pair of directions at that
vertex to the first two coordinate vectors.

* `Knot.SpineModel.exists_isVertexLinear`: the linearisation.
* `Knot.SpineModel.IsVertexLinear.exists_aligned`: the directions at the vertices aligned.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {k j : ℕ} {O : Set (ℂ × ℂ)}

/-- The vertex between the circles `k` and `k + 1`. -/
def vertex (a : ℕ → ℝ) (k : ℕ) : ℂ × ℂ := (((a (k + 1) : ℝ) : ℂ), 0)

theorem loop_pi (g : ℕ) (a : ℕ → ℝ) (k : ℕ) : loop g a k (π : ℝ) = vertex a k := by
  have h : loopX a k (π : ℝ) = ((a (k + 1) : ℝ) : ℂ) := by
    rw [loopX_ofReal, Real.cos_pi]
    congr 1
    simp only [mid, rad]
    ring
  refine Prod.ext h ?_
  show rad a k * sin ((π : ℝ) : ℂ) * _ = 0
  rw [← ofReal_sin, Real.sin_pi]
  simp

theorem vertex_mem_spine (hr : IsRoots g a) (hk : k + 1 < 2 * g) : vertex a k ∈ spine g a :=
  loop_pi g a k ▸ loop_mem_spine hr (by omega) π

theorem eq_of_vertex_eq (hr : IsRoots g a) (hk : k + 1 < 2 * g) (hj : j + 1 < 2 * g)
    (h : vertex a k = vertex a j) : k = j :=
  Nat.succ_injective (hr.eq_of_eq (by omega) (by omega) (ofReal_inj.1 (congrArg Prod.fst h)))

/-- The only point of the spine over a root is its vertex. -/
theorem eq_vertex_of_re (hk : k + 1 ≤ 2 * g) {q : ℂ × ℂ} (hq : q ∈ spine g a)
    (h : q.1.re = a (k + 1)) : q = vertex a k := by
  have h1 : q.1 = ((a (k + 1) : ℝ) : ℂ) := Complex.ext (by simpa using h) (by simpa using hq.2.1)
  refine Prod.ext h1 ?_
  have h2 := mem_curve.1 hq.1
  rw [h1, poly, Finset.prod_eq_zero (Finset.mem_range.2 (by omega : k + 1 < 2 * g + 1))
    (sub_self _), mul_self_eq_zero] at h2
  exact h2

theorem vertexCoord_mul_I_pow (k : ℕ) (q : ℂ × ℂ) : vertexCoord k q * I ^ k = q.2 := by
  rw [vertexCoord, mul_assoc, ← mul_pow, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg],
    one_pow, mul_one]

/-- The map is smooth near the spine, embeds it, and on the curve near each vertex it is a vertex
map with the directions `A` and `B` and without mixed term. -/
structure IsVertexLinear (g : ℕ) (a : ℕ → ℝ) (O : Set (ℂ × ℂ))
    (f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)) (A B : ℕ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiffOn ℝ ∞ f O
  emb : IsSpineEmbedding g a f
  linear : ∀ k, k + 1 < 2 * g → ∀ᶠ q in 𝓝 (vertex a k), q ∈ curve g a →
    f q = vertexMap (f (vertex a k)) (A k) (B k) 0 k q

theorem differentiableAt_of_smooth (hO : IsOpen O) {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffOn ℝ ∞ f O)
    {q : ℂ × ℂ} (hq : q ∈ O) : DifferentiableAt ℝ f q :=
  (hf.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)

theorem differentiableAt_loop (hr : IsRoots g a) (hk : k < 2 * g) (θ : ℝ) :
    DifferentiableAt ℝ (loop g a k) (θ : ℂ) :=
  ((contDiffAt_loop (ofReal_mem_loopDomain hr hk θ)).differentiableAt (by simp)).restrictScalars ℝ

/-- **An embedding of the spine may be made linear at the vertices.** -/
theorem exists_isVertexLinear (hr : IsRoots g a) (hO : IsOpen O) (hsO : spine g a ⊆ O)
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiffOn ℝ ∞ f O) (he : IsSpineEmbedding g a f) :
    ∃ f' A B, IsVertexLinear g a O f' A B ∧ SpineIsotopic g a f f' := by
  -- the linear maps at the vertices, continued off the curve
  set S := Finset.range (2 * g - 1)
  have hS : ∀ {i}, i ∈ S ↔ i + 1 < 2 * g := fun {i} => by simp [S]; omega
  set Df : ℕ → (ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := fun i => fderiv ℝ f (vertex a i)
  set G : ℕ → ℂ × ℂ → ℂ × ℂ := fun i q =>
    (-(equation g a q) * (deriv (poly g a) (vertex a i).1)⁻¹, q.2)
  set Δ : ℕ → ℂ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i q => f (vertex a i) + Df i (G i q) - f q
    with hΔdef
  have hGs : ∀ i, ContDiff ℝ ∞ (G i) := fun i =>
    (((contDiff_equation g a).neg).mul contDiff_const).prodMk contDiff_snd
  have hΔs : ∀ i, ContDiffOn ℝ ∞ (Δ i) O := fun i =>
    (contDiff_const.add ((Df i).contDiff.comp (hGs i))).contDiffOn.sub hf
  have hv : ∀ {i}, i + 1 < 2 * g → vertex a i ∈ O := fun hi => hsO (vertex_mem_spine hr hi)
  have hpoly : ∀ {i}, i + 1 < 2 * g → poly g a (vertex a i).1 = 0 := fun {i} hi => by
    rw [← mem_curve.1 (vertex_mem_spine hr hi).1]
    exact mul_zero _
  have hG0 : ∀ {i}, i + 1 < 2 * g → G i (vertex a i) = 0 := fun {i} hi => by
    refine Prod.ext ?_ rfl
    show -(equation g a (vertex a i)) * _ = 0
    rw [equation, hpoly hi]
    simp [vertex]
  have hΔ0 : ∀ {i}, i + 1 < 2 * g → Δ i (vertex a i) = 0 := fun {i} hi => by
    simp [hΔdef, hG0 hi]
  have hΔ1 : ∀ {i}, i + 1 < 2 * g → fderiv ℝ (Δ i) (vertex a i) = 0 := by
    intro i hi
    have hG : HasFDerivAt (G i) (ContinuousLinearMap.id ℝ (ℂ × ℂ)) (vertex a i) := by
      have h1 : DifferentiableAt ℝ (equation g a) (vertex a i) :=
        (contDiff_equation g a).differentiable (by simp) _
      refine ((h1.hasFDerivAt.neg.mul_const _).prodMk hasFDerivAt_snd).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun w => Prod.ext ?_ rfl
      simp only [ContinuousLinearMap.prod_apply, smul_apply, neg_apply, smul_eq_mul,
        fderiv_real_equation, ContinuousLinearMap.id_apply]
      simp only [vertex, mul_zero, zero_mul, zero_sub, neg_neg]
      have hne := deriv_poly_ne_zero hr (hpoly hi)
      simp only [vertex] at hne
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hd : HasFDerivAt (Δ i) _ (vertex a i) :=
      ((hasFDerivAt_const (f (vertex a i)) (vertex a i)).add
        ((Df i).hasFDerivAt.comp _ hG)).sub
        (differentiableAt_of_smooth hO hf (hv hi)).hasFDerivAt
    rw [hd.fderiv, zero_add, ContinuousLinearMap.comp_id, sub_self]
  let b : ContDiffBump (0 : ℂ × ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  set H : ℕ → ℝ → ℂ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i => cutoff (vertex a i) b (Δ i)
  have hH : ∀ i ∈ S, ∀ q, _ := fun i hi q => tendsto_cutoff b (g := Δ i)
    ((hO.eventually_mem (hv (hS.1 hi))).mono fun x hx =>
      ((hΔs i).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
    (((hΔs i).continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
      (hO.mem_nhds (hv (hS.1 hi)))) (hΔ0 (hS.1 hi)) (hΔ1 (hS.1 hi)) q
  set F : ℝ × ℝ → ℂ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p q => f q + p.2 • ∑ i ∈ S, H i p.1 q with
    hFdef
  have hemb : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, IsSpineEmbedding g a (F (ε, t)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hpt : ∀ q : ℂ × ℂ, Tendsto (fun z : (ℝ × ℝ) × (ℂ × ℂ) => (z.1.1, z.2))
        (𝓝 ((0, t), q)) (𝓝 (0, q)) := fun q =>
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto _
    have hsum0 : ∀ q, ∑ i ∈ S, H i 0 q = 0 := fun q =>
      Finset.sum_eq_zero fun i _ => if_neg (lt_irrefl 0)
    have hF0 : F (0, t) = f := funext fun q => by simp [hFdef, hsum0]
    have hd : ∀ q ∈ spine g a, ∀ᶠ z : (ℝ × ℝ) × (ℂ × ℂ) in 𝓝 ((0, t), q),
        z.2 ∈ O ∧ ∀ i ∈ S, DifferentiableAt ℝ (H i z.1.1) z.2 := fun q hq =>
      (continuousAt_snd.eventually (hO.eventually_mem (hsO hq))).and
        (S.eventually_all.2 fun i hi => (hpt q).eventually (hH i hi q).1)
    refine eventually_isSpineEmbedding (F := F) (p₀ := ((0 : ℝ), t)) hr (fun q hq => ?_)
      (fun q hq => (hd q hq).mono fun z hz => (differentiableAt_of_smooth hO hf hz.1).add
        ((DifferentiableAt.fun_sum hz.2).const_smul z.1.2)) (fun q hq => ?_) (hF0.symm ▸ he)
    · show Tendsto _ _ (𝓝 (F (0, t) q))
      rw [hF0]
      have h1 : Tendsto (fun z : (ℝ × ℝ) × (ℂ × ℂ) => f z.2) (𝓝 ((0, t), q)) (𝓝 (f q)) :=
        (hf.contDiffAt (hO.mem_nhds (hsO hq))).continuousAt.tendsto.comp (continuous_snd.tendsto _)
      have h2 : Tendsto (fun z : (ℝ × ℝ) × (ℂ × ℂ) => ∑ i ∈ S, H i z.1.1 z.2) (𝓝 ((0, t), q))
          (𝓝 (∑ i ∈ S, 0)) := tendsto_finsetSum S fun i hi => (hH i hi q).2.1.comp (hpt q)
      simpa [Function.uncurry_def, hFdef] using
        h1.add (((continuous_snd.comp continuous_fst).tendsto ((((0 : ℝ), t), q))).smul h2)
    · have heq : (fun z : (ℝ × ℝ) × (ℂ × ℂ) => fderiv ℝ (F z.1) z.2) =ᶠ[𝓝 ((0, t), q)]
          fun z => fderiv ℝ f z.2 + z.1.2 • ∑ i ∈ S, fderiv ℝ (H i z.1.1) z.2 := by
        filter_upwards [hd q hq] with z hz
        exact ((differentiableAt_of_smooth hO hf hz.1).hasFDerivAt.add
          ((HasFDerivAt.fun_sum fun i hi => (hz.2 i hi).hasFDerivAt).const_smul z.1.2)).fderiv
      refine ContinuousAt.congr_of_eventuallyEq ?_ heq
      refine (((hf.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
        (hO.mem_nhds (hsO hq))).comp_of_eq continuousAt_snd rfl).add ?_
      refine (continuous_snd.comp continuous_fst).continuousAt.smul ?_
      show Tendsto _ _ (𝓝 (∑ i ∈ S, fderiv ℝ (H i 0) q))
      rw [Finset.sum_eq_zero (f := fun i => fderiv ℝ (H i 0) q) fun i _ => by
        rw [show H i 0 = fun _ => (0 : EuclideanSpace ℝ (Fin 3)) from funext fun x => if_neg
          (lt_irrefl 0),
          fderiv_fun_const, Pi.zero_apply]]
      have h2 : Tendsto (fun z : (ℝ × ℝ) × (ℂ × ℂ) => ∑ i ∈ S, fderiv ℝ (H i z.1.1) z.2)
          (𝓝 ((0, t), q)) (𝓝 (∑ i ∈ S, 0)) :=
        tendsto_finsetSum S fun i hi => (hH i hi q).2.2.1.comp (hpt q)
      simpa using h2
  have hsep : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ᶠ q in 𝓝 (vertex a i), H j ε q = 0 := by
    refine S.eventually_all.2 fun i hi => S.eventually_all.2 fun j hj => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · exact ((hH j hj (vertex a i)).2.2.2 fun h =>
        hij (eq_of_vertex_eq hr (hS.1 hi) (hS.1 hj) h)).curry_nhds.mono fun _ h _ => h
  obtain ⟨ε, ⟨hεe, hεs⟩, hε⟩ := (((hemb.and hsep).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have hsm : ContDiffOn ℝ ∞ (uncurry fun t => F (ε, t)) (univ ×ˢ O) :=
    (hf.comp contDiffOn_snd fun z hz => hz.2).add (contDiffOn_fst.smul
      (ContDiffOn.sum fun i _ z hz => ((contDiffAt_cutoff b
        ((hΔs i).contDiffAt (hO.mem_nhds hz.2))).comp z contDiffAt_snd).contDiffWithinAt))
  refine ⟨F (ε, 1), fun i => Df i (0, I ^ i), fun i => Df i (0, I ^ (i + 1)),
    ⟨hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq => ⟨trivial, hq⟩,
      hεe 1 (right_mem_Icc.2 zero_le_one), fun i hi => ?_⟩, ?_⟩
  · have hval : ∀ᶠ q in 𝓝 (vertex a i), ∑ l ∈ S, H l ε q = Δ i q := by
      have h1 : ∀ᶠ q in 𝓝 (vertex a i), ∀ l ∈ S, l ≠ i → H l ε q = 0 :=
        S.eventually_all.2 fun l hl => by
          by_cases h : l = i
          · exact Eventually.of_forall fun _ h' => absurd h h'
          · exact (hεs i (hS.2 hi) l hl fun e => h e.symm).mono fun _ h' _ => h'
      filter_upwards [h1, Metric.closedBall_mem_nhds (vertex a i)
        (mul_pos hε b.rIn_pos)] with q hq hq'
      rw [Finset.sum_eq_single i hq fun h => absurd (hS.2 hi) h]
      exact cutoff_eq_of_le b _ hε (by rwa [← dist_eq_norm])
    have hF : ∀ᶠ q in 𝓝 (vertex a i), F (ε, 1) q = f (vertex a i) + Df i (G i q) :=
      hval.mono fun q hq => by simp [hFdef, hq, hΔdef]
    have hFv : F (ε, 1) (vertex a i) = f (vertex a i) := by
      rw [hF.self_of_nhds, hG0 hi, map_zero, add_zero]
    filter_upwards [hF] with q hq hc
    rw [hq, hFv, vertexMap, smul_zero, add_zero, ← map_smul, ← map_smul, add_assoc, ← map_add]
    congr 2
    refine Prod.ext ?_ ?_
    · show -(equation g a q) * _ = _
      rw [show equation g a q = 0 from hc]
      simp
    · show q.2 = _
      conv_lhs => rw [← vertexCoord_mul_I_pow i q, ← re_add_im (vertexCoord i q)]
      simp only [Prod.smul_mk, Prod.mk_add_mk, real_smul, pow_succ]
      ring
  · have h0 : F (ε, 0) = f := funext fun q => by simp [hFdef]
    have := spineIsotopic_of_family hr hO hsO hsm fun t ht => hεe t ht
    rwa [h0] at this

theorem IsSpineEmbedding.comp (hr : IsRoots g a) (hO : IsOpen O) (hsO : spine g a ⊆ O)
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiffOn ℝ ∞ f O) (h : IsSpineEmbedding g a f)
      {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : Differentiable ℝ Φ) (hi : Injective Φ) (hd : ∀ x, Injective (fderiv ℝ Φ x)) :
    IsSpineEmbedding g a (Φ ∘ f) :=
  ⟨fun k hk j hj θ φ he => h.inj k hk j hj θ φ (hi he), fun k hk θ => by
    rw [Function.comp_assoc, fderiv_comp _ (hΦ _)
      ((differentiableAt_of_smooth hO hf (hsO (loop_mem_spine hr hk θ))).comp _
        (differentiableAt_loop hr hk θ))]
    exact (hd _).comp (h.immersive k hk θ)⟩

/-- A family of injective immersions of space moves an embedding by a spine isotopy. -/
theorem spineIsotopic_comp (hr : IsRoots g a) (hO : IsOpen O) (hsO : spine g a ⊆ O)
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiffOn ℝ ∞ f O) (h : IsSpineEmbedding g a f)
    {Φ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΦ : ContDiff ℝ ∞ (uncurry Φ))
      (h0 : ∀ x, Φ 0 x = x)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective (Φ t) ∧ ∀ x, Injective (fderiv ℝ (Φ t) x)) :
    ContDiffOn ℝ ∞ (Φ 1 ∘ f) O ∧ IsSpineEmbedding g a (Φ 1 ∘ f) ∧
      SpineIsotopic g a f (Φ 1 ∘ f) := by
  have hΦt : ∀ t, ContDiff ℝ ∞ (Φ t) := fun t => hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hemb : ∀ t ∈ Icc (0 : ℝ) 1, IsSpineEmbedding g a (Φ t ∘ f) := fun t ht =>
    h.comp hr hO hsO hf ((hΦt t).differentiable (by simp)) (hinj t ht).1 (hinj t ht).2
  refine ⟨(hΦt 1).comp_contDiffOn hf, hemb 1 (right_mem_Icc.2 zero_le_one), ?_⟩
  have := spineIsotopic_of_family hr hO hsO (f := fun t => Φ t ∘ f)
    (hΦ.comp_contDiffOn (contDiffOn_fst.prodMk (hf.comp contDiffOn_snd fun z hz => hz.2))) hemb
  rwa [show Φ 0 ∘ f = f from funext fun x => h0 (f x)] at this

namespace IsVertexLinear

variable {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} {A B : ℕ → EuclideanSpace ℝ (Fin 3)}

theorem spineIsotopic_refl (hr : IsRoots g a) (hO : IsOpen O) (hsO : spine g a ⊆ O)
    (h : IsVertexLinear g a O f A B) : SpineIsotopic g a f f :=
  spineIsotopic_of_family hr hO hsO (f := fun _ => f)
    (h.smooth.comp contDiffOn_snd fun _ hz => hz.2) fun _ _ => h.emb

/-- The directions at a vertex are independent. -/
theorem independent (hr : IsRoots g a) (h : IsVertexLinear g a O f A B) (hk : k + 1 < 2 * g) :
    LinearIndependent ℝ ![A k, B k] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have hk' : k < 2 * g := by omega
  have hζ := ofReal_mem_loopDomain hr hk' π
  set d := deriv (loop g a k) ((π : ℝ) : ℂ) with hd
  have hl : HasFDerivAt (loop g a k) (fderiv ℝ (loop g a k) (π : ℝ)) (π : ℝ) :=
    (differentiableAt_loop hr hk' π).hasFDerivAt
  have heq : f ∘ loop g a k =ᶠ[𝓝 ((π : ℝ) : ℂ)]
      vertexMap (f (vertex a k)) (A k) (B k) 0 k ∘ loop g a k := by
    have hto : Tendsto (loop g a k) (𝓝 ((π : ℝ) : ℂ)) (𝓝 (vertex a k)) :=
      loop_pi g a k ▸ hl.continuousAt.tendsto
    filter_upwards [hto.eventually (h.linear k hk),
      (isOpen_loopDomain g a k).mem_nhds hζ] with z hz hz'
    exact hz (loop_mem_curve hk' hz')
  set v : ℂ := vertexCoord k d with hvdef
  have hd1 : d.1 = 0 := by
    rw [hd, deriv_fst_loop hζ, ← ofReal_sin, Real.sin_pi]
    simp
  have hv : v ≠ 0 := by
    refine mul_ne_zero (fun h2 => deriv_loop_ne_zero hr hk' hζ (Prod.ext hd1 h2))
      (pow_ne_zero _ (neg_ne_zero.2 I_ne_zero))
  let T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := reCLM.smulRight (A k) + imCLM.smulRight (B k)
  let V : ℂ × ℂ →L[ℝ] ℂ :=
    (((ContinuousLinearMap.mul ℂ ℂ).flip ((-I) ^ k)).comp
      (ContinuousLinearMap.snd ℂ ℂ ℂ)).restrictScalars ℝ
  have hVm : HasFDerivAt (vertexMap (f (vertex a k)) (A k) (B k) 0 k) (T.comp V)
      (loop g a k (π : ℝ)) := by
    refine ((T.comp V).hasFDerivAt.const_add (f (vertex a k))).congr_of_eventuallyEq
      (Eventually.of_forall fun q => ?_)
    simp [vertexMap, vertexCoord, T, V, add_assoc, mul_comm]
  have hF := (hVm.comp _ hl).congr_of_eventuallyEq heq
  have h1 := h.emb.immersive k hk' π
  rw [hF.fderiv] at h1
  set z : ℂ := (s + t * I) / v with hz
  have h2 : ((T.comp V).comp (fderiv ℝ (loop g a k) (π : ℝ))) z = 0 := by
    rw [ContinuousLinearMap.comp_apply, fderiv_real_loop hr hk']
    have e : V (z • d) = s + t * I := by
      show (z • d).2 * (-I) ^ k = _
      rw [Prod.smul_snd, smul_eq_mul, mul_assoc]
      exact div_mul_cancel₀ _ hv
    rw [ContinuousLinearMap.comp_apply, e]
    simpa [T] using hst
  have h3 := (injective_iff_map_eq_zero _).1 h1 z h2
  rw [hz, div_eq_zero_iff, or_iff_left hv] at h3
  exact ⟨by simpa using congrArg Complex.re h3, by simpa using congrArg Complex.im h3⟩

theorem map_vertex_ne (hr : IsRoots g a) (h : IsVertexLinear g a O f A B) (hk : k + 1 < 2 * g)
    (hj : j + 1 < 2 * g) (hne : k ≠ j) : f (vertex a k) ≠ f (vertex a j) := fun he =>
  hne (eq_of_vertex_eq hr hk hj
    (h.emb.injOn hr (vertex_mem_spine hr hk) (vertex_mem_spine hr hj) he))

/-- A transvection about the image of one vertex. -/
theorem exists_transvect (hr : IsRoots g a) (hO : IsOpen O) (hsO : spine g a ⊆ O)
    (h : IsVertexLinear g a O f A B) (hk : k + 1 < 2 * g) (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      {u : EuclideanSpace ℝ (Fin 3)}
    (hu : φ u = 0) :
    ∃ f', IsVertexLinear g a O f' (update A k (A k + φ (A k) • u))
        (update B k (B k + φ (B k) • u)) ∧ SpineIsotopic g a f f' ∧
      ∀ i, i + 1 < 2 * g → f' (vertex a i) = f (vertex a i) := by
  set p := f (vertex a k) with hp
  have hev : ∀ᶠ R in 𝓝 (0 : ℝ), ∀ i ∈ Finset.range (2 * g - 1), i ≠ k →
      R < dist (f (vertex a i)) p := by
    refine (Finset.range (2 * g - 1)).eventually_all.2 fun i hi => ?_
    by_cases hik : i = k
    · exact Eventually.of_forall fun _ h' => absurd hik h'
    · exact (eventually_lt_nhds (dist_pos.2 (h.map_vertex_ne hr
        (by simp at hi; omega) hk hik))).mono fun _ h' _ => h'
  obtain ⟨R, hRd, hR⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨Φ, hΦ, hΦ0, hΦinj, hΦoff, hΦp⟩ := exists_supported_transvection p hR φ hu
  obtain ⟨hsm, hemb, hiso⟩ := spineIsotopic_comp hr hO hsO h.smooth h.emb hΦ hΦ0 hΦinj
  have hpt : ∀ i, i + 1 < 2 * g → (Φ 1 ∘ f) (vertex a i) = f (vertex a i) := fun i hi => by
    rcases eq_or_ne i k with rfl | hik
    · simpa using hΦp.self_of_nhds
    · exact hΦoff 1 _ (hRd i (Finset.mem_range.2 (by omega)) hik).le
  refine ⟨Φ 1 ∘ f, ⟨hsm, hemb, fun i hi => ?_⟩, hiso, hpt⟩
  have hcont : ContinuousAt f (vertex a i) :=
    (differentiableAt_of_smooth hO h.smooth (hsO (vertex_mem_spine hr hi))).continuousAt
  rw [hpt i hi]
  rcases eq_or_ne i k with rfl | hik
  · filter_upwards [h.linear i hi, hcont.eventually hΦp] with q hq hΦq hc
    rw [update_self, update_self, Function.comp_apply, hΦq, hq hc, ← hp]
    simp only [vertexMap, smul_zero, add_zero, map_add, map_smul, map_sub, smul_eq_mul]
    module
  · filter_upwards [h.linear i hi, (hcont.dist continuousAt_const).eventually
      (eventually_gt_nhds (hRd i (Finset.mem_range.2 (by omega)) hik))] with q hq hR' hc
    rw [update_of_ne hik, update_of_ne hik, Function.comp_apply, hΦoff 1 _ hR'.le, hq hc]

end IsVertexLinear

/-- A property of pairs of directions that holds for the first two coordinate vectors and is
pulled back by transvections holds for every independent pair. -/
theorem pair_induction {P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Prop}
    (base : P (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))
    (step : ∀ A B (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) u, φ u = 0 → P (A + φ A • u) (B + φ B •
      u) → P A B)
    {A B : EuclideanSpace ℝ (Fin 3)} (h : LinearIndependent ℝ ![A, B]) : P A B := by
  let ψ : ℝ → ℝ → ℝ → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun x y z =>
    x • EuclideanSpace.proj 0 + y • EuclideanSpace.proj 1 + z • EuclideanSpace.proj 2
  have hψ : ∀ x y z (v : EuclideanSpace ℝ (Fin 3)), ψ x y z v = x * v 0 + y * v 1 + z * v 2 := fun x
    y z v => by
    simp [ψ]
  have hindep : ∀ {A B : EuclideanSpace ℝ (Fin 3)} (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) {u}, φ u =
    0 → LinearIndependent ℝ ![A, B] →
      LinearIndependent ℝ ![A + φ A • u, B + φ B • u] := fun {A B} φ {u} hu h => by
    refine LinearIndependent.pair_iff.2 fun s t hst => LinearIndependent.pair_iff.1 h s t ?_
    have h1 := congrArg φ hst
    simp only [map_add, map_smul, hu, smul_eq_mul, mul_zero, add_zero, map_zero] at h1
    rw [show s • A + t • B = (s • (A + φ A • u) + t • (B + φ B • u)) -
      (s * φ A + t * φ B) • u by module, hst, h1]
    simp
  -- move a vector by one transvection
  have move : ∀ (A B : EuclideanSpace ℝ (Fin 3)) (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin 3)), φ A = 1 → φ w = 1 →
      LinearIndependent ℝ ![A, B] →
      (∀ B', LinearIndependent ℝ ![w, B'] → P w B') → P A B := fun A B φ w hA hw h hP => by
    refine step A B φ (w - A) (by rw [map_sub, hA, hw, sub_self]) ?_
    have h' := hindep φ (u := w - A) (by rw [map_sub, hA, hw, sub_self]) h
    rw [hA, one_smul, add_sub_cancel] at h' ⊢
    exact hP _ h'
  -- the second vector, the first being aligned
  have second : ∀ B, LinearIndependent ℝ ![EuclideanSpace.single (0 : Fin 3) (1 : ℝ), B] →
      P (EuclideanSpace.single 0 1) B := by
    have hz : ∀ B : EuclideanSpace ℝ (Fin 3), B 2 ≠ 0 → P (EuclideanSpace.single 0 1) B := fun B hB
      => by
      refine step _ _ (ψ 0 1 ((1 - B 1) / B 2)) (EuclideanSpace.single 1 1 - B) ?_ ?_
      · rw [map_sub, hψ, hψ]
        simp
        field_simp
        ring
      · rw [show ψ 0 1 ((1 - B 1) / B 2) (EuclideanSpace.single 0 1) = 0 by rw [hψ]; simp,
          show ψ 0 1 ((1 - B 1) / B 2) B = 1 by rw [hψ]; field_simp; ring, zero_smul, one_smul,
          add_zero, add_sub_cancel]
        exact base
    intro B hB
    by_cases h2 : B 2 = 0
    swap
    · exact hz B h2
    have h1 : B 1 ≠ 0 := fun h1 => by
      have := LinearIndependent.pair_iff.1 hB (B 0) (-1) (by
        ext i; fin_cases i <;> simp [h1, h2])
      simp at this
    refine step _ _ (ψ 0 (B 1)⁻¹ 1) (EuclideanSpace.single 2 1 - B) ?_ ?_
    · rw [map_sub, hψ, hψ]
      simp [h2, h1]
    · rw [show ψ 0 (B 1)⁻¹ 1 (EuclideanSpace.single 0 1) = 0 by rw [hψ]; simp,
        show ψ 0 (B 1)⁻¹ 1 B = 1 by rw [hψ]; simp [h2, h1], zero_smul, one_smul, add_zero,
        add_sub_cancel]
      exact hz _ (by simp)
  have hfirst : ∀ A B : EuclideanSpace ℝ (Fin 3), A 1 ≠ 0 ∨ A 2 ≠ 0 → LinearIndependent ℝ ![A, B] →
    P A B := by
    rintro A B (hA | hA) h
    · exact move A B (ψ 1 ((1 - A 0) / A 1) 0) _ (by rw [hψ]; field_simp; ring)
        (by rw [hψ]; simp) h second
    · exact move A B (ψ 1 0 ((1 - A 0) / A 2)) _ (by rw [hψ]; field_simp; ring)
        (by rw [hψ]; simp) h second
  by_cases hA : A 1 ≠ 0 ∨ A 2 ≠ 0
  · exact hfirst A B hA h
  · simp only [ne_eq, not_or, not_not] at hA
    have h0 : A 0 ≠ 0 := fun h0 => by
      have hA0 : A = 0 := by ext i; fin_cases i <;> simp [h0, hA]
      exact h.ne_zero 0 (by simpa using hA0)
    exact move A B (ψ (A 0)⁻¹ 0 1) (EuclideanSpace.single 2 1)
      (by rw [hψ]; simp [h0, hA.2]) (by rw [hψ]; simp) h
      fun B' h' => hfirst _ B' (Or.inr (by simp)) h'

/-- **The directions at all vertices may be aligned with the first two axes.** -/
theorem IsVertexLinear.exists_aligned (hr : IsRoots g a) (hO : IsOpen O) (hsO : spine g a ⊆ O)
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} {A B : ℕ → EuclideanSpace ℝ (Fin 3)}
      (h : IsVertexLinear g a O f A B) :
    ∃ f', IsVertexLinear g a O f' (fun _ => EuclideanSpace.single 0 1)
        (fun _ => EuclideanSpace.single 1 1) ∧ SpineIsotopic g a f f' ∧
      ∀ i, i + 1 < 2 * g → f' (vertex a i) = f (vertex a i) := by
  suffices H : ∀ n, ∃ f' A' B', IsVertexLinear g a O f' A' B' ∧ SpineIsotopic g a f f' ∧
      (∀ i, i + 1 < 2 * g → f' (vertex a i) = f (vertex a i)) ∧
      ∀ i, i + 1 < 2 * g → i < n →
        A' i = EuclideanSpace.single 0 1 ∧ B' i = EuclideanSpace.single 1 1 by
    obtain ⟨f', A', B', h', hiso, hpt, hal⟩ := H (2 * g)
    refine ⟨f', ⟨h'.smooth, h'.emb, fun i hi => ?_⟩, hiso, hpt⟩
    obtain ⟨e1, e2⟩ := hal i hi (by omega)
    rw [← e1, ← e2]
    exact h'.linear i hi
  intro n
  induction n with
  | zero => exact ⟨f, A, B, h, h.spineIsotopic_refl hr hO hsO, fun _ _ => rfl, by omega⟩
  | succ n ih =>
    obtain ⟨f₁, A₁, B₁, h₁, hiso₁, hpt₁, hal₁⟩ := ih
    by_cases hn : n + 1 < 2 * g
    swap
    · exact ⟨f₁, A₁, B₁, h₁, hiso₁, hpt₁, fun i hi hin => hal₁ i hi (by omega)⟩
    refine pair_induction (P := fun u v => ∀ f' A' B', IsVertexLinear g a O f' A' B' →
      SpineIsotopic g a f f' → (∀ i, i + 1 < 2 * g → f' (vertex a i) = f (vertex a i)) →
      (∀ i, i + 1 < 2 * g → i < n →
        A' i = EuclideanSpace.single 0 1 ∧ B' i = EuclideanSpace.single 1 1) →
      A' n = u → B' n = v → _) ?_ ?_ (h₁.independent hr hn) f₁ A₁ B₁ h₁ hiso₁ hpt₁ hal₁ rfl rfl
    · intro f' A' B' h' hiso hpt hal hu hv
      refine ⟨f', A', B', h', hiso, hpt, fun i hi hin => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hin with hlt | rfl
      exacts [hal i hi hlt, ⟨hu, hv⟩]
    · intro u v φ w hw hP f' A' B' h' hiso hpt hal hu hv
      obtain ⟨f'', h'', hiso'', hpt''⟩ := h'.exists_transvect hr hO hsO hn φ hw
      refine hP f'' _ _ h'' (hiso.trans hiso'') (fun i hi => (hpt'' i hi).trans (hpt i hi))
        (fun i hi hin => ?_) (by rw [update_self, hu]) (by rw [update_self, hv])
      rw [update_of_ne (by omega), update_of_ne (by omega)]
      exact hal i hi hin

end Knot.SpineModel

end
