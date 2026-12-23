/-
The poles of the second row and the target.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.Collision
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.RootValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Embedding
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleCoordinate
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleLimit
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleRows

/-!
# The poles of the second row and the target

Let a curve in a fibre of the slice, with planes, be holomorphic off one point, where the first row
`(A, B)` of its polynomial of matrices converges and the second row `(C, E)` has a simple pole.  The
first row is `(x - q) (C₁, E₁)` there and the residue of the second row is `s (C₁, E₁)`, where `s`
is the residue of the leading coefficient of `C`.  For `s = 0` there is no pole, and `q` is a root
of the determinant.  For `s ≠ 0` the curve goes on in the target, which extends the fibre by the
zeros of the function `f`, and `f` has a simple zero with the derivative `1 / s`.  Conversely, a
simple zero of `f` is such a pole.

## Main definitions

* `SymplecticKhovanov.firstRow μ N`: the values of the first row at the roots, and the planes.
* `SymplecticKhovanov.IsPoleData μ s r b`: the residue and the values of the first row at a pole.

## Main results

* `SymplecticKhovanov.IsPoleData.of_tendsto`: limits of poles.
* `SymplecticKhovanov.exists_update_contMDiffAt`: poles with the residue zero.
* `SymplecticKhovanov.IsPoleTarget.exists_update_contMDiffAt`: the curve goes on in the target.
* `SymplecticKhovanov.IsPoleTarget.exists_isPoleData`: the converse.
-/

open EmbeddedKahler Filter Function Metric Polynomial FurtherProofs.SeidelSmith SeidelSmith Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SymplecticKhovanov

variable {n N : ℕ}

/-- The values of the first row at the roots, and the planes. -/
def firstRow (μ : Fin (2 * n) → ℂ) (N : ℕ) :
    PlaneSpace (Slice n) N →L[ℂ] (Fin (2 * n) → Fin 2 → ℂ) × EuclideanSpace ℂ (Fin N) :=
  ((ContinuousLinearMap.pi fun k => .pi fun b => valueEntry (centred μ k) 0 b).comp
    (WithLp.fstL 2 ℂ _ _)).prod (WithLp.sndL 2 ℂ _ _)

/-- The residue `r` of the coordinates and the values `b` of the first row at a simple pole of the
second row whose leading coefficient has the residue `s`. -/
structure IsPoleData (μ : Fin (2 * n) → ℂ) (s : ℂ) (r : PlaneSpace (Slice n) N)
    (b : (Fin (2 * n) → Fin 2 → ℂ) × EuclideanSpace ℂ (Fin N)) : Prop where
  snd_eq_zero : r.snd = 0
  poleFunction_eq : poleFunction n r.fst = -s
  exists_zero : ∃ (q : ℂ) (P : Fin 2 → ℂ[X]), (P 0).coeff (n - 1) = 1 ∧ ∀ a, (P a).degree < n ∧
    ∀ l, rootValue μ 0 l 0 a + b.1 l a = (centred μ l - q) * (P a).eval (centred μ l) ∧
      valueEntry (centred μ l) 1 a r.fst = s * (P a).eval (centred μ l)

/-- The degrees of `C₁` and `E₁`. -/
theorem degree_poleMatrix_lt (hn : n ≠ 0) (z : Slice n) (b : Fin 2) :
    (poleMatrix z 1 b).degree < n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  have h1 : ∀ b, poleTail (m + 1) z 1 b ∈ degreeLT ℂ (m + 1) := fun b =>
    degreeLT_mono m.le_succ (poleTail_mem hn z (by simp))
  refine mem_degreeLT.1 (add_mem (h1 b) ?_)
  fin_cases b
  · exact X_pow_mem_degreeLT m
  · exact zero_mem _

/-- The degrees of the entries are at most `n`. -/
theorem degree_blockPolynomial_lt (hn : n ≠ 0) (y : Slice n) (a b : Fin 2) :
    (blockPolynomial y a b).degree < ↑(2 * n) := by
  have h1 : (n : WithBot ℕ) < ↑(2 * n) := Nat.cast_lt.2 (by omega)
  refine (degree_sub_le _ _).trans_lt (max_lt (lt_of_le_of_lt ?_ h1)
    ((degree_tail_lt y a b).trans h1))
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs
  · exact degree_X_pow_le n
  · simp

/-- The values at the roots are affine functions. -/
theorem eval_blockPolynomial_centred (μ : Fin (2 * n) → ℂ) (y : Slice n) (k : Fin (2 * n))
    (a b : Fin 2) : (blockPolynomial y a b).eval (centred μ k) =
      rootValue μ 0 k a b + valueEntry (centred μ k) a b y := by
  have h1 : rootValue μ 0 k a b = (blockPolynomial (0 : Slice n) a b).eval (centred μ k) := rfl
  rw [h1, valueEntry_apply, blockPolynomial, blockPolynomial, map_zero, sub_zero, Matrix.sub_apply,
    eval_sub, sub_eq_add_neg]

/-- The first row converges, and the second row has a simple pole. -/
theorem IsPoleData.exists_coeffTendsto (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hμ : Injective μ)
    {u : ℂ → PlaneSpace (Slice n) N} {a s : ℂ} {r : PlaneSpace (Slice n) N}
    {b : (Fin (2 * n) → Fin 2 → ℂ) × EuclideanSpace ℂ (Fin N)}
    (hp : HasSimplePole (firstRow μ N) u a r b) (hs : IsPoleData μ s r b) :
    ∃ (q : ℂ) (P : Fin 2 → ℂ[X]), (∀ b, (P b).degree < n) ∧
      (∀ b, CoeffTendsto (fun z => blockPolynomial (u z).fst 0 b) (𝓝[≠] a) ((X - C q) * P b)) ∧
      ∀ b, CoeffTendsto (fun z => C (z - a) * blockPolynomial (u z).fst 1 b) (𝓝[≠] a)
        (C s * P b) := by
  obtain ⟨q, P, -, hP⟩ := hs.exists_zero
  have hc : Injective (centred μ) := fun i j h => hμ (sub_left_injective h)
  have hd : ∀ {Q : ℂ[X]} {x : ℂ}, Q.degree < ↑(2 * n) → (C x * Q).degree < ↑(2 * n) := fun h =>
    mem_degreeLT.1 (C_mul_mem_degreeLT _ (mem_degreeLT.2 h))
  refine ⟨q, P, fun b => (hP b).1, fun a' => ?_, fun a' => ?_⟩
  · refine CoeffTendsto.of_eval hc (fun z => ?_) ?_ fun k => ?_
    · rw [Fintype.card_fin]
      exact degree_blockPolynomial_lt hn _ _ _
    · rw [Fintype.card_fin]
      exact mem_degreeLT.1 (degreeLT_mono (by omega) (mul_mem_degreeLT (natDegree_X_sub_C q).le
        (mem_degreeLT.2 (hP a').1)))
    · have h1 := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hp.regular.fst_nhds k) a').const_add
        (rootValue μ 0 k 0 a')
      rw [((hP a').2 k).1] at h1
      simp only [eval_blockPolynomial_centred, eval_mul, eval_sub, eval_X, eval_C]
      exact h1
  · refine CoeffTendsto.of_eval hc (fun z => ?_) ?_ fun k => ?_
    · rw [Fintype.card_fin]
      exact hd (degree_blockPolynomial_lt hn _ _ _)
    · rw [Fintype.card_fin]
      exact hd ((hP a').1.trans (Nat.cast_lt.2 (by omega)))
    · have h1 := ((valueEntry (centred μ k) 1 a').continuous.tendsto _).comp
        (((WithLp.continuous_fst ..).tendsto r).comp hp.residue)
      rw [((hP a').2 k).2] at h1
      have h2 := ((tendsto_sub_nhdsNE a).mul_const (rootValue μ 0 k 1 a')).add h1
      rw [zero_mul, zero_add] at h2
      simp only [eval_blockPolynomial_centred, eval_mul, eval_C, mul_add]
      exact h2.congr fun z => congrArg _ (map_smul (valueEntry (centred μ k) 1 a') _ _)

/-- **Limits of poles.** -/
theorem IsPoleData.of_tendsto (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hμ : Injective μ) {s : ℕ → ℂ}
    {r : ℕ → PlaneSpace (Slice n) N} {b : ℕ → (Fin (2 * n) → Fin 2 → ℂ) × EuclideanSpace ℂ (Fin N)}
    {s' : ℂ} {r' : PlaneSpace (Slice n) N}
    {b' : (Fin (2 * n) → Fin 2 → ℂ) × EuclideanSpace ℂ (Fin N)}
    (h : ∀ i, IsPoleData μ (s i) (r i) (b i)) (hs : Tendsto s atTop (𝓝 s'))
    (hr : Tendsto r atTop (𝓝 r')) (hb : Tendsto b atTop (𝓝 b')) : IsPoleData μ s' r' b' := by
  have hr1 : Tendsto (fun i => (r i).fst) atTop (𝓝 r'.fst) :=
    ((WithLp.continuous_fst ..).tendsto r').comp hr
  have hr2 : Tendsto (fun i => (r i).snd) atTop (𝓝 r'.snd) :=
    ((WithLp.continuous_snd ..).tendsto r').comp hr
  refine ⟨tendsto_nhds_unique hr2 (tendsto_const_nhds.congr fun i => (h i).snd_eq_zero.symm),
    tendsto_nhds_unique (((LinearMap.toContinuousLinearMap (poleFunction n)).continuous.tendsto
      _).comp hr1) (hs.neg.congr fun i => (h i).poleFunction_eq.symm), ?_⟩
  choose q P hP1 hP using fun i => (h i).exists_zero
  have hc : Injective (centred μ) := fun i j h => hμ (sub_left_injective h)
  have hb' : ∀ l a, Tendsto (fun i => rootValue μ 0 l 0 a + (b i).1 l a) atTop
      (𝓝 (rootValue μ 0 l 0 a + b'.1 l a)) := fun l a =>
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hb.fst_nhds l) a).const_add _
  obtain ⟨φ, hφ, q', hq, hQ⟩ := exists_coeffTendsto_of_mul (m := n) (q := q) (G := fun a i => P i a)
    (b₀ := 0) (P := fun a => Lagrange.interpolate Finset.univ (centred μ)
      fun l => rootValue μ 0 l 0 a + b'.1 l a) (fun a i => (hP i a).1) hP1 fun a => by
    refine CoeffTendsto.of_eval hc (fun i => ?_) ?_ fun l => ?_
    · rw [Fintype.card_fin]
      exact mem_degreeLT.1 (degreeLT_mono (by omega) (mul_mem_degreeLT (natDegree_X_sub_C _).le
        (mem_degreeLT.2 (hP i a).1)))
    · exact Lagrange.degree_interpolate_lt _ hc.injOn
    · rw [Lagrange.eval_interpolate_at_node _ hc.injOn (Finset.mem_univ l)]
      refine (hb' l a).congr fun i => ?_
      rw [((hP i a).2 l).1]
      simp
  choose Q hQd hQ using hQ
  have hφ' := hφ.tendsto_atTop
  have hev : ∀ a l, Tendsto (fun i => (P (φ i) a).eval (centred μ l)) atTop
      (𝓝 ((Q a).eval (centred μ l))) := fun a l => (hQ a).eval (fun i => (hP (φ i) a).1) (hQd a) _
  refine ⟨q', Q, tendsto_nhds_unique (hQ 0 (n - 1)) (tendsto_const_nhds.congr fun i =>
    (hP1 (φ i)).symm), fun a => ⟨hQd a, fun l => ⟨?_, ?_⟩⟩⟩
  · exact tendsto_nhds_unique ((hb' l a).comp hφ') (((hq.const_sub (centred μ l)).mul
      (hev a l)).congr fun i => ((hP (φ i) a).2 l).1.symm)
  · exact tendsto_nhds_unique ((((valueEntry (centred μ l) 1 a).continuous.tendsto _).comp
      hr1).comp hφ') (((hs.comp hφ').mul (hev a l)).congr fun i => ((hP (φ i) a).2 l).2.symm)

section Poles

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {M Z T : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace Z] [ChartedSpace (Fin (2 * n) → ℂ) Z] [TopologicalSpace T]
  [ChartedSpace (Fin (2 * n) → ℂ) T] {ι : M → Slice n} {κ : Z → Slice n} {j : M → T} {i : Z → T}
  {μ : Fin (2 * n) → ℂ} {c : ℝ} {v : ℂ → M × (Fin N → ℂ)} {a s : ℂ} {ρ : ℝ}
  {r : PlaneSpace (Slice n) N} {b : (Fin (2 * n) → Fin 2 → ℂ) × EuclideanSpace ℂ (Fin N)}

/-- **A pole with residue zero** is none, and the first row vanishes there at a root. -/
theorem exists_update_contMDiffAt [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] (hn : n ≠ 0)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hμ : Injective μ) (hY : range ι = fibre n μ)
    (hc : 0 < c) (hρ : 0 < ρ)
    (hv : DifferentiableOn ℂ (planesEmbedding c N ι ∘ v) (ball a ρ \ {a}))
    (hp : HasSimplePole (firstRow μ N) (planesEmbedding c N ι ∘ v) a r b) (hs : IsPoleData μ s r b)
    (hs0 : s = 0) : ∃ x : M × (Fin N → ℂ),
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (2 * n + N) → ℂ) ∞ (update v a x) a ∧
      ∃ k, rootValue μ (ι x.1) k 0 = 0 := by
  obtain ⟨q, P, hP, h0, h1⟩ := hs.exists_coeffTendsto hn hμ hp
  have hd : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ (planesEmbedding c N ι ∘ v) z := by
    filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds a hρ) {a}] with z hz
    exact hv.differentiableAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
  have hr1 := ((WithLp.continuous_fst 2 (Slice n) (EuclideanSpace ℂ (Fin N))).tendsto r).comp
    hp.residue
  have hr2 : ∀ a' b', CoeffTendsto (fun z => C (z - a) *
      blockPolynomial (planesEmbedding c N ι (v z)).fst a' b') (𝓝[≠] a) 0 := by
    refine Fin.forall_fin_two.2 ⟨fun b' => ?_, fun b' => ?_⟩
    · have h2 := (CoeffTendsto.C (tendsto_sub_nhdsNE a)).mul (h0 b')
      rwa [C_0, zero_mul] at h2
    · have h2 := h1 b'
      rwa [hs0, C_0, zero_mul] at h2
  have hr : r = 0 := by
    have h2 : tail r.fst = tail (0 : Slice n) := by
      ext1 a' b'
      have h2 := coeffTendsto_linearMap hr1 (Matrix.entryLinearMap ℂ ℂ[X] a' b' ∘ₗ tail)
      have h3 := ((CoeffTendsto.C (tendsto_sub_nhdsNE a)).mul
        (CoeffTendsto.const (Matrix.scalar (Fin 2) (X ^ n) a' b'))).sub (hr2 a' b')
      rw [C_0, zero_mul, sub_zero] at h3
      rw [map_zero]
      refine h2.unique (h3.congr' (Eventually.of_forall fun z => ?_))
      beta_reduce
      rw [← mul_sub, blockPolynomial, Matrix.sub_apply, sub_sub_cancel]
      change _ = tail ((z - a) • (planesEmbedding c N ι (v z)).fst) a' b'
      rw [map_smul, Matrix.smul_apply, smul_eq_C_mul]
    exact WithLp.ofLp_injective 2 (Prod.ext (blockPolynomial_injective
      (congrArg (Matrix.scalar (Fin 2) (X ^ n) - ·) h2)) hs.snd_eq_zero)
  obtain ⟨L, hL⟩ := exists_contDiffAt_update hd (hr ▸ hp.residue)
  have hLc := continuousAt_update_same.1 hL.continuousAt
  have he := isKahlerEmbedding_planesEmbedding (N := N) hc hι
  obtain ⟨x, rfl⟩ : L ∈ range (planesEmbedding c N ι) := he.2.1.mem_of_tendsto hLc
    (Eventually.of_forall fun z => mem_range_self _)
  refine ⟨x, ?_, ?_⟩
  · have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneSpace (Slice n) N) ∞
        (planesEmbedding c N ι ∘ update v a x) a := by
      rw [comp_update]
      exact ((hL.restrict_scalars ℝ).of_le (by exact_mod_cast le_top)).contMDiffAt
    exact (ContMDiffAt.iff_comp_isImmersionAt (he.1.isImmersion.isImmersionAt _)).2
      ⟨he.1.isEmbedding.continuousAt_iff.2 h2.continuousAt, h2⟩
  · have h2 : ∀ b', blockPolynomial (ι x.1) 0 b' = (X - C q) * P b' := fun b' => by
      refine CoeffTendsto.unique (l := 𝓝[≠] a) ?_ (h0 b')
      have h3 := ((WithLp.continuous_fst 2 (Slice n) (EuclideanSpace ℂ (Fin N))).tendsto _).comp hLc
      exact (CoeffTendsto.const _).sub
        (coeffTendsto_linearMap h3 (Matrix.entryLinearMap ℂ ℂ[X] 0 b' ∘ₗ tail))
    have h3 : (blockPolynomial (ι x.1)).det = ∏ k, (X - C (centred μ k)) :=
      mem_fibre_iff.1 (hY ▸ mem_range_self x.1)
    have h4 := congrArg (Polynomial.eval q) h3
    rw [Matrix.det_fin_two, h2, h2, eval_prod] at h4
    simp only [eval_sub, eval_mul, eval_X, eval_C, sub_self, zero_mul] at h4
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h4.symm
    refine ⟨k, funext fun b' => ?_⟩
    have h5 : rootValue μ (ι x.1) k 0 b' = (blockPolynomial (ι x.1) 0 b').eval (centred μ k) := rfl
    rw [h5, h2, sub_eq_zero.1 hk]
    simp

/-- **The strip goes on in the target**, which it meets in a simple zero of `f`. -/
theorem IsPoleTarget.exists_update_contMDiffAt (h : IsPoleTarget ι κ j i) (hn : n ≠ 0)
    (hμ : Injective μ) (hY : range ι = fibre n μ) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) (hc : 0 < c) (hρ : 0 < ρ)
    (hv : DifferentiableOn ℂ (planesEmbedding c N ι ∘ v) (ball a ρ \ {a}))
    (hp : HasSimplePole (firstRow μ N) (planesEmbedding c N ι ∘ v) a r b) (hs : IsPoleData μ s r b)
    (hs0 : s ≠ 0) : ∃ x : T × (Fin N → ℂ), x.1 ∉ range j ∧
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (2 * n + N) → ℂ) ∞
        (update (fun z => Prod.map j id (v z)) a x) a ∧
      HasDerivAt (fun z => extend i (fun z => poleFunction n (κ z)) 0
        (update (fun z => Prod.map j id (v z)) a x z).1) s⁻¹ a := by
  obtain ⟨q, P, hP, h0, h1⟩ := hs.exists_coeffTendsto hn hμ hp
  set u : ℂ → Slice n := fun z => ι (v z).1 with hu
  change ∀ b, CoeffTendsto (fun z => blockPolynomial (u z) 0 b) _ _ at h0
  change ∀ b, CoeffTendsto (fun z => C (z - a) * blockPolynomial (u z) 1 b) _ _ at h1
  have hd : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ (planesEmbedding c N ι ∘ v) z := by
    filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds a hρ) {a}] with z hz
    exact hv.differentiableAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
  have hcomp : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
      (ℓ : PlaneSpace (Slice n) N →L[ℂ] F) {z : ℂ},
      DifferentiableAt ℂ (planesEmbedding c N ι ∘ v) z →
        DifferentiableAt ℂ (fun z => ℓ (planesEmbedding c N ι (v z))) z := fun ℓ z h =>
    (ℓ.hasFDerivAt.comp z h.hasFDerivAt).differentiableAt
  have hne : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
  obtain ⟨y, hy⟩ : ∃ y : ℂ → Z, ∀ᶠ z in 𝓝[≠] a, j (v z).1 = i (y z) := by
    refine Filter.Eventually.choice (r := fun z y => j (v z).1 = i y) ?_
    have h2 := h1 0 (n - 1)
    rw [coeff_C_mul, coeff_eq_one_of_coeffTendsto hn (hP 0) (h0 0), mul_one] at h2
    filter_upwards [h2.eventually_ne hs0] with z hz
    rw [coeff_C_mul] at hz
    exact h.exists_apply_eq hn hY hZ (right_ne_zero_of_mul hz)
  set w : ℂ → Slice n := fun z => κ (y z) with hw
  have hyw : ∀ᶠ z in 𝓝[≠] a, poleFunction n (w z) ≠ 0 ∧ poleMap (w z) = u z :=
    hy.mono fun z hz => ((h.apply_eq_iff _ _).1 hz).imp_right Eq.symm
  obtain ⟨hf, hwa⟩ := tendsto_poleCoordinates hn hs0 hP h0 h1 hyw
  have hwd : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ w z := by
    rw [eventually_nhdsWithin_iff] at hyw hd ⊢
    filter_upwards [hd, hyw.eventually_nhds] with z hz hz' hza
    refine differentiableAt_poleCoordinates hn (u := u) ?_ ?_
    · exact hcomp (WithLp.fstL 2 ℂ (Slice n) (EuclideanSpace ℂ (Fin N))) (hz hza)
    · filter_upwards [hz', isOpen_ne.mem_nhds hza] with y h1 h2
      exact h1 h2
  obtain ⟨L, hL⟩ := exists_contDiffAt_update hwd hwa
  have hLc : Tendsto w (𝓝[≠] a) (𝓝 L) := continuousAt_update_same.1 hL.continuousAt
  obtain ⟨z₀, rfl⟩ : L ∈ range κ := hκ.2.1.mem_of_tendsto hLc (Eventually.of_forall fun z =>
    mem_range_self _)
  have hf0 : poleFunction n (κ z₀) = 0 := tendsto_nhds_unique (((LinearMap.toContinuousLinearMap
    (poleFunction n)).continuous.tendsto _).comp hLc) (tendsto_of_simpleZero hs0 hf).2
  have hy' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ (update y a z₀) a := by
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Slice n) ∞ (κ ∘ update y a z₀) a := by
      rw [comp_update]
      exact ((hL.restrict_scalars ℝ).of_le (by exact_mod_cast le_top)).contMDiffAt
    exact (ContMDiffAt.iff_comp_isImmersionAt (hκ.1.isImmersion.isImmersionAt _)).2
      ⟨hκ.1.isEmbedding.continuousAt_iff.2 h2.continuousAt, h2⟩
  obtain ⟨p, hp'⟩ : ∃ p, ContDiffAt ℂ ω (update (fun z => (v z).2) a p) a := by
    let ℓ : PlaneSpace (Slice n) N →L[ℂ] Fin N → ℂ := (c : ℂ)⁻¹ •
      (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin N => ℂ).toContinuousLinearMap.comp
        (WithLp.sndL 2 ℂ (Slice n) (EuclideanSpace ℂ (Fin N)))
    have hℓ : ∀ z, ℓ (planesEmbedding c N ι (v z)) = (v z).2 := fun z => by
      change (c : ℂ)⁻¹ • c • (v z).2 = _
      rw [← Complex.coe_smul, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hc.ne')]
    simp only [← hℓ]
    refine exists_contDiffAt_update (hd.mono fun z hz => hcomp ℓ hz) ?_
    have h2 := (ℓ.continuous.tendsto _).comp hp.residue
    simp only [Function.comp_def, map_smul] at h2
    refine h2.trans_eq (congrArg 𝓝 ?_)
    change (c : ℂ)⁻¹ • r.snd.ofLp = 0
    rw [hs.snd_eq_zero]
    simp
  have hev : ∀ᶠ z in 𝓝 a, update (fun z => Prod.map j id (v z)) a (i z₀, p) z =
      (i (update y a z₀ z), update (fun z => (v z).2) a p z) := by
    rw [eventually_nhdsWithin_iff] at hy
    filter_upwards [hy] with z hz
    rcases eq_or_ne z a with rfl | hza
    · simp only [update_self]
    · simp only [update_of_ne hza]
      exact Prod.ext (hz hza) rfl
  refine ⟨(i z₀, p), (h.poleFunction_eq_zero_iff hn hY hZ z₀).1 hf0, ?_, ?_⟩
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have h2 : ContMDiffAt 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ i (update y a z₀ a) :=
      (h.isLocalDiffeomorph _).contMDiffAt
    exact (contMDiff_toJoined _).comp a ((h2.comp a hy').prodMk
      ((hp'.restrict_scalars ℝ).of_le (by exact_mod_cast le_top)).contMDiffAt)
  · refine HasDerivAt.congr_of_eventuallyEq (f := fun z => poleFunction n (κ (update y a z₀ z))) ?_
      (hev.mono fun z hz => ?_)
    · rw [hasDerivAt_iff_tendsto_slope]
      refine hf.congr' (hne.mono fun z hz => ?_)
      rw [slope_def_module, update_self, hf0, sub_zero, update_of_ne hz, smul_eq_mul]
    · beta_reduce
      rw [hz]
      exact h.injective.extend_apply _ _ _

/-- **A simple zero of `f` is a simple pole of the fibre coordinates.** -/
theorem IsPoleTarget.exists_isPoleData (h : IsPoleTarget ι κ j i) (hn : n ≠ 0)
    (hY : range ι = fibre n μ) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) {w : ℂ → T × (Fin N → ℂ)}
    (hw : ContinuousAt w a) (hwa : (w a).1 ∉ range j)
    (hwv : ∀ᶠ z in 𝓝[≠] a, w z = Prod.map j id (v z))
    (hf : HasDerivAt (fun z => extend i (fun z => poleFunction n (κ z)) 0 (w z).1) s⁻¹ a)
    (hs0 : s ≠ 0) :
    ∃ r b, HasSimplePole (firstRow μ N) (planesEmbedding c N ι ∘ v) a r b ∧ IsPoleData μ s r b := by
  have hir : ∀ᶠ z in 𝓝 a, (w z).1 ∈ range i := hw.fst.eventually
    (h.isLocalDiffeomorph.isOpen_range.mem_nhds
      (((h.range_union_range ▸ mem_univ (w a).1 : (w a).1 ∈ range j ∪ range i)).resolve_left hwa))
  obtain ⟨y, hy⟩ : ∃ y : ℂ → Z, ∀ᶠ z in 𝓝 a, i (y z) = (w z).1 :=
    Filter.Eventually.choice (r := fun z y => i y = (w z).1) hir
  have hya : ContinuousAt y a :=
    (h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
      h.injective).isEmbedding.continuousAt_iff.2 (hw.fst.congr (hy.mono fun z hz => hz.symm))
  set W : ℂ → Slice n := fun z => κ (y z) with hW
  have hWa : Tendsto W (𝓝[≠] a) (𝓝 (W a)) :=
    (hκ.1.isEmbedding.continuous.continuousAt.comp hya).tendsto.mono_left nhdsWithin_le_nhds
  have hfW : ∀ᶠ z in 𝓝 a, extend i (fun z => poleFunction n (κ z)) 0 (w z).1 =
      poleFunction n (W z) := hy.mono fun z hz => by rw [← hz, h.injective.extend_apply]
  have hW0 : poleFunction n (W a) = 0 :=
    (h.poleFunction_eq_zero_iff hn hY hZ _).2 (hy.self_of_nhds ▸ hwa)
  have hne : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
  have hs' : Tendsto (fun z => (z - a)⁻¹ * poleFunction n (W z)) (𝓝[≠] a) (𝓝 s⁻¹) := by
    refine (hasDerivAt_iff_tendsto_slope.1 (hf.congr_of_eventuallyEq
      (hfW.mono fun z hz => hz.symm))).congr' (hne.mono fun z hz => ?_)
    rw [slope_def_module, hW0, sub_zero, smul_eq_mul]
  have hu : ∀ᶠ z in 𝓝[≠] a, poleMap (W z) = ι (v z).1 := by
    filter_upwards [hwv, nhdsWithin_le_nhds hy] with z h1 h2
    rw [h1] at h2
    exact ((h.apply_eq_iff _ _).1 h2.symm).2.symm
  obtain ⟨h0, h1⟩ := coeffTendsto_poleMap hn hs0 hWa hs' hu
  set q := poleShift n (W a) + 2 * poleSum n (W a)
  have hP := degree_poleMatrix_lt hn (W a)
  obtain ⟨R, hR⟩ : ∃ R : Slice n, tail R =
      !![0, 0; -(C s * poleMatrix (W a) 1 0), -(C s * poleMatrix (W a) 1 1)] := by
    have h2 := fun b => neg_mem (C_mul_mem_degreeLT s (mem_degreeLT.2 (hP b)))
    refine exists_tail_eq (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
      Fin.forall_fin_two.2 ⟨mem_degreeLT.1 (h2 0), mem_degreeLT.1 (h2 1)⟩⟩) ?_
    · simp
    · simp
    · have h3 := coeff_eq_zero_of_degree_lt
        (mem_degreeLT.1 (poleTail_mem (a := 1) (b := 1) hn (W a) (by simp)))
      have h4 : poleMatrix (W a) 1 1 = poleTail n (W a) 1 1 := add_zero _
      simp [h4, h3]
  have hv2 : Tendsto (fun z => (v z).2) (𝓝[≠] a) (𝓝 (w a).2) :=
    (hw.snd.tendsto.mono_left nhdsWithin_le_nhds).congr' (hwv.mono fun z hz => by rw [hz]; rfl)
  have hc2 : Tendsto (fun z => WithLp.toLp 2 (c • (v z).2)) (𝓝[≠] a)
      (𝓝 (WithLp.toLp 2 (c • (w a).2))) :=
    ((PiLp.continuous_toLp 2 fun _ : Fin N => ℂ).tendsto _).comp (hv2.const_smul c)
  refine ⟨planePoint R 0, (fun k a' => (centred μ k - q) *
    (poleMatrix (W a) 1 a').eval (centred μ k) - rootValue μ 0 k 0 a', WithLp.toLp 2 (c • (w a).2)),
      ⟨?_, ?_⟩, ?_, ?_, q, poleMatrix (W a) 1, coeff_poleMatrix hn _,
        fun b => ⟨hP b, fun l => ⟨?_, ?_⟩⟩⟩
  · refine ((WithLp.prodContinuousLinearEquiv 2 ℂ (Slice n)
      (EuclideanSpace ℂ (Fin N))).symm.continuous.tendsto (R, 0)).comp
        (f := fun z => ((z - a) • ι (v z).1, (z - a) • WithLp.toLp 2 (c • (v z).2)))
        (Tendsto.prodMk_nhds (tendsto_of_coeffTendsto fun a' b' => ?_) ?_)
    · have h2 : CoeffTendsto (fun z => C (z - a) * blockPolynomial (ι (v z).1) a' b') (𝓝[≠] a)
          (-tail R a' b') := by
        have h3 := (CoeffTendsto.C (tendsto_sub_nhdsNE a)).mul (h0 b')
        rw [C_0, zero_mul] at h3
        rw [hR]
        fin_cases a' <;> fin_cases b'
        · simpa using h3
        · simpa using h3
        · simpa using h1 0
        · simpa using h1 1
      have h3 := ((CoeffTendsto.C (tendsto_sub_nhdsNE a)).mul
        (CoeffTendsto.const (Matrix.scalar (Fin 2) (X ^ n) a' b'))).sub h2
      rw [C_0, zero_mul, zero_sub, neg_neg] at h3
      refine h3.congr' (Eventually.of_forall fun z => ?_)
      beta_reduce
      rw [map_smul, Matrix.smul_apply, smul_eq_C_mul, ← mul_sub, blockPolynomial, Matrix.sub_apply,
        sub_sub_cancel]
    · have h2 := (tendsto_sub_nhdsNE a).smul hc2
      rw [zero_smul] at h2
      exact h2
  · refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun a' => ?_) hc2
    have h2 := ((h0 a').eval (m := 2 * n) (fun z => degree_blockPolynomial_lt hn _ _ _)
      (mem_degreeLT.1 (degreeLT_mono (by omega) (mul_mem_degreeLT (natDegree_X_sub_C q).le
        (mem_degreeLT.2 (hP a'))))) (centred μ k)).sub_const (rootValue μ 0 k 0 a')
    simp only [eval_blockPolynomial_centred, add_sub_cancel_left, eval_mul, eval_sub, eval_X,
      eval_C] at h2
    exact h2
  · rfl
  · change poleFunction n R = -s
    rw [poleFunction_apply, hR]
    change (-(C s * poleMatrix (W a) 1 0)).coeff (n - 1) = -s
    rw [coeff_neg, coeff_C_mul, coeff_poleMatrix hn, mul_one]
  · exact add_sub_cancel _ _
  · have h2 : tail R 1 b = -(C s * poleMatrix (W a) 1 b) := by
      rw [hR]
      fin_cases b <;> rfl
    change valueEntry (centred μ l) 1 b R = _
    rw [valueEntry_apply, h2]
    simp

end Poles

end SymplecticKhovanov
