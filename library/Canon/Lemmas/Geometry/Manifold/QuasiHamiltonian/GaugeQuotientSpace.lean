/-
Gauge quotients as quasi-Hamiltonian spaces.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.LocallyFree
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeForm
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeKernel

/-!
# Gauge quotients as quasi-Hamiltonian spaces

Let a Banach Lie group `L` with an evaluation `ev : L →* G`, split by the constants `c`, act on a
normed space `V` with the invariant `hol` conjugated by the evaluation, and let the kernel `Ω` of
the evaluation have a gauge cover. For an equivariant proper map `Ψ : N → V` and a closed,
invariant, weakly nondegenerate `α` on `N` with the moment map condition for `α + Ψ^*ε`, the orbit
space of `Ω`, with the residual action of `G`, is a quasi-Hamiltonian space.

## Main results

* `LieGroup.contMDiffSMul_gaugeQuotient`: the residual action is smooth.
* `LieGroup.isQuasiHamiltonian_gaugeQuotient`: the space.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold J ∞ M] [MulAction G M]
  {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] {HL : Type*} [TopologicalSpace HL]
  {IL : ModelWithCorners ℝ EL HL}
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] [Group L] [LieGroup IL ∞ L]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction L V]
  {ι : Type*} {Ω : Subgroup L} {hol : V → G} {U : ι → Set G} {σ : ι → G → V} {g : ι → V → L}
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction L N]
  {Ψ : N → V} {q : N → M} {Φ : M → G} {ev : L →* G} {c : G → L}
  (hQ : Manifold.IsGaugeQuotient IL IN Ω hol Ψ q Φ)
  (hq : ContMDiff IN J ∞ q) (hd : ∀ z, Surjective (mfderiv IN J q z))
  (hc : ContMDiff I IL ∞ c) (hevc : ∀ k, ev (c k) = k)
  (hqe : ∀ (u : L) z, q (u • z) = ev u • q z)
include hQ hq hd hc hevc hqe

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [LieGroup IL ∞ L] in
/-- The residual action is smooth. -/
theorem contMDiffSMul_gaugeQuotient : ContMDiffSMul I J ∞ G M := by
  refine ⟨fun ⟨k, m⟩ => ?_⟩
  obtain ⟨z, rfl⟩ := hQ.isOpenQuotientMap.surjective m
  obtain ⟨t, -, hts, htr⟩ := Manifold.exists_contMDiffAt_section_of_finiteDimensional hq (hd z)
  have h1 : ContMDiffAt (I.prod J) (IL.prod IN) ∞ (fun p : G × M => (c p.1, t p.2)) (k, q z) :=
    (hc.contMDiffAt.comp (k, q z) contMDiffAt_fst).prodMk
      (hts.self_of_nhds.comp (k, q z) contMDiffAt_snd)
  refine ((hq.comp hQ.contMDiff_smul).contMDiffAt.comp (k, q z) h1).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually htr] with p hp
  show p.1 • p.2 = q (c p.1 • t p.2)
  rw [hqe, hevc, hp]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ M] [LieGroup IL ∞ L]
  [LieGroup I ∞ G] hd [IN.Boundaryless] [IsManifold IN ∞ N] in
/-- The differential of the projection on the direction of a constant is a generating field. -/
theorem mfderiv_gaugeQuotient_generator [ContMDiffSMul I J ∞ G M]
    (hev : MDifferentiableAt IL I ev 1)
    (hc₁ : c 1 = 1) (z : N) (X : GroupLieAlgebra I G) :
    mfderiv IN J q z (mfderiv IL IN (fun u : L => u • z) 1 (mfderiv I IL c 1 X)) =
        generatingVectorField I J X (q z) ∧
      (mfderiv IL I ev 1 (mfderiv I IL c 1 X) : E) = X := by
  have hact : MDifferentiableAt IL IN (fun u : L => u • z) 1 :=
    ((hQ.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)) 1
  have hcd : MDifferentiableAt I IL c 1 := (hc.mdifferentiable (by simp)) 1
  refine ⟨?_, ?_⟩
  · have h1 := mfderiv_comp_apply_of_eq (g := fun u : L => u • z) (f := c) 1 hact hcd hc₁ X
    have hactc : MDifferentiableAt I IN ((fun u : L => u • z) ∘ c) 1 :=
      (hc₁.symm ▸ hact : MDifferentiableAt IL IN (fun u : L => u • z) (c 1)).comp 1 hcd
    have h2 := mfderiv_comp_apply_of_eq (g := q) (f := (fun u : L => u • z) ∘ c) 1
      ((hq.mdifferentiable (by simp)) z) hactc (show c 1 • z = z by rw [hc₁, one_smul]) X
    rw [show q ∘ (fun u : L => u • z) ∘ c = fun k : G => k • q z from
      funext fun k => (hqe (c k) z).trans (by rw [hevc])] at h2
    exact (congrArg (mfderiv IN J q z) h1).symm.trans h2.symm
  · have h1 := mfderiv_comp_apply_of_eq (g := ev) (f := c) 1 hev hcd hc₁ X
    rw [show ev ∘ c = id from funext hevc, mfderiv_id] at h1
    exact h1.symm

/-- **The quotient is quasi-Hamiltonian.** -/
theorem isQuasiHamiltonian_gaugeQuotient (h : Manifold.IsGaugeCover IL I Ω hol U σ g)
    (hV : ContMDiff (IL.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun x : L × V => x.1 • x.2)
    (hev : MDifferentiableAt IL I ev 1) (hΩ : ∀ u ∈ Ω, ev u = 1) (hc₁ : c 1 = 1)
    (hcurve : ∀ ξ : TangentSpace IL (1 : L), mfderiv IL I ev 1 ξ = 0 →
      ∃ d : ℝ → L, MDifferentiableAt 𝓘(ℝ) IL d 0 ∧ d 0 = 1 ∧ (∀ᶠ t in 𝓝 0, d t ∈ Ω) ∧
        mfderiv 𝓘(ℝ) IL d 0 (1 : ℝ) = ξ)
    (hhol : ∀ (u : L) a, hol (u • a) = ev u * hol a * (ev u)⁻¹)
    (hΨe : ∀ (u : L) z, Ψ (u • z) = u • Ψ z)
    {m : OrthogonalStructure I G} (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    {α : (z : N) → TangentSpace IN z [⋀^Fin 2]→L[ℝ] ℝ} (hα : Manifold.IsSmoothForm IN α)
    (hαd : Manifold.extDeriv IN α = 0)
    (hαi : ∀ u : L, Manifold.pullback IN IN (fun z : N => u • z) α = α)
    (hαn : ∀ z u, (∀ w, α z ![u, w] = 0) → u = 0)
    {ε : (a : V) → TangentSpace 𝓘(ℝ, V) a [⋀^Fin 2]→L[ℝ] ℝ}
    (hε : Manifold.IsSmoothForm 𝓘(ℝ, V) ε)
    (hεd : Manifold.extDeriv 𝓘(ℝ, V) ε =
      -Manifold.pullback 𝓘(ℝ, V) I hol m.cartanThreeForm)
    (hεi : ∀ u : L, Manifold.pullback 𝓘(ℝ, V) 𝓘(ℝ, V) (fun a : V => u • a) ε = ε)
    (hmom : ∀ z (ξ : TangentSpace IL (1 : L)) (w : TangentSpace IN z),
      α z ![mfderiv IL IN (fun u : L => u • z) 1 ξ, w] +
          Manifold.pullback IN 𝓘(ℝ, V) Ψ ε z ![mfderiv IL IN (fun u : L => u • z) 1 ξ, w] =
        1 / 2 * m.form (show E from Manifold.pullback IN I (hol ∘ Ψ)
          (leftMaurerCartan I + rightMaurerCartan I) z ![w]) (mfderiv IL I ev 1 ξ)) :
    ∃ η : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ, IsQuasiHamiltonian J m η Φ ∧
      Manifold.pullback IN J q η = α + Manifold.pullback IN 𝓘(ℝ, V) Ψ ε ∧
      ∀ η', Manifold.pullback IN J q η' = α + Manifold.pullback IN 𝓘(ℝ, V) Ψ ε → η' = η := by
  have hqd : MDifferentiable IN J q := hq.mdifferentiable (by simp)
  have hΨd : MDifferentiable IN 𝓘(ℝ, V) Ψ := hQ.contMDiff.mdifferentiable (by simp)
  have hu : ∀ u : L, MDifferentiable IN IN fun z : N => u • z := fun u =>
    (hQ.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have huV : ∀ u : L, MDifferentiable 𝓘(ℝ, V) 𝓘(ℝ, V) fun a : V => u • a := fun u =>
    (hV.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  obtain ⟨η, hη, hηq, hηd, huniq⟩ := hQ.existsUnique_gaugeForm h hq hd
    (fun u _ => huV u) hev hΩ hα hαd (fun u _ => hαi u) hε hεd (fun u _ => hεi u)
    (fun z ξ v hξ hj => by
      obtain ⟨j, hj⟩ := hj
      have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
      have hz : ∀ w, α z ![mfderiv IL IN (fun u : L => u • z) 1 ξ, w] +
          Manifold.pullback IN 𝓘(ℝ, V) Ψ ε z ![mfderiv IL IN (fun u : L => u • z) 1 ξ, w] = 0 :=
        fun w => by
          rw [hmom, hξ]
          exact (congrArg (1 / 2 * ·) (map_zero _)).trans (mul_zero _)
      fin_cases j
      · rw [hv, show v 0 = _ from hj]
        exact hz _
      · have hsw : ∀ (β : TangentSpace IN z [⋀^Fin 2]→L[ℝ] ℝ) a b,
            β ![a, b] = -β ![b, a] := fun β a b => by
          have := β.toAlternatingMap.map_swap ![b, a] (show (0 : Fin 2) ≠ 1 by decide)
          rwa [show ![b, a] ∘ Equiv.swap (0 : Fin 2) 1 = ![a, b] from
            funext fun i => by fin_cases i <;> rfl] at this
        rw [hv, show v 1 = _ from hj]
        exact (congrArg₂ (· + ·) (hsw (α z) _ _)
          (hsw (Manifold.pullback IN 𝓘(ℝ, V) Ψ ε z) _ _)).trans
            ((neg_add _ _).symm.trans ((congrArg Neg.neg (hz (v 0))).trans neg_zero)))
  have hsm : ContMDiffSMul I J ∞ G M := contMDiffSMul_gaugeQuotient hQ hq hd hc hevc hqe
  have hΦs : ContMDiff J I ∞ Φ := hQ.contMDiff_map h hq hd
  have hsurj := hQ.isOpenQuotientMap.surjective
  have hΦq : Φ ∘ q = hol ∘ Ψ := funext hQ.map_apply
  have hstep : ∀ z (a b : TangentSpace IN z), η (q z) ![mfderiv IN J q z a, mfderiv IN J q z b] =
      α z ![a, b] + Manifold.pullback IN 𝓘(ℝ, V) Ψ ε z ![a, b] := fun z a b => by
    rw [show ![mfderiv IN J q z a, mfderiv IN J q z b] = fun i => mfderiv IN J q z (![a, b] i) from
      funext fun i => by fin_cases i <;> rfl,
      ← Manifold.pullback_apply (I := IN) (I' := J) q η, hηq]
    rfl
  refine ⟨η, isQuasiHamiltonian_of_disjoint hm hsm hη hΦs (fun k x => ?_) (fun k => ?_) hηd
    (fun x X w => ?_) (fun x v hv hav => ?_), hηq, huniq⟩
  · obtain ⟨z, rfl⟩ := hsurj x
    conv_lhs => rw [← hevc k, ← hqe]
    rw [hQ.map_apply, hQ.map_apply, hΨe, hhol, hevc]
  · refine huniq _ ?_
    have hkd : MDifferentiable J J fun x : M => k • x := fun x =>
      mdifferentiableAt_const_smul I k x
    have hck : (fun x : M => k • x) ∘ q = q ∘ fun z : N => c k • z :=
      funext fun z => (show k • q z = q (c k • z) by rw [hqe, hevc])
    rw [← Manifold.pullback_comp hkd hqd, hck, Manifold.pullback_comp hqd (hu _), hηq,
      Manifold.pullback_add, hαi, ← Manifold.pullback_comp hΨd (hu _),
      show Ψ ∘ (fun z : N => c k • z) = (fun a : V => c k • a) ∘ Ψ from
        funext fun z => hΨe _ z, Manifold.pullback_comp (huV _) hΨd, hεi]
  · obtain ⟨z, rfl⟩ := hsurj x
    obtain ⟨w, rfl⟩ := hd z w
    obtain ⟨h1, h2⟩ := mfderiv_gaugeQuotient_generator hQ hq hc hevc hqe hev hc₁ z X
    rw [ContinuousAlternatingMap.toBilin_apply, infinitesimalAt_apply, ← h1, m.bilin_comm,
      ← pullback_leftMaurerCartan_add_right, ← one_div]
    refine ((hstep z _ w).trans (hmom z _ w)).trans ?_
    rw [h2, ← hΦq, Manifold.pullback_comp (hΦs.mdifferentiable (by simp)) hqd,
      Manifold.pullback_apply (I := IN) (I' := J)]
    rw [show (fun i => mfderiv IN J q z (![w] i)) = ![mfderiv IN J q z w] from
      funext fun i => by fin_cases i; rfl]
    rfl
  · refine hQ.eq_zero_of_kernel hev hΩ hcurve h hq hd hV (hΦs.mdifferentiable (by simp)) hαn hηq
      hv ((bijective_mfderiv_inv_mul (Φ x)).1 ?_)
    rw [map_zero]
    exact hav

end LieGroup
