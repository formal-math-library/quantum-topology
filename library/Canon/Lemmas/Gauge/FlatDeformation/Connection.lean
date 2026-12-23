/-
Deformations of a flat connection with prescribed transition functions of its horizontal sections.
-/
import Canon.Gauge.FlatConnectionSpace
import Canon.Lemmas.Gauge.ChernWeilPullback
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Gauge.FlatDeformation.Frames
import Canon.Lemmas.Gauge.HyperplaneFlat
import Canon.Lemmas.Gauge.PrincipalDivision
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Deformations of a flat connection

Let `Θ₀` be a flat connection on a smooth principal bundle over a compact manifold, with horizontal
sections `s i` over a finite open cover, and `g i j` a smooth family of cocycles, locally constant
on the base, whose value at the parameter `v₀` gives the transition functions of the sections.
Then a smooth family of flat connections through `Θ₀` has horizontal sections with the transition
functions `g i j` near `v₀`.  It does not depend on the parameter where the cocycle does not.
Locally it is the pullback of `Θ₀` by a bundle map built from the frames of
`LieGroup.exists_cocycle_frames`.

## Main results

* `PrincipalBundle.IsSmooth.exists_localCoordinate`: the group coordinate of a local section.
* `PrincipalBundle.IsConnection.apply_mfderiv_smul_of_horizontal`: a connection on the derivative
  of a moved horizontal map.
* `LieGroup.curvatureForm_congr_of_eventuallyEq`: the curvature is local.
* `PrincipalBundle.exists_flatConnections_family`: the family of flat connections.
-/

open Bundle MulOpposite Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  [IsManifold J ∞ X]

/-- The curvature at a point depends only on the germ of the form there. -/
theorem curvatureForm_congr_of_eventuallyEq
    {Θ Θ' : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G} {x : X}
    (h : ∀ᶠ y in 𝓝 x, Θ y = Θ' y) (v w : TangentSpace J x) :
    curvatureForm I J Θ x v w = curvatureForm I J Θ' x v w := by
  have hc : formInChart I J Θ x =ᶠ[𝓝[range J] (extChartAt J x x)] formInChart I J Θ' x := by
    have ht : Tendsto (extChartAt J x).symm (𝓝[range J] (extChartAt J x x)) (𝓝 x) := by
      have h1 := (continuousAt_extChartAt_symm (I := J) x).tendsto
      rw [extChartAt_to_inv] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually h] with z hz
    simp only [formInChart, hz]
  have he := hc.extDerivWithin_eq (hc.self_of_nhdsWithin (mem_range_self _))
  unfold curvatureForm
  rw [he, h.self_of_nhds]

end LieGroup

namespace PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {Q : PrincipalBundle.{u} G B} [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E]
  {hQ : Q.IsSmooth IB I IQ}

/-- The group coordinate of a smooth section over an open set. -/
theorem IsSmooth.exists_localCoordinate (hQ : Q.IsSmooth IB I IQ) {U : Set B} (hU : IsOpen U)
    {s : B → Q.E} (hs : ContMDiffOn IB IQ ∞ s U) (hsec : ∀ x ∈ U, Q.proj (s x) = x) :
    ∃ τ : Q.E → G, ContMDiffOn IQ I ∞ τ (Q.proj ⁻¹' U) ∧
      (∀ q, Q.proj q ∈ U → op (τ q) • s (Q.proj q) = q) ∧
      ∀ (a : G) q, Q.proj q ∈ U → τ (op a • q) = τ q * a := by
  classical
  let τ : Q.E → G := fun q =>
    if h : Q.proj q ∈ U then (Q.exists_smul_eq (hsec (Q.proj q) h)).choose else 1
  have hτ : ∀ q, Q.proj q ∈ U → op (τ q) • s (Q.proj q) = q := fun q h => by
    simp only [τ, dif_pos h]
    exact (Q.exists_smul_eq (hsec (Q.proj q) h)).choose_spec
  refine ⟨τ, fun q₀ hq₀ => ?_, hτ, fun a q hq => ?_⟩
  · obtain ⟨e, he, hsm, hes, -⟩ := hQ.exists_trivialization (Q.proj q₀)
    have hπ := hQ.contMDiff_proj
    have h₁ : ContMDiffAt IQ I ∞ (fun p => (e (s (Q.proj p))).2) q₀ :=
      contMDiffAt_snd.comp q₀ (((hes.contMDiffAt (e.open_source.mem_nhds
        (e.mem_source.mpr ((hsec (Q.proj q₀) hq₀).symm ▸ he)))).comp q₀
          (((hs.contMDiffAt (hU.mem_nhds hq₀))).comp q₀ hπ.contMDiffAt)))
    have h₂ : ContMDiffAt IQ I ∞ (fun p => (e p).2) q₀ :=
      contMDiffAt_snd.comp q₀ (hes.contMDiffAt (e.open_source.mem_nhds (e.mem_source.mpr he)))
    refine ((h₁.inv.mul h₂).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(hπ.continuous.tendsto q₀).eventually (e.open_baseSet.mem_nhds he),
      (hU.preimage hπ.continuous).mem_nhds hq₀] with p hp hpU
    have h := hsm (s (Q.proj p)) (e.mem_source.mpr ((hsec (Q.proj p) hpU).symm ▸ hp)) (τ p)
    rw [hτ p hpU] at h
    show τ p = ((e (s (Q.proj p))).2)⁻¹ * (e p).2
    rw [h, inv_mul_cancel_left]
  · refine Q.smul_left_injective (s (Q.proj q)) ?_
    show op (τ (op a • q)) • s (Q.proj q) = op (τ q * a) • s (Q.proj q)
    rw [op_mul, mul_smul, hτ q hq]
    have h := hτ (op a • q) (by rwa [Q.proj_smul])
    rwa [Q.proj_smul] at h

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N]

/-- A connection on the derivative of a moved horizontal map: if `σ` is horizontal at `n`, the
value on the derivative of `σ · h` is the logarithmic derivative of `h`. -/
theorem IsConnection.apply_mfderiv_smul_of_horizontal
    {Θ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G} (hΘ : Q.IsConnection I IQ hQ Θ)
    {σ : N → Q.E} {h : N → G} {n : N} (hσ : MDifferentiableAt IN IQ σ n)
    (hh : MDifferentiableAt IN I h n) {w : TangentSpace IN n}
    (h0 : Θ (σ n) (mfderiv IN IQ σ n w) = 0) :
    Θ (op (h n) • σ n) (mfderiv IN IQ (fun y => op (h y) • σ y) n w) =
      mfderiv IN I (fun y => (h n)⁻¹ * h y) n w := by
  exact (hΘ.apply_mfderiv_smul hσ hh w).trans ((congrArg₂ (fun c d : E => c + d)
    ((congrArg (fun c : E => LieGroup.adjoint I G (h n)⁻¹ c) h0).trans
      (map_zero (LieGroup.adjoint I G (h n)⁻¹)))
    (mfderiv_comp_apply_of_eq (g := fun z : G => (h n)⁻¹ * z) (f := h) n
      ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)) hh rfl w).symm).trans
        (zero_add _))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth cut-off of the parameters into a neighbourhood of `v₀`. -/
theorem exists_parameter_cutoff [FiniteDimensional ℝ V] {O : Set V} (hO : IsOpen O) {v₀ : V}
    (hv₀ : v₀ ∈ O) :
    ∃ r : V → V, ContDiff ℝ ∞ r ∧ (∀ v, r v ∈ O) ∧ ∀ᶠ v in 𝓝 v₀, r v = v := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO v₀ hv₀
  let b : ContDiffBump v₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun v => v₀ + b v • (v - v₀),
    contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const)), fun v => ?_, ?_⟩
  · by_cases hv : v ∈ Metric.ball v₀ (ε / 2)
    · exact hball ((convex_ball v₀ ε).add_smul_sub_mem (Metric.mem_ball_self hε)
        (Metric.ball_subset_ball (by linarith) hv) ⟨b.nonneg, b.le_one⟩)
    · show v₀ + b v • (v - v₀) ∈ O
      rw [b.zero_of_le_dist (not_lt.1 hv), zero_smul, add_zero]
      exact hv₀
  · filter_upwards [b.eventuallyEq_one] with v hv
    simp only [hv, Pi.one_apply, one_smul, add_sub_cancel]

/-- **Deformation of a flat connection.** See the module documentation. -/
theorem exists_flatConnections_family [CompactSpace B] [T2Space B] [FiniteDimensional ℝ EB]
    [FiniteDimensional ℝ V]
    {Θ₀ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G}
    (hΘ₀ : Θ₀ ∈ Q.flatConnections I IQ hQ) {ι : Type*} [Finite ι] {U : ι → Set B}
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) {s : ι → B → Q.E}
    (hs : ∀ i, ContMDiffOn IB IQ ∞ (s i) (U i)) (hsec : ∀ i, ∀ x ∈ U i, Q.proj (s i x) = x)
    (hhor : ∀ i, ∀ x ∈ U i, ∀ u, Θ₀ (s i x) (mfderiv IB IQ (s i) x u) = 0)
    {g : ι → ι → V × B → G} {v₀ : V}
    (hg : ∀ i j, ContMDiffOn (𝓘(ℝ, V).prod IB) I ∞ (g i j) (univ ×ˢ (U i ∩ U j)))
    (hgl : ∀ i j v, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, g i j (v, y) = g i j (v, x))
    (hgc : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, ∀ v, g i j (v, x) * g j k (v, x) = g i k (v, x))
    (hgs : ∀ i j, ∀ x ∈ U i ∩ U j, s j x = op (g i j (v₀, x)) • s i x) :
    ∃ (W : ι → Set B) (t : ι → V × B → Q.E)
      (γ : V → ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G),
      (∀ i, IsOpen (W i) ∧ W i ⊆ U i) ∧ (∀ x, ∃ i, x ∈ W i) ∧
      (∀ v, γ v ∈ Q.flatConnections I IQ hQ) ∧ γ v₀ = Θ₀ ∧
      (∀ p, (∀ᶠ x in 𝓝 (Q.proj p), ∀ v i j, x ∈ U i ∩ U j → g i j (v, x) = g i j (v₀, x)) →
        ∀ v, γ v p = Θ₀ p) ∧
      ContMDiff (𝓘(ℝ, V).prod IQ.tangent) 𝓘(ℝ, E) ∞
        (fun z : V × TangentBundle IQ Q.E => @id E (γ z.1 z.2.1 z.2.2)) ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, V).prod IB) IQ ∞ (t i) (univ ×ˢ W i) ∧
        ∀ x ∈ W i, t i (v₀, x) = s i x ∧ ∀ v, Q.proj (t i (v, x)) = x ∧
          ∀ u, γ v (t i (v, x)) (mfderiv IB IQ (fun y => t i (v, y)) x u) = 0) ∧
      (∀ i, ∀ x ∈ W i, (∀ v j k, x ∈ U j ∩ U k → g j k (v, x) = g j k (v₀, x)) →
        ∀ v, t i (v, x) = s i x) ∧
      ∀ᶠ v in 𝓝 v₀, ∀ i j, ∀ x ∈ W i ∩ W j, t j (v, x) = op (g i j (v, x)) • t i (v, x) := by
  classical
  obtain ⟨O, W₁, f, hO, hv₀, hW₁, hW₁cov, hfs, hf1, hfg⟩ :=
    LieGroup.exists_cocycle_frames (I := I) (v₀ := v₀) hU hcov hg hgc
  obtain ⟨W, hWcov, hWo, hWcl⟩ := exists_subset_iUnion_closure_subset
    (isClosed_univ (X := B)) (fun i => (hW₁ i).1) (fun x _ => toFinite _)
    (fun x _ => mem_iUnion.2 (hW₁cov x))
  have hWW₁ : ∀ i, W i ⊆ W₁ i := fun i => subset_closure.trans (hWcl i)
  have hWU : ∀ i, W i ⊆ U i := fun i => (hWW₁ i).trans (hW₁ i).2
  choose O' F hO'o hv₀' hO'O hFs hF1 hFK L hL hLW₁ hFL using fun i =>
    LieGroup.exists_extension_of_eq_one (J := IB) hO hv₀ (hW₁ i).1
      isClosed_closure.isCompact (hWcl i) (hfs i) fun x _ => hf1 v₀ x (fun _ _ _ => rfl) i
  obtain ⟨r, hr, hrO, hrv⟩ := exists_parameter_cutoff
    (isOpen_iInter_of_finite hO'o) (mem_iInter.2 hv₀')
  have hr₀ : r v₀ = v₀ := hrv.self_of_nhds
  -- the frames, cut off, and the bundle maps
  let c : ι → V × B → G := fun i z => F i (r z.1, z.2)
  have hc : ∀ i, ContMDiff (𝓘(ℝ, V).prod IB) I ∞ (c i) := fun i =>
    (hFs i).comp_contMDiff ((hr.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
      fun z => ⟨mem_iInter.1 (hrO z.1) i, mem_univ _⟩
  choose τ hτs hτ hτe using fun i => hQ.exists_localCoordinate (hU i) (hs i) (hsec i)
  let Φ : ι → V × Q.E → Q.E := fun i z =>
    op ((τ i z.2)⁻¹ * (c i (z.1, Q.proj z.2))⁻¹ * τ i z.2) • z.2
  have hcout : ∀ i v x, x ∉ U i → c i (v, x) = 1 := fun i v x hx =>
    hFL i _ x fun h => hx ((hW₁ i).2 (hLW₁ i h))
  have hcone : ∀ i v x, (∀ j k, x ∈ U j ∩ U k → g j k (r v, x) = g j k (v₀, x)) → c i (v, x) = 1 :=
    fun i v x h => hF1 i _ x fun _ => hf1 _ x h i
  have hΦin : ∀ i v q, Q.proj q ∈ U i →
      Φ i (v, q) = op ((c i (v, Q.proj q))⁻¹ * τ i q) • s i (Q.proj q) := by
    intro i v q hq
    show op ((τ i q)⁻¹ * (c i (v, Q.proj q))⁻¹ * τ i q) • q = _
    conv_lhs => arg 2; rw [← hτ i q hq]
    rw [← mul_smul, ← op_mul]
    congr 2
    group
  have hπ := hQ.contMDiff_proj
  have hΦs : ∀ i, ContMDiff (𝓘(ℝ, V).prod IQ) IQ ∞ (Φ i) := by
    intro i z
    have hS : ContMDiff ((𝓘(ℝ, V).prod IQ)) (𝓘(ℝ, V).prod IB) ∞
        (fun w : V × Q.E => (w.1, Q.proj w.2)) := contMDiff_fst.prodMk (hπ.comp contMDiff_snd)
    by_cases hz : Q.proj z.2 ∈ U i
    · have hτz : ContMDiffAt (𝓘(ℝ, V).prod IQ) I ∞ (fun w : V × Q.E => τ i w.2) z :=
        ((hτs i).contMDiffAt (((hU i).preimage hπ.continuous).mem_nhds hz)).comp z
          contMDiffAt_snd
      exact hQ.contMDiff_smul.contMDiffAt.comp z (contMDiffAt_snd.prodMk
        ((hτz.inv.mul (((hc i).comp hS) z).inv).mul hτz))
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      have hzL : Q.proj z.2 ∈ (L i)ᶜ := fun h => hz ((hW₁ i).2 (hLW₁ i h))
      filter_upwards [((hL i).isClosed.isOpen_compl.preimage
        (hπ.continuous.comp continuous_snd)).mem_nhds hzL] with w hw
      show op ((τ i w.2)⁻¹ * (F i (r w.1, Q.proj w.2))⁻¹ * τ i w.2) • w.2 = w.2
      rw [hFL i _ (Q.proj w.2) hw, inv_one, mul_one, inv_mul_cancel, op_one, one_smul]
  have hΦg : ∀ i v (a : G) q, Φ i (v, op a • q) = op a • Φ i (v, q) := by
    intro i v a q
    show op ((τ i (op a • q))⁻¹ * (c i (v, Q.proj (op a • q)))⁻¹ * τ i (op a • q)) • op a • q =
      op a • op ((τ i q)⁻¹ * (c i (v, Q.proj q))⁻¹ * τ i q) • q
    rw [Q.proj_smul, smul_smul, smul_smul, ← op_mul, ← op_mul]
    congr 2
    by_cases hq : Q.proj q ∈ U i
    · rw [hτe i a q hq]
      group
    · rw [hcout i v _ hq]
      group
  have hΦv : ∀ i v, ContMDiff IQ IQ ∞ fun q => Φ i (v, q) := fun i v =>
    (hΦs i).comp (contMDiff_const.prodMk contMDiff_id)
  let Θ : ι → V → ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G := fun i v q =>
    Θ₀ (Φ i (v, q)) ∘L mfderiv IQ IQ (fun p => Φ i (v, p)) q
  have hΘone : ∀ i v q, (∀ᶠ x in 𝓝 (Q.proj q), c i (v, x) = 1) → Θ i v q = Θ₀ q := by
    intro i v q h
    have hid : (fun p => Φ i (v, p)) =ᶠ[𝓝 q] id := by
      filter_upwards [hπ.continuous.continuousAt.eventually h] with p hp
      show op ((τ i p)⁻¹ * (c i (v, Q.proj p))⁻¹ * τ i p) • p = p
      rw [hp, inv_one, mul_one, inv_mul_cancel, op_one, one_smul]
    ext w
    have e : mfderiv IQ IQ (fun p => Φ i (v, p)) q w = w := by
      rw [hid.mfderiv_eq, mfderiv_id]
      rfl
    exact (congrArg (fun a : EQ => Θ₀ (Φ i (v, q)) a) e).trans
      (form_apply_congr Θ₀ hid.eq_of_nhds _)
  have hΘc : ∀ i v, Q.IsConnection I IQ hQ (Θ i v) := fun i v =>
    isConnection_comp_mfderiv hQ (hΦv i v) (hΦg i v) hΘ₀.1
  have hΘf : ∀ i v q (a b : TangentSpace IQ q), LieGroup.curvatureForm I IQ (Θ i v) q a b = 0 :=
    fun i v q a b => (LieGroup.curvatureForm_comp_mfderiv (hΦv i v)
      (fun x => LieGroup.differentiableWithinAt_formInChart hΘ₀.1.contMDiff x) q a b).trans
      (hΘ₀.2 _ _ _)
  -- the value of a pullback, in the coordinate of the section
  let h : ι → V → Q.E → G := fun i v q => (c i (v, Q.proj q))⁻¹ * τ i q
  have hΘval : ∀ i v q, Q.proj q ∈ U i → ∀ w : TangentSpace IQ q,
      Θ i v q w = mfderiv IQ I (fun y => (h i v q)⁻¹ * h i v y) q w := by
    intro i v q hq w
    have hn : ∀ᶠ y in 𝓝 q, Q.proj y ∈ U i := ((hU i).preimage hπ.continuous).mem_nhds hq
    have hev : (fun p => Φ i (v, p)) =ᶠ[𝓝 q] fun p => op (h i v p) • s i (Q.proj p) :=
      hn.mono fun y hy => hΦin i v y hy
    have hsd : MDifferentiableAt IB IQ (s i) (Q.proj q) :=
      ((hs i).contMDiffAt ((hU i).mem_nhds hq)).mdifferentiableAt (by simp)
    have hσ : MDifferentiableAt IQ IQ (fun p => s i (Q.proj p)) q :=
      hsd.comp q (hπ.mdifferentiableAt (by simp))
    have hh : MDifferentiableAt IQ I (h i v) q :=
      (((hc i).comp (contMDiff_const.prodMk hπ)).contMDiffAt.inv.mul
        ((hτs i).contMDiffAt (((hU i).preimage hπ.continuous).mem_nhds hq))).mdifferentiableAt
          (by simp)
    have h0 : Θ₀ (s i (Q.proj q)) (mfderiv IQ IQ (fun p => s i (Q.proj p)) q w) = 0 :=
      (congrArg (fun a : EQ => Θ₀ (s i (Q.proj q)) a) (mfderiv_comp_apply_of_eq (g := s i)
        (f := Q.proj) q hsd (hπ.mdifferentiableAt (by simp)) rfl w)).trans
          (hhor i (Q.proj q) hq _)
    show Θ₀ (Φ i (v, q)) (mfderiv IQ IQ (fun p => Φ i (v, p)) q w) = _
    rw [hev.mfderiv_eq]
    exact (form_apply_congr Θ₀ hev.self_of_nhds _).trans
      (hΘ₀.1.apply_mfderiv_smul_of_horizontal hσ hh h0)
  -- the relation of two pullbacks
  have hFf : ∀ i v, ∀ x ∈ W i, c i (v, x) = f i (r v, x) := fun i v x hx =>
    hFK i _ (mem_iInter.1 (hrO v) i) x (subset_closure hx)
  have hrel : ∀ i j v, ∀ x ∈ W i ∩ W j,
      g i j (v₀, x) * c j (v, x) = c i (v, x) * g i j (r v, x) := fun i j v x hx => by
    rw [hFf i v x hx.1, hFf j v x hx.2]
    exact hfg i j _ (hO'O i (mem_iInter.1 (hrO v) i)) x ⟨hWW₁ i hx.1, hWW₁ j hx.2⟩
  have hΘij : ∀ i j v q, Q.proj q ∈ W i ∩ W j → Θ i v q = Θ j v q := by
    intro i j v q hq
    ext w
    rw [hΘval i v q (hWU i hq.1), hΘval j v q (hWU j hq.2)]
    have hh : ∀ y, Q.proj y ∈ W i ∩ W j → h j v y = (g i j (r v, Q.proj y))⁻¹ * h i v y := by
      intro y hy
      have hi := hWU i hy.1
      have hj := hWU j hy.2
      have e : τ i y = g i j (v₀, Q.proj y) * τ j y := by
        refine Q.smul_left_injective (s i (Q.proj y)) ?_
        show op (τ i y) • s i (Q.proj y) = op (g i j (v₀, Q.proj y) * τ j y) • s i (Q.proj y)
        rw [hτ i y hi, op_mul, mul_smul, ← hgs i j _ ⟨hi, hj⟩, hτ j y hj]
      show (c j (v, Q.proj y))⁻¹ * τ j y = _ * ((c i (v, Q.proj y))⁻¹ * τ i y)
      rw [e, eq_inv_mul_iff_mul_eq.2 (hrel i j v _ hy)]
      group
    have hloc : (fun y => (h i v q)⁻¹ * h i v y) =ᶠ[𝓝 q] fun y => (h j v q)⁻¹ * h j v y := by
      filter_upwards [(((hWo i).inter (hWo j)).preimage hπ.continuous).mem_nhds hq,
        (hπ.continuous.tendsto q).eventually
          (hgl i j (r v) _ ⟨hWU i hq.1, hWU j hq.2⟩)] with y hy hyg
      rw [hh q hq, hh y hy, hyg]
      group
    exact congrArg (fun a : EQ →L[ℝ] E => a w) hloc.mfderiv_eq
  have hWcov' : ∀ x, ∃ i, x ∈ W i := fun x => mem_iUnion.1 (hWcov (mem_univ x))
  choose idx hidx using hWcov'
  let γ : V → ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G := fun v q =>
    Θ (idx (Q.proj q)) v q
  have hγ : ∀ i v q, Q.proj q ∈ W i → γ v q = Θ i v q := fun i v q hq =>
    hΘij _ i v q ⟨hidx _, hq⟩
  have hγs : ContMDiff (𝓘(ℝ, V).prod IQ.tangent) 𝓘(ℝ, E) ∞
      (fun z : V × TangentBundle IQ Q.E => @id E (γ z.1 z.2.1 z.2.2)) := by
    intro z
    set i := idx (Q.proj z.2.1)
    have S₁ : ContMDiff (𝓘(ℝ, V).prod IQ.tangent) (𝓘(ℝ, V).tangent.prod IQ.tangent) ∞
        (fun w : V × TangentBundle IQ Q.E =>
          ((⟨w.1, 0⟩ : TangentBundle 𝓘(ℝ, V) V), w.2)) :=
      ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, V) (M := V))).comp contMDiff_fst).prodMk
        contMDiff_snd
    have S := ((hΘ₀.1.contMDiff.comp ((hΦs i).contMDiff_tangentMap le_rfl)).comp
      (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, V)) (M := V) (I' := IQ) (M' := Q.E))).comp
        S₁
    refine S.contMDiffAt.congr_of_eventuallyEq ?_
    have hn : {w : V × TangentBundle IQ Q.E | Q.proj w.2.1 ∈ W i} ∈ 𝓝 z :=
      ((hWo i).preimage (hπ.continuous.comp
        ((FiberBundle.continuous_proj EQ (TangentSpace IQ)).comp continuous_snd))).mem_nhds
          (hidx _)
    filter_upwards [hn] with w hw
    rw [hγ i w.1 w.2.1 hw]
    have e := mfderiv_prod_eq_add_apply (I := 𝓘(ℝ, V)) (I' := IQ) (I'' := IQ) (f := Φ i)
      (p := (w.1, w.2.1)) (v := ((0 : V), (w.2.2 : EQ)))
      ((hΦs i).mdifferentiableAt (by simp))
    refine (congrArg (fun a : EQ => @id E (Θ₀ (Φ i (w.1, w.2.1)) a)) (e.trans ?_)).symm
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  refine ⟨W, fun i z => op (c i z) • s i z.2, γ, fun i => ⟨hWo i, hWU i⟩,
    fun x => ⟨idx x, hidx x⟩, fun v => ⟨⟨?_, fun a q w => ?_, fun q ξ => ?_⟩, fun q a b => ?_⟩,
    funext fun q => hΘone _ v₀ q (.of_forall fun x => hcone _ v₀ x fun j k _ => by rw [hr₀]),
    fun q hq v => hΘone _ v q (hq.mono fun x hx => hcone _ v x (hx _)), hγs,
    fun i => ⟨?_, fun x hx => ⟨?_, fun v => ⟨?_, fun u => ?_⟩⟩⟩, fun i x hx hu v => ?_, ?_⟩
  · exact hγs.comp (contMDiff_const.prodMk contMDiff_id)
  · show Θ (idx (Q.proj (op a • q))) v (op a • q) _ = _
    rw [Q.proj_smul]
    exact (hΘc _ v).equivariant a q w
  · exact (hΘc _ v).vertical q ξ
  · rw [LieGroup.curvatureForm_congr_of_eventuallyEq (Θ' := Θ (idx (Q.proj q)) v) ?_ a b]
    · exact hΘf _ v q a b
    · filter_upwards [((hWo _).preimage hπ.continuous).mem_nhds (hidx (Q.proj q))] with y hy
      exact hγ _ v y hy
  · exact hQ.contMDiff_smul.comp_contMDiffOn
      ((((hs i).mono (hWU i)).comp contMDiffOn_snd fun z hz => hz.2).prodMk
        (hc i).contMDiffOn)
  · show op (c i (v₀, x)) • s i x = s i x
    rw [hcone i v₀ x fun j k _ => by rw [hr₀], op_one, one_smul]
  · show Q.proj (op (c i (v, x)) • s i x) = x
    rw [Q.proj_smul, hsec i x (hWU i hx)]
  · have hproj : ∀ y ∈ U i, Q.proj (op (c i (v, y)) • s i y) = y := fun y hy => by
      rw [Q.proj_smul, hsec i y hy]
    have hp : Q.proj (op (c i (v, x)) • s i x) ∈ W i := by rw [hproj x (hWU i hx)]; exact hx
    rw [hγ i v _ hp]
    have hev : (fun y => Φ i (v, op (c i (v, y)) • s i y)) =ᶠ[𝓝 x] s i := by
      filter_upwards [(hU i).mem_nhds (hWU i hx)] with y hy
      rw [hΦin i v _ (by rw [hproj y hy]; exact hy), hproj y hy]
      have e : τ i (op (c i (v, y)) • s i y) = c i (v, y) := by
        refine Q.smul_left_injective (s i y) ?_
        have := hτ i (op (c i (v, y)) • s i y) (by rw [hproj y hy]; exact hy)
        rwa [hproj y hy] at this
      rw [e, inv_mul_cancel, op_one, one_smul]
    have hd : MDifferentiableAt IB IQ (fun y => op (c i (v, y)) • s i y) x :=
      (hQ.contMDiff_smul.contMDiffAt.comp x
        (((hs i).contMDiffAt ((hU i).mem_nhds (hWU i hx))).prodMk
        ((hc i).comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt)).mdifferentiableAt
          (by simp)
    have e := mfderiv_comp_apply_of_eq (g := fun p => Φ i (v, p))
      (f := fun y => op (c i (v, y)) • s i y) x ((hΦv i v).mdifferentiableAt (by simp)) hd rfl u
    rw [show ((fun p => Φ i (v, p)) ∘ fun y => op (c i (v, y)) • s i y) =
      fun y => Φ i (v, op (c i (v, y)) • s i y) from rfl, hev.mfderiv_eq] at e
    exact ((congrArg (fun a : EQ => Θ₀ (Φ i (v, op (c i (v, x)) • s i x)) a) e.symm).trans
      (form_apply_congr Θ₀ hev.self_of_nhds _)).trans (hhor i x (hWU i hx) u)
  · show op (c i (v, x)) • s i x = s i x
    rw [hcone i v x (hu _), op_one, one_smul]
  · filter_upwards [hrv] with v hv i j x hx
    show op (c j (v, x)) • s j x = op (g i j (v, x)) • op (c i (v, x)) • s i x
    rw [hgs i j x ⟨hWU i hx.1, hWU j hx.2⟩, smul_smul, smul_smul, ← op_mul, ← op_mul,
      hrel i j v x hx, hv]

end PrincipalBundle
