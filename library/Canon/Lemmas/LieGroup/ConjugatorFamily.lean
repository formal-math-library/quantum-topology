/-
Smooth conjugators between two smooth systems of elements of a compact Lie group.
-/
import Canon.Lemmas.Goldman.LieGroup.Velocity
import Canon.Lemmas.Manifold.GroupODE
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth families of conjugators

Two systems `g` and `g'` of elements of a compact Lie group `G`, one for each edge `e` of a finite
graph and depending smoothly on a parameter `v`, are conjugate at `v` by a family `k` of elements
indexed by the vertices when `g e * k (tgt e) = k (src e) * g' e` for every edge.  If the systems
are conjugate near `v₀` and the only self-conjugators of `g'` at `v₀` are central and constant
along the edges, then the conjugators can be chosen smoothly near `v₀`.

## Main results

* `LieGroup.ChartCalculus.exists_contMDiffOn_conjugator`: the smooth choice of conjugators.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Pointwise

noncomputable section

namespace LieGroup.ChartCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

omit [LieGroup I ∞ G] in
/-- The inverse chart along a coordinate, at the origin. -/
private theorem logDeriv_param_apply {ι : Type*} [Fintype ι] (i : ι) :
    logDeriv I (fun x : ι → E => param I G (origin I G + x i)) 0 =
      ContinuousLinearMap.proj (R := ℝ) i := by
  rw [logDeriv_of_eq_one I (by simp)]
  have hev : (fun x : ι → E => chart I G (param I G (origin I G + x i))) =ᶠ[𝓝 0]
      fun x => origin I G + x i := by
    have hc : ContinuousAt (fun x : ι → E => origin I G + x i) 0 :=
      (continuous_const.add (continuous_apply i)).continuousAt
    filter_upwards [hc.preimage_mem_nhds ((isOpen_extChartAt_target (I := I) (1 : G)).mem_nhds
      (by rw [Pi.zero_apply, add_zero]; exact mem_extChartAt_target (1 : G)))] with x hx
    exact (extChartAt I (1 : G)).right_inv hx
  rw [hev.fderiv_eq, fderiv_const_add]
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) i).fderiv

/-- The exponential map of a compact Lie group: it is smooth, its logarithmic derivative at `0`
is the identity, and conjugation acts on it by the adjoint action. -/
private theorem exists_exp [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] :
    ∃ ex : E → G, ContMDiff 𝓘(ℝ, E) I ∞ ex ∧ ex 0 = 1 ∧
      logDeriv I ex 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ a X, a * ex X * a⁻¹ = ex (chartAd I a X) := by
  obtain ⟨g, hgs, hg0, hgd, hgu⟩ := LieGroup.exists_rightLogDeriv_solution (I := I) (G := G)
    (fun _ => BoundarylessManifold.isInteriorPoint' (I := I) _)
    (a := fun z : ℝ × E => z.2) contDiff_snd
  have huniq : ∀ (γ : ℝ → G) (X : E), γ 0 = 1 →
      (∀ t, HasRightLogDerivAt I γ X t) → ∀ t, γ t = g (t, X) := fun γ X h0 h t => by
    rw [hgu γ (-(|t| + 1)) (|t| + 1) X ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      (fun u _ => h u) t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, h0, mul_one]
  have hscale : ∀ (r : ℝ) X, g (1, r • X) = g (r, X) := fun r X => by
    refine ((huniq (fun t => g (t * r, X)) (r • X) (by simp [hg0]) (fun t => ?_) 1).symm).trans
      (by simp)
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => g (s, X)) (t * r) _ := hgd (t * r) X
    have hl : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u * r) t _ :=
      ((hasFDerivAt_id t).mul_const r).hasMFDerivAt
    refine (hd.comp t hl).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    let L : E →L[ℝ] E := mfderiv I I (fun k : G => k * g (t * r, X)) 1
    show (r • (1 : ℝ)) • L X = (1 : ℝ) • L (r • X)
    rw [map_smul, smul_eq_mul, mul_one, one_smul]
  refine ⟨fun X => g (1, X), hgs.comp (contDiff_const.prodMk contDiff_id).contMDiff, ?_, ?_,
    fun a X => ?_⟩
  · refine (huniq (fun _ => 1) 0 rfl (fun t => ?_) 1).symm
    refine (hasMFDerivAt_const (1 : G) t).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    rw [show (@id E (rightTranslate I (1 : G) (0 : E))) = 0 from
      map_zero (mfderiv I I (fun k : G => k * (1 : G)) 1)]
    simp
    rfl
  · have hex : ContMDiff 𝓘(ℝ, E) I ∞ fun X => g (1, X) :=
      hgs.comp (contDiff_const.prodMk contDiff_id).contMDiff
    have h0 : g (1, (0 : E)) = 1 := by simpa [hg0] using hscale 0 0
    rw [logDeriv_of_eq_one I (x := fun X => g (1, X)) (p := 0) h0, ← mfderiv_eq_fderiv_chart I (hex.mdifferentiableAt (by simp)) h0]
    refine ContinuousLinearMap.ext fun X => ?_
    have hline : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => r • X) 0
        (ContinuousLinearMap.toSpanSingleton ℝ X) :=
      (ContinuousLinearMap.toSpanSingleton ℝ X).hasFDerivAt.hasMFDerivAt
    have hcomp := (hex.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) hline
    rw [show (fun X => g (1, X)) ∘ (fun r : ℝ => r • X) = fun r => g (r, X) from
      funext fun r => hscale r X, zero_smul] at hcomp
    have h := DFunLike.congr_fun (hasMFDerivAt_unique hcomp (hgd 0 X)) (1 : ℝ)
    let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I (fun X => g (1, X)) 0
    have h' : L ((1 : ℝ) • X) = (1 : ℝ) • @id E (rightTranslate I (g (0, X)) X) := h
    rw [one_smul, one_smul, hg0, rightTranslate,
      show (fun k : G => k * 1) = id from funext mul_one, mfderiv_id] at h'
    exact h'
  · refine huniq (fun t => a * g (t, X) * a⁻¹) (chartAd I a X) (by simp [hg0]) (fun t => ?_) 1
    set δ := a * g (t, X) * a⁻¹
    let F : G → G := fun k => a * k * a⁻¹
    have hF : ∀ x, MDifferentiableAt I I F x := fun x =>
      ((contMDiff_const.mul contMDiff_id).mul contMDiff_const).mdifferentiableAt
        (n := ∞) (by simp)
    have hR : ∀ b x : G, MDifferentiableAt I I (fun k : G => k * b) x := fun b x =>
      mdifferentiableAt_mul_right b x
    have e1 := mfderiv_comp_apply_of_eq (g := F) (f := fun k : G => k * g (t, X)) (1 : G)
      (hF _) (hR _ _) (one_mul _) X
    have e2 := mfderiv_comp_apply_of_eq (g := fun k : G => k * δ) (f := F) (1 : G)
      (hR δ (1 : G)) (hF _) (by simp [F]) X
    rw [show F ∘ (fun k : G => k * g (t, X)) = (fun k : G => k * δ) ∘ F from
      funext fun k => by simp only [F, δ, Function.comp_apply]; group] at e1
    refine ((hF _).hasMFDerivAt.comp t (hgd t X)).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    have hAd : (mfderiv I I F 1 X : E) = chartAd I a X :=
      DFunLike.congr_fun (mfderiv_conj_eq_chartAd I a) X
    let L : E →L[ℝ] E := mfderiv I I F (g (t, X))
    show L ((1 : ℝ) • @id E (rightTranslate I (g (t, X)) X)) =
      (1 : ℝ) • @id E (rightTranslate I δ (chartAd I a X))
    rw [one_smul, one_smul]
    exact (e1.symm.trans e2).trans (congrArg (mfderiv I I (fun k : G => k * δ) 1) hAd)

/-- Among finitely many conditions there are enough to cut out a subspace of a
finite-dimensional space. -/
private theorem exists_finset_iInf_le {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {κ : Type*} (D : κ → Submodule ℝ W) :
    ∃ S : Finset κ, ∀ e, (⨅ i ∈ S, D i) ≤ D e := by
  classical
  have hne : ∃ n, ∃ S : Finset κ, Module.finrank ℝ (⨅ i ∈ S, D i : Submodule ℝ W) = n :=
    ⟨_, ∅, rfl⟩
  obtain ⟨S, hS⟩ := Nat.find_spec hne
  refine ⟨S, fun e => ?_⟩
  rw [← Submodule.eq_of_le_of_finrank_le (S₁ := ⨅ i ∈ insert e S, D i)
    (biInf_mono fun _ h => Finset.mem_insert_of_mem h) (hS.le.trans (Nat.find_min' hne ⟨_, rfl⟩))]
  exact biInf_le _ (Finset.mem_insert_self e S)

/-- Near `v₀` every conjugation is by `k₀` times an element near `1` times a self-conjugator: so
there are conjugators `k₀ * w` with `w` in a given neighbourhood of `1`. -/
private theorem eventually_exists_near {V : Type*} [TopologicalSpace V] {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    {ι : Type*} {κ : Type*} {src tgt : κ → ι} {g g' : κ → V → G} (hg : ∀ e, Continuous (g e))
    (hg' : ∀ e, Continuous (g' e)) {v₀ : V}
    (hex : ∀ᶠ v in 𝓝 v₀, ∃ k : ι → G, ∀ e, g e v * k (tgt e) = k (src e) * g' e v)
    (M : Submonoid (ι → G))
    (hM : ∀ m ∈ M, ∀ (v : V) (k : ι → G),
      (∀ e, g e v * (k * m) (tgt e) = (k * m) (src e) * g' e v) ↔
        ∀ e, g e v * k (tgt e) = k (src e) * g' e v)
    (hcent : ∀ k : ι → G, (∀ e, g' e v₀ * k (tgt e) = k (src e) * g' e v₀) → k ∈ M)
    {k₀ : ι → G} (hk₀ : ∀ e, g e v₀ * k₀ (tgt e) = k₀ (src e) * g' e v₀)
    {U : Set (ι → G)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ v in 𝓝 v₀, ∃ w ∈ U, ∀ e, g e v * (k₀ * w) (tgt e) = (k₀ * w) (src e) * g' e v := by
  obtain ⟨U', hU'sub, hUo, hU1⟩ := mem_nhds_iff.1 hU
  have hΩ : IsOpen ({k₀} * U' * (M : Set (ι → G))) := hUo.mul_left.mul_right
  have hfar : ∀ᶠ v in 𝓝 v₀, ∀ k ∈ ({k₀} * U' * (M : Set (ι → G)))ᶜ,
      ∃ e, g e v * k (tgt e) ≠ k (src e) * g' e v := by
    refine hΩ.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun k hk => ?_
    have hne' : ∃ e, g e v₀ * k (tgt e) ≠ k (src e) * g' e v₀ := by
      by_contra hall
      push Not at hall
      refine hk ⟨k₀ * 1, Set.mul_mem_mul rfl hU1, k₀⁻¹ * k, hcent _ fun e => ?_, by simp⟩
      have h1 : g' e v₀ = (k₀ (src e))⁻¹ * g e v₀ * k₀ (tgt e) := by
        rw [mul_assoc, hk₀ e, inv_mul_cancel_left]
      calc g' e v₀ * (k₀⁻¹ * k) (tgt e)
          = (k₀ (src e))⁻¹ * (g e v₀ * k (tgt e)) := by
            rw [h1, Pi.mul_apply, Pi.inv_apply]; group
        _ = (k₀⁻¹ * k) (src e) * g' e v₀ := by
            rw [hall e, Pi.mul_apply, Pi.inv_apply, mul_assoc]
    obtain ⟨e, he⟩ := hne'
    exact ((((hg e).comp continuous_fst).mul
      ((continuous_apply (tgt e)).comp continuous_snd)).continuousAt.ne_iff_eventually_ne
      (((continuous_apply (src e)).comp continuous_snd).mul
        ((hg' e).comp continuous_fst)).continuousAt).1 he |>.mono fun z hz => ⟨e, hz⟩
  filter_upwards [hex, hfar] with v ⟨k, hk⟩ hv
  have hkΩ : k ∈ {k₀} * U' * (M : Set (ι → G)) := by_contra fun h => (hv k h).elim fun e he =>
    he (hk e)
  obtain ⟨_, ⟨a, ha, w, hw, rfl⟩, m, hm', rfl⟩ := hkΩ
  replace ha : k₀ = a := ha.symm
  subst ha
  exact ⟨w, hU'sub hw, (hM m hm' v _).1 hk⟩

variable [FiniteDimensional ℝ E] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {κ : Type*} {src tgt : κ → ι} {g g' : κ → V → G}

/-- **Smooth conjugators.** Systems `g` and `g'` that are conjugate near `v₀`, where the only
self-conjugators of `g'` are central and constant along the edges, are conjugate near `v₀` by a
smooth family. -/
theorem exists_contMDiffOn_conjugator (hg : ∀ e, ContMDiff 𝓘(ℝ, V) I ∞ (g e))
    (hg' : ∀ e, ContMDiff 𝓘(ℝ, V) I ∞ (g' e)) {v₀ : V}
    (hex : ∀ᶠ v in 𝓝 v₀, ∃ k : ι → G, ∀ e, g e v * k (tgt e) = k (src e) * g' e v)
    (hcent : ∀ k : ι → G, (∀ e, g' e v₀ * k (tgt e) = k (src e) * g' e v₀) →
      (∀ i, k i ∈ Subgroup.center G) ∧ ∀ e, k (tgt e) = k (src e)) :
    ∃ O : Set V, IsOpen O ∧ v₀ ∈ O ∧ ∃ k : V → ι → G,
      (∀ i, ContMDiffOn 𝓘(ℝ, V) I ∞ (fun v => k v i) O) ∧
      ∀ v ∈ O, ∀ e, g e v * k v (tgt e) = k v (src e) * g' e v := by
  classical
  obtain ⟨k₀, hk₀⟩ := hex.self_of_nhds
  -- the self-conjugators
  let M : Submonoid (ι → G) :=
    { carrier := {m | (∀ i, m i ∈ Subgroup.center G) ∧ ∀ e, m (tgt e) = m (src e)}
      one_mem' := ⟨fun _ => Subgroup.one_mem _, fun _ => rfl⟩
      mul_mem' := fun ha hb => ⟨fun i => Subgroup.mul_mem _ (ha.1 i) (hb.1 i),
        fun e => by simp [ha.2 e, hb.2 e]⟩ }
  have hM : ∀ m ∈ M, ∀ (v : V) (k : ι → G),
      (∀ e, g e v * (k * m) (tgt e) = (k * m) (src e) * g' e v) ↔
        ∀ e, g e v * k (tgt e) = k (src e) * g' e v := by
    intro m hm v k
    refine forall_congr' fun e => ?_
    have hc : Commute (m (src e)) (g' e v) := (Subgroup.mem_center_iff.1 (hm.1 _) _).symm
    rw [Pi.mul_apply, Pi.mul_apply, hm.2 e, mul_assoc (k (src e)), hc.eq, ← mul_assoc,
      ← mul_assoc, mul_left_inj]
  -- its Lie algebra, cut out by finitely many edges
  let D : κ → (ι → E) →ₗ[ℝ] E := fun e => (LinearMap.proj (src e) : (ι → E) →ₗ[ℝ] E) -
    (chartAd I (g' e v₀)).toLinearMap ∘ₗ LinearMap.proj (tgt e)
  have hDmem : ∀ e ξ, ξ ∈ LinearMap.ker (D e) ↔ ξ (src e) = chartAd I (g' e v₀) (ξ (tgt e)) :=
    fun e ξ => by simp [D, sub_eq_zero]
  let K : Finset κ → Submodule ℝ (ι → E) := fun S => ⨅ e ∈ S, LinearMap.ker (D e)
  obtain ⟨S, hS⟩ := exists_finset_iInf_le fun e => LinearMap.ker (D e)
  have hKS : ∀ ξ ∈ K S, ∀ e, ξ (src e) = chartAd I (g' e v₀) (ξ (tgt e)) := fun ξ hξ e =>
    (hDmem e ξ).1 (hS e hξ)
  let r := Module.finrank ℝ (K S)
  let eb : (Fin r → ℝ) ≃ₗ[ℝ] K S := (Module.finBasis ℝ (K S)).equivFun.symm
  let J : (Fin r → ℝ) →ₗ[ℝ] ι → E := (K S).subtype ∘ₗ eb.toLinearMap
  obtain ⟨P₀, hP₀⟩ := J.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 ((K S).injective_subtype.comp eb.injective))
  let Pc : (ι → E) →L[ℝ] Fin r → ℝ := P₀.toContinuousLinearMap
  have hPJ : ∀ t, Pc (J t) = t := fun t => LinearMap.congr_fun hP₀ t
  -- the exponentials of the Lie algebra
  obtain ⟨ex, hexs, hex0, hexd, hexc⟩ := exists_exp (G := G) I
  let σ : (Fin r → ℝ) → ι → G := fun t i => ex (J t i)
  let Jc : ι → (Fin r → ℝ) →L[ℝ] E :=
    fun i => (LinearMap.proj i ∘ₗ J).toContinuousLinearMap
  have hσ : ∀ i t, ContMDiffAt 𝓘(ℝ, Fin r → ℝ) I ∞ (fun u => σ u i) t := fun i t =>
    (hexs.comp (Jc i).contDiff.contMDiff).contMDiffAt
  have hσ0 : ∀ i, σ 0 i = 1 := fun i => by simp [σ, hex0]
  have hσM : ∀ t, σ t ∈ M := fun t => hcent _ fun e => by
    rw [← mul_inv_eq_iff_eq_mul, hexc, ← hKS (J t) (eb t).2 e]
  have hσJ : ∀ i t, logDeriv I (fun u => σ u i) 0 t = J t i := fun i t => by
    show logDeriv I (fun u => ex (Jc i u)) 0 t = Jc i t
    rw [logDeriv_comp I hexs.contMDiffAt (Jc i).differentiableAt, map_zero, hexd,
      ContinuousLinearMap.fderiv]
    rfl
  -- coordinates near `k₀`
  let pc : (ι → E) → ι → G := fun x i => param I G (origin I G + x i)
  have hpc0 : ∀ i, pc 0 i = 1 := fun i => by simp [pc]
  have hpc : ∀ {x : ι → E} {i}, origin I G + x i ∈ (extChartAt I (1 : G)).target →
      ContMDiffAt 𝓘(ℝ, ι → E) I ∞ (fun y => pc y i) x := fun {x i} h =>
    (contMDiffAt_param I h).comp x (f := fun y : ι → E => origin I G + y i)
      (contDiff_const.add (contDiff_apply ℝ E i)).contDiffAt.contMDiffAt
  have hbase : ∀ i, origin I G + (0 : ι → E) i ∈ (extChartAt I (1 : G)).target := fun i => by
    rw [Pi.zero_apply, add_zero]; exact mem_extChartAt_target (1 : G)
  have hpc0' : ∀ i, ContMDiffAt 𝓘(ℝ, ι → E) I ∞ (fun y => pc y i) 0 := fun i => hpc (hbase i)
  -- every small perturbation of a conjugator can be normalised
  have hexists : ∀ W ∈ 𝓝 (0 : ι → E), ∀ᶠ v in 𝓝 v₀, ∃ x ∈ W, Pc x = 0 ∧
      ∀ e, g e v * (k₀ * pc x) (tgt e) = (k₀ * pc x) (src e) * g' e v := by
    intro W hW
    let ν : (ι → E) × (Fin r → ℝ) → ι → E := fun z i =>
      chart I G (pc z.1 i * σ z.2 i) - origin I G
    have hm : ∀ i, ContMDiffAt 𝓘(ℝ, (ι → E) × (Fin r → ℝ)) I ∞
        (fun z => pc z.1 i * σ z.2 i) (0 : (ι → E) × (Fin r → ℝ)) := fun i =>
      ((hpc0' i).comp (0 : (ι → E) × (Fin r → ℝ)) contDiff_fst.contDiffAt.contMDiffAt).mul
        ((hσ i 0).comp (0 : (ι → E) × (Fin r → ℝ)) contDiff_snd.contDiffAt.contMDiffAt)
    have hm1 : ∀ i, pc (0 : (ι → E) × (Fin r → ℝ)).1 i *
        σ (0 : (ι → E) × (Fin r → ℝ)).2 i = 1 := fun i => by simp [hpc0, hσ0]
    have hνs : ContDiffAt ℝ ∞ ν 0 := contDiffAt_pi.2 fun i =>
      (contDiffAt_chart_comp_of_eq_one I (hm i) (hm1 i)).sub contDiffAt_const
    have hν0 : ν 0 = 0 := funext fun i => by simp [ν, hpc0, hσ0]
    have hνd : ∀ u t, fderiv ℝ ν 0 (u, t) = u + J t := fun u t => funext fun i => by
      show fderiv ℝ ν 0 (u, t) i = u i + J t i
      rw [fderiv_pi (φ := fun i z => ν z i) fun i => (contDiffAt_pi.1 hνs i).differentiableAt
        (by simp), ContinuousLinearMap.pi_apply, fderiv_sub_const, ← logDeriv_of_eq_one I
          (x := fun z : (ι → E) × (Fin r → ℝ) => pc z.1 i * σ z.2 i) (p := 0) (hm1 i)]
      show logDeriv I (fun z : (ι → E) × (Fin r → ℝ) =>
        pc (ContinuousLinearMap.fst ℝ _ _ z) i * σ (ContinuousLinearMap.snd ℝ _ _ z) i) 0 (u, t) = _
      rw [logDeriv_mul I
          (x := fun z : (ι → E) × (Fin r → ℝ) => pc (ContinuousLinearMap.fst ℝ _ _ z) i)
          (y := fun z : (ι → E) × (Fin r → ℝ) => σ (ContinuousLinearMap.snd ℝ _ _ z) i)
          (ContMDiffAt.comp (0 : (ι → E) × (Fin r → ℝ)) (g := fun y => pc y i)
            (f := ContinuousLinearMap.fst ℝ (ι → E) (Fin r → ℝ)) (hpc0' i)
            (ContinuousLinearMap.fst ℝ (ι → E) (Fin r → ℝ)).contDiff.contDiffAt.contMDiffAt)
          (ContMDiffAt.comp (0 : (ι → E) × (Fin r → ℝ)) (g := fun y => σ y i)
            (f := ContinuousLinearMap.snd ℝ (ι → E) (Fin r → ℝ)) (hσ i _)
            (ContinuousLinearMap.snd ℝ (ι → E) (Fin r → ℝ)).contDiff.contDiffAt.contMDiffAt),
        logDeriv_comp I (y := fun y => pc y i)
          (f := ⇑(ContinuousLinearMap.fst ℝ (ι → E) (Fin r → ℝ))) (hpc0' i)
          (ContinuousLinearMap.fst ℝ (ι → E) (Fin r → ℝ)).differentiableAt,
        logDeriv_comp I (y := fun y => σ y i)
          (f := ⇑(ContinuousLinearMap.snd ℝ (ι → E) (Fin r → ℝ))) (hσ i _)
          (ContinuousLinearMap.snd ℝ (ι → E) (Fin r → ℝ)).differentiableAt,
        ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
      simp only [map_zero, logDeriv_param_apply, hσ0, inv_one, chartAd_one, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hσJ, pc]
      rfl
    have hΘd := hνs.hasStrictFDerivAt (n := ∞) (by simp)
    have hΘs := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (0 : (ι → E) × (Fin r → ℝ)))).prodMk
      ((Pc.hasStrictFDerivAt).comp 0 hΘd)
    have hmap := hΘs.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun z =>
      ⟨(z.1, z.2 - Pc z.1), by simp [hνd, hPJ]⟩)
    rw [show ((0 : (ι → E) × (Fin r → ℝ)).1, Pc (ν 0)) = (0, 0) by simp [hν0]] at hmap
    have hA : {z | ν z ∈ W ∧ ∀ i, pc z.1 i * σ z.2 i ∈ (extChartAt I (1 : G)).source} ∈
        𝓝 (0 : (ι → E) × (Fin r → ℝ)) :=
      (hνs.continuousAt.eventually_mem (by rwa [hν0])).and
        (eventually_all.2 fun i => eventually_mem_chart I (hm i).continuousAt (hm1 i))
    have hB := image_mem_map (m := fun z => ((z : (ι → E) × (Fin r → ℝ)).1, Pc (ν z))) hA
    rw [hmap, nhds_prod_eq] at hB
    obtain ⟨B, hB₁, C, hC, hBC⟩ := Filter.mem_prod_iff.1 hB
    have hU : {w : ι → G | (fun i => chart I G (w i) - origin I G) ∈ B ∧
        ∀ i, w i ∈ (extChartAt I (1 : G)).source} ∈ 𝓝 1 := by
      refine (ContinuousAt.eventually_mem ?_ (by
        rwa [show (fun i => chart I G ((1 : ι → G) i) - origin I G) = 0 from funext fun i => by simp])).and
        (eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually_mem
          (extChartAt_source_mem_nhds (1 : G)))
      exact continuousAt_pi.2 fun i => (ContinuousAt.comp_of_eq (g := fun a : G => chart I G a)
        (f := fun w : ι → G => w i) (continuousAt_extChartAt (I := I) (1 : G))
        (continuous_apply i).continuousAt rfl).sub continuousAt_const
    filter_upwards [eventually_exists_near (fun e => (hg e).continuous)
      (fun e => (hg' e).continuous) hex M hM hcent hk₀ hU] with v ⟨w, ⟨hwB, hwc⟩, hk⟩
    obtain ⟨⟨x, t⟩, ⟨hzW, hzc⟩, hz⟩ :=
      hBC (Set.mk_mem_prod hwB (mem_of_mem_nhds hC))
    simp only [Prod.mk.injEq] at hz
    have hpw : pc x = w := funext fun i => by
      rw [hz.1]
      simp only [pc, add_sub_cancel]
      exact (extChartAt I (1 : G)).left_inv (hwc i)
    refine ⟨ν (x, t), hzW, hz.2, ?_⟩
    have hpν : k₀ * pc (ν (x, t)) = k₀ * w * σ t := funext fun i => by
      simp only [pc, ν, Pi.mul_apply, add_sub_cancel]
      rw [show param I G (chart I G (param I G (origin I G + x i) * σ t i)) = _ from
        (extChartAt I (1 : G)).left_inv (hzc i), mul_assoc, ← hpw]
    rw [hpν]
    exact (hM _ (hσM t) v _).2 hk
  -- the equations of the edges in `S`
  let q : κ → V × (ι → E) → G := fun e z => (g' e z.1)⁻¹ * (pc z.2 (src e))⁻¹ *
    ((k₀ (src e))⁻¹ * g e z.1 * k₀ (tgt e)) * pc z.2 (tgt e)
  have hmid : ∀ e, (k₀ (src e))⁻¹ * g e v₀ * k₀ (tgt e) = g' e v₀ := fun e => by
    rw [mul_assoc, hk₀ e, inv_mul_cancel_left]
  have hqsol : ∀ e v x, g e v * (k₀ * pc x) (tgt e) = (k₀ * pc x) (src e) * g' e v →
      q e (v, x) = 1 := fun e v x h => by
    simp only [Pi.mul_apply] at h
    calc q e (v, x) = (g' e v)⁻¹ * (pc x (src e))⁻¹ * (k₀ (src e))⁻¹ *
          (g e v * (k₀ (tgt e) * pc x (tgt e))) := by simp only [q]; group
      _ = 1 := by rw [h]; group
  have hq : ∀ e (z : V × (ι → E)), (∀ i, origin I G + z.2 i ∈ (extChartAt I (1 : G)).target) →
      ContMDiffAt 𝓘(ℝ, V × (ι → E)) I ∞ (q e) z := fun e z hz =>
    ((((hg' e).contMDiffAt.comp z contDiff_fst.contDiffAt.contMDiffAt).inv.mul
      ((hpc (hz (src e))).comp z contDiff_snd.contDiffAt.contMDiffAt).inv).mul
      ((contMDiffAt_const.mul ((hg e).contMDiffAt.comp z
        contDiff_fst.contDiffAt.contMDiffAt)).mul contMDiffAt_const)).mul
      ((hpc (hz (tgt e))).comp z contDiff_snd.contDiffAt.contMDiffAt)
  have hq0 : ∀ e, q e (v₀, 0) = 1 := fun e => by simp [q, hpc0, hmid e]
  have htg : ∀ᶠ x : ι → E in 𝓝 0, ∀ i, origin I G + x i ∈ (extChartAt I (1 : G)).target :=
    eventually_all.2 fun i => ((by fun_prop : Continuous fun x : ι → E => origin I G + x i)
      ).continuousAt.eventually_mem ((isOpen_extChartAt_target (1 : G)).mem_nhds (hbase i))
  let F : V × (ι → E) → S → E := fun z e => chart I G (q e z) - origin I G
  have hFs : ∀ᶠ z in 𝓝 (v₀, (0 : ι → E)), ContDiffAt ℝ ∞ F z := by
    have h1 : ∀ᶠ z in 𝓝 (v₀, (0 : ι → E)),
        ∀ i, origin I G + z.2 i ∈ (extChartAt I (1 : G)).target :=
      (continuousAt_snd (p := (v₀, (0 : ι → E)))).eventually htg
    have h2 : ∀ᶠ z in 𝓝 (v₀, (0 : ι → E)), ∀ e : S, q e z ∈ (chartAt H (1 : G)).source :=
      eventually_all.2 fun e => (hq e _ (by simpa using htg.self_of_nhds)).continuousAt.eventually
        (by rw [hq0]; exact (chartAt H (1 : G)).open_source.mem_nhds (mem_chart_source H (1 : G)))
    filter_upwards [h1, h2] with z hz hz'
    exact contDiffAt_pi.2 fun e =>
      (contDiffAt_chart_comp I (hq e z hz) (hz' e)).sub contDiffAt_const
  have hFd : ∀ x (e : S), fderiv ℝ F (v₀, 0) (0, x) e =
      x (tgt e) - chartAd I (g' e v₀)⁻¹ (x (src e)) := fun x e => by
    have hF := hFs.self_of_nhds.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hin := hF.hasFDerivAt.comp (f := fun y : ι → E => (v₀, y)) 0
      ((hasFDerivAt_const v₀ (0 : ι → E)).prodMk (hasFDerivAt_id 0))
    have hqd : logDeriv I (fun y : ι → E => q e (v₀, y)) 0 x =
        x (tgt e) - chartAd I (g' e v₀)⁻¹ (x (src e)) := by
      simp only [q, hmid]
      rw [logDeriv_mul I
        (x := fun y => (g' e v₀)⁻¹ * (pc y (src e))⁻¹ * g' e v₀) (y := fun y => pc y (tgt e))
        ((contMDiffAt_const.mul (hpc0' _).inv).mul contMDiffAt_const) (hpc0' _),
        logDeriv_mul I (x := fun y => (g' e v₀)⁻¹ * (pc y (src e))⁻¹) (y := fun _ => g' e v₀)
          (contMDiffAt_const.mul (hpc0' _).inv) contMDiffAt_const,
        logDeriv_const_mul, logDeriv_inv I (hpc0' _)]
      simp [pc, logDeriv_param_apply, sub_eq_neg_add, ContinuousLinearMap.proj]
    rw [show fderiv ℝ F (v₀, 0) (0, x) = fderiv ℝ (fun y => F (v₀, y)) 0 x from by
      rw [show (fun y => F (v₀, y)) = F ∘ fun y => (v₀, y) from rfl, hin.fderiv]; simp]
    rw [fderiv_pi (φ := fun (e : S) (y : ι → E) => F (v₀, y) e) fun e =>
      (hasFDerivAt_pi'.1 hin e).differentiableAt, ContinuousLinearMap.pi_apply]
    show fderiv ℝ (fun y => chart I G (q e (v₀, y)) - origin I G) 0 x = _
    rw [fderiv_sub_const,
      ← logDeriv_of_eq_one I (x := fun y : ι → E => q e (v₀, y)) (p := 0) (hq0 e), hqd]
  -- a left inverse of the derivative
  let D₀ : (ι → E) →ₗ[ℝ] (S → E) × (Fin r → ℝ) :=
    ((fderiv ℝ F (v₀, 0)).toLinearMap ∘ₗ LinearMap.inr ℝ V (ι → E)).prod Pc.toLinearMap
  obtain ⟨L₀, hL₀⟩ := D₀.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x hx => by
      obtain ⟨hx₁, hx₂⟩ := Prod.mk_eq_zero.1 (hx : (fderiv ℝ F (v₀, 0) (0, x), Pc x) = 0)
      have hxK : x ∈ K S := by
        simp only [K, Submodule.mem_iInf]
        intro e he
        refine (hDmem e x).2 ?_
        have h := sub_eq_zero.1 ((hFd x ⟨e, he⟩).symm.trans (congrFun hx₁ ⟨e, he⟩))
        rw [h, chartAd_apply_inv]
      have hJ : J (eb.symm ⟨x, hxK⟩) = x := by simp [J]
      have h : eb.symm ⟨x, hxK⟩ = 0 := (hPJ _).symm.trans ((congrArg Pc hJ).trans hx₂)
      rw [← hJ, h, map_zero])
  let L : (S → E) × (Fin r → ℝ) →L[ℝ] ι → E := L₀.toContinuousLinearMap
  let Ψ : V × (ι → E) → V × (ι → E) := fun z => (z.1, L (F z, Pc z.2))
  have hΨs : ∀ᶠ z in 𝓝 (v₀, (0 : ι → E)), ContDiffAt ℝ ∞ Ψ z := hFs.mono fun z hz =>
    contDiffAt_fst.prodMk
      (L.contDiff.contDiffAt.comp z (hz.prodMk (Pc.contDiff.contDiffAt.comp z contDiffAt_snd)))
  let d : V →L[ℝ] ι → E :=
    L ∘L ((fderiv ℝ F (v₀, 0) ∘L ContinuousLinearMap.inl ℝ V (ι → E)).prod 0)
  let Ψ' : (V × (ι → E)) ≃L[ℝ] V × (ι → E) := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ V (ι → E)).prod
      (d ∘L ContinuousLinearMap.fst ℝ V (ι → E) + ContinuousLinearMap.snd ℝ V (ι → E)))
    ((ContinuousLinearMap.fst ℝ V (ι → E)).prod
      (ContinuousLinearMap.snd ℝ V (ι → E) - d ∘L ContinuousLinearMap.fst ℝ V (ι → E)))
    (fun z => by simp) (fun z => by simp)
  have hΨd : HasFDerivAt Ψ (Ψ' : V × (ι → E) →L[ℝ] V × (ι → E)) (v₀, 0) := by
    have h := hasFDerivAt_fst.prodMk (L.hasFDerivAt.comp (v₀, (0 : ι → E))
      ((hFs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk
        (Pc.hasFDerivAt.comp (v₀, (0 : ι → E)) hasFDerivAt_snd)))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, x⟩ => Prod.ext rfl ?_)
    show L (fderiv ℝ F (v₀, 0) (u, x), Pc x) = d u + x
    rw [show ((fderiv ℝ F (v₀, 0) (u, x), Pc x) : (S → E) × (Fin r → ℝ)) =
      (fderiv ℝ F (v₀, 0) (u, 0), 0) + D₀ x by simp [D₀, ← map_add], map_add]
    exact congrArg₂ (· + ·) rfl (LinearMap.congr_fun hL₀ x)
  let f := hΨs.self_of_nhds.toOpenPartialHomeomorph Ψ hΨd (by simp)
  have hsrc : (v₀, (0 : ι → E)) ∈ f.source :=
    hΨs.self_of_nhds.mem_toOpenPartialHomeomorph_source hΨd (by simp)
  have hF00 : F (v₀, 0) = 0 := funext fun e => by simp [F, hq0]
  have hΨ0 : Ψ (v₀, 0) = (v₀, 0) := by simp [Ψ, hF00, ← Prod.zero_eq_mk]
  have htgt : (v₀, (0 : ι → E)) ∈ f.target := hΨ0 ▸ f.map_source hsrc
  have hsymm0 : f.symm (v₀, 0) = (v₀, 0) := by
    conv_lhs => rw [← hΨ0]
    exact f.left_inv hsrc
  have hinv : ∀ᶠ z in 𝓝 (v₀, (0 : ι → E)), ContDiffAt ℝ ∞ Ψ z ∧
      fderiv ℝ Ψ z ∈ range ((↑) : ((V × (ι → E)) ≃L[ℝ] V × (ι → E)) → _) :=
    hΨs.and ((hΨs.self_of_nhds.continuousAt_fderiv (by simp)).eventually_mem
      (by rw [hΨd.fderiv]; exact ContinuousLinearEquiv.nhds Ψ'))
  have hslice : ContinuousAt (fun v : V => f.symm (v, 0)) v₀ :=
    ContinuousAt.comp (g := f.symm) (f := fun v : V => (v, (0 : ι → E)))
      (f.continuousAt_symm htgt) (by fun_prop)
  let x : V → ι → E := fun v => (f.symm (v, 0)).2
  have hx0 : x v₀ = 0 := by simp [x, hsymm0]
  have hxc : ContinuousAt x v₀ := continuousAt_snd.comp hslice
  have hxs : ∀ᶠ v in 𝓝 v₀, ContDiffAt ℝ ∞ x v := by
    have h1 : ∀ᶠ v in 𝓝 v₀, (v, (0 : ι → E)) ∈ f.target :=
      (by fun_prop : ContinuousAt (fun v : V => (v, (0 : ι → E))) v₀).eventually_mem
        (f.open_target.mem_nhds htgt)
    rw [← hsymm0] at hinv
    filter_upwards [h1, hslice.eventually hinv] with v hv ⟨hv1, e, he⟩
    exact contDiffAt_snd.comp v ((f.contDiffAt_symm hv
      (he ▸ (hv1.differentiableAt (by simp)).hasFDerivAt : HasFDerivAt Ψ (e : _ →L[ℝ] _) _)
      hv1).comp v (contDiffAt_id.prodMk contDiffAt_const))
  have hxsol : ∀ᶠ v in 𝓝 v₀,
      ∀ e, g e v * (k₀ * pc (x v)) (tgt e) = (k₀ * pc (x v)) (src e) * g' e v := by
    have hn := f.open_source.mem_nhds hsrc
    rw [nhds_prod_eq] at hn
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hn
    filter_upwards [hA, hexists B hB] with v hvA ⟨y, hy, hPy, hys⟩
    have hΨy : Ψ (v, y) = (v, 0) := by
      have hF0 : F (v, y) = 0 := funext fun e => by simp [F, hqsol e v y (hys e)]
      simp [Ψ, hF0, hPy, ← Prod.zero_eq_mk]
    have hxy : x v = y := by
      show (f.symm (v, 0)).2 = y
      rw [← hΨy]
      exact congrArg Prod.snd (f.left_inv (hAB (Set.mk_mem_prod hvA hy)))
    rwa [hxy]
  obtain ⟨O, hO, hOo, hv₀O⟩ := eventually_nhds_iff.1
    ((hxs.and hxsol).and (hxc.eventually (by rw [hx0]; exact htg)))
  exact ⟨O, hOo, hv₀O, fun v => k₀ * pc (x v),
    fun i v hv => (contMDiffAt_const.mul
      ((hpc ((hO v hv).2 i)).comp v (hO v hv).1.1.contMDiffAt)).contMDiffWithinAt,
    fun v hv => (hO v hv).1.2⟩

end LieGroup.ChartCalculus
