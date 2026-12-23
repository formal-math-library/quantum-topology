/-
Anti-self-dual connections with conditions on surfaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TorusLimit
import Canon.Lemmas.FurtherProofs.PropertyP.End.Law
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Limit

/-!
# Conditions without a perturbation

If the number of a space with insertions is not zero, then there are an anti-self-dual connection
and finitely many points which cost a unit of the charge each, such that sums of transports in
disjoint regions vanish somewhere on the surfaces, unless a region contains one of the points.

## Main results

* `FurtherProofs.PropertyP.CountsSolutions.exists_antiSelfDual`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Counting} {c : TwistedSpace → ℝ} {X : TwistedSpace} {l : List (Place X.toPiece)}

/-- **Anti-self-dual connections with conditions** on the surfaces of a list of places. -/
theorem CountsSolutions.exists_antiSelfDual (hn : CountsSolutions n c) (hX : X.IsConnected)
    (hl : IsSeparated l) (h0 : n X l ≠ 0) {O : Fin l.length → Set X}
    (hO : ∀ i, IsOpen (O i) ∧ ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O i, g • x ∈ O i)
    (hO' : Pairwise fun i i' => Disjoint (O i) (O i')) {κ : Type} [Fintype κ]
    {b : Fin l.length → X} {γ : ∀ i, κ → PathSystem X.frame (Fin 2 → ℤˣ) (b i)}
    {w : Fin l.length → κ → X → ℝ}
    (hw : ∀ i, IsTransportWeight (γ i) (w i) ∧ ∀ k, HasCompactSupport (w i k) ∧
      tsupport (w i k) ⊆ O i ∧ ∀ x ∈ tsupport (w i k), ∀ s, (γ i k).point (s, x) ∈ O i) :
    ∃ (B : Fin 4 → X → ℍ[ℝ]) (S : Set X), IsSolution X.isLocalFrameOn (q := pairTwist) 0 B ∧
      S.Finite ∧ (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ S, g • x ∈ S) ∧
      charge X.isLocalFrameOn B + S.ncard ≤ c X + l.length ∧
      ∀ i, Disjoint (O i) S →
        ∃ x ∈ (l.get i).zeros, transportSum pairTwist (γ i) (w i) B x = 0 := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡 4) (M := X.toPiece)
  have := hX.preconnectedSpace_carrier
  -- small neighbourhoods of the surfaces
  choose V hVo hV hVc hVK using fun i : Fin l.length =>
    exists_open_between_and_isCompact_closure (l.get i).isCompact (l.get i).isOpen_region
      fun x hx => hx.1
  have hf : ∀ i : Fin l.length, ContinuousOn (fun x => ‖(l.get i).toFun x‖) (l.get i).region :=
    fun i => (l.get i).contMDiffOn.continuousOn.norm
  let U : ℕ → Fin l.length → Set X := fun m i =>
    V i ∩ (fun x => ‖(l.get i).toFun x‖) ⁻¹' Iio (1 / ((m : ℝ) + 1))
  have hU : ∀ m i, IsOpen (U m i) ∧ (l.get i).zeros ⊆ U m i ∧ U m i ⊆ univ := fun m i =>
    ⟨((hf i).mono (subset_closure.trans (hVc i))).isOpen_inter_preimage (hVo i) isOpen_Iio,
      fun x hx => ⟨hV i hx, by
        show ‖(l.get i).toFun x‖ < _
        rw [hx.2, norm_zero]
        positivity⟩, subset_univ _⟩
  have hW : IsFreePart X 0 univ := ⟨isOpen_univ, isPreconnected_univ, fun _ _ _ => trivial,
    disjoint_left.2 fun _ _ h => h.elim, ⟨0, subset_univ _⟩⟩
  have hε0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose A x hA hcA hx using fun m : ℕ => hn.exists_solution hX hl h0 0
    Perturbation.hasCompactDomain_zero (r := 0) default .zero univ hW (U m) O (hU m)
    (fun i => ⟨(hO i).1, (hO i).2, subset_univ _⟩) hO' b γ w hw (1 / ((m : ℝ) + 1)) (by positivity)
    m
  have hΛ : ∀ m k x, ‖selfDualCurvature X.isLocalFrameOn (A m) k x +
      (0 : Perturbation (I := 𝓡 4) X.frame pairTwist).toFun (A m) k x‖ ≤ 1 := fun m k x =>
    ((hA m).norm_le k x).trans (div_le_one_of_le₀ (by linarith [m.cast_nonneg (α := ℝ)])
      (by positivity))
  obtain ⟨B, S, φ, hB, hS, hSg, hcB, hφ, hlim⟩ := X.exists_limit hX 0
    Perturbation.hasCompactDomain_zero ⟨0, fun _ h => h.elim⟩ (k := c X + l.length) (R₀ := 0)
    (fun m => (hA m).isConnection) (fun m => (hA m).integrable) (fun m => (hcA m).le) hΛ
    (fun p hp k => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hε0) (fun _ => zero_le)
      fun m => (hA m).eLpNorm_le k hp)
    fun R => by
      filter_upwards [eventually_ge_atTop ⌈R⌉₊] with m hm k x _ hx
      exact (hA m).eq_zero k (hx.le.trans ((Nat.le_ceil R).trans (by exact_mod_cast hm)))
  refine ⟨B, S, hB, hS, hSg, hcB, fun i hi => ?_⟩
  -- the points on the surface converge along an ultrafilter
  obtain ⟨𝓤, h𝓤⟩ : ∃ 𝓤 : Ultrafilter ℕ, (𝓤 : Filter ℕ) ≤ atTop := ⟨.of atTop, Ultrafilter.of_le _⟩
  have hφ0 := hφ.tendsto_atTop.mono_left h𝓤
  obtain ⟨y, hy, hxy⟩ := (hVK i).ultrafilter_le_nhds (𝓤.map fun m => x (φ m) i)
    (tendsto_principal.2 (Eventually.of_forall fun m => subset_closure (hx (φ m) i).1.1))
  have hy' := hVc i hy
  have hy0 : (l.get i).toFun y = 0 := norm_eq_zero.1 (tendsto_nhds_unique
    (((hf i).continuousAt ((l.get i).isOpen_region.mem_nhds hy')).tendsto.comp hxy)
    (squeeze_zero (fun _ => norm_nonneg _) (fun m => (hx (φ m) i).1.2.le) (hε0.comp hφ0)))
  refine ⟨y, ⟨hy', hy0⟩, ConvergesOn.transportSum_eq_zero (l := (𝓤 : Filter ℕ))
    (fun L hL hLc ε hε => (hlim L hL hLc ε hε).filter_mono h𝓤) X.isLocalFrameOn
    hS.isClosed.isOpen_compl X.isTwist.norm_eq_one (fun m => (hA (φ m)).isConnection)
    hB.isConnection hxy (fun k => (((hw i).1.contMDiff k).continuous.tendsto _).comp hxy)
    (fun k hk => ?_) (squeeze_zero_norm (fun m => (hx (φ m) i).2) (hε0.comp hφ0))⟩
  have h1 := subset_tsupport (w i k) hk
  exact ⟨(hw i).1.tsupport_subset k h1, fun s _ => disjoint_left.1 hi (((hw i).2 k).2.2 y h1 s)⟩

end FurtherProofs.PropertyP
