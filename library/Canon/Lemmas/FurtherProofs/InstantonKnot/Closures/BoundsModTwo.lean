/-
Closed curves that bound modulo two.
-/
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.Manifold.LoopAvoidThin
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ShortPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Signs
import Canon.Lemmas.Skein.LinkingSign.Linkable

/-!
# Closed curves that bound modulo two

In a closed oriented three-manifold a closed curve on which all double covers are trivial bounds
modulo two.  The curve is the union of the centre lines of a family of bands, so there is a double
cover of its complement which extends over none of its circles.  The signs that compare the sheets
over two near points are the values of the transport of this cover on the short paths.

## Main results

* `InstantonKnot.boundsModTwo_of_isLinkingTransport`: a linking transport gives the signs.
* `InstantonKnot.boundsModTwo_of_forall_hasSign`
-/

open scoped Manifold ContDiff
open Set Topology Function
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- A transport with values in the signs which does not extend over the core of a tube has the value
`-1` on a loop near each point of the core. -/
theorem exists_loop_toCocycle_eq_neg_one {X : Type*} [TopologicalSpace X] {ν : ℝ × ℂ → X}
    (hν : FundamentalGroup.IsTubeMap ν) {S T : Set X} (hS : IsOpen S) (hST : S ⊆ T)
    (hrange : range ν ⊆ T) (hcore : T \ S = range fun s : ℝ => ν (s, 0)) {τ : PathTransport ↥S ℤˣ}
    (hτ : ¬∃ ρ : PathTransport ↥T ℤˣ, ρ.comap ⟨inclusion hST, continuous_inclusion hST⟩ = τ)
    (s₀ : ℝ) {N : Set X} (hN : N ∈ 𝓝 (ν (s₀, 0))) :
    ∃ (a : X) (p : Path a a), (∀ t, p t ∈ N ∩ S) ∧ τ.toCocycle a a p = -1 := by
  have hc : ContinuousAt (fun w : ℂ => ν (s₀, w)) 0 :=
    (hν.continuous.comp (by fun_prop)).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds hN)
  -- a thin tube that begins at the point
  let κ : ℝ × ℂ → X := fun q => ν (q.1 + s₀, ((r / 2 : ℝ) : ℂ) * q.2)
  have hr2 : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  let e : ℝ × ℂ ≃ₜ ℝ × ℂ := (Homeomorph.addRight s₀).prodCongr (Homeomorph.mulLeft₀ _ hr2)
  have hκ : FundamentalGroup.IsTubeMap κ := by
    refine ⟨hν.continuous.comp e.continuous, hν.isOpenMap.comp e.isOpenMap, fun s w => ?_,
      fun s s' w w' h => ?_⟩
    · simp only [κ]
      rw [add_right_comm, hν.periodic]
    · obtain ⟨h1, k, hk⟩ := hν.injective _ _ _ _ h
      exact ⟨mul_left_cancel₀ hr2 h1, k, by rw [← hk]; ring⟩
  have hκr : range κ ⊆ T := fun x ⟨q, hq⟩ => hrange ⟨e q, hq⟩
  have hκc : T \ S = range fun s : ℝ => κ (s, 0) := by
    rw [hcore]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨s - s₀, by simp only [κ, sub_add_cancel, mul_zero]⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨s + s₀, by simp only [κ, mul_zero]⟩
  have hm := (PathTransport.toFun_meridianPath_eq_neg_one_iff hκ hS hST hκr hκc τ).2 hτ
  refine ⟨_, (PathTransport.meridianPath hκ
    (PathTransport.mem_of_diff_eq_core hκ hκr hκc)).map continuous_subtype_val,
    fun t => ⟨?_, ?_⟩, ?_⟩
  · refine (show κ (0, Complex.exp (2 * Real.pi * t * Complex.I)) ∈ N from ?_)
    simp only [κ, zero_add]
    refine hball (mem_ball_zero_iff.2 ?_)
    have ht : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, ht, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  · exact Subtype.coe_prop _
  · rw [PathTransport.toCocycle_map, hm]

/-- The centre lines of a family of bands with a linking transport bound modulo two. -/
theorem boundsModTwo_of_isLinkingTransport (o : Manifold.Orientation (𝓡 3) Y) {n : ℕ}
    {b : Fin n → ℝ × ℝ → Y} (hb : Skein.IsBandFamily (𝓡 3) b)
    {τ : PathTransport ↥(Skein.coreSet b)ᶜ ℤˣ} (hτ : Skein.IsLinkingTransport b τ) :
    BoundsModTwo (Skein.coreSet b) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  let := TopologicalSpace.metrizableSpaceMetric Y
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have hO : IsOpen (Skein.coreSet b)ᶜ := hb.isClosed_coreSet.isOpen_compl
  have hΦ := τ.isCocycleOn_toCocycle
  obtain ⟨ε, hε⟩ := exists_forall_path_eq hΦ fun z hz => by
    obtain ⟨r, hr, htgt, hsub⟩ := Manifold.exists_chartBall_subset (n := 3) (hO.mem_nhds hz)
    exact ⟨_, (Manifold.isOpen_chartBall z r).mem_nhds (Manifold.mem_chartBall_self z hr), hsub,
      fun p hp => hΦ.eq_one_of_mem_chartBall htgt hsub p hp⟩
  refine ⟨ε, fun z hz => ?_, fun z hz N hN ⟨s, hs⟩ => ?_⟩
  · obtain ⟨N, hN, hNc, hNO, h⟩ := hε z hz
    refine ⟨N, hN, fun x hx y hy t ht => ?_⟩
    obtain ⟨p, hp⟩ := hNc.joinedIn x hx y hy
    obtain ⟨q, hq⟩ := hNc.joinedIn y hy t ht
    rw [h p hp, h q hq, h (p.trans q) (Path.trans_mem hp hq),
      hΦ.1 p q (fun t => hNO (hp t)) fun t => hNO (hq t)]
  · obtain ⟨i, u, rfl⟩ := hz
    obtain ⟨ν, hν, hd, -, hνb⟩ := hb.exists_isTubeMap_cores o (by simp) isOpen_univ
      (subset_univ _)
    have hu : b i (u, 0) = ν i (2 * Real.pi * u, 0) := (hνb i u).symm
    rw [hu] at hN
    obtain ⟨a, p, hp, hpa⟩ := exists_loop_toCocycle_eq_neg_one (hν i) hO
      (compl_subset_compl.2 (Skein.coreSetOff_subset_coreSet b i))
      (Skein.IsBandFamily.range_subset_compl_coreSetOff hd hνb i)
      (Skein.IsBandFamily.compl_coreSetOff_diff_eq hd hνb i) (hτ i) _ hN
    choose! U hU hUs using hs
    choose! V hV hVc hVO hVε using hε
    have h0 : VanKampen.IsCocycleOn (N ∩ (Skein.coreSet b)ᶜ) fun x y (_ : Path x y) => s x * s y :=
      ⟨fun {x y z} _ _ _ _ => by
        rw [mul_assoc, ← mul_assoc (s y), Int.units_mul_self, one_mul], fun _ _ _ _ _ => rfl⟩
    have h1 := (hΦ.mono inter_subset_right).eq_of_forall_mem
      (W := fun y : ↥(N ∩ (Skein.coreSet b)ᶜ) => interior (U y ∩ V y)) (fun _ => isOpen_interior) h0
      (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2
        (Filter.inter_mem (hU y hy) (hV y hy.2))⟩) (fun y {c d} q _ hq => by
          have hq' : ∀ t, q t ∈ U y ∩ V y := fun t => interior_subset (hq t)
          rw [← hVε y y.2.2 q fun t => (hq' t).2]
          exact hUs y y.2 c (q.source ▸ (hq' 0).1) d (q.target ▸ (hq' 1).1)) p hp
    rw [hpa, Int.units_mul_self] at h1
    exact absurd h1 (by decide)

/-- A closed curve on which every double cover is trivial bounds modulo two. -/
theorem boundsModTwo_of_forall_hasSign [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    {θ : Y → ℂ} {w : Set Y} (hw : IsTransverseCurve (𝓡 3) θ w) (h : ∀ ρ, HasSign ρ w 1) :
    BoundsModTwo w := by
  obtain ⟨n, c, hc, hdisj, hwc, hv⟩ := hw
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hcore : Skein.Fibred.IsCoreSystem (𝓡 3) fun k s => c k (Circle.exp (2 * Real.pi * s)) := by
    refine ⟨fun k => (c k).contMDiff.comp (contMDiff_circleExp.comp
      (contDiff_const.mul contDiff_id).contMDiff), fun k s => ?_, fun k s => ?_,
      fun k l s t h => ?_, fun _ _ => BoundarylessManifold.isInteriorPoint⟩
    · show c k (Circle.exp (2 * Real.pi * (s + 1))) = c k (Circle.exp (2 * Real.pi * s))
      rw [mul_add, mul_one, Circle.exp_add_two_pi]
    · have hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => c k (Circle.exp t)) (2 * Real.pi * s) :=
        ((c k).contMDiff.comp contMDiff_circleExp).mdifferentiableAt (by simp)
      have hg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * Real.pi * s) s
          ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) :=
        ((hasFDerivAt_id s).const_mul (2 * Real.pi)).hasMFDerivAt
      have hinj : ∀ A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3), A 1 ≠ 0 →
          Injective (A ∘L ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ)) := fun A hA x y hxy => by
        have h1 : (2 * Real.pi * x) • A 1 = (2 * Real.pi * y) • A 1 := by
          rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
          exact hxy
        exact mul_left_cancel₀ hpi (smul_left_injective ℝ hA h1)
      show Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        ((fun t => c k (Circle.exp t)) ∘ fun s => 2 * Real.pi * s) s)
      rw [(hf.hasMFDerivAt.comp s hg).mfderiv]
      exact hinj _ (hv k _).1
    · obtain rfl : k = l := by
        by_contra hkl
        exact disjoint_left.1 (hdisj hkl) (mem_range_self _) ⟨_, h.symm⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hc k).injective h)
      refine ⟨rfl, -m, mul_left_cancel₀ hpi ?_⟩
      push_cast
      linear_combination -hm
  obtain ⟨b, hb, hbc⟩ := hcore.exists_isBandFamily (by simp)
  have hset : Skein.coreSet b = w := by
    rw [hwc]
    ext x
    simp only [Skein.coreSet, mem_ofPred_eq, mem_iUnion, mem_range, hbc]
    refine exists_congr fun k => ⟨fun ⟨s, hs⟩ => ⟨_, hs⟩, fun ⟨z, hz⟩ => ?_⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t / (2 * Real.pi), by rw [mul_div_cancel₀ _ hpi, hz]⟩
  have hnull : hb.IsNull := by
    intro ρ
    refine HasSign.unique (ρ := ρ) (w := w)
      ⟨n, fun k => (c k : C(Circle, Y)), hc, hdisj, hwc, ?_⟩ (h ρ)
    exact Finset.prod_congr rfl fun k _ => ρ.toFun_congr _ _ fun t => (hbc k t).symm
  obtain ⟨τ, hτ⟩ := hb.exists_isLinkingTransport o (by simp) hnull
  exact hset ▸ boundsModTwo_of_isLinkingTransport o hb hτ

end FurtherProofs.InstantonKnot
