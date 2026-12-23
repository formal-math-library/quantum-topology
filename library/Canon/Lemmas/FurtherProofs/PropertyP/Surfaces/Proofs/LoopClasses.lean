/-
Closed curves as classes of loops, and what their degrees say about a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Levels

/-!
# Degrees on classes of loops

A closed curve gives a class in the fundamental group on which every map to the circle takes its
degree along the curve.  So a closed surface with three dual pairs of curves and maps to the circle
has genus at least two, and a map with pairing one with another map is onto on the fundamental
group.

## Main results

* `FurtherProofs.PropertyP.two_le_genus`
* `FurtherProofs.PropertyP.surjective_loopDegree_of_circlePairing`
-/

noncomputable section

open Set Function Topology Bruschlinsky
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.PropertyP

open Canon.IsAnnularBand (dualMap)

/-- A closed curve gives a class of loops on which every map to the circle takes its degree along
the curve. -/
theorem exists_loopDegree_eq {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    {c : ℝ → X} (hc : Continuous c) (hp : Periodic c 1) :
    ∃ a : FundamentalGroup X x, ∀ (u : C(X, Circle)) (k : ℤ),
      HasDegree (fun y => (u y : ℂ)) c k → loopDegree x u a = Multiplicative.ofAdd k := by
  let l : Path (c 0) (c 0) := ⟨⟨fun t => c t, by fun_prop⟩, by simp, by simpa using hp 0⟩
  let q := PathConnectedSpace.somePath x (c 0)
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.trans (l.trans q.symm))),
    fun u k ⟨θ, hθ, hθ1, hu⟩ => ?_⟩
  have he : ∀ t, Circle.exp (2 * Real.pi * θ t) = u (c t) := fun t =>
    Circle.ext ((Circle.coe_exp _).trans (by simp [← hu]))
  have hq1 : q (projIcc (0 : ℝ) 1 zero_le_one 1) = c 0 := by
    rw [projIcc_right]
    exact q.target
  obtain ⟨F, ⟨hF1, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun t : ℝ => u (q (projIcc (0 : ℝ) 1 zero_le_one t)),
      u.continuous.comp (q.continuous.comp continuous_projIcc)⟩ : C(ℝ, Circle))
    1 (2 * Real.pi * θ 0) ((he 0).trans (congrArg u hq1.symm))
  have hF' : ∀ t : unitInterval, Circle.exp (F t) = u (q t) := fun t =>
    (congrFun hF (t : ℝ)).trans (by simp)
  have h1 : F 1 + k * (2 * Real.pi) = 2 * Real.pi * θ 1 := by
    have h := hθ1 0
    rw [zero_add] at h
    rw [hF1, h]
    ring
  -- an angle along the whole loop, put together from angles along its three parts
  let r : Path (F 0) (2 * Real.pi * θ 0) :=
    ⟨⟨fun t => F t, by fun_prop⟩, by simp, by simpa using hF1⟩
  let m : Path (2 * Real.pi * θ 0) (2 * Real.pi * θ 1) :=
    ⟨⟨fun t => 2 * Real.pi * θ t, by fun_prop⟩, by simp, by simp⟩
  let r' : Path (2 * Real.pi * θ 1) (F 0 + k * (2 * Real.pi)) :=
    ⟨⟨fun t => F (unitInterval.symm t) + k * (2 * Real.pi),
      (F.continuous.comp (continuous_subtype_val.comp unitInterval.continuous_symm)).add
        continuous_const⟩, by simpa using h1, by simp⟩
  have hr : ∀ t, Circle.exp (r t) = u (q t) := fun t => hF' t
  have hm : ∀ t, Circle.exp (m t) = u (l t) := fun t => he t
  have hr' : ∀ t, Circle.exp (r' t) = u (q.symm t) := fun t =>
    (Circle.periodic_exp.int_mul k (F (unitInterval.symm t))).trans (hF' (unitInterval.symm t))
  obtain ⟨L, hL, hq⟩ : ∃ L : C(unitInterval, ℝ),
      (∀ t, Circle.exp (L t) = u ((q.trans (l.trans q.symm)) t)) ∧
        L 1 - L 0 = k * (2 * Real.pi) := by
    refine ⟨(r.trans (m.trans r')).toContinuousMap, fun t => ?_, ?_⟩
    · change Circle.exp ((r.trans (m.trans r')) t) = _
      simp only [Path.trans_apply]
      split_ifs
      exacts [hr _, hm _, hr' _]
    · change (r.trans (m.trans r')) 1 - (r.trans (m.trans r')) 0 = _
      rw [Path.target, Path.source]
      ring
  exact (Circle.fundamentalGroupEquiv_apply_eq_iff ((q.trans (l.trans q.symm)).map u.continuous) L
    hL k).2 (by linarith)

variable {S : Type} [TopologicalSpace S]

/-- **A closed surface with three closed curves and three maps to the circle dual to them has genus
at least two**, since its fundamental group has two generators for each handle. -/
theorem two_le_genus {n : ℕ} (hS : Surface.IsOfType S n 0 0)
    (h3 : HasDualCurves (univ : Set S) 3) : 2 ≤ n := by
  have := hS.pathConnectedSpace
  obtain ⟨u, c, hu, hd⟩ := h3
  let x := c 0 0
  let v : Fin 3 → C(S, Circle) := fun i => ⟨fun y => ⟨u i y, mem_sphere_zero_iff_norm.2
    ((hu i).2.1 y (mem_univ y))⟩, (continuousOn_univ.1 (hu i).1).subtype_mk _⟩
  obtain ⟨E⟩ := nonempty_fundamentalGroup_mulEquiv hS x
  choose a ha using fun j => exists_loopDegree_eq x (hu j).2.2.continuous (hu j).2.2.periodic
  let ψ : Fin 3 → PresentedGroup {Surface.surfaceRelator n} →* Multiplicative ℤ :=
    fun i => (loopDegree x (v i)).comp E.symm.toMonoidHom
  let φ : PresentedGroup {Surface.surfaceRelator n} →* Multiplicative (Fin 3 → ℤ) :=
    { toFun := fun g => Multiplicative.ofAdd fun i => (ψ i g).toAdd
      map_one' := funext fun i => map_one (ψ i)
      map_mul' := fun g h => funext fun i => map_mul (ψ i) g h }
  let V : Submodule ℤ (Fin 3 → ℤ) :=
    Submodule.span ℤ (range fun s => (φ (PresentedGroup.of s)).toAdd)
  have hV : ∀ g, (φ g).toAdd ∈ V := PresentedGroup.generated_by _
    (V.toAddSubgroup.toSubgroup.comap φ) fun s => Submodule.subset_span ⟨s, rfl⟩
  have htop : V = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℤ (Fin 3)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h1 : (φ (E (a j))).toAdd = Pi.basisFun ℤ (Fin 3) j := funext fun i => by
      refine (congrArg (fun b => (loopDegree x (v i) b).toAdd) (E.symm_apply_apply (a j))).trans ?_
      rw [ha j (v i) _ (hd i j), Pi.basisFun_apply, Pi.single_apply]
      rfl
    exact h1 ▸ hV (E (a j))
  have := finrank_le_of_span_eq_top htop
  simp at this
  omega

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  [CompactSpace S]

/-- **A map to the circle that pairs to one with another map is onto on the fundamental group.** -/
theorem surjective_loopDegree_of_circlePairing [PathConnectedSpace S]
    (o : Manifold.Orientation (𝓡 2) S) {γ : C(S, Circle)} {b : S → ℂ}
    (hγ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (γ x : ℂ)) (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b)
    (hb1 : ∀ s, ‖b s‖ = 1) (h : |circlePairing o (fun x => (γ x : ℂ)) b| = 1) (x : S) :
    Surjective (loopDegree x γ) := by
  let θ : C(S, Circle) := ⟨fun x => ⟨b x, mem_sphere_zero_iff_norm.2 (hb1 x)⟩,
    hb.continuous.subtype_mk _⟩
  obtain ⟨β, -, hr⟩ := Canon.exists_regularValue_offValue
    { carrier := S, orientation := o.toOther } (θ := θ) hb
  obtain ⟨m, e, he, -, -, hsum⟩ := exists_circlePairing_eq_sum o (θ := θ) hb hr hγ
    fun s => Circle.norm_coe _
  have hband : ∀ c, ∃ k : ℤ, circlePairing o (fun x => (dualMap (e c) x : ℂ))
      (fun x => (γ x : ℂ)) = k ∧ Multiplicative.ofAdd k ∈ (loopDegree x γ).range := fun c => by
    have hc : Continuous fun t : ℝ => e c (t, 0) := (he c).contMDiff.continuous.comp (by fun_prop)
    have hp : Periodic (fun t : ℝ => e c (t, 0)) 1 := fun t => (he c).periodic t 0
    obtain ⟨k, hk⟩ := exists_hasDegree (f := fun x => (γ x : ℂ)) (hγ.continuous.comp hc)
      (fun t => Circle.norm_coe _) hp
    obtain ⟨a, ha⟩ := exists_loopDegree_eq x hc hp
    have hka : Multiplicative.ofAdd k ∈ (loopDegree x γ).range := ⟨a, ha γ k hk⟩
    rcases abs_eq_abs.1 (abs_circlePairing_dualMap o (he c) hγ (fun _ => Circle.norm_coe _) hk)
      with h | h
    · exact ⟨k, h, hka⟩
    · exact ⟨-k, by rw [h, Int.cast_neg], inv_mem hka⟩
  choose k hk hkr using hband
  have h1 : Multiplicative.ofAdd (∑ c, k c) ∈ (loopDegree x γ).range := by
    rw [ofAdd_sum]
    exact prod_mem fun c _ => hkr c
  have h2 : |∑ c, k c| = 1 := by
    have h3 : circlePairing o b (fun x => (γ x : ℂ)) = (∑ c, k c : ℤ) := by
      rw [Int.cast_sum]
      exact hsum.trans (Finset.sum_congr rfl fun c _ => hk c)
    rw [circlePairing_swap o hγ (fun s => Circle.norm_coe _) hb hb1] at h3
    rw [← abs_neg, h3] at h
    exact_mod_cast h
  intro y
  have h3 := zpow_mem h1 ((∑ c, k c) * y.toAdd)
  rwa [← ofAdd_zsmul, smul_eq_mul, mul_right_comm, ← abs_mul_abs_self, h2, one_mul, one_mul,
    ofAdd_toAdd] at h3

end FurtherProofs.PropertyP
