/-
Maps to the circle and the labels of the generators on the zero surgery of a knot.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.WindingBound
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.HeegaardFloer.EulerCharacteristic.ArcTurns
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelLeadGeometry
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.SweepPurity
import Canon.Lemmas.Surface.InteriorNull

/-!
# The labels of the generators of the zero surgery

On the surface of a surgery on a knot every loop is, for the maps to the circle, a combination of
the attaching circles and of the meridian, and the map `f` of the frame counts the meridian.  So
the restriction to the surface of a map of the surgered manifold to the circle is a power of `f` up
to a real exponential.  On the zero surgery the turns of `f` along the arcs between two generators
are the difference of their labels.  So generators with one label are joined by a class of Whitney
disks and have the same `Spin^c` structure.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Lemma 2.19.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_zpow_mul_exp`: maps to the circle.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.spinClass_eq_of_surgeryLabel_eq`: equal labels.
-/

open scoped Manifold ContDiff Real
open Set Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Diag FloerAnalysis.CrossingRing HeegaardFloer HeegaardFloer.CurveFamily Bruschlinsky

noncomputable section

/-- A map to the circle has degree zero along the boundary of a disc. -/
theorem Circle.degree_comp_eq_zero_of_disc {X : Type*} [TopologicalSpace X] (u : C(X, Circle))
    {F : closedBall (0 : ℂ) 1 → X} (hF : Continuous F) {c : C(Circle, X)}
    (hc : ∀ (z : closedBall (0 : ℂ) 1) (v : Circle), (z : ℂ) = v → F z = c v) :
    Circle.degree (u.comp c) = 0 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  let bd : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun v => ⟨v, mem_closedBall_zero_iff.2 (Circle.norm_coe v).le⟩,
      continuous_subtype_val.subtype_mk _⟩
  have h : u.comp c = (u.comp ⟨F, hF⟩).comp bd :=
    ContinuousMap.ext fun v => congrArg u (hc (bd v) v rfl).symm
  rw [h, ← degree_cls, eq_zero_of_contractibleSpace (cls _), map_zero]

namespace FloerAnalysis

/-- Every class of the abelianised fundamental group is that of a closed curve. -/
theorem BDC.exists_loopCls_eq {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X}
    (z : Additive (Abelianization (FundamentalGroup X x₀))) :
    ∃ c : C(Circle, X), BDC.loopCls x₀ c = z := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨c, hc⟩ := FundamentalGroup.exists_circleMap p
  exact ⟨c, BDC.loopCls_eq (FundamentalGroup.representsLoop_fromPath p c hc)⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g d : ℕ} {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}

/-- **A class from arcs that turn as a combination of the curves.**  Arcs in the two tori from `x`
to `y` and back give a class when along them every map to the circle turns as along one integral
combination of the curves. -/
theorem exists_whitneyClass_of_combination (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {s t s' t' : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y)
    (hs' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y)
    (ht' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x) (n m : Fin d → ℤ)
    (hsum : ∀ u : C(S, Circle),
      ∑ k, Circle.displacement u (curvePath (a k) (ha.continuous k) (s k) (t k)) +
          ∑ k, Circle.displacement u (curvePath (b k) (hb.continuous k) (s' k) (t' k)) =
        ((∑ k, n k * Circle.degree (u.comp ⟨a k, ha.continuous k⟩) +
          ∑ k, m k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩) : ℤ) : ℝ)) :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) := by
  have hshift : ∀ {c : Fin d → Circle → S} {ϑ : Fin d → ℝ} (K : Fin d → ℤ),
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (ϑ k + K k * (2 * π)))) =
        SymmetricProductSpace.mk (fun k => c k (Circle.exp (ϑ k))) := fun K =>
    congrArg _ (funext fun k => congrArg _ (Circle.exp_eq_exp.2 ⟨K k, rfl⟩))
  refine exists_whitneyClass_of_angles hS hd ha hb (s := s)
    (t := fun k => t k + (-n k : ℤ) * (2 * π)) (s' := s')
    (t' := fun k => t' k + (-m k : ℤ) * (2 * π)) hs ((hshift _).trans ht) hs'
    ((hshift _).trans ht') fun u => ?_
  have eA : ∀ k, Circle.displacement u
      (curvePath (a k) (ha.continuous k) (s k) (t k + (-n k : ℤ) * (2 * π))) =
      Circle.displacement u (curvePath (a k) (ha.continuous k) (s k) (t k)) +
        (-n k : ℤ) * Circle.degree (u.comp ⟨a k, ha.continuous k⟩) := fun k =>
    Joined.displacement_curvePath_add u ⟨a k, ha.continuous k⟩ (s k) (t k) (-n k)
  have eB : ∀ k, Circle.displacement u
      (curvePath (b k) (hb.continuous k) (s' k) (t' k + (-m k : ℤ) * (2 * π))) =
      Circle.displacement u (curvePath (b k) (hb.continuous k) (s' k) (t' k)) +
        (-m k : ℤ) * Circle.degree (u.comp ⟨b k, hb.continuous k⟩) := fun k =>
    Joined.displacement_curvePath_add u ⟨b k, hb.continuous k⟩ (s' k) (t' k) (-m k)
  have h := hsum u
  push_cast at h
  simp only [eA, eB, Finset.sum_add_distrib, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  linarith

end FloerAnalysis

namespace KnotFloer.SurgeryFormula.SurgeryGeometry

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ}

section AnySlope

variable {n : ℤ} (G : SurgeryGeometry T q n)

/-- The map of the frame counts the meridian among the cores. -/
theorem degree_map_core (k : Fin (G.t + 1)) :
    Circle.degree (G.F.map.comp ⟨G.F.core k, G.F.isCurveFamily_core.continuous k⟩) =
      if k = G.F.μ then 1 else 0 := by
  obtain ⟨H, hH⟩ := exists_isCircleLift G.F.map (G.F.isCurveFamily_core.continuous k)
  have h1 := G.F.degree_core k H hH 0
  have h2 := Circle.lift_add_two_pi
    (f := G.F.map.comp ⟨G.F.core k, G.F.isCurveFamily_core.continuous k⟩) hH.1 hH.2 0
  have h3 := add_left_cancel (h2.symm.trans h1)
  have hπ := Real.two_pi_pos.ne'
  split_ifs at h3 ⊢
  · exact_mod_cast mul_right_cancel₀ hπ (h3.trans (one_mul _).symm)
  · exact_mod_cast (mul_eq_zero.1 h3).resolve_right hπ

/-- **Loops of the surface of a surgery.**  For the maps to the circle a loop is a combination of
the lower circles, of the upper circles of the surgery off the meridian, and of the meridian, which
the map of the frame counts. -/
theorem exists_degree_eq_sum_shifted
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (ℓ : C(Circle, G.S)) :
    ∃ i j : Fin (G.t + 1) → ℤ, j G.F.μ = 0 ∧ ∀ u : C(G.S, Circle),
      Circle.degree (u.comp ℓ) =
        ∑ k, i k * Circle.degree (u.comp ⟨G.F.lower k, G.F.isCurveFamily_lower.continuous k⟩) +
          ∑ k, j k * Circle.degree (u.comp ⟨shiftedFamily G.F G.φ G.γ k,
            G.first.isCurveFamily_first.continuous k⟩) +
          Circle.degree (G.F.map.comp ℓ) * Circle.degree
            (u.comp ⟨G.F.core G.F.μ, G.F.isCurveFamily_core.continuous G.F.μ⟩) := by
  obtain ⟨i, j, hij⟩ := G.exists_degree_eq_sum_cores G.first ho ℓ
  have hlow : ∀ k, Circle.degree
      (G.F.map.comp ⟨G.F.lower k, G.F.isCurveFamily_lower.continuous k⟩) = 0 := fun k => by
    rw [show G.F.map.comp ⟨G.F.lower k, G.F.isCurveFamily_lower.continuous k⟩ =
      ContinuousMap.const Circle 1 from ContinuousMap.ext (G.F.map_lower k), Circle.degree_const]
  have hμ : Circle.degree (G.F.map.comp ℓ) = j G.F.μ := by
    rw [hij]
    simp [hlow, degree_map_core]
  refine ⟨i, update j G.F.μ 0, update_self .., fun u => ?_⟩
  obtain ⟨hh, hhp, -⟩ := shiftHeight_spec G.φ
  rw [hij, hμ, add_assoc, ← Finset.sum_erase_add Finset.univ (fun k => j k * _)
      (Finset.mem_univ G.F.μ), ← Finset.sum_erase_add Finset.univ
      (fun k => update j G.F.μ 0 k * _) (Finset.mem_univ G.F.μ), update_self, zero_mul, add_zero]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.ne_of_mem_erase hk
  rw [update_of_ne hk]
  exact congrArg (j k * ·) (degree_comp_graphCircle (G.F.isBand k) hh.continuous hhp rfl
    (update_of_ne hk G.γ fun j => graphCircle (G.F.band j) (shiftHeight G.φ)) u).symm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {U₁ U₂ : Set Y} {j : G.S → Y}

/-- **Maps of the surgered manifold to the circle.**  On the surface such a map is, up to a real
exponential, a power of the map of the frame.  If the exponent is zero, it has a real logarithm on
the whole manifold. -/
theorem exists_zpow_mul_exp (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 U₁ U₂
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j)
    (θ : C(Y, Circle)) :
    ∃ (e : ℤ) (h : C(G.S, ℝ)), (∀ p, θ (j p) = G.F.map p ^ e * Circle.exp (h p)) ∧
      (e = 0 → ∃ h' : C(Y, ℝ), ∀ x, θ x = Circle.exp (h' x)) := by
  have hj := hc.complexStructure.isEmbedding
  set u : C(G.S, Circle) := θ.comp ⟨j, hj.continuous⟩
  set e := Circle.degree (u.comp ⟨G.F.core G.F.μ, G.F.isCurveFamily_core.continuous G.F.μ⟩)
  have hlow : ∀ k, Circle.degree
      (u.comp ⟨G.F.lower k, G.F.isCurveFamily_lower.continuous k⟩) = 0 := fun k => by
    obtain ⟨F, hF, -, -, hFb⟩ := hc.isPointed.lower_bounds k
    exact Circle.degree_comp_eq_zero_of_disc θ hF.continuous
      (c := ⟨j ∘ G.F.lower k, hj.continuous.comp (G.F.isCurveFamily_lower.continuous k)⟩) hFb
  have hup : ∀ k, Circle.degree (u.comp ⟨shiftedFamily G.F G.φ G.γ k,
      G.first.isCurveFamily_first.continuous k⟩) = 0 := fun k => by
    obtain ⟨F, hF, -, -, hFb⟩ := hc.isPointed.upper_bounds k
    exact Circle.degree_comp_eq_zero_of_disc θ hF.continuous
      (c := ⟨j ∘ shiftedFamily G.F G.φ G.γ k,
        hj.continuous.comp (G.first.isCurveFamily_first.continuous k)⟩) hFb
  have : LocallyPathConnectedSpace G.S := G.F.isOfType.locallyPathConnectedSpace
  obtain ⟨L, hL⟩ := Circle.exists_log_of_forall_degree (u / G.F.map ^ e) fun ℓ => by
    obtain ⟨i, k, -, hik⟩ := G.exists_degree_eq_sum_shifted ho ℓ
    rw [← degree_cls, cls_div, cls_zsmul, map_sub, map_zsmul, degree_cls, degree_cls, hik]
    simp [hlow, hup, e, mul_comm]
  refine ⟨e, L, fun p => ?_, fun he => ?_⟩
  · rw [hL]
    exact (mul_div_cancel _ _).symm
  · have h : ∀ p, θ (j p) = Circle.exp (2 * π * (L p / (2 * π))) := fun p => by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hL, he, zpow_zero, div_one]
      rfl
    obtain ⟨f, hf, hfθ⟩ := SpinAdmissible.liftsFromSurface_of_isHeegaardSplitting
      hc.isPointed.isHeegaardSplitting hj hc.complexStructure.range_eq (fun x => (θ x : ℂ))
      (by fun_prop) (fun x => Circle.norm_coe _)
      ⟨⟨fun p => L p / (2 * π), by fun_prop⟩, fun p => congrArg Subtype.val (h p)⟩
    refine ⟨⟨fun x => 2 * π * f x, by fun_prop⟩, fun x => Circle.ext ((hfθ x).trans ?_)⟩
    change _ = ((Circle.exp (2 * π * f x) : Circle) : ℂ)
    rw [Circle.coe_exp]
    push_cast
    rfl

end AnySlope

variable (G : SurgeryGeometry T q 0) {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {U₁ U₂ : Set Y} {j : G.S → Y}
  {Hb : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}

/-- **Generators with one label are joined** by a class of Whitney disks. -/
theorem nonempty_whitneyClass_of_surgeryLabel_eq
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hM : G.F.IsBandLifts Hb M)
    (hHw : IsFractionalLift G.F G.a₀ G.δ₀ q 0 G.ε G.b
      (fun j θ => G.b + turnLevel q 0 G.ε j θ) G.γ (M G.F.μ) R Hw)
    {x y : SymmetricProductSpace G.S (G.t + 1)}
    (hx : x ∈ torus (range ∘ G.F.lower) ∩ torus (range ∘ shiftedFamily G.F G.φ G.γ))
    (hy : y ∈ torus (range ∘ G.F.lower) ∩ torus (range ∘ shiftedFamily G.F G.φ G.γ))
    (hlab : surgeryLabel 0 (shiftedFamily G.F G.φ G.γ)
        (update (fun k s => M k (s, shiftHeight G.φ s)) G.F.μ Hw) x =
      surgeryLabel 0 (shiftedFamily G.F G.φ G.γ)
        (update (fun k s => M k (s, shiftHeight G.φ s)) G.F.μ Hw) y) :
    Nonempty (WhitneyClass (torus (range ∘ G.F.lower))
      (torus (range ∘ shiftedFamily G.F G.φ G.γ)) x y) := by
  have := G.F.isOfType.pathConnectedSpace
  have ha := G.F.isCurveFamily_lower
  have hb := G.first.isCurveFamily_first
  set b := shiftedFamily G.F G.φ G.γ
  set H := update (fun k s => M k (s, shiftHeight G.φ s)) G.F.μ Hw
  obtain ⟨hh, hhp, -⟩ := shiftHeight_spec G.φ
  have hH : ∀ k, IsCircleLift G.F.map (b k) (H k) := fun k =>
    (IsFractionalLift.family_lifts hhp hh.continuous hM hHw k).1
  have hper : ∀ k θ, H k (θ + 2 * π) = H k θ + (0 : ℤ) * (2 * π) := fun k θ => by
    have h := (IsFractionalLift.family_lifts hhp hh.continuous hM hHw k).2 θ
    rwa [show update (fun _ => (0 : ℤ)) G.F.μ 0 k = 0 by simp] at h
  have hlift : ∀ {c : Fin (G.t + 1) → Circle → G.S}, ∀ z ∈ torus (range ∘ c),
      ∃ ϑ : Fin (G.t + 1) → ℝ,
        SymmetricProductSpace.mk (fun k => c k (Circle.exp (ϑ k))) = z := by
    rintro c z ⟨p, hp, rfl⟩
    choose w hw using hp
    choose ϑ hϑ using fun k => Circle.exp_surjective (w k)
    exact ⟨ϑ, congrArg _ (funext fun k => by rw [hϑ, hw])⟩
  obtain ⟨s, hs⟩ := hlift x hx.1
  obtain ⟨t, ht⟩ := hlift y hy.1
  obtain ⟨s', hs'⟩ := hlift y hy.2
  obtain ⟨t', ht'⟩ := hlift x hx.2
  -- at the generators the lifts are whole turns
  have hone : ∀ z ∈ torus (range ∘ G.F.lower), ∀ θ : Fin (G.t + 1) → ℝ,
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (θ k))) = z →
      ∀ k, ∃ m : ℤ, H k (θ k) = m * (2 * π) := by
    rintro z hz θ rfl k
    obtain ⟨σ, hσ⟩ := mk_mem_torus_iff.1 hz
    obtain ⟨r, hr⟩ := hσ k
    exact (hH k).exists_eq_int_mul (hr ▸ G.F.map_lower (σ k) r)
  choose mx hmx using hone x hx.1 t' ht'
  choose my hmy using hone y hy.1 s' hs'
  have hsum : ∑ k, mx k = ∑ k, my k := by
    rw [← ht', ← hs', surgeryLabel_eq_sum hb hper (fun _ => rfl) hmx,
      surgeryLabel_eq_sum hb hper (fun _ => rfl) hmy] at hlab
    exact_mod_cast hlab
  -- the arcs as a loop, which the map of the frame does not see
  obtain ⟨x₀⟩ : Nonempty G.S := inferInstance
  obtain ⟨z, hz⟩ := exists_loop_sum x₀ ha.continuous hb.continuous hs ht hs' ht'
  obtain ⟨c, rfl⟩ := BDC.exists_loopCls_eq z
  have hc : ∀ u : C(G.S, Circle), loopPairing x₀ (cls u) (BDC.loopCls x₀ c) =
      Circle.degree (u.comp c) := fun u =>
    congrFun (BDC.degreeHom_loopCls x₀ (fun _ : Unit => u) c) ()
  have h0 : Circle.degree (G.F.map.comp c) = 0 := by
    have h := hz G.F.map
    rw [hc, Finset.sum_eq_zero fun k _ => by
        rw [displacement_curvePath_eq G.F.map _ (H := fun _ => 0) continuous_const
          fun θ => by rw [Circle.exp_zero, G.F.map_lower]]
        simp, zero_add, Finset.sum_congr rfl fun k _ => by
        rw [displacement_curvePath_eq G.F.map _ (hH k).1 (hH k).2, hmx, hmy, ← sub_mul,
          mul_div_cancel_right₀ _ Real.two_pi_pos.ne'], Finset.sum_sub_distrib] at h
    have h' := congrArg (Int.cast (R := ℝ)) hsum
    push_cast at h'
    rw [h', sub_self] at h
    exact_mod_cast h
  obtain ⟨i, k, -, hik⟩ := G.exists_degree_eq_sum_shifted ho c
  refine exists_whitneyClass_of_combination G.F.isOfType (by omega) ha hb hs ht hs' ht' i k
    fun u => ?_
  rw [← hz, hc, hik, h0, zero_mul, add_zero]

/-- **Generators with one label are in one `Spin^c` structure.** -/
theorem spinClass_eq_of_surgeryLabel_eq [CompactSpace Y]
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (A : AnalyticData G.surgeryPair)
    (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 U₁ U₂
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j)
    (hM : G.F.IsBandLifts Hb M)
    (hHw : IsFractionalLift G.F G.a₀ G.δ₀ q 0 G.ε G.b
      (fun j θ => G.b + turnLevel q 0 G.ε j θ) G.γ (M G.F.μ) R Hw)
    {s t : SmoothEulerStructure (𝓡 3) Y} {x y : (G.surgeryDiagram A hc).Generator}
    (hx : x ∈ (G.surgeryDiagram A hc).spinGenerators s)
    (hy : y ∈ (G.surgeryDiagram A hc).spinGenerators t)
    (hlab : surgeryLabel 0 (shiftedFamily G.F G.φ G.γ)
        (update (fun k s => M k (s, shiftHeight G.φ s)) G.F.μ Hw) x.1 =
      surgeryLabel 0 (shiftedFamily G.F G.φ G.γ)
        (update (fun k s => M k (s, shiftHeight G.φ s)) G.F.μ Hw) y.1) : s = t := by
  obtain ⟨ψ⟩ := G.nonempty_whitneyClass_of_surgeryLabel_eq ho hM hHw x.2 y.2 hlab
  exact SpinClass.eq_of_mem_spinGenerators_of_whitneyClass (G.surgeryDiagram A hc) hx hy ψ

end KnotFloer.SurgeryFormula.SurgeryGeometry
