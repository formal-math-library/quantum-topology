import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Retraction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Annulus
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.BandField

/-!
# Loops of the exterior

The number of a loop of the exterior is the value of the primitive of `N` on its image less that
of the primitive of `M` on it less that of the cocycle on the band of whole orbits over it.  It is
the same for homotopic loops.  A field along the loop that turns alike against both ends of a lift
of the homotopy of glued data has at `M` this number less its turns against a lift over a disc of
`N` as defect.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.bandNumber`: the number.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.bandNumber_eq_of_homotopic`:
  homotopic loops.
*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.defect_eq_bandNumber_sub_turns`:
  the defect. -/

open Module Set Function Metric AlgebraicTopology FloerAnalysis FloerAnalysis.SpinClass EulerVect
  PoleDegree Bundle SingularSimplex

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC
  _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {g : Metric4 X}
  {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {D : TraceModel X M N}

/-- The image in `N` of a loop of the exterior. -/
def acrossLoop (D : TraceModel X M N) (l : C(Circle, M)) (hl : ∀ z, l z ∉ D.core) :
    C(Circle, N) :=
  ⟨fun z => D.across (l z), D.continuousOn_across.comp_continuous l.continuous hl⟩

/-- The number of a loop of the exterior on the band over it. -/
def bandNumber (D : TraceModel X M N) (ψ : singularCochain X ℚ 2) (ζM : singularCochain M ℚ 1)
    (ξ : singularCochain N ℚ 1) (C : singularChain (unitInterval × Circle) 2) (l : C(Circle, M))
    (hl : ∀ z, l z ∉ D.core) : ℚ :=
  loopValue ξ (D.acrossLoop l hl) - loopValue ζM l -
    Finsupp.linearCombination ℤ ψ (singularChainPush 2 (D.band l hl) C)

/-- The point at no time over a foot is the foot, whole orbits end at the image. -/
theorem point_ends {jM : M → X} {jN : N → X}
    (hfM : ∀ y, jM y ∈ D.lower.domain ∧ D.lower.base (jM y) = y ∧ D.lower.time (jM y) = 0)
    (hfN : ∀ y, jN y ∈ D.upper.domain ∧ D.upper.base (jN y) = y ∧ D.upper.time (jN y) = 0)
    {y : M} (hy : y ∉ D.core) :
    D.lower.point 0 y = jM y ∧ D.lower.point (D.length y) y = jN (D.across y) := by
  constructor
  · have e := D.lower.point_time _ (hfM y).1
    rwa [(hfM y).2.1, (hfM y).2.2] at e
  · obtain ⟨h1, h2, h3⟩ := D.point_length _ hy _ (right_mem_Icc.2 (D.length_pos _ hy).le)
    set x := D.lower.point (D.length y) y
    have hu : x ∈ D.upper.domain := (D.mem_upper_iff _ h1).2 (h2.symm ▸ hy)
    have hb : D.upper.base x = D.across y := by rw [D.base_eq _ ⟨h1, hu⟩, h2]
    have ht : D.upper.time x = 0 := by
      have := D.time_add _ ⟨h1, hu⟩
      rw [h2, h3] at this
      linarith
    have e := D.upper.point_time x hu
    have e' := D.upper.point_time _ (hfN (D.across y)).1
    rw [hb, ht] at e
    rw [(hfN _).2.1, (hfN _).2.2] at e'
    exact e.symm.trans e'

variable {ψ : singularCochain X ℚ 2} {jM : C(M, X)} {jN : C(N, X)}
  {ζM : singularCochain M ℚ 1} {ξ : singularCochain N ℚ 1}
  (hfM : ∀ y, jM y ∈ D.lower.domain ∧ D.lower.base (jM y) = y ∧ D.lower.time (jM y) = 0)
  (hfN : ∀ y, jN y ∈ D.upper.domain ∧ D.upper.base (jN y) = y ∧ D.upper.time (jN y) = 0)
  (hζM : singularCoboundary ℚ M ℚ 1 ζM = singularCochainMap ℚ ℚ 2 jM ψ)
  (hξ : singularCoboundary ℚ N ℚ 1 ξ = singularCochainMap ℚ ℚ 2 jN ψ)
  {C : singularChain (unitInterval × Circle) 2}
  (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
    Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)

include hfM hfN hξ hC

include hζM in
/-- **Homotopic loops of the exterior have one number.** -/
theorem bandNumber_eq_of_homotopic (hψ : singularCoboundary ℚ X ℚ 2 ψ = 0) {S : Type*}
    [TopologicalSpace S] {ι : C(S, M)} (hι : ∀ p, ι p ∉ D.core) {f f' : C(Circle, S)}
    (h : f.Homotopic f') :
    D.bandNumber ψ ζM ξ C (ι.comp f) (fun _ => hι _) =
      D.bandNumber ψ ζM ξ C (ι.comp f') (fun _ => hι _) := by
  obtain ⟨G⟩ := h
  let lM : C(unitInterval × Circle, M) := ι.comp G.toContinuousMap
  let fN : C(unitInterval × Circle, N) :=
    ⟨fun x => D.across (lM x), D.continuousOn_across.comp_continuous lM.continuous fun x => hι _⟩
  let u : C(unitInterval × unitInterval × Circle, M) :=
    lM.comp ⟨fun x => (x.1, x.2.2), by fun_prop⟩
  have hHc : Continuous fun x : unitInterval × unitInterval × Circle =>
      D.lower.point ((x.2.1 : ℝ) * D.length (u x)) (u x) := by
    refine D.lower.continuousOn_point.comp_continuous
      (f := fun x : unitInterval × unitInterval × Circle => ((x.2.1 : ℝ) * D.length (u x), u x))
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
        (D.continuousOn_length.comp_continuous u.continuous fun x => hι _)).prodMk u.continuous)
      fun x => ?_
    have hL := D.length_pos _ (hι (G (x.1, x.2.2)))
    obtain ⟨h1, h2, h3⟩ := D.point_length _ (hι (G (x.1, x.2.2))) _ ⟨hL.le, le_rfl⟩
    exact ⟨_, h1, h2, by rw [h3]; exact ⟨mul_nonneg x.2.1.2.1 hL.le,
      mul_le_of_le_one_left hL.le x.2.1.2.2⟩⟩
  have hv := value_eq_of_homotopy hψ hζM hξ ⟨_, hHc⟩ lM fN
    (fun r z => by
      show D.lower.point (((0 : unitInterval) : ℝ) * _) _ = _
      rw [Icc.coe_zero, zero_mul]
      exact (point_ends hfM hfN (hι (G (r, z)))).1)
    (fun r z => by
      show D.lower.point (((1 : unitInterval) : ℝ) * _) _ = _
      rw [Icc.coe_one, one_mul]
      exact (point_ends hfM hfN (hι (G (r, z)))).2) hC
  have eN : ∀ (r : unitInterval) (f₀ : C(Circle, S)) (_ : ∀ z, G (r, z) = f₀ z),
      fN.comp (annulusRim r) = D.acrossLoop (ι.comp f₀) (fun _ => hι _) ∧
        lM.comp (annulusRim r) = ι.comp f₀ ∧
        (⟨_, hHc⟩ : C(unitInterval × unitInterval × Circle, X)).comp
            ⟨fun q => (r, q), by fun_prop⟩ =
          D.band (ι.comp f₀) (fun _ => hι _) := fun r f₀ hr => by
    refine ⟨ContinuousMap.ext fun z => ?_, ContinuousMap.ext fun z => ?_,
      ContinuousMap.ext fun x => ?_⟩
    · show D.across (ι (G (r, z))) = D.across (ι (f₀ z))
      rw [hr]
    · show ι (G (r, z)) = ι (f₀ z)
      rw [hr]
    · show D.lower.point ((x.1 : ℝ) * D.length (ι (G (r, x.2)))) (ι (G (r, x.2))) =
        D.lower.point ((x.1 : ℝ) * D.length (ι (f₀ x.2))) (ι (f₀ x.2))
      rw [hr]
  obtain ⟨a0, b0, c0⟩ := eN 0 f G.apply_zero
  obtain ⟨a1, b1, c1⟩ := eN 1 f' G.apply_one
  rw [a0, b0, c0, a1, b1, c1] at hv
  exact hv

variable [T1Space M] {P : Finset (ℝ × M)} {F : D.JoinData (P : Set (ℝ × M))}
  {hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}

/-- **The defect of a field at `M`.**  The loop has no singular foot and bounds a disc in `N`. -/
theorem defect_eq_bandNumber_sub_turns
    {η : singularCochain (pairOfFields oX g (gluedFields F hP)).Pairs ℚ 1}
    (h : IsPairPrimitive (pairOfFields oX g (gluedFields F hP)) ψ η)
    (hlow : D.lower.IsPositive oX) (hup : D.upper.IsPositive oX) {l : C(Circle, M)}
    (hl : ∀ z, l z ∉ D.core) (hlP : ∀ z σ, (σ, l z) ∉ P)
    {Sb : C(unitInterval × Circle, ℂ × ℂ)}
    (hSb : ∀ q, IsSpinor (F.joining (D.phase (D.band l hl q)) (l q.2)) (Sb q) ∧ Sb q ≠ 0)
    {v : C(Circle, ℝ × ℂ)} {k : ℤ}
    (hk₀ : Winds (fun θ => normal (Sb (0, Circle.exp θ)) (v (Circle.exp θ))) k)
    (hk₁ : Winds (fun θ => normal (Sb (1, Circle.exp θ)) (v (Circle.exp θ))) k)
    (hout : ∀ y, jN y ∉ (gluedFields F hP).points) {d : C(closedBall (0 : ℂ) 1, N)}
    (hd : ∀ z, d (discRim z) = D.across (l z)) {s : closedBall (0 : ℂ) 1 → ℂ × ℂ}
    (hs : Continuous s) (hsn : ∀ a, IsSpinor (F.upperMap (d a)) (s a) ∧ s a ≠ 0) {m : ℤ}
    (hm : Winds (fun θ => normal (s (discRim (Circle.exp θ)))
      (D.transfer (l (Circle.exp θ)) (v (Circle.exp θ)))) m)
    (hT : Continuous fun z => (⟨jM (l z), D.T (jM (l z))⟩ : TangentBundle (𝓡∂ 4) X))
    (hw : Continuous fun z =>
      (⟨jM (l z), D.lower.push (jM (l z)) (v z)⟩ : TangentBundle (𝓡∂ 4) X))
    (hp : ∀ z, jM (l z) ∉ (pairOfFields oX g (gluedFields F hP)).punctures) :
    loopValue η (pairSection (pairOfFields oX g (gluedFields F hP)) (p := fun z => jM (l z))
        (u := fun z => D.T (jM (l z))) (w := fun z => D.lower.push (jM (l z)) (v z)) hT hw hp) -
      loopValue ζM l = D.bandNumber ψ ζM ξ C l hl - (m : ℚ) := by
  have htop : ∀ z, jN (d (discRim z)) = D.band l hl (1, z) := fun z => by
    show _ = D.lower.point (((1 : unitInterval) : ℝ) * _) _
    rw [Icc.coe_one, one_mul, hd]
    exact (point_ends hfM hfN (hl z)).2.symm
  have e := loopValue_band_field_eq h hlow hup hlP hSb hk₀ hk₁ hξ
    (fun a => ⟨(hfN _).1, (hfN _).2.2, (hfN _).2.1⟩) htop (fun a => hout _) hs hsn hm hC
    (loopValue ζM l)
  have e₁ : d.comp discRim = D.acrossLoop l hl := ContinuousMap.ext hd
  rw [e₁] at e
  refine Eq.trans ?_ (e.trans (by unfold bandNumber; ring))
  congr 2
  refine ContinuousMap.ext fun z => Subtype.ext ?_
  have hz : D.band l hl ((0 : unitInterval), z) = jM (l z) := by
    show D.lower.point (((0 : unitInterval) : ℝ) * _) _ = _
    rw [Icc.coe_zero, zero_mul]
    exact (point_ends hfM hfN (hl z)).1
  exact congrArg (fun x : X => (⟨x, (D.T x, D.lower.push x (v z))⟩ :
    Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
      ((TangentSpace (𝓡∂ 4) : X → Type) ×ᵇ (TangentSpace (𝓡∂ 4) : X → Type))))
    hz.symm

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

end
