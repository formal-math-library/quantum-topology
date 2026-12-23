import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.BandLoop
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.DefectCochain

/-!
# The cocycle of a surface of the exterior

Let a surface lie in the exterior of a glued structure with a field read from `M` nowhere parallel
there to the map of `M` off a set `B`.  The difference of the primitive by pairs and that of `M` is
a closed cochain off `B`.  Its value on a loop that bounds in `M` is minus the turns of the field,
and on a loop along which the field turns alike against both ends of the homotopy and whose image
bounds in `N` it is the number on the band less the turns there.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.exists_surfaceCochain`:
  the cocycle. -/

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
  {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T1Space M] {D : TraceModel X M N}
  {P : Finset (ℝ × M)} {F : D.JoinData (P : Set (ℝ × M))}
  {hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}

/-- **The image of `T` at a foot** is the map on `M`. -/
theorem read_J_foot {x : X} {y : M}
    (hx : x ∈ D.lower.domain ∧ D.lower.base x = y ∧ D.lower.time x = 0)
    (hp : x ∉ (gluedFields F hP).points) :
    D.lower.read x ((pairOfFields oX g (gluedFields F hP)).J x (D.T x)) = F.lowerMap y := by
  obtain ⟨hl, hb, ht⟩ := hx
  rw [read_J_gluedFields_lower F hP hl hp, hb]
  split_ifs with hu
  · rw [show D.phase x = 0 by simp [phase, ht],
      F.joining_zero _ (hb ▸ (D.mem_upper_iff _ hl).1 hu)]
  · rfl

/-- **The cocycle off the bad points.** -/
theorem exists_surfaceCochain {ψ : singularCochain X ℚ 2} {jM : C(M, X)} {jN : C(N, X)}
    {η : singularCochain (pairOfFields oX g (gluedFields F hP)).Pairs ℚ 1}
    (h : IsPairPrimitive (pairOfFields oX g (gluedFields F hP)) ψ η)
    (hlow : D.lower.IsPositive oX) (hup : D.upper.IsPositive oX)
    (hfM : ∀ y, jM y ∈ D.lower.domain ∧ D.lower.base (jM y) = y ∧ D.lower.time (jM y) = 0)
    (hfN : ∀ y, jN y ∈ D.upper.domain ∧ D.upper.base (jN y) = y ∧ D.upper.time (jN y) = 0)
    (hin : ∀ y, jM y ∉ (gluedFields F hP).points) (hout : ∀ y, jN y ∉ (gluedFields F hP).points)
    {ζM : singularCochain M ℚ 1} {ξ : singularCochain N ℚ 1}
    (hζM : singularCoboundary ℚ M ℚ 1 ζM = singularCochainMap ℚ ℚ 2 jM ψ)
    (hξ : singularCoboundary ℚ N ℚ 1 ξ = singularCochainMap ℚ ℚ 2 jN ψ)
    {C : singularChain (unitInterval × Circle) 2}
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)
    {S : Type} [TopologicalSpace S] [T2Space S] (ι : C(S, M))
    (hιP : ∀ p σ, (σ, ι p) ∉ P) {B : Set S} {y : S → ℝ × ℂ} (hy : ContinuousOn y Bᶜ)
    (hny : ∀ p ∉ B, ∀ r : ℝ, y p ≠ r • F.lowerMap (ι p)) :
    ∃ φ : singularCochain ↥Bᶜ ℚ 1, singularCoboundary ℚ ↥Bᶜ ℚ 1 φ = 0 ∧
      (∀ (f : C(Circle, ↥Bᶜ)) (d : C(closedBall (0 : ℂ) 1, M)),
        (∀ z, d (discRim z) = ι (f z)) → ∀ s : closedBall (0 : ℂ) 1 → ℂ × ℂ, Continuous s →
        (∀ a, IsSpinor (F.lowerMap (d a)) (s a) ∧ s a ≠ 0) → ∀ m : ℤ,
        Winds (fun θ => normal (s (discRim (Circle.exp θ))) (y (f (Circle.exp θ)))) m →
        loopValue φ f = -(m : ℚ)) ∧
      ∀ (f : C(Circle, ↥Bᶜ)) (l : C(Circle, M)) (hl : ∀ z, l z ∉ D.core),
        (∀ z, l z = ι (f z)) → ∀ Sb : C(unitInterval × Circle, ℂ × ℂ),
        (∀ q, IsSpinor (F.joining (D.phase (D.band l hl q)) (l q.2)) (Sb q) ∧ Sb q ≠ 0) →
        ∀ k : ℤ, Winds (fun θ => normal (Sb (0, Circle.exp θ)) (y (f (Circle.exp θ)))) k →
        Winds (fun θ => normal (Sb (1, Circle.exp θ)) (y (f (Circle.exp θ)))) k →
        ∀ d : C(closedBall (0 : ℂ) 1, N), (∀ z, d (discRim z) = D.across (l z)) →
        ∀ s : closedBall (0 : ℂ) 1 → ℂ × ℂ, Continuous s →
        (∀ a, IsSpinor (F.upperMap (d a)) (s a) ∧ s a ≠ 0) → ∀ m : ℤ,
        Winds (fun θ => normal (s (discRim (Circle.exp θ)))
          (D.transfer (l (Circle.exp θ)) (y (f (Circle.exp θ))))) m →
        loopValue φ f = D.bandNumber ψ ζM ξ C l hl - (m : ℚ) := by
  have hT : Continuous fun y => (⟨jM y, D.T (jM y)⟩ : TangentBundle (𝓡∂ 4) X) :=
    D.continuousOn_T.comp_continuous jM.continuous fun y => ne_centre (hfM y).1
  obtain ⟨φ, hφ, hval, hdisc⟩ := h.exists_defectCochain hlow (fun y => (hfM y).1)
    (fun y => hin y) (fun y => D.T_ne_zero _ (ne_centre (hfM y).1)) hT hζM ι (κ := Empty)
    (e := fun k => k.elim) (fun k => k.elim) (fun k => k.elim) (c := fun k => k.elim)
    (fun k => k.elim) (Z := B) (E := B) (fun k => k.elim) (fun k => k.elim) Subset.rfl hy
    (fun p hp _ r => by rw [read_J_foot (hfM _) (hin _)]; exact hny p hp r)
  have hid : ∀ p : S, squash (fun k : Empty => k.elim) (fun k : Empty => k.elim) p = p := fun p =>
    discMap_of_forall_notMem fun k => k.elim
  refine ⟨φ, hφ, fun f d hd s hs hsn m hm => ?_,
    fun f l hl hlf Sb hSb k hk₀ hk₁ d hd s hs hsn m hm => ?_⟩
  · refine hdisc f d (fun z => by rw [hid]; exact hd z) s hs (fun a => ?_) m
      (by simpa [hid] using hm)
    rw [read_J_foot (hfM _) (hin _)]
    exact hsn a
  · obtain ⟨hw, hsq, e⟩ := hval f
    have el : (⟨_, hsq⟩ : C(Circle, M)) = l := ContinuousMap.ext fun z => by
      show ι (squash _ _ (f z)) = l z
      rw [hid, hlf]
    have hv : Continuous fun z => y (f z) :=
      hy.comp_continuous (continuous_subtype_val.comp f.continuous) fun z => (f z).2
    have hwl : Continuous fun z => (⟨jM (l z), D.lower.push (jM (l z)) (y (f z))⟩ :
        TangentBundle (𝓡∂ 4) X) := by
      refine (funext fun z => ?_ : _ = fun z => (⟨jM (l z), D.lower.push (jM (l z)) (y (f z))⟩ :
        TangentBundle (𝓡∂ 4) X)) ▸ hw
      rw [hid, hlf]
    rw [e, el, ← defect_eq_bandNumber_sub_turns hfM hfN hξ hC h hlow hup hl
      (fun z σ => by rw [hlf]; exact hιP _ _) hSb (v := ⟨_, hv⟩) hk₀ hk₁ hout hd hs hsn hm
      (hT.comp l.continuous) hwl fun z => hin _]
    congr 2
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    exact (congrArg (fun p : S => (⟨jM (ι p), (D.T (jM (ι p)),
      D.lower.push (jM (ι p)) (y p))⟩ :
        Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
          ((TangentSpace (𝓡∂ 4) : X → Type) ×ᵇ (TangentSpace (𝓡∂ 4) : X → Type))))
        (hid (f z))).trans
      (congrArg (fun x : M => (⟨jM x, (D.T (jM x), D.lower.push (jM x) (y (f z)))⟩ :
        Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
          ((TangentSpace (𝓡∂ 4) : X → Type) ×ᵇ (TangentSpace (𝓡∂ 4) : X → Type))))
        (hlf z).symm)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel
