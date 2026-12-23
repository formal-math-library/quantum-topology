import Canon.Lemmas.FloerTheory.Poincare.HatCone
import Canon.Lemmas.FloerTheory.Poincare.LowBottom
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedStep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.QuadrupleStep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Poincare.Proofs.IntegralBlocks
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.HasTriangleFacts

/-!
# The integral comparison at a quadruple

In a small quadruple let the hat complex of the third pair have homology smaller than the number
of structures of the first, and let the rigid triangles at the top raise the degree by at most
`r` and twice the multiplicity.  One of finitely many systems of orientations makes the signed
count of all these triangles a chain map that lifts their number modulo two.  So some integral
correction term of the second manifold is at most `r` more than the greatest of the first.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Poincare.exists_le_int_of_quadruple`: the comparison over
  the integers. -/

open scoped Manifold ContDiff Topology

open Set Manifold3 HeegaardFloer HeegaardFloer.CurveFamily AlgebraicTopology Module FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Surgery.Plus
  FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus FloerAnalysis.FlavourLevels
  FloerTheory.NegativeDefinite FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Poincare

open _root_.FloerTheory.Poincare

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {h : F.IsSmall Q K circ lo hi ch q hε hε'}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
  {Δ : MultiAnalyticData (F.quadruple h hS hc)}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin (F.quadruple h hS hc).d → ℂ)
    (SymmetricProductSpace (F.quadruple h hS hc).Surface (F.quadruple h hS hc).d))}
  {z : Finset S}
  {g : (F.quadruple h hS hc).Generator 0 1 ⊕ (F.quadruple h hS hc).Generator 0 3 ≃
    (F.quadruple h hS hc).Generator 0 2}
  {M₀ M₁ : BordismB.ClosedOrientedManifold 3}
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃] [CompactSpace M₃]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃] [IsManifold (𝓡 3) ∞ M₃]
  {o₃ : Manifold.Orientation (𝓡 3) M₃}

omit [CompactSpace S] [CompactSpace M₃] in
/-- **The integral comparison at a quadruple**: some correction term of the second manifold is at
most `E + r`, the first having all at most `E`. -/
theorem exists_le_int_of_quadruple (hε20 : ε < 1 / 20)
    (H : TriangleModel Δ F.coarseSystem Q K circ lo hi ch q z O (h.topFirst hS hc)
      (h.topSecond hS hc) g)
    (T : PlusTops Δ O (h.topFirst hS hc) (h.topSecond hS hc))
    (hadm : (F.quadruple h hS hc).IsAdmissible)
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M₀.carrier)
    (hM₁ : Manifold3.IsRationalHomologySphere (𝓡 3) M₁.carrier)
    {A₀ B₀ : Set M₀.carrier} {ι₀ : S → M₀.carrier} {A₁ B₁ : Set M₁.carrier} {ι₁ : S → M₁.carrier} {A₃ B₃ : Set M₃} {ι₃ : S → M₃}
    {d₀ : IsComplexHeegaardDiagram M₀.orientation (t + 1) 1 A₀ B₀
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ (F.quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ (F.quadruple h hS hc).curve 1 k)
      (fun _ => ι₀ F.base) ι₀}
    {hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (F.quadruple h hS hc).curve 0) ∩
        torus (range ∘ (F.quadruple h hS hc).curve 1) → ∀ z, u z = u 0}
    {d₁ : IsComplexHeegaardDiagram M₁.orientation (t + 1) 1 A₁ B₁
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ (F.quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ (F.quadruple h hS hc).curve 2 k)
      (fun _ => ι₁ F.base) ι₁}
    {hs₁ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (F.quadruple h hS hc).curve 0) ∩
        torus (range ∘ (F.quadruple h hS hc).curve 2) → ∀ z, u z = u 0}
    {d₃ : IsComplexHeegaardDiagram o₃ (t + 1) 1 A₃ B₃
      (fun k : Fin (t + 1 + 1 - 1) => ι₃ ∘ (F.quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₃ ∘ (F.quadruple h hS hc).curve 3 k)
      (fun _ => ι₃ F.base) ι₃}
    {hs₃ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (F.quadruple h hS hc).curve 0) ∩
        torus (range ∘ (F.quadruple h hS hc).curve 3) → ∀ z, u z = u 0}
    {deg : {deg : DegreeFamily // IsAbsoluteGrading deg}}
    (hT₀ : HasIntegralTowers M₀) (hT₁ : HasIntegralTowers M₁)
    {d : Manifold.VectorFieldClass (𝓡 3) M₀.carrier → ℚ}
    {d' : Manifold.VectorFieldClass (𝓡 3) M₁.carrier → ℚ}
    (hd : ∀ t, IsCorrectionTerm M₀.orientation t (d t))
    (hd' : ∀ t, IsCorrectionTerm M₁.orientation t (d' t))
    {n : ℕ}
    (hn : (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃).HoldsForGenericPath fun J =>
      finrank (ZMod 2) (LinearMap.ker (hatMap (totalCount
          (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃) J))) ≤
        n + finrank (ZMod 2) (LinearMap.range (hatMap (totalCount
          (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃) J))))
    (hcard : n < Nat.card (Manifold.VectorFieldClass (𝓡 3) M₀.carrier))
    {E r : ℚ} (hE : ∀ u, d u ≤ E)
    (hr : ∀ (x : (pairDiagram Δ 1 zero_ne_one d₀ hs₀).Generator)
      (y : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).Generator)
      (ψ : TriangleClass (torus (range ∘ (F.quadruple h hS hc).curve 0))
        (torus (range ∘ (F.quadruple h hS hc).curve 1))
        (torus (range ∘ (F.quadruple h hS hc).curve 2)) x.1 (h.topFirst hS hc).1 y.1) (m : ℤ),
      IsTriangleIndex (range ∘ (F.quadruple h hS hc).curve 0)
        (range ∘ (F.quadruple h hS hc).curve 1) (range ∘ (F.quadruple h hS hc).curve 2) ψ 0 →
      IsTriangleMultiplicity (S := (F.quadruple h hS hc).Surface) F.base ψ m →
      deg.1 (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁) y - deg.1
        (pairDiagram Δ 1 zero_ne_one d₀ hs₀) x ≤ r + 2 * m) :
    ∃ t, d' t ≤ E + r := by
  classical
  have : ConnectedSpace M₀.carrier := hM₀.2.2.2.2.1
  have : ConnectedSpace M₁.carrier := hM₁.2.2.2.2.1
  set D₀ := pairDiagram Δ 1 zero_ne_one d₀ hs₀ with hD₀
  set D₁ := pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁ with hD₁
  choose σ hσ using fun x => (SpinClass.existsUnique_mem_spinGenerators D₀ x).exists
  choose σ' hσ' using fun x => (SpinClass.existsUnique_mem_spinGenerators D₁ x).exists
  obtain ⟨V, hV, o₁, o₂, hX⟩ := exists_signedStep_topFirst h hε20 hS hc Δ
  obtain ⟨U, hU, hR₃⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram
    (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃) (show 0 < t + 1 + 1 - 1 by omega)
      hn
  obtain ⟨J, L, ⟨L', hXL, rfl⟩, hb₀, hb₁, -, -, hr₃, hJO, hends, hcyc, e, lt, hlt, f₂, H', hD⟩ :=
    exists_paths_of_quadruple (O := O ∩ (U ∩ V))
    (H.mono inter_subset_left (Filter.inter_mem H.nhds (Filter.inter_mem hU hV)))
    (T.mono inter_subset_left) hadm
    (hasPlusSquareZero MinusParity.systemInputs) hasPlusTriangleFacts
    (holdsForGenericPath_integralTower (D := D₀) hM₀ hT₀ deg (Nat.succ_pos t) hd o₁)
    (holdsForGenericPath_integralTower (D := D₁) hM₁ hT₁ deg (Nat.succ_pos t) hd' o₂)
    (R₀ := fun _ => True) (R₁ := fun _ => True)
    (HS.holdsForGenericPath_of_forall _ fun _ => trivial)
    (HS.holdsForGenericPath_of_forall _ fun _ => trivial) hR₃ hX
  obtain ⟨k, hsel⟩ := hXL (hJO 1 2 (by decide)).2.2 hcyc hends
  obtain ⟨f, hneg, hsupp, hcast, hcomm⟩ := hsel (fun _ _ _ _ => True)
    (fun _ _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl) fun _ _ _ _ _ _ => Iff.rfl
  have := finite_vectorFieldClass hM₀ D₀ (Nat.succ_pos t)
  have := finite_vectorFieldClass hM₁ D₁ (Nat.succ_pos t)
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) M₀.carrier)
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) M₁.carrier)
  have : Finite D₀.Generator := AnalyticBridge.finite_generator _
  have : Finite D₁.Generator := AnalyticBridge.finite_generator _
  have : Finite (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃).Generator :=
    AnalyticBridge.finite_generator _
  have : Finite (Gen ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1)) :=
    ‹Finite D₀.Generator›
  have : Finite (Gen ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 2)) :=
    ‹Finite D₁.Generator›
  let r₃ : (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃).Generator ≃
      (univ : Set ((F.quadruple h hS hc).pair 0 3 (by decide)).Generator) :=
    (Equiv.Set.univ _).symm
  have : IsStrictOrder _ fun u v => lt (Sum.map id r₃ u) (Sum.map id r₃ v) :=
    { irrefl := fun u => irrefl (r := lt) _
      trans := fun u v w => trans_of lt }
  have hoff : ∀ (i j : Fin 4), (∀ k, F.base ∉ range ((F.quadruple h hS hc).curve i k)) →
      (∀ k, F.base ∉ range ((F.quadruple h hS hc).curve j k)) →
      F.base ∈ offCurves (range ∘ (F.quadruple h hS hc).curve i)
        (range ∘ (F.quadruple h hS hc).curve j) := fun i j hi hj => by
    rintro (hm | hm) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    exacts [hi k hk, hj k hk]
  have hz₀ := hoff 0 1 (fun k => (hends.off k).1) fun k => (hends.off k).2.1
  have hz₁ := hoff 0 2 (fun k => (hends.off k).1) fun k => (hends.off k).2.2
  refine exists_blockBottom_le_int_of_convolve (G := D₀.Generator) (G' := D₁.Generator)
    (c := signedCount (D := D₀) (o₁ k) (J 0 1)) (c' := signedCount (D := D₁) (o₂ k) (J 0 2)) (φ := f)
    (fun x y n hn => DiscLevels.weightCount_of_neg hends.nonneg_ab x y hn)
    (fun x y n hn => DiscLevels.weightCount_of_neg hends.nonneg_ac x y hn) hneg
    (levelMap_sq_signedCount hM₀ (Nat.succ_pos t) hz₀ hends.nonneg_ab hends.finite_ab hσ (hb₀ k))
    (levelMap_sq_signedCount hM₁ (Nat.succ_pos t) hz₁ hends.nonneg_ac hends.finite_ac hσ' (hb₁ k))
    hcomm (fun x y n => eq_of_signedCount_ne_zero hM₀ hσ)
    (fun x y n => eq_of_signedCount_ne_zero hM₁ hσ')
    (isBlockBottom_signedCount hM₀ (Nat.succ_pos t) hz₀ hends.nonneg_ab hends.finite_ab hσ (hb₀ k))
    (isBlockBottom_signedCount hM₁ (Nat.succ_pos t) hz₁ hends.nonneg_ac hends.finite_ac hσ' (hb₁ k))
    hE (fun x y m hne => ?_) ?_ (by rwa [← Nat.card_eq_fintype_card])
  · obtain ⟨ψ, -, hμ, hm⟩ := hsupp x y m hne
    have := hr x y ψ m hμ hm
    linarith
  have hcone : castCoeff (ZMod 2) (coneCoeff (signedCount (D := D₀) (o₁ k) (J 0 1))
      (signedCount (D := D₁) (o₂ k) (J 0 2)) f) = coneCoeff (totalCount D₀ (J 0 1)) (totalCount D₁ (J 0 2))
        fun x v => triangleLevelCount (range ∘ (F.quadruple h hS hc).curve 0)
          (range ∘ (F.quadruple h hS hc).curve 1) (range ∘ (F.quadruple h hS hc).curve 2)
          F.base (L' 0 1 2) x.1 (h.topFirst hS hc).1 v.1 := by
    funext u v m
    rcases u with x | x <;> rcases v with y | y
    · exact (Int.cast_neg _).trans (congrArg Neg.neg
        (cast_signedCount hM₀ hz₀ hends.nonneg_ab hends.finite_ab hσ (hb₀ k) x y m))
    · refine (hcast x y m).trans ?_
      simp only [BasepointChange.selectedLevelCount, true_and]
      rfl
    · simp [castCoeff, coneCoeff]
    · exact cast_signedCount hM₁ hz₁ hends.nonneg_ac hends.finite_ac hσ' (hb₁ k) x y m
  rw [hcone]
  exact hasHatRankLE_cone_of_orderedData (orderedData_comp_equiv_third hD r₃)
    (hr₃ (hJO 0 3 (by decide)).2.1)

end FurtherProofs.DInvariant.FloerTheory.Poincare

end
