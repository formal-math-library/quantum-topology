import Canon.Lemmas.FloerTheory.Poincare.HatCone
import Canon.Lemmas.FloerTheory.Poincare.LowBottom
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.QuadrupleStep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Poincare.Proofs.Blocks
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.HasTriangleFacts

/-!
# The comparison at a quadruple

In a small quadruple let the hat complex of the third pair have homology smaller than the number
of structures of the first, and let the rigid triangles at the top raise the degree by at most
`r` and twice the multiplicity.  Then some correction term of the second manifold is at most `r`
more than the greatest of the first.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Poincare.exists_le_of_quadruple`: the comparison over the
  field with two elements. -/

open scoped Manifold ContDiff Topology

open Set Manifold3 HeegaardFloer HeegaardFloer.CurveFamily Module FloerAnalysis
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
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [CompactSpace M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₁ : Manifold.Orientation (𝓡 3) M₁}
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃] [CompactSpace M₃]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃] [IsManifold (𝓡 3) ∞ M₃]
  {o₃ : Manifold.Orientation (𝓡 3) M₃}

omit [CompactSpace S] [CompactSpace M₃] in
/-- **The comparison at a quadruple**: some correction term of the second manifold is at most
`E + r`, the first having all at most `E`. -/
theorem exists_le_of_quadruple
    (H : TriangleModel Δ F.coarseSystem Q K circ lo hi ch q z O (h.topFirst hS hc)
      (h.topSecond hS hc) g)
    (T : PlusTops Δ O (h.topFirst hS hc) (h.topSecond hS hc))
    (hadm : (F.quadruple h hS hc).IsAdmissible)
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M₀)
    (hM₁ : Manifold3.IsRationalHomologySphere (𝓡 3) M₁)
    {A₀ B₀ : Set M₀} {ι₀ : S → M₀} {A₁ B₁ : Set M₁} {ι₁ : S → M₁} {A₃ B₃ : Set M₃} {ι₃ : S → M₃}
    {d₀ : IsComplexHeegaardDiagram o₀ (t + 1) 1 A₀ B₀
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ (F.quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ (F.quadruple h hS hc).curve 1 k)
      (fun _ => ι₀ F.base) ι₀}
    {hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (F.quadruple h hS hc).curve 0) ∩
        torus (range ∘ (F.quadruple h hS hc).curve 1) → ∀ z, u z = u 0}
    {d₁ : IsComplexHeegaardDiagram o₁ (t + 1) 1 A₁ B₁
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
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    {d : Manifold.VectorFieldClass (𝓡 3) M₀ → ℚ} {d' : Manifold.VectorFieldClass (𝓡 3) M₁ → ℚ}
    (hd : ∀ t, IsCorrectionTermModTwo o₀ t (d t)) (hd' : ∀ t, IsCorrectionTermModTwo o₁ t (d' t))
    {n : ℕ}
    (hn : (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃).HoldsForGenericPath fun J =>
      finrank (ZMod 2) (LinearMap.ker (hatMap (totalCount
          (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃) J))) ≤
        n + finrank (ZMod 2) (LinearMap.range (hatMap (totalCount
          (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃) J))))
    (hcard : n < Nat.card (Manifold.VectorFieldClass (𝓡 3) M₀))
    {E r : ℚ} (hE : ∀ u, d u ≤ E)
    (hr : ∀ (x : (pairDiagram Δ 1 zero_ne_one d₀ hs₀).Generator)
      (y : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).Generator)
      (ψ : TriangleClass (torus (range ∘ (F.quadruple h hS hc).curve 0))
        (torus (range ∘ (F.quadruple h hS hc).curve 1))
        (torus (range ∘ (F.quadruple h hS hc).curve 2)) x.1 (h.topFirst hS hc).1 y.1) (m : ℤ),
      IsTriangleIndex (range ∘ (F.quadruple h hS hc).curve 0)
        (range ∘ (F.quadruple h hS hc).curve 1) (range ∘ (F.quadruple h hS hc).curve 2) ψ 0 →
      IsTriangleMultiplicity (S := (F.quadruple h hS hc).Surface) F.base ψ m →
      deg (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁) y - deg
        (pairDiagram Δ 1 zero_ne_one d₀ hs₀) x ≤ r + 2 * m) :
    ∃ t, d' t ≤ E + r := by
  classical
  set D₀ := pairDiagram Δ 1 zero_ne_one d₀ hs₀ with hD₀
  set D₁ := pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁ with hD₁
  choose σ hσ using fun x => (SpinClass.existsUnique_mem_spinGenerators D₀ x).exists
  choose σ' hσ' using fun x => (SpinClass.existsUnique_mem_spinGenerators D₁ x).exists
  obtain ⟨U, hU, hR₃⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram
    (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃) (show 0 < t + 1 + 1 - 1 by omega)
      hn
  obtain ⟨J, L, -, hb₀, hb₁, -, -, hr₃, hJO, -, -, e, lt, hlt, f₂, H', hD⟩ :=
    exists_paths_of_quadruple (O := O ∩ U)
    (H.mono inter_subset_left (Filter.inter_mem H.nhds hU)) (T.mono inter_subset_left) hadm
    (hasPlusSquareZero MinusParity.systemInputs) hasPlusTriangleFacts
    (holdsForGenericPath_isBlockBottom hM₀ hdeg D₀ (Nat.succ_pos t) hσ hd)
    (holdsForGenericPath_isBlockBottom hM₁ hdeg D₁ (Nat.succ_pos t) hσ' hd')
    (R₀ := fun _ => True) (R₁ := fun _ => True)
    (HS.holdsForGenericPath_of_forall _ fun _ => trivial)
    (HS.holdsForGenericPath_of_forall _ fun _ => trivial) hR₃
    (hasPlusTriangleFacts _ Δ rfl hadm)
  have := finite_vectorFieldClass hM₀ D₀ (Nat.succ_pos t)
  have := finite_vectorFieldClass hM₁ D₁ (Nat.succ_pos t)
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) M₀)
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) M₁)
  have : Finite D₀.Generator := AnalyticBridge.finite_generator _
  have : Finite D₁.Generator := AnalyticBridge.finite_generator _
  have : Finite (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃).Generator :=
    AnalyticBridge.finite_generator _
  let r₃ : (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃).Generator ≃
      (univ : Set ((F.quadruple h hS hc).pair 0 3 (by decide)).Generator) :=
    (Equiv.Set.univ _).symm
  have : IsStrictOrder _ fun u v => lt (Sum.map id r₃ u) (Sum.map id r₃ v) :=
    { irrefl := fun u => irrefl (r := lt) _
      trans := fun u v w => trans_of lt }
  have : Finite (Gen ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1)) :=
    ‹Finite D₀.Generator›
  have : Finite (Gen ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 2)) :=
    ‹Finite D₁.Generator›
  have hD' := orderedData_comp_equiv_third hD r₃
  refine exists_blockBottom_le_of_convolve (G := D₀.Generator) (G' := D₁.Generator)
    (c := totalCount D₀ (J 0 1)) (c' := totalCount D₁ (J 0 2))
    hD.cA_neg hD.cB_neg hD.f_neg (OrderedData.levelMap_sq hD.cA_neg hD.cA_sq).1
    (OrderedData.levelMap_sq hD.cB_neg hD.cB_sq).1 hD.f_comm
    (fun x y k => NegativeDefinite.eq_of_levelCount_ne_zero D₀ (hσ x) (hσ y))
    (fun x y k => NegativeDefinite.eq_of_levelCount_ne_zero D₁ (hσ' x) (hσ' y)) hb₀ hb₁ hE
    (fun x y k hk => ?_)
    (hasHatRankLE_cone_of_orderedData hD' (hr₃ (hJO 0 3 (by decide)).2))
    (by rwa [← Nat.card_eq_fintype_card])
  obtain ⟨ψ, hμ, hm⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero hk
  have := hr x y ψ k hμ hm
  linarith

end FurtherProofs.DInvariant.FloerTheory.Poincare

end
