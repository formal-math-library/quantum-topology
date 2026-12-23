/-
Lemmas only: systems of orientations with difference one differ by a change of signs.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.FloerTheory.Invariance.Differences.Proofs.TamedTorsor
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.JoinedOfClass
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.TripleSystems
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedBijection
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedMoves
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Composites

/-!
# Systems with difference one

Two systems of orientations of one diagram whose difference is trivial differ by signs of the
generators.  So a change of the signs leads from one to the other.

## Main results

* `FurtherProofs.ContactClass.exists_signs_of_difference_one`: signs of the generators.
* `FurtherProofs.ContactClass.exists_equiv_of_difference_one`: the change of the signs.
-/

open Set Manifold3 HeegaardFloer HeegaardFloer.HasChernPairing HeegaardFloer.WhitneyPath
  FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.Degeneration FloerTheory.Differences
  StatementNotions
open FloerAnalysis.AnalyticBridge (pointed data)
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

section Placed

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (o : Manifold.Orientation (𝓡 3) M) {P : PlacedSet M} (hk : P.diagram.k = 1)
  (hι : Topology.IsEmbedding P.map) (hrange : range P.map = P.lowerBody ∩ P.upperBody)
  (hD : IsPointedHeegaardDiagram P.diagram.genus P.diagram.k P.lowerBody P.upperBody
    (fun i => P.map ∘ P.diagram.lower (Fin.cast P.diagram.genus_add_k_sub_one i))
    (fun i => P.map ∘ P.diagram.upper (Fin.cast P.diagram.genus_add_k_sub_one i))
    (P.map ∘ P.diagram.w))
  (hjoin : ∀ x ∈ P.gens, ∀ y ∈ P.gens, Nonempty (Cls P.diagram.lower P.diagram.upper x y))
include o hk hι hrange hD hjoin

/-- **Systems with difference one** differ by signs of the generators. -/
theorem exists_signs_of_difference_one {õ õ' : TamedOrientations P.diagram}
    (h : HasTamedDifference P õ õ' 1) : ∃ ε : P.diagram.Generator → ℤˣ, ∀ x ∈ P.gens, ∀ y ∈ P.gens,
      ∀ φ : Cls P.diagram.lower P.diagram.upper x y, HasSignRatio õ õ' φ (ε x * ε y) := by
  classical
  rcases P.gens.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · exact ⟨1, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
  obtain ⟨χ, hχ, hχm, -⟩ := SignedStages.exists_tamedRatioCharacter õ õ'
  obtain ⟨-, hsurf, -, -⟩ := exists_dualDomains o hk P.diagram.genus_add_k_sub_one hι hrange hD
  -- the character is one at loops
  have hone : ∀ ψ : Cls P.diagram.lower P.diagram.upper x₀ x₀, χ (x := x₀) (y := x₀) ψ = 1 := by
    intro ψ
    obtain ⟨δ, hδ, hu⟩ := exists_torsorKey o hk hι hrange hD hjoin õ õ' hx₀
    obtain ⟨f, hf⟩ := exists_isDomain ψ
    obtain ⟨T, θ, hT, hθ⟩ := hsurf f (hf.isPeriodicDomain
      (fun i => (P.diagram.isClosed_circles i).1) (fun i => (P.diagram.isClosed_circles i).2)
      (by simp))
    refine SignedStages.hasSignRatio_tamed_unique (hχ x₀ x₀ ψ) ?_
    have := hδ x₀ hx₀ ψ T θ f hf (fun p _ => (hT p).symm) hθ
    rwa [← hu 1 h] at this
  let ρ := fun y (hy : y ∈ P.gens) => (hjoin x₀ hx₀ y hy).some
  refine ⟨fun y => if hy : y ∈ P.gens then χ (ρ y hy) else 1, fun x hx y hy φ => ?_⟩
  let η := (hjoin y hy x₀ hx₀).some
  have h₁ := hone (juxtapose (juxtapose (ρ x hx) φ) η)
  have h₂ := hone (juxtapose (ρ y hy) η)
  rw [hχm] at h₁ h₂
  rw [hχm] at h₁
  have h₃ : χ φ = χ (ρ x hx) * χ (ρ y hy) := by
    rw [← mul_right_cancel (h₁.trans h₂.symm), ← mul_assoc, Int.units_mul_self, one_mul]
  simpa only [dif_pos hx, dif_pos hy, ← h₃] using hχ x y φ

end Placed

variable {X : BasedThreeManifold} {s : X.SpinClass} {n : FloerVertex X Flavour.hat s}

/-- The signed counts of two systems that differ by signs. -/
theorem orientedCount_of_differBySigns {o o' : n.diagram.Orientations}
    {ε : n.diagram.Generator → ℤˣ} (h : DifferBySigns o o' (n.diagram.spinGenerators s) ε)
    (x y : n.diagram.spinGenerators s) (k : ℤ) :
    orientedCount o' n.path x y k = ε x.1 * ε y.1 * orientedCount o n.path x y k := by
  unfold orientedCount AnalyticDiagram.integralHomology.count
  split_ifs
  · rw [mul_zero]
  simp only [← Units.val_mul, ← smul_eq_mul (ε x.1 * ε y.1 : ℤˣ).val, smul_finsum]
  refine finsum_congr fun φ => ?_
  split_ifs
  · simp only [smul_finsum]
    refine finsum_congr fun O => finsum_congr fun _ => ?_
    exact FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio
      (fun J r hJ hr b hb => h x.1 x.2 y.1 y.2 φ J r b hJ hr hb) n.path O
  · rw [smul_zero]

/-- **The change of the signs** leads from one system to the other. -/
theorem exists_equiv_of_difference_one (hd : 0 < n.diagram.genus + 1 - 1)
    {o o' : n.diagram.Orientations} {õ õ' : TamedOrientations (pointed n.diagram hd)}
    (ho : IsTamedExtension (data n.diagram hd) õ o)
    (ho' : IsTamedExtension (data n.diagram hd) õ' o')
    (h : HasTamedDifference (placedSet n.diagram hd (n.diagram.spinGenerators s)) õ õ' 1)
    {ι : Type*} [Preorder ι] {T : ι → Set (n.diagram.spinGenerators s)} (hT : Monotone T) :
    ∃ e : n.diagram.integralHomology o n.path Flavour.hat (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
        n.diagram.integralHomology o' n.path Flavour.hat (n.diagram.spinGenerators s),
      SignedFloerLimit.IsMoveComposite n n o o' e ∧ RestrictsTo T T e := by
  have := AnalyticBridge.finite_generator n.diagram
  have hc := n.diagram.isDiagram.complexStructure
  obtain ⟨ε, hε⟩ := exists_signs_of_difference_one X.orientation rfl hc.isEmbedding hc.range_eq
    n.diagram.isDiagram.isPointed (fun x hx y hy =>
      SpinClass.joined_of_mem_spinGenerators n.diagram hx hy) h
  have hs : DifferBySigns o o' (n.diagram.spinGenerators s) ε := by
    intro x hx y hy φ J r b hJ hr hb
    rw [← ho φ J r b hJ hr hb, ← ho' φ J r b hJ hr hb]
    exact hε x hx y hy φ J r (FarFloer.Signs.isTamedPath_of_isPath (A := data n.diagram hd) hJ) hr b
      hb
  obtain ⟨e, he, hr⟩ := exists_equiv_of_signedBijection (c := orientedCount o n.path)
    (c' := orientedCount o' n.path) (e := Equiv.refl (n.diagram.spinGenerators s))
    (r := fun x y => x.1.1 = y.1.1) (ε := fun x => ε x.1) (fun x y =>
      ⟨fun h => Subtype.ext (Subtype.ext h.symm), fun h => h ▸ rfl⟩)
    (orientedCount_of_differBySigns hs)
  exact ⟨e, .single (.signs ε hs e he), hr hT fun _ _ => .rfl⟩

end FurtherProofs.ContactClass

end
