/-
The curves of a bordered manifold with signed multiplicities, and glued manifolds.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.DiagramHomology
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeDegree
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeMultiplicity
import Canon.Lemmas.FurtherProofs.GraphManifold.SignedCurves
import Canon.Lemmas.FurtherProofs.GraphManifold.WordDegree
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Assembly.Invariants
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Assembly.Pairing
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Twist.CircleCode

/-!
# The signed curves of bordered manifolds

Every bordered manifold with torus boundary has curves with signed multiplicities.  For two of them
glued along their boundaries these determine the dimension of the hat homology and the order of the
first homology.

## Main definitions

* `FurtherProofs.GraphManifold.HasSignedCurves`: the curves of a bordered manifold.

## Main results

* `FurtherProofs.GraphManifold.exists_hasSignedCurves`: they exist.
* `FurtherProofs.GraphManifold.HasSignedCurves.exists_isHatHomology`: the hat homology.
* `FurtherProofs.GraphManifold.HasSignedCurves.natCard_abelianization`: the first homology.
-/

open scoped Manifold ContDiff
open Set BorderedFloer BorderedFloer.CodeGluing BorderedFloer.CurvePairing BorderedFloer.Gluing
  BorderedFloer.CurveUniqueness
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.GraphManifold

/-- The curves `W` with their multiplicities are those of the manifold `M` with the parametrisation
`φ` of its boundary torus: they give its type D structure, and the code of a nice diagram has their
signed numbers of letters. -/
structure HasSignedCurves {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (φ : ℝ × ℝ → M)
    (W : SignedCurves) : Prop where
  exists_isCFD : ∃ (n : ℕ) (N : TypeD (Fin n)),
    IsCFD ((𝓡∂ 3).boundary M) φ N ∧ N.IsHomotopyEquivalent W.typeD
  exists_representation : ∃ (H : AnalyticBorderedDiagram torusCircle)
    (γ : Fin 2 → Circle → H.Surface) (m : ℕ) (p : Fin m)
    (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (low : Fin m → Fin H.alphaCount ⊕ Fin 2)
    (up : Fin m → Fin (H.alphaCount + 1)) (P : Finset (Fin m × ZMod 4)),
      IsNiceRepresentation φ H γ p edge low up P ∧ IsNiceBordered H ∧ H.IsAdmissible ∧
        IsCircleCode p edge low up P ∧ HasMultiplicities p edge low up W.word W.mult

section existence

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M}

/-- The code of a nice representation is a circle code. -/
theorem isCircleCode_of_isNiceRepresentation (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) {H : AnalyticBorderedDiagram torusCircle}
    {γ : Fin 2 → Circle → H.Surface} {m : ℕ} {p : Fin m}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
    {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)}
    (h : IsNiceRepresentation φ H γ p edge low up P) : IsCircleCode p edge low up P := by
  have := hφ.compactSpace
  obtain ⟨o, hr⟩ := h.represents
  obtain ⟨pt, c, w, -, hcode, -⟩ := h.code
  obtain ⟨C, U, a, b, l, hd, ⟨pt', c', w', hcode'⟩, hn⟩ := exists_isBorderedDiagram hφ hr
    (isLoopPairAt_iff.1 (IsNiceRepresentation.isLoopPairAt h)) ⟨pt, c, w, hcode⟩
  exact isCircleCode_of_isNiceBorderedDiagram ho hφ hd hcode' (hn h.nice)

/-- **Every bordered manifold has signed curves.** -/
theorem exists_hasSignedCurves (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) : ∃ W, HasSignedCurves φ W := by
  obtain ⟨n, N, hN⟩ := exists_isCFD ho hφ
  obtain ⟨r, C, -, -, hall, -⟩ := exists_reducedInvariant ho hφ
  obtain ⟨k, w, hw, -, hNw⟩ := exists_wordTypeD
    (hall (.refl _) ⟨rfl, 1, 0, 0, 1, by norm_num, by simp⟩ n N hN)
  obtain ⟨r₁, k₁, rk, v, hv, Ψ, hs, hrk, hwv, -⟩ := exists_isSimpleFamily hw
    (Φ := fun c => (C c).monodromy)
  have hNv := CurveExistence.isHomotopyEquivalent_trans hNw hwv
  obtain ⟨H, γ, m, p, edge, low, up, P, X, hrep, hnice, hadm, hi, hδ, hNX⟩ :=
    exists_niceRepresentation (exists_niceStructure ho hN)
  have hcirc := isCircleCode_of_isNiceRepresentation ho hφ hrep
  have hXv := CurveExistence.isHomotopyEquivalent_trans
    (CurveExistence.isHomotopyEquivalent_symm hNX) hNv
  obtain ⟨a, ha, hmult⟩ := exists_hasMultiplicities hcirc hi hδ hs hv Ψ hXv
  obtain ⟨σ, η, hσ, hη, i, hi₀⟩ := exists_isGraded_rat hcirc hδ
  refine ⟨⟨r₁, k₁, v, hv, hs, rk, hrk, Ψ, a, ha, ![η 0, η 1], fun h0 => hi₀ ?_, fun c =>
    letterSum_eq_zero hσ hη hv Ψ hXv (hrk c)⟩, ⟨n, N, hN, hNv⟩,
      H, γ, m, p, edge, low, up, P, hrep, hnice, hadm, hcirc, hmult⟩
  have h₀ : η 0 = 0 := congrFun h0 0
  have h₁ : η 1 = 0 := congrFun h0 1
  have h₂ : η 2 = 0 := (hη 0).trans (by rw [h₀, neg_zero])
  have h₃ : η 3 = 0 := (hη 1).trans (by rw [h₁, neg_zero])
  fin_cases i <;> assumption

end existence

section glued

variable {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanHalfSpace 3) M₁]
  [IsManifold (𝓡∂ 3) ∞ M₁] {φ₁ : ℝ × ℝ → M₁} {W₁ : SignedCurves}
  {M₂ : Type} [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (EuclideanHalfSpace 3) M₂]
  [IsManifold (𝓡∂ 3) ∞ M₂] {φ₂ : ℝ × ℝ → M₂} {W₂ : SignedCurves} {Y : Type*} [TopologicalSpace Y]
  [T2Space Y] {i₁ : M₁ → Y} {i₂ : M₂ → Y}

/-- **The hat homology of two glued manifolds** is given by the intersections of their curves. -/
theorem HasSignedCurves.exists_isHatHomology (h₁ : HasSignedCurves φ₁ W₁)
    (h₂ : HasSignedCurves φ₂ W₂) (ho₁ : Nonempty (Manifold.Orientation (𝓡∂ 3) M₁))
    (ho₂ : Nonempty (Manifold.Orientation (𝓡∂ 3) M₂))
    (hφ₂ : IsBorderedStructure ((𝓡∂ 3).boundary M₂) φ₂) (hi₁ : Topology.IsEmbedding i₁)
    (hi₂ : Topology.IsEmbedding i₂) (hY : range i₁ ∪ range i₂ = univ)
    (hglue : ∀ x y, i₁ x = i₂ y ↔ ∃ u : ℝ × ℝ, x = φ₁ u.swap ∧ y = φ₂ u) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V), HeegaardFloer.IsHatHomology Y V ∧
      Module.finrank (ZMod 2) V = W₂.reflect.intersection W₁ := by
  obtain ⟨n₁, N₁, hN₁, hw₁⟩ := h₁.exists_isCFD
  obtain ⟨n₂, N₂, hN₂, hw₂⟩ := h₂.exists_isCFD
  refine ⟨_, _, _, isHatHomology_morphismDiff_of_orientation ho₁ ho₂
    (fun _ hK => exists_isCFD_comp ho₂ hφ₂ hK)
    (fun _ _ _ _ _ _ h h' => isHomotopyEquivalent_of_isCFD ho₂ h h')
    (fun _ _ _ _ h => Extend.isExtendable_of_isCFD ho₂ h) (isHomotopyEquivalent_twist ho₂) i₁ i₂
    hi₁ hi₂ hY (H := .refl _) hglue (.refl _) ⟨rfl, 1, 0, 0, 1, by norm_num, by simp⟩ (fun x => rfl)
    n₁ n₂ N₁ N₂ hN₁ hN₂ _ _ _ W₂.word W₂.isReducedWord W₂.system hw₂, ?_⟩
  exact (finrank_morphismHomology_eq (CurveExistence.isHomotopyEquivalent_refl _) hw₁).trans
    (W₂.reflect.finrank_homology_eq W₁)

/-- **The first homology of two glued manifolds** has as many elements as the signed number of
intersections of their curves, if that is not zero. -/
theorem HasSignedCurves.natCard_abelianization (h₁ : HasSignedCurves φ₁ W₁)
    (h₂ : HasSignedCurves φ₂ W₂) (hφ₁ : IsBorderedStructure ((𝓡∂ 3).boundary M₁) φ₁)
    (hφ₂ : IsBorderedStructure ((𝓡∂ 3).boundary M₂) φ₂) (hi₁ : Topology.IsEmbedding i₁)
    (hi₂ : Topology.IsEmbedding i₂) (hY : range i₁ ∪ range i₂ = univ)
    (hglue : ∀ x y, i₁ x = i₂ y ↔ ∃ u : ℝ × ℝ, x = φ₁ u.swap ∧ y = φ₂ u) (y : Y) :
    Nat.card (Abelianization (FundamentalGroup Y y)) = (W₂.reflect.cross W₁).natAbs := by
  obtain ⟨H₁, γ₁, m₁, p₁, edge₁, low₁, up₁, P₁, hr₁, hn₁, ha₁, hc₁, hm₁⟩ := h₁.exists_representation
  obtain ⟨H₂, γ₂, m₂, p₂, edge₂, low₂, up₂, P₂, hr₂, hn₂, ha₂, hc₂, hm₂⟩ := h₂.exists_representation
  obtain ⟨d, n, U, V, α, β, w, e, a, b, edge, circ, P, hD, hcell, hG, hdart, -⟩ :=
    exists_gluedCode_of_representations hφ₁ hφ₂ hi₁ hi₂ hY hglue hr₁ hn₁ ha₁ hr₂ hn₂
      fun v hv _ => ha₂ v hv
  obtain ⟨s, hs, hcard⟩ := FloerAnalysis.BDC.exists_endOrientation_natCard_eq hD hcell
  refine (Nat.card_congr Additive.ofMul).trans ((hcard y).trans
    ((natAbs_det_glued hG hdart hc₁ hc₂ hs hm₁ hm₂).trans (congrArg Int.natAbs ?_)))
  rw [SignedCurves.cross, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  show _ = W₂.mult d * W₁.mult c * (letterSum (fun i => 3 - W₂.word d i) 2 * _ -
    letterSum (fun i => 3 - W₂.word d i) 1 * _)
  rw [(letterSum_three_sub _).1, (letterSum_three_sub _).2]
  ring

end glued

end FurtherProofs.GraphManifold
