/-
Data in general position on a half which consists of several parts.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.JoinedUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetDegree
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetSum

/-!
# Split halves as pieces of nets

A half of a twisted space is the disjoint union of several halves.  Then there are data in general
position on the parts and on the whole half, for which the solutions on the half are the families of
solutions on the parts.

## Main results

* `FurtherProofs.PropertyP.SolvedHalf.IsSum.hasTrivialEnds_iff`: trivial torus ends.
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.exists_forall_isRegular`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- **A solution has trivial ends** if its restrictions to all parts of the half have trivial
ends. -/
theorem SolvedHalf.IsSum.hasTrivialEnds_iff {ϑ N α E₀ H₀ : Type} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace N]
    [ChartedSpace H₀ N] [MulAction (Fin 2 → ℤˣ) N] [Fintype α] {K : α → Type}
    [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H₀ (K a)] [∀ a, MulAction (Fin 2 → ℤˣ) (K a)]
    {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
    {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y} {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ}
    {b : ∀ a, K a → ℍ[ℝ]} {L : SolvedHalf ϑ f A c} {M : ∀ a, SolvedHalf ϑ (e a) (B a) (b a)}
    {φ : ∀ a, K a → N} {j : ∀ a, (M a).toPiece → L.toPiece}
    {g : (Σ a, Fin (M a).places.length) ≃ Fin L.places.length} (h : L.IsSum M φ j g) :
    HasTrivialEnds L.toPiece.frame pairTwist L.time L.form ↔
      ∀ a, HasTrivialEnds (M a).toPiece.frame pairTwist (M a).time (M a).form :=
  (Piece.hasTrivialEnds_sigma_iff h.isSum.isEmbedding h.isSum.bijective
    L.contMDiff_time.continuous).trans (forall_congr' fun a => iff_of_eq (congrArg₂ _
      (funext (h.isSum.time_eq a)) (funext₂ (h.form_eq a))))

variable {N K E' α : Type} {E : α → Type} [Fintype α] [DecidableEq α] [∀ a, Fintype (E a)]
  [Fintype E'] [∀ a, Nonempty (E a)] [Finite K] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {ht : IsTwist f.toFun pairTwist}
  {V : Set N}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
  {δ : ℝ} {κ : Type*} [Finite κ] {Ψ : κ → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)}
  {σ : E' → ℤˣ} {ν : (Σ a, E a) ≃ E'} {T : E' → NeckTerm f.isFrame K}
  [MeasurableSpace (Sheets E' N)] [BorelSpace (Sheets E' N)] [Nonempty (Sheets E' N)]
  [∀ a, MeasurableSpace (Sheets (E a) N)] [∀ a, BorelSpace (Sheets (E a) N)]
  {B : Sheets E' N → Matrix (Fin 4) (Fin 4) ℝ} {b : Sheets E' N → ℍ[ℝ]}
  {O : TwistedHalf (sheetsFrame σ f.toFun) B b} [MeasurableSpace O.toPiece] [BorelSpace O.toPiece]
  {A : ∀ a, Sheets (E a) N → Matrix (Fin 4) (Fin 4) ℝ} {c : ∀ a, Sheets (E a) N → ℍ[ℝ]}
  {M : ∀ a, TwistedHalf (sheetsFrame (fun e => σ (ν ⟨a, e⟩)) f.toFun) (A a) (c a)}
  [∀ a, MeasurableSpace (M a).toPiece] [∀ a, BorelSpace (M a).toPiece]
  {j : ∀ a, (M a).toPiece → O.toPiece} {n : ∀ a, List (Place (M a).toPiece)}
  {l : List (Place O.toPiece)} {i : (Σ a, Fin (n a).length) ≃ Fin l.length}

/-- **A half which consists of several parts** as a piece of a net: its solutions are the families
of solutions on the parts. -/
theorem TwistedHalf.IsSum.exists_forall_isRegular
    (hM : O.IsSum M (fun a => Sheets.map (fun e => ν ⟨a, e⟩) id) j)
    (hf : ∀ a, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (sheetsFrame (fun e => σ (ν ⟨a, e⟩)) f.toFun) univ)
    (hO : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (sheetsFrame σ f.toFun) univ)
    (hT : ∀ e, (T e).IsRegular ht V K₀) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hL : ∀ a x, ∃ z, (M a).neck (1, z) ∈ connectedComponent x) (hn : ∀ a, IsSeparated (n a))
    (hnM : ∀ a, ∀ p ∈ n a, p.region ⊆ {x | (M a).neckTime x < 1 / 2} ∧
      ∃ z, p.zeros ⊆ connectedComponent z)
    (hl : ∀ a m, ((n a).get m).IsImage (j a) (l.get (i ⟨a, m⟩))) :
    ∃ n₀ : ℕ, ∀ m ≥ n₀, ∃ r₀ : ℝ≥0, ∀ r ≥ r₀,
      ∃ (P : ∀ a, Perturbation (I := 𝓡 4) (M a).toPiece.frame pairTwist)
        (C : ∀ a, Insertions (M a).toPiece.frame (Fin 2 → ℤˣ) (Fin (n a).length) (Fin m) ℂ)
        (Z : α → Type) (_ : ∀ a, Fintype (Z a)) (k : ∀ a, Z a → E a → K) (z : ∀ _, _) (ξ : ∀ _, _)
        (w : ∀ _, _)
        (P' : Perturbation (I := 𝓡 4) O.toPiece.frame pairTwist)
        (C' : Insertions O.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) (Fin m) ℂ)
        (k' : (∀ a, Z a) → E' → K) (z' : _) (ξ' : _) (w' : _),
        (∀ a, ((M a).netPiece (hf a) Sheets.mk (P a) (C a) (k a) (z a) (ξ a) (w a)).IsRegular r
          (fun e => σ (ν ⟨a, e⟩)) (fun e => T (ν ⟨a, e⟩)) V
          (∑ e, SliceTerm.signFlow ht K₀ δ (σ (ν ⟨a, e⟩)) - (M a).degree δ)) ∧
        (O.netPiece hO Sheets.mk P' C' k' z' ξ' w').IsRegular r σ T V
          (∑ e, SliceTerm.signFlow ht K₀ δ (σ e) - O.degree δ) ∧
        (∀ v a e, k' v (ν ⟨a, e⟩) = k a (v a) e) ∧
        ∀ v, ((O.netPiece hO Sheets.mk P' C' k' z' ξ' w').solved r v).IsSum
          (fun a => ((M a).netPiece (hf a) Sheets.mk (P a) (C a) (k a) (z a) (ξ a) (w a)).solved r
            (v a)) (fun a => Sheets.map (fun e => ν ⟨a, e⟩) id) j i := by
  have : ∀ a, Nonempty (Sheets (E a) N) := fun a =>
    ⟨Sheets.mk (Classical.arbitrary _) (Classical.arbitrary N)⟩
  have hφ : ∀ a e, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i z => ((σ (ν ⟨a, e⟩) : ℤ) : ℝ) • f.toFun i z)
      (sheetsFrame (fun e => σ (ν ⟨a, e⟩)) f.toFun) (Sheets.mk e) :=
    fun a e => isFrameEmbedding_sheetsMk (fun e => σ (ν ⟨a, e⟩)) e
  have hb : ∀ a, Bijective fun p : Σ _ : E a, N => Sheets.mk p.1 p.2 := fun a =>
    (Equiv.refl _).bijective
  have hF : ∀ a, ((M a).weightedOperator δ).IsFredholm := fun a =>
    isFredholm_copies (hφ a) (hb a) hδ (hf a) (isTwist_sheetsFrame ht) (M a)
  obtain ⟨n₀, h⟩ := TwistedHalf.exists_forall_isRegular_family hf hφ hb
    (fun a => isTwist_sheetsFrame ht) (fun a e => hT _) hK₀ hδ hΨ hV hVG hL hn hnM
  refine ⟨n₀, fun m hm => ?_⟩
  obtain ⟨r₀, h⟩ := h m hm
  refine ⟨r₀, fun r hr => ?_⟩
  choose P C Z hZ k z ξ w h using h r hr
  obtain ⟨P', C', k', z', ξ', w', h1, h2, h3⟩ := NetPiece.exists_sum (O := O) (χ := Sheets.mk)
    (p := fun a => (M a).netPiece (hf a) Sheets.mk (P a) (C a) (k a) (z a) (ξ a) (w a)) (σ := σ)
    (T := T) hM hO (isTwist_sheetsFrame ht) (fun a e y => rfl) hl h
  refine ⟨P, C, Z, hZ, k, z, ξ, w, P', C', k', z', ξ', w', h, ?_, h1, h3⟩
  rw [hM.degree_eq_sum hF, ← Equiv.sum_comp ν, Fintype.sum_sigma, Int.cast_sum,
    ← Finset.sum_sub_distrib]
  exact h2

end FurtherProofs.PropertyP
