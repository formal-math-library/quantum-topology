/-
The existence of disjoint unions of halves with solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolvedProduct
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumData

/-!
# Disjoint unions of halves with solutions

Finitely many halves with regular solutions, whose slices are the parts of a three-manifold, are one
half with a regular solution.

## Main results

* `FurtherProofs.PropertyP.exists_isFrameEmbedding_of_sigma`: maps of the parts are one map.
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.exists_solvedHalf`: solutions on the parts.
* `FurtherProofs.PropertyP.SolvedHalf.exists_isSum`: the disjoint union.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- Embeddings for the opposite frames. -/
theorem IsFrameEmbedding.neg {G K : Type} [Group G] [MulAction G N] [TopologicalSpace K]
    [ChartedSpace H' K] [MulAction G K] {f : Fin 3 → (y : N) → TangentSpace J y}
    {e : Fin 3 → (y : K) → TangentSpace J y} {φ : N → K} (h : IsFrameEmbedding J J G f e φ) :
    IsFrameEmbedding J J G (fun i y => -f i y) (fun i y => -e i y) φ :=
  ⟨h.isLocalDiffeomorph, h.injective, h.map_smul, fun i y =>
    (map_neg _ _).trans (congrArg _ (h.mfderiv_eq i y))⟩

/-- **Embeddings of the parts** of a three-manifold with disjoint images are one embedding. -/
theorem exists_isFrameEmbedding_of_sigma {G : Type} [Group G] [MulAction G N] {N' : Type}
    [TopologicalSpace N'] [ChartedSpace H' N'] [MulAction G N'] {α : Type*} {K : α → Type}
    [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)] [∀ a, MulAction G (K a)]
    {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y} {f : Fin 3 → (y : N) → TangentSpace J y}
    {f' : Fin 3 → (y : N') → TangentSpace J y} {φ : ∀ a, K a → N} {ψ : ∀ a, K a → N'}
    (hφ : ∀ a, IsFrameEmbedding J J G (e a) f (φ a)) (hb : Bijective fun p : Σ a, K a => φ p.1 p.2)
    (hψ : ∀ a, IsFrameEmbedding J J G (e a) f' (ψ a))
    (hi : Injective fun p : Σ a, K a => ψ p.1 p.2) :
    ∃ χ : N → N', IsFrameEmbedding J J G f f' χ ∧ ∀ a y, χ (φ a y) = ψ a y := by
  let E := Equiv.ofBijective _ hb
  have h1 : ∀ a y, ψ (E.symm (φ a y)).1 (E.symm (φ a y)).2 = ψ a y := fun a y =>
    congrArg (fun p : Σ a, K a => ψ p.1 p.2) (E.symm_apply_apply ⟨a, y⟩)
  have h2 : ∀ a y, IsLocalDiffeomorphAt J J ∞ (fun z => ψ (E.symm z).1 (E.symm z).2) (φ a y) :=
    fun a y => by
      have h3 := (hφ a).isLocalDiffeomorph y
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        (h3.localInverse_isLocalDiffeomorphAt.comp _ _ ((hψ a).isLocalDiffeomorph _)) ?_
      filter_upwards [h3.localInverse_eventuallyEq_right] with z hz
      conv_rhs => rw [← show φ a (h3.localInverse z) = z from hz]
      exact (h1 a _).symm
  refine ⟨fun z => ψ (E.symm z).1 (E.symm z).2, ⟨fun z => ?_, hi.comp E.symm.injective,
    fun g z => ?_, fun i z => ?_⟩, h1⟩ <;> obtain ⟨⟨a, y⟩, rfl⟩ := hb.2 z
  · exact h2 a y
  · dsimp only
    rw [← (hφ a).map_smul, h1, h1, (hψ a).map_smul]
  · dsimp only
    rw [← (hφ a).mfderiv_eq, h1, ← (hψ a).mfderiv_eq, ← funext (h1 a)]
    exact (mfderiv_comp_apply y ((h2 a y).mdifferentiableAt (by simp))
      (((hφ a).isLocalDiffeomorph y).mdifferentiableAt (by simp)) _).symm

variable [Fintype ϑ] [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {α : Type} [Fintype α]
  {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [∀ a, IsManifold J ∞ (K a)] [∀ a, MeasurableSpace (K a)]
  [∀ a, BorelSpace (K a)] {hf : IsLocalFrameOn J E' ∞ f univ}
  {he : ∀ a, IsLocalFrameOn J E' ∞ (e a) univ} {S : SliceTerm hf pairTwist}
  {P : ∀ a, SliceTerm (he a) pairTwist}

/-- **Regular solutions on the parts** of a half are one regular solution. -/
theorem TwistedHalf.IsSum.exists_solvedHalf [Nonempty α] {M : ∀ a, SolvedHalf ϑ (e a) (B a) (b a)}
    {φ : ∀ a, K a → N} {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    {j : ∀ a, (M a).toPiece → L.toPiece} (h : L.IsSum (fun a => (M a).toTwistedHalf) φ j)
    (hS : ∀ a D i y, S.toFun D i (φ a y) = (P a).toFun (fun i y => D i (φ a y)) i y)
    (hS' : ∀ a D d i y, S.deriv D d i (φ a y) =
      (P a).deriv (fun i y => D i (φ a y)) (fun i y => d i (φ a y)) i y)
    {V : ∀ a, Set (K a)} (hM : ∀ a, (M a).IsRegular (P a) (V a)) {l : List (Place L.toPiece)}
    (g : (Σ a, Fin (M a).places.length) ≃ Fin l.length)
    (hl : ∀ a i, ((M a).places.get i).IsImage (j a) (l.get (g ⟨a, i⟩))) :
    ∃ (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ)
      (D D' : Fin 4 → L.toPiece → ℍ[ℝ]) (p : Fin l.length → L.toPiece) (w : N → ℍ[ℝ]),
      SolvedHalf.IsSum ⟨L, l, P, C, D, D', p, w⟩ M φ j g ∧
        SolvedHalf.IsRegular ⟨L, l, P, C, D, D', p, w⟩ S (⋃ a, φ a '' V a) := by
  obtain ⟨P, hP⟩ := Piece.exists_sigma_perturbation h.isEmbedding h.bijective
    fun a => (M a).perturbation
  obtain ⟨C, hC, hC'⟩ := Piece.exists_sigma_insertions h.isEmbedding h.bijective hP
    (fun a => (hM a).isCountData.isAdmissible) g
  have hE : ∀ {γ : Type} {Y : γ → Type} {Z : Type} {i : ∀ a, Y a → Z}
      (h : Bijective fun p : Σ a, Y a => i p.1 p.2) {V : Type} (v : ∀ a, Y a → V), ∃ w : Z → V,
        ∀ a y, w (i a y) = v a y := @fun _ _ _ _ h _ v =>
    ⟨fun z => v ((Equiv.ofBijective _ h).symm z).1 ((Equiv.ofBijective _ h).symm z).2, fun a y =>
      congrArg (fun p : Σ a, _ => v p.1 p.2) ((Equiv.ofBijective _ h).symm_apply_apply ⟨a, y⟩)⟩
  choose D hD using fun i => hE h.bijective fun a => (M a).form i
  choose D' hD' using fun i => hE h.bijective fun a => (M a).limit i
  obtain ⟨w, hw⟩ := hE h.bijective_slices fun a => (M a).gauge
  let L' : SolvedHalf ϑ f A c := ⟨L, l, P, C, D, D', fun n => j _ ((M (g.symm n).1).point
    (g.symm n).2), w⟩
  have h1 : L'.IsSum M φ j g := ⟨h, hP, hC, fun a i x => hD i a x, fun a i x => hD' i a x,
    fun a n => congrArg (fun p : Σ a, Fin (M a).places.length => j p.1 ((M p.1).point p.2))
      (g.symm_apply_apply ⟨a, n⟩), hw⟩
  refine ⟨P, C, D, D', _, w, h1, h.isCountData hS hS' hP hl (fun a => (hM a).isCountData) hC hC',
    h1.isRegularToward hC' (fun a => (hM a).isCountData.isAdmissible)
      (fun a => (hM a).isCountData.runsIn) fun a => ?_, fun y => ?_⟩
  · have h2 := (hM a).isRegularToward
    rwa [← funext fun i => funext (hD i a), ← funext fun i => funext (hD' i a)] at h2
  · obtain ⟨⟨a, y⟩, rfl⟩ := h.bijective_slices.2 y
    exact (hw a y).trans_ne ((hM a).gauge_ne_zero y)

/-- **Disjoint unions of halves with regular solutions.** -/
theorem SolvedHalf.exists_isSum [Nonempty α] [Nonempty N]
    {M : ∀ a, SolvedHalf ϑ (e a) (B a) (b a)} {φ : ∀ a, K a → N}
    (hφ : ∀ a, IsFrameEmbedding J J (Fin 2 → ℤˣ) (e a) f (φ a))
    (hb : Bijective fun p : Σ a, K a => φ p.1 p.2) (hA : ∀ a y, A (φ a y) = B a y)
    (hc : ∀ a y, c (φ a y) = b a y)
    (hS : ∀ a D i y, S.toFun D i (φ a y) = (P a).toFun (fun i y => D i (φ a y)) i y)
    (hS' : ∀ a D d i y, S.deriv D d i (φ a y) =
      (P a).deriv (fun i y => D i (φ a y)) (fun i y => d i (φ a y)) i y)
    {V : ∀ a, Set (K a)} (hM : ∀ a, (M a).IsRegular (P a) (V a)) :
    ∃ (L : SolvedHalf ϑ f A c) (j : ∀ a, (M a).toPiece → L.toPiece)
      (g : (Σ a, Fin (M a).places.length) ≃ Fin L.places.length),
      L.IsSum M φ j g ∧ L.IsRegular S (⋃ a, φ a '' V a) := by
  obtain ⟨L, j, h⟩ := TwistedHalf.exists_isSum (fun a => (M a).toTwistedHalf) hφ hb hA hc
  let _ : MeasurableSpace L.toPiece := borel _
  have _ : BorelSpace L.toPiece := ⟨rfl⟩
  obtain ⟨l, g, hl⟩ := Piece.exists_sigma_places h.isEmbedding fun a => (M a).places
  obtain ⟨P, C, D, D', p, w, hL⟩ := h.exists_solvedHalf hS hS' hM g hl
  exact ⟨⟨L, l, P, C, D, D', p, w⟩, j, g, hL⟩

end FurtherProofs.PropertyP
