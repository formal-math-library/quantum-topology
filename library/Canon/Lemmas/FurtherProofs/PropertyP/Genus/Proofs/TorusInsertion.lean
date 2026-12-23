/-
One insertion in the product of a torus and the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.QuietTori
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusColumns
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TubeUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LengthChange
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RegularFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionPlaces

/-!
# One insertion in the product of a torus and the plane

The charges of the solutions on the product of a torus and the plane are even, and one insertion
needs a solution of charge one.  So a single insertion in a tube around an odd torus gives zero.

## Main results

* `FurtherProofs.PropertyP.exists_forall_number_eq_zero`: an odd number of insertions.
* `FurtherProofs.PropertyP.vanishesOnTori_number`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

instance : ConnectedSpace (HalfTori 1) where
  toNonempty := ⟨slicePoint 1 0⟩
  toPreconnectedSpace := preconnectedSpace_iff_connectedComponent.2 fun y =>
    eq_univ_of_forall fun y' => by
      have : Subsingleton (rootsOfUnity 1 ℂ) := by
        rw [rootsOfUnity_one]
        infer_instance
      obtain ⟨ζ, x, rfl⟩ := isTorusUnion_slicePoint.exists_eq y
      obtain ⟨ζ', x', rfl⟩ := isTorusUnion_slicePoint.exists_eq y'
      exact isTorusUnion_slicePoint.mem_connectedComponent_iff.2 (Subsingleton.elim _ _)

/-- **An odd number of insertions** in one half gives zero on long necks, if the neck is a torus
with half translations and the trivial connection on this half has the index zero. -/
theorem exists_forall_number_eq_zero {A : HalfTori 1 → Matrix (Fin 4) (Fin 4) ℝ}
    {c : HalfTori 1 → ℍ[ℝ]} {L : TwistedHalf (slicesFrame 1) A c}
    {R : TwistedHalf (fun i y => -slicesFrame 1 i y) (fun y => -A y) c} [MeasurableSpace R.toPiece]
    [BorelSpace R.toPiece] (h0 : ∀ D, IsLinearization R.toPiece.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist) 0 D → D.toLinearMap.index = 0)
    {X₀ : TwistedSpace} {i₀ k₀} {r : ℝ} (hX₀ : L.IsUnion R X₀ i₀ k₀ r) (hX₀c : X₀.IsConnected)
    {l : List (Place L.toPiece)} (hl : IsSeparated l) {l' : List (Place R.toPiece)}
    (hl' : IsSeparated l') (hodd : Odd l'.length) :
    ∃ T₀, ∀ T ≥ T₀, ∀ (X : TwistedSpace) i k, L.IsUnion R X i k T →
      ∀ n n' : List (Place X.toPiece), List.Forall₂ (Place.IsImage i) l n →
        List.Forall₂ (Place.IsImage k) l' n' → IsSeparated (n ++ n') → number X (n ++ n') = 0 := by
  let _ : MeasurableSpace (HalfTori 1) := borel _
  have : BorelSpace (HalfTori 1) := ⟨rfl⟩
  let _ : MeasurableSpace L.toPiece := borel _
  have : BorelSpace L.toPiece := ⟨rfl⟩
  have hp := isHalfTorusUnion_halfTori (k := 1)
  obtain ⟨o, ⟨e, he, he'⟩, hff⟩ := exists_orientedFrame (isLocalFrameOn_slicesFrame 1)
  obtain rfl : e = slicesFrame 1 := hff
  obtain ⟨x, hx, hxs, -, -, hxe⟩ := exists_isQuietSystem_halfTori 1
  obtain ⟨δ, a, hS, hδ, hker, hm⟩ := hp.exists_isNeckSystem (f := ⟨_, he, he'⟩) hx hxs hxe
  obtain ⟨Ψ, hΨ, -⟩ :=
    isTorusUnion_slicePoint.exists_isColumnSystem smul_slicePoint one_pos (zero_add 1).ge
  have hL := hX₀.exists_neck_mem hX₀c
  have hR := hX₀.symm.exists_neck_mem hX₀c
  have hL1 := hX₀.preconnectedSpace hX₀c
  have hR1 := hX₀.symm.preconnectedSpace hX₀c
  obtain ⟨n₁, h₁⟩ := TwistedHalf.exists_forall_isRegularData (L := fun _ : Unit => L) hδ hS .zero
    hker hm hΨ isOpen_univ (fun _ _ _ => trivial) (fun _ => hL) (l := fun _ => l) (fun _ => hl)
    (fun _ _ _ _ _ _ => trivial) fun _ q _ => ⟨L.neck (1, slicePoint 1 0), fun _ _ => by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩
  obtain ⟨n₂, h₂⟩ := TwistedHalf.exists_forall_isRegularData_neg (R := fun _ : Unit => R)
    (isLocalFrameOn_neg_fun he) hδ hS .zero hker hm hΨ isOpen_univ (fun _ _ _ => trivial)
    (fun _ => hR) (l := fun _ => l') (fun _ => hl') (fun _ _ _ _ _ _ => trivial) fun _ q _ =>
      ⟨R.neck (1, slicePoint 1 0), fun _ _ => by
        rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩
  obtain ⟨P₁, C₁, F, b, h₁⟩ := h₁ (max n₁ n₂) (le_max_left _ _)
  obtain ⟨P₂, C₂, G, b', h₂⟩ := h₂ (max n₁ n₂) (le_max_right _ _)
  let _ := Fintype.ofFinite (rootsOfUnity 1 ℂ → ℤˣ)
  obtain ⟨T₀, h⟩ := TwistedHalf.exists_forall_number_eq_of_later hS hp.isTwist
    (fun i => (h₁ i).1 b le_rfl) (fun j => (h₂ j).1 b' le_rfl) (fun _ => hL) (fun _ => hR)
    (fun _ _ => L.hasUnionIndex_later R hδ b b') (fun i => (h₁ i).2) fun j => (h₂ j).2
  refine ⟨T₀, fun T hT X i k hU n n' hn hn' hs => ?_⟩
  obtain ⟨s, s', d, -, -, -, h⟩ := h T hT (fun _ _ => X) (fun _ _ => i) (fun _ _ => k)
    fun _ _ => ⟨hU, hX₀.isConnected hU hX₀c⟩
  have h3 : ∀ k, G () k = ∅ := fun k => Finset.eq_empty_of_forall_notMem fun z hz => by
    have h4 : (R.degree (-δ) : ℝ) = a :=
      hp.degree_neg_eq (f := ⟨_, he, he'⟩) R h0 hδ (hx.isCritical k) (hm k)
    have h5 := ((TwistedHalf.isSolutionSystem_later (b := b')).2 (h₂ ()).2 k l'.length (by
      rw [h4, Fintype.card_fin]
      ring)).1 z hz
    obtain ⟨j, hj⟩ := ((h₂ ()).1 b' le_rfl).isCountData.exists_eq_two_mul
      (p := slicePoint) ⟨isTorusUnion_slicePoint, fun ζ x i =>
        (congrArg _ (one_smul ℝ _)).trans (mfderiv_slicePoint ζ x i), smul_slicePoint⟩
      (hx.neg SliceTerm.reverse_toFun_neg) h5
    have h6 : (l'.length : ℤ) = 2 * j := by exact_mod_cast hj
    obtain ⟨r, hr⟩ := hodd
    omega
  rw [h () () n n' hn hn' hs]
  simp [h3]

/-- **One insertion in a tube around an odd torus** gives zero. -/
theorem vanishesOnTori_number : VanishesOnTori number := by
  refine isInvariant_number.vanishesOnTori fun m c s hs hc L => ?_
  intro R hL X i k T hU l p l' p' hl hp hll' hpp' hs'
  let i₁ : MeasurableSpace (torusHalf (.whole 1) m).toPiece := borel _
  have i₂ : BorelSpace (torusHalf (.whole 1) m).toPiece := ⟨rfl⟩
  have h0 := fun D hD => index_torusHalf (.whole 1) m (D := D) hD
  let _ : MeasurableSpace R.toPiece := i₁
  have : BorelSpace R.toPiece := i₂
  have hz {Y : Piece (Fin 2 → ℤˣ) pairTwist} {U : Set Y} {l : List (Place Y)}
      (hl : ∀ q ∈ l, q.region ⊆ U) : ∀ q ∈ l, q.zeros ⊆ U := fun q hq x hx => hl q hq hx.1
  have hp : ∀ q ∈ [p], q.region ⊆ {x | R.neckTime x < 1} := by simpa using hp
  have hpp' : List.Forall₂ (Place.IsImage k) [p] [p'] := .cons hpp' .nil
  have hX := hL X i k T hU
  obtain ⟨hls, hps⟩ := (hU.isSeparated_append_iff (hz hl) (hz hp) hll' hpp').1 hs'
  obtain ⟨T₀, h⟩ := exists_forall_number_eq_zero (R := R) h0 hU hX hls hps odd_one
  obtain ⟨X', i', k', hU'⟩ := L.exists_isUnion R (le_max_right T₀ 1)
  obtain ⟨n, n', hn, hn'⟩ := hU'.exists_places hl hp
  obtain ⟨ε, hε⟩ := hU'.exists_forall_number_eq isInvariant_number (hL _ _ _ _ hU') hU
  have hs := (hU'.isSeparated_append_iff (hz hl) (hz hp) hn hn').2 ⟨hls, hps⟩
  rw [hε l [p] n n' l' [p'] (hz hl) (hz hp) hn hn' hll' hpp' hs,
    h _ (le_max_left _ _) X' i' k' hU' n n' hn hn' hs, mul_zero]

end FurtherProofs.PropertyP
