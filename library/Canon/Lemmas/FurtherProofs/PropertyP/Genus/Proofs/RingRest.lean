/-
The rest of a ring of two pieces of a net, with their data and solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Rings
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetDegree
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetSum

/-!
# The solutions on the rest of a ring

Two pieces of a net are joined to a ring by two tubes.  The data on the two pieces are data on the
rest of the ring without the tubes, and the solutions on it are the pairs of solutions on the
pieces.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_ringRest`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Function Manifold
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N K : Type} [Fintype ϑ] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N]
  [CompactSpace N] [T2Space N] [Nonempty N] [MeasurableSpace N] [BorelSpace N]
  {o₁ : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o₁} {ht : IsTwist f.toFun pairTwist}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {M : SurfaceNeck} {Φ : ℝ × N → M.piece}
  {p : Bool → NetPiece ϑ N ℤˣ K} {T : Bool → NeckTerm f.isFrame K} {V : Set N} {r : ℝ≥0} {δ : ℝ}

/-- **The rest of a ring of two pieces** with their data.  Its solutions are the pairs of solutions
on the pieces. -/
theorem SurfaceNeck.IsCylinder.exists_ringRest (hM : M.IsCylinder Φ f.toFun)
    (hA : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hc' : ∀ y, c y * c y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y) {u : M.piece → ℍ[ℝ]}
    (hu : ∀ ⦃R : Piece (Fin 2 → ℤˣ) pairTwist⦄ ⦃τ : R → ℝ⦄
      ⦃k : OpenPartialHomeomorph (ℝ × N) R⦄, IsProductPart (Fin 2 → ℤˣ) f.toFun R.frame univ τ A k →
        Piece.IsPart (fun x => Φ (k.symm x)) ∧
          Piece.CarriesField (fun x => Φ (k.symm x)) (fun x => c (k.symm x).2) u)
    (hp : ∀ a, (p a).HasEnds f.toFun (fun s => -s) (fun _ => A) fun _ => c)
    (hpc : ∀ a, (p a).half.toPiece.IsConnected) (hcard : ∃ a, 0 < (p a).half.card)
    (hpl : ∀ a, (p a).places = [])
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (G : ℤˣ → ℝ) (hpr : ∀ a, (p a).IsRegular r (fun s => -s) (fun _ => T a) V
      (∑ s, G (-s) - (p a).half.degree δ)) :
    ∃ (X : TwistedSpace) (e : Bool → M.piece → X.toPiece) (o : NetPiece ϑ N (Bool × ℤˣ) K)
      (g : o.half.toPiece → X.toPiece) (ε : ℤˣ) (ν : (∀ a, (p a).solutions) ≃ o.solutions)
      (φ : ∀ a, (p a).slices → o.slices) (j : ∀ a, (p a).half.toPiece → o.half.toPiece),
      (∀ a, Piece.CarriesField (e a) u X.complexField ∧
        ∀ he : Piece.IsPart (e a), (M.cut he).IsConnected) ∧
      o.IsRest f.toFun (fun _ => A) (fun _ => c) (Equiv.refl _) Φ e g ε ∧ o.places = [] ∧
      o.IsRegular r Prod.snd (fun k => T (ringJoint.symm k).1) V
        (∑ k : Bool × ℤˣ, G k.2 - o.half.degree δ) ∧
      (∀ a s y, φ a ((p a).copy s y) = o.copy (ringJoint ⟨a, s⟩) y) ∧
      ∀ v, (∀ a s, o.point (ν v) (ringJoint ⟨a, s⟩) = (p a).point (v a) s) ∧
        (HasTrivialEnds o.half.toPiece.frame pairTwist o.half.time (o.value (ν v)).1 ↔
          ∀ a, HasTrivialEnds (p a).half.toPiece.frame pairTwist (p a).half.time
            ((p a).value (v a)).1) ∧
        ∃ i, (o.solved r (ν v)).IsSum (fun a => (p a).solved r (v a)) φ j i := by
  obtain ⟨O, φ, l, X, i, e, h, hJ⟩ := hM.exists_isRing f.isFrame ht hA hA' hAg hc hc' hcg hu hp hpc
    hcard
  have : Nonempty (Sheets (Bool × ℤˣ) N) := ⟨Sheets.mk (false, 1) (Classical.arbitrary N)⟩
  borelize (Sheets (Bool × ℤˣ) N)
  borelize (O.toPiece : Type)
  have hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (sheetsFrame Prod.snd f.toFun)
      (univ : Set (Sheets (Bool × ℤˣ) N)) := isLocalFrameOn_sheetsFrame f.isFrame
  have hl : IsEmpty (Σ a, Fin (p a).places.length) := ⟨fun n => absurd n.2.2 (by simp [hpl])⟩
  have : IsEmpty (Fin ([] : List (Place O.toPiece)).length) := Fin.isEmpty'
  obtain ⟨P, C, k, z, ξ, w, h1, h2, h3⟩ := NetPiece.exists_sum (σ := Prod.snd)
    (T := fun k => T (ringJoint.symm k).1) (ν := ringJoint) (χ := Sheets.mk) (l := [])
    (i := Equiv.equivOfIsEmpty _ _) h.isSum hg (isTwist_sheetsFrame ht) h.apply_copy
    (fun a n => (hl.false ⟨a, n⟩).elim) fun a => by
      simp only [Equiv.symm_apply_apply]
      exact hpr a
  obtain ⟨ε, h4⟩ := h.exists_isRest hg (n := []) (by simp) P C k z ξ w
  refine ⟨X, e, O.netPiece hg Sheets.mk P C k z ξ w, i, ε, Equiv.refl _, φ, l,
    fun a => ⟨hJ a, fun _ => h.isConnected_cut hM hpc a⟩, h4, rfl, ?_, h.apply_copy,
    fun v => ⟨h1 v, ?_, _, h3 v⟩⟩
  · have h5 : ∑ a, (∑ s, G (-s) - ((p a).half.degree δ : ℝ)) =
        ∑ k : Bool × ℤˣ, G k.2 - O.degree δ := by
      rw [h.isSum.degree_eq_sum fun a => ?_, Int.cast_sum, Finset.sum_sub_distrib,
        Fintype.sum_prod_type]
      · exact congrArg (· - _) (Finset.sum_congr rfl fun a _ => Equiv.sum_comp (Equiv.neg ℤˣ) G)
      · obtain ⟨-, -, -, ⟨ht₁, -⟩, -⟩ := hpr a
        exact isFredholm_copies (hp a).isFrameEmbedding
          ((hp a).bijective.comp (Equiv.sigmaEquivProd ℤˣ N).bijective) hδ (p a).isFrame ht₁ _
    exact h5 ▸ h2
  · refine (Piece.hasTrivialEnds_sigma_iff h.isSum.isEmbedding h.isSum.bijective
      O.contMDiff_time.continuous).trans (forall_congr' fun a => ?_)
    have h5 : (fun x => O.time (l a x)) = (p a).half.time := funext (h.isSum.time_eq a)
    have h6 : (fun i x => (z v).1 i (l a x)) = ((p a).value (v a)).1 :=
      funext₂ ((h3 v).form_eq a)
    rw [h5]
    exact iff_of_eq (congrArg _ h6)

end FurtherProofs.PropertyP
