/-
The number of solutions on a space with a stretched metric.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Invariance

/-!
# The number of solutions and stretched frames

If the metric of a twisted space is changed in a compact part, then the number of solutions changes
by a sign at most.  There is no sign if the complex structure on forms stays the same and the matrix
between the frames is positive definite at each point, as for a neck which is made longer.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPart.number_eq`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Two frames which are positive in a third one are equal if they are rotations of each other. -/
theorem eq_of_posDef_frameMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {e f g : Fin 4 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (hg : IsLocalFrameOn I E ∞ g univ) {x : M}
    (h : (frameMatrix he f x).PosDef) (h' : (frameMatrix he g x).PosDef)
    (hr : frameMatrix hg f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (i : Fin 4) :
    f i x = g i x := by
  have h1 : frameMatrix he f x = frameMatrix he g x := by
    have hs : ∀ {A : Matrix (Fin 4) (Fin 4) ℝ}, A.PosDef → Aᵀ = A := fun hA => by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    refine eq_of_posDef_of_mul_self_eq h h' ?_
    have h2 : (frameMatrix hg f x)ᵀ * frameMatrix hg f x = 1 :=
      (Matrix.mem_orthogonalGroup_iff' _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hr).1
    calc frameMatrix he f x * frameMatrix he f x
        = (frameMatrix he f x)ᵀ * frameMatrix he f x := by rw [hs h]
      _ = frameMatrix he g x * frameMatrix he g x := by
        rw [← frameMatrix_mul he hg, Matrix.transpose_mul, mul_assoc,
          ← mul_assoc (frameMatrix hg f x)ᵀ, h2, one_mul, hs h']
  rw [← sum_frameMatrix_smul he f i x, h1, sum_frameMatrix_smul he g i x]

/-- **The number of solutions on a stretched space**: let two twisted spaces be the same with the
same complex structure on forms, so that the matrix between the frames is positive definite at each
point and `1` outside of a compact set.  Then the numbers of solutions agree. -/
theorem Piece.IsPart.number_eq {X Y : TwistedSpace} {F : X.toPiece → Y.toPiece}
    (hX : X.IsConnected) (hF : Piece.IsPart F) (hs : Function.Surjective F)
    (hK : ∃ K, IsCompact K ∧ ∀ x ∉ K, ∀ i,
      mfderiv (𝓡 4) (𝓡 4) F x (X.toPiece.frame i x) = Y.toPiece.frame i (F x))
    (hP : ∀ x, ∃ P : Matrix (Fin 4) (Fin 4) ℝ, P.PosDef ∧ ∀ i,
      mfderiv (𝓡 4) (𝓡 4) F x (X.toPiece.frame i x) = ∑ j, P i j • Y.toPiece.frame j (F x))
    (hc : ∀ x : X, Y.complexField (F x) = X.complexField x) {l : List (Place X.toPiece)}
    {l' : List (Place Y.toPiece)} (hl : IsSeparated l) (hll : List.Forall₂ (Place.IsImage F) l l') :
    number Y l' = number X l := by
  obtain ⟨φ, e', hφ, h, he', ht', hmat⟩ := hF.exists_isFrameDiffeo hs
  obtain ⟨K, hK, hFK⟩ := hK
  have hpos : ∀ x, (frameMatrix X.isLocalFrameOn e' x).PosDef := fun x => by
    obtain ⟨P, hP, hP'⟩ := hP x
    rw [← Matrix.inv_eq_right_inv (hmat x P hP')]
    exact hP.inv
  have hone : ∀ x ∉ K, frameMatrix X.isLocalFrameOn e' x = 1 := fun x hx => by
    rw [← hmat x 1 fun i => (hFK x hx i).trans (by simp [Matrix.one_apply]), one_mul]
  obtain ⟨g, hg, hgt, r, hr, hgr, hgp, hrot, hnum⟩ := exists_forall_number_reframe_eq hX he' ht' hK
    (fun x hx => (hone x hx).symm ▸ one_mem _) fun x => (hpos x).det_pos
  obtain rfl : e' = g := funext fun i => funext fun x =>
    eq_of_posDef_frameMatrix X.isLocalFrameOn hg (hpos x) (hgp x) (hrot x) i
  have hY : Y.IsConnected := (hF.isConnected_iff hs).1 hX
  have hl' : IsSeparated l' := (IsSeparated.of_isImage hF hll).1 hl
  have hll' : List.Forall₂
      (Place.IsImage (X := (X.reframe hg hgt hr hgr).toPiece) (Y := Y.toPiece) φ)
      (l.map Place.reframe) l' := List.forall₂_map_left_iff.2 (hll.imp fun p p' hp =>
    ⟨hp.region_eq.trans (image_congr fun x _ => (hφ x).symm), fun x hx =>
      (congrArg p'.toFun (hφ x)).trans (hp.apply_eq x hx)⟩)
  by_cases hind : X.HasIndex (2 * l.length)
  · obtain ⟨hZ, hn⟩ := hnum hl hind
    rw [← hn]
    exact IsFrameDiffeo.number_eq (X := X.reframe hg hgt hr hgr) h hX hY
      (fun x => (congrArg Y.complexField (hφ x)).trans (hc x)) (List.pairwise_map.2 hl) hl' hll'
      (by rwa [List.length_map])
  · obtain ⟨ε, hε⟩ := isInvariant_number.part hX hF hs ⟨K, hK, fun x hx => ⟨1, one_mem _, fun i =>
      (hFK x hx i).trans (by simp [Matrix.one_apply])⟩⟩
    rw [hε l l' hl hll, number_eq_zero fun A₀ h1 h2 => hind ⟨A₀, h1, h2⟩, mul_zero]

end FurtherProofs.PropertyP
