/-
The model of the holonomy of a braid word is the braid representation of the
Knizhnik–Zamolodchikov associator, written on the edges.
-/
import Canon.Lemmas.Kontsevich.Plat.WordModel
import Canon.Lemmas.StrandChord.BraidRepSymbol
import Canon.Lemmas.StrandChord.ChordSumBelow
import Canon.StrandChord.KZAssociator

/-!
# The model of the holonomy of a braid word and the braid representation

The braid representation `StrandChord.braidRep` of the Knizhnik–Zamolodchikov associator sends the
braid of a word to a pair whose first part is an element of the completed algebra of chord
diagrams on the places on top of the word.  Replacing each of these places by the edge that sits
there gives the model `Kontsevich.Plat.wordModel` of the holonomy of the word.

## Main results

* `Kontsevich.Plat.pull_letter`: the factor `StrandChord.BraidRep.letter` of a letter, written on
  the edges, is `Kontsevich.Plat.letterModel`.
* `Kontsevich.Plat.wordModel_eq`: the product formula on the edges.
* `Kontsevich.Plat.regularised_wordModel_eq`: the same between the regularising factors.
* `Kontsevich.Plat.expS_regGen_one`: the regularising factor of the places as the exponential of
  a combination of the sums `StrandChord.CompletedChordAlgebra.chordSum`.
-/

open StrandChord StrandChord.ChordAlgebra StrandChord.CompletedChordAlgebra KZAssociator Braid

noncomputable section

namespace Kontsevich

namespace Plat

variable {N : ℕ}

/-- The Knizhnik–Zamolodchikov associator is the ratio of the two normalised solutions for the
scaled chords of the first two and of the last two of three strands. -/
theorem kzAssociator_eq_kzPhi_kzScalar :
    kzAssociator =
      kzPhi (chordPart ℂ kzScalar (0 : Fin 3) 1) (chordPart ℂ kzScalar 1 2) := by
  unfold kzAssociator evalChords
  exact KZAssociator.map_lift_phi (chordPart ℂ kzScalar (0 : Fin 3) 1)
    (chordPart ℂ kzScalar 1 2) _

/-- A permutation of the strands moves a scaled chord to the scaled chord of the images. -/
theorem mapPart_pull_perm_chordPart (ρ : Equiv.Perm (Fin N)) (c : ℂ) {i j : Fin N} (h : i ≠ j) :
    mapPart (ChordAlgebra.pull ℂ fun e => some (ρ.symm e))
        (ChordAlgebra.pull_mem_degreePart ℂ _) 1 (chordPart ℂ c i j) =
      chordPart ℂ c (ρ i) (ρ j) := by
  apply Subtype.ext
  rw [coe_mapPart, coe_chordPart, coe_chordPart, map_smul, ChordAlgebra.pull_perm_of_chord ℂ ρ h]

/-- A permutation of the strands moves the sum `C_j` of a placement to that of the composed
placement. -/
theorem mapPart_pull_perm_edgeChordSum (ρ σ : Equiv.Perm (Fin N)) (j : Fin N) :
    mapPart (ChordAlgebra.pull ℂ fun e => some (ρ.symm e))
        (ChordAlgebra.pull_mem_degreePart ℂ _) 1 (edgeChordSum σ j) =
      edgeChordSum (ρ * σ) j := by
  apply Subtype.ext
  rw [coe_mapPart, coe_edgeChordSum, coe_edgeChordSum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : σ i ≠ σ j := fun h => (mem_filter_lt.1 hi).ne (σ.injective h)
  have := congrArg Subtype.val (mapPart_pull_perm_chordPart ρ kzScalar hij)
  rw [coe_mapPart] at this
  exact this

/-- The places over the first of the three strands of the cabling of the letter `p`: those
before the lower place. -/
theorem filter_cab_zero (p : Fin (N - 1)) :
    Finset.univ.filter (fun a : Fin N => BraidRep.cab N p.val a = some 0) =
      Finset.univ.filter (· < lowerPlace p) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, lowerPlace]
  unfold BraidRep.cab
  split_ifs with h1 h2 h3
  · simp [h1]
  · simp [h1]
  · simp [h1]
  · simp [h1]

/-- The lower place of the letter `p` is the only one over the second of the three strands of
its cabling. -/
theorem filter_cab_one (p : Fin (N - 1)) :
    Finset.univ.filter (fun a : Fin N => BraidRep.cab N p.val a = some 1) = {lowerPlace p} := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
    lowerPlace]
  unfold BraidRep.cab
  split_ifs with h1 h2 h3
  · simp; omega
  · simp [h2]
  · simp; omega
  · simp [h2]

/-- The upper place of the letter `p` is the only one over the third of the three strands of
its cabling. -/
theorem filter_cab_two (p : Fin (N - 1)) :
    Finset.univ.filter (fun a : Fin N => BraidRep.cab N p.val a = some 2) = {upperPlace p} := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
    upperPlace]
  unfold BraidRep.cab
  split_ifs with h1 h2 h3
  · simp; omega
  · simp; omega
  · simp [h3]
  · simp [h3]

/-- The associator cabled on the places of the letter `p`: `Φ(C_p, B)` on the places. -/
theorem pull_cab_kzAssociator (p : Fin (N - 1)) :
    pull ℂ (BraidRep.cab N p.val) kzAssociator =
      kzPhi (edgeChordSum 1 (lowerPlace p)) (edgePairChord 1 p) := by
  rw [kzAssociator_eq_kzPhi_kzScalar, pull_kzPhi_chordPart _ kzScalar (by decide) (by decide)
    (filter_cab_zero p) (filter_cab_one p) (filter_cab_one p) (filter_cab_two p)]
  simp only [Finset.sum_singleton]
  rfl

/-- The inverse of the associator cabled on the places of the letter `p`: `Φ(B, C_p)` on the
places. -/
theorem pull_cab_permute_kzAssociator (p : Fin (N - 1)) :
    pull ℂ (BraidRep.cab N p.val) (permute ℂ (Equiv.swap 0 2) kzAssociator) =
      kzPhi (edgePairChord 1 p) (edgeChordSum 1 (lowerPlace p)) := by
  rw [kzAssociator_eq_kzPhi_kzScalar, permute_swap_zero_two_kzPhi_chordPart,
    pull_kzPhi_chordPart _ kzScalar (by decide) (by decide)
    (filter_cab_one p) (filter_cab_two p) (filter_cab_zero p) (filter_cab_one p)]
  simp only [Finset.sum_singleton]
  rfl

/-- A permutation of the strands moves the chord of a letter of a placement to that of the
composed placement. -/
theorem mapPart_pull_perm_edgePairChord (ρ σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) :
    mapPart (ChordAlgebra.pull ℂ fun e => some (ρ.symm e))
        (ChordAlgebra.pull_mem_degreePart ℂ _) 1 (edgePairChord σ p) =
      edgePairChord (ρ * σ) p :=
  mapPart_pull_perm_chordPart ρ kzScalar (σ.injective.ne (lowerPlace_ne_upperPlace p))

/-- The element `R` of the two places of a letter and its inverse are the exponential series of
the scaled chord of the two places at `π i` and at `-π i`. -/
theorem rMatrix_val_eq_expS_edgePairChord (p : Fin (N - 1)) (b : Bool) :
    (if b then (rMatrix ℂ (lowerPlace p) (upperPlace p)).val
      else ((rMatrix ℂ (lowerPlace p) (upperPlace p))⁻¹ :
        (CompletedChordAlgebra ℂ (Fin N))ˣ).val) =
      expS (edgePairChord 1 p)
        (if b then (Real.pi : ℂ) * Complex.I else -((Real.pi : ℂ) * Complex.I)) := by
  have h : (Real.pi : ℂ) * Complex.I * kzScalar = 2⁻¹ := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    unfold kzScalar
    field_simp [Complex.I_ne_zero]
  have e : (rMatrix ℂ (lowerPlace p) (upperPlace p)).val =
      expS (edgePairChord 1 p) ((Real.pi : ℂ) * Complex.I) :=
    rMatrix_val_eq_expS h _ _
  cases b with
  | true => exact e
  | false =>
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [e]
    exact expS_mul_neg _ _

/-- The factor of a letter in the braid representation of the Knizhnik–Zamolodchikov associator,
written on the edges, is the model of the letter: the places are replaced by the edges of the
placement above the letter. -/
theorem pull_letter (σ : Equiv.Perm (Fin N)) (p : Fin (N - 1)) (b : Bool) :
    pull ℂ (fun e => some ((σ * BraidGroup.adjSwap N p).symm e))
        (BraidRep.letter ℂ kzAssociator N p b) =
      letterModel σ p b := by
  have hs : (fun c => (some ((σ * BraidGroup.adjSwap N p).symm c)).bind fun a =>
      some ((BraidGroup.adjSwap N p).symm a)) = fun e => some (σ.symm e) := by
    funext c
    show some ((BraidGroup.adjSwap N p).symm ((σ * BraidGroup.adjSwap N p).symm c)) = _
    congr 1
    rw [← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def, ← Equiv.Perm.mul_apply,
      ← mul_inv_rev, mul_adjSwap_mul_adjSwap]
  unfold BraidRep.letter letterModel
  rw [map_mul, map_mul]
  congr 1
  · congr 1
    · rw [pull_cab_permute_kzAssociator, pull_kzPhi, mapPart_pull_perm_edgePairChord,
        mapPart_pull_perm_edgeChordSum, mul_one, edgePairChord_mul_adjSwap]
    · refine (congrArg _ (rMatrix_val_eq_expS_edgePairChord p b)).trans ?_
      rw [pull_expS, mapPart_pull_perm_edgePairChord, mul_one, edgePairChord_mul_adjSwap]
  · unfold permute
    rw [CompletedChordAlgebra.pull_pull, hs, pull_cab_kzAssociator, pull_kzPhi,
      mapPart_pull_perm_edgeChordSum, mapPart_pull_perm_edgePairChord, mul_one]

/-- **The product formula on the edges.**  The model of the holonomy of a braid word is the
part in the completed algebra of the braid representation of the Knizhnik–Zamolodchikov
associator on the braid of the word, the places on top of the word being replaced by the edges
at these places. -/
theorem wordModel_eq (h : IsAssociator ℂ kzAssociator) (W : List (Fin (N - 1) × Bool)) :
    wordModel W = pull ℂ (fun e => some ((strandPerm W).symm e))
      (braidRep h N (BraidGroup.mk N (FreeGroup.mk W))).left.val := by
  induction W with
  | nil =>
    rw [BraidGroup.mk_mk_nil, map_one]
    exact (map_one _).symm
  | cons a W ih =>
    obtain ⟨p, b⟩ := a
    have hs : (fun c => (some ((strandPerm W * BraidGroup.adjSwap N p).symm c)).bind fun a =>
        some ((BraidGroup.adjSwap N p).symm a)) = fun e => some ((strandPerm W).symm e) := by
      funext c
      show some ((BraidGroup.adjSwap N p).symm
        ((strandPerm W * BraidGroup.adjSwap N p).symm c)) = _
      congr 1
      rw [← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def,
        ← Equiv.Perm.mul_apply, ← mul_inv_rev, mul_adjSwap_mul_adjSwap]
    rw [BraidRep.val_left_braidRep_mk_cons]
    show letterModel (strandPerm W) p b * wordModel W =
      CompletedChordAlgebra.pull ℂ
        (fun e => some ((strandPerm W * BraidGroup.adjSwap N p).symm e)) _
    rw [map_mul, pull_letter, ih]
    refine congrArg (letterModel (strandPerm W) p b * ·) ?_
    unfold permute
    rw [CompletedChordAlgebra.pull_pull, hs]

/-- A permutation of the strands moves the generator of the regularising factors of a placement
to that of the composed placement. -/
theorem mapPart_pull_perm_regGen (ρ σ : Equiv.Perm (Fin N)) :
    mapPart (ChordAlgebra.pull ℂ fun e => some (ρ.symm e))
        (ChordAlgebra.pull_mem_degreePart ℂ _) 1 (regGen σ) =
      regGen (ρ * σ) := by
  apply Subtype.ext
  rw [coe_mapPart]
  unfold regGen
  rw [Submodule.coe_sum, Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Submodule.coe_smul, Submodule.coe_smul, map_smul, ← mapPart_pull_perm_edgeChordSum ρ σ j,
    coe_mapPart]

/-- **The regularised product formula.**  The model of the holonomy of a braid word between the
regularising factors of the placements above and below it is, on the edges, the part in the
completed algebra of the braid representation of the Knizhnik–Zamolodchikov associator between
the regularising factor of the places and its inverse, permuted by the permutation of the
braid. -/
theorem regularised_wordModel_eq (h : IsAssociator ℂ kzAssociator)
    (W : List (Fin (N - 1) × Bool)) (s : ℂ) :
    expS (regGen (strandPerm W)) s * wordModel W * expS (regGen 1) (-s) =
      CompletedChordAlgebra.pull ℂ
        (fun e => some (BraidGroup.toPerm N (BraidGroup.mk N (FreeGroup.mk W)) e))
        (expS (regGen 1) s * (braidRep h N (BraidGroup.mk N (FreeGroup.mk W))).left.val *
          permute ℂ (BraidGroup.toPerm N (BraidGroup.mk N (FreeGroup.mk W)))
            (expS (regGen 1) (-s))) := by
  have hτ : BraidGroup.toPerm N (BraidGroup.mk N (FreeGroup.mk W)) = (strandPerm W).symm := by
    rw [strandPerm_eq_toPerm_inv]
    rfl
  have hs : (fun c => (some ((strandPerm W).symm c)).bind fun a =>
      some (((strandPerm W).symm).symm a)) = some := by
    funext c
    show some (((strandPerm W).symm).symm ((strandPerm W).symm c)) = _
    rw [Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [hτ, map_mul, map_mul, ← wordModel_eq, pull_expS, mapPart_pull_perm_regGen, mul_one]
  refine congrArg (expS (regGen (strandPerm W)) s * wordModel W * ·) ?_
  unfold permute
  rw [CompletedChordAlgebra.pull_pull, hs, CompletedChordAlgebra.pull_some]

/-- The regularising factor of the places is the exponential of a combination of the sums of
the chords from the places below a place to this place. -/
theorem expS_regGen_one (s : ℂ) :
    expS (regGen (1 : Equiv.Perm (Fin N))) s =
      GradedCompletion.exp (∑ j : Fin N,
        (((N - 1 - j.val : ℕ) : ℂ) * kzScalar * s) • CompletedChordAlgebra.chordSum ℂ j) := by
  rw [expS_eq_exp]
  congr 1
  refine GradedCompletion.ext fun d => ?_
  rw [map_smul, GradedCompletion.component_ofHomogeneous, component_sum_smul_chordSum]
  by_cases hd : d = 1
  · rw [if_pos hd, if_pos hd]
    unfold regGen
    rw [Submodule.coe_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.coe_smul, coe_edgeChordSum, ChordAlgebra.chordSum, Finset.smul_sum,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coe_chordPart, smul_smul, smul_smul]
    congr 1
    ring
  · rw [if_neg hd, if_neg hd, smul_zero]

end Plat

end Kontsevich
