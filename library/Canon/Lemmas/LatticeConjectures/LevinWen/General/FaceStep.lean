import Canon.Lemmas.LatticeConjectures.LevinWen.General.Descent
import Canon.Lemmas.LatticeConjectures.LevinWen.General.FaceMove

/-!
# The face move of the descent

An operator that absorbs the plaquette operator of a face carries the label of an edge that has
the face on one side only to the vacuum, and changes no label away from the face.

## Main results

* `LatticeConjectures.LevinWenNet.regionLabel_flip_of_loopNet_ne_zero`
* `LatticeConjectures.LevinWenNet.exists_mulVec_eq_of_face`
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB Matrix

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {dir : E → D}

/-- A non-zero entry of a loop operator has a bond at every dart of the region that fits. -/
theorem exists_bondFits_of_loopNet_ne_zero (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
    {W : Finset V} {gl : Finset D} {σ : D → M} {y' y : V → State T}
    (h : loopNet T Γ dir W gl σ y' y ≠ 0) :
    (∀ v, v ∉ W → y' v = y v) ∧ ∃ g : D → Bond T, (∀ d ∈ gl, g (Γ.flip d) = g d) ∧
      ∀ d, Γ.vert d ∈ W → BondFits Γ dir σ (g d) (y' (Γ.vert d)) (y (Γ.vert d)) d := by
  simp only [loopNet_eq_sum, Matrix.sum_apply] at h
  obtain ⟨β, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [net, Matrix.of_apply] at h
  split_ifs at h with hW
  · refine ⟨hW, ?_⟩
    obtain ⟨g, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at h with hg
    · exact ⟨g, hg.1, fun d hd => bondFits_of_term_ne_zero hb hΓ h hd⟩
    · exact absurd rfl h
  · exact absurd rfl h

/-- The two ends of a glued edge show one label after a loop operator. -/
theorem regionLabel_flip_of_loopNet_ne_zero (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
    {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) {σ : D → M} {y' y : V → State T}
    (h : loopNet T Γ dir W gl σ y' y ≠ 0) {d : D} (hd : d ∈ gl) :
    regionLabel T Γ dir y' (Γ.flip d) = regionLabel T Γ dir y' d := by
  obtain ⟨-, g, hg, hfit⟩ := exists_bondFits_of_loopNet_ne_zero hb hΓ h
  have h1 := (hfit d (hR.vert_mem d hd)).2.2.2.2
  have h2 := (hfit _ (hR.vert_mem _ (hR.flip_mem d hd))).2.2.2.2
  rw [hg d hd] at h2
  exact h2.symm.trans h1

variable [DecidableEq F]

/-- A string round one face keeps the labels at the darts away from the face. -/
theorem regionLabel_eq_of_loopNet_faceLabel_ne_zero (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
    {W : Finset V} {gl : Finset D} {p : F} {s : M} {y' y : V → State T}
    (h : loopNet T Γ dir W gl (faceLabel T Γ p s) y' y ≠ 0) {e : D} (he : Γ.vert e ∈ W)
    (h1 : Γ.face e ≠ p) (h2 : Γ.face (Γ.flip e) ≠ p) :
    regionLabel T Γ dir y' e = regionLabel T Γ dir y e := by
  obtain ⟨-, g, -, hfit⟩ := exists_bondFits_of_loopNet_ne_zero hb hΓ h
  obtain ⟨f1, f2, f3, f4, f5⟩ := hfit e he
  have hl : ∀ c, c = e ∨ c = Γ.rot.symm e → faceLabel T Γ p s c = T.one := by
    rintro c (rfl | rfl)
    · exact if_neg h1
    · rw [faceLabel, if_neg (by rwa [face_rot_symm])]
  have hc : (leftCorner Γ dir e = e ∨ leftCorner Γ dir e = Γ.rot.symm e) ∧
      (rightCorner Γ dir e = e ∨ rightCorner Γ dir e = Γ.rot.symm e) := by
    unfold leftCorner rightCorner
    split_ifs <;> simp
  rw [hl _ hc.1] at f1
  rw [hl _ hc.2, dual_vacuum] at f2
  clear hl hc
  generalize g e = b at f1 f2 f3 f4 f5
  obtain ⟨⟨p₁, a, mid, φ⟩, ⟨a', q₁, z, ψ⟩⟩ := b
  dsimp only at f1 f2 f3 f4 f5
  subst f1 f2 f4
  change stateLabel Γ dir (y' (Γ.vert e)) e = stateLabel Γ dir (y (Γ.vert e)) e
  rw [← f3, ← f5, T.vacuum_left _ _ φ]
  exact (T.vacuum_right _ _ ψ).symm

/-- An operator that absorbs the plaquette operator of the face `p` carries an edge with `p` on
one side only to the vacuum. -/
theorem exists_mulVec_eq_of_face (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent)
    {K : Bond T → Bond T → State T → State T → Bond T → ℂ} (hK : IsNormalisedGauge T K)
    {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) {p : F}
    (hp : ∀ d, Γ.face d = p → d ∈ gl) {P : Matrix (V → State T) (V → State T) ℂ}
    (hP : P * netPlaquette T Γ dir W gl p = P) {d : D} (hd : Γ.face d = p)
    (hsep : Γ.face (Γ.flip d) ≠ p) (y : V → State T) :
    ∃ v : (V → State T) → ℂ, P.mulVec (Pi.single y 1) = P.mulVec v ∧
      ∀ z, v z ≠ 0 → regionLabel T Γ dir z d = T.one ∧
        (∀ e, Γ.vert e ∈ W → Γ.face e ≠ p → Γ.face (Γ.flip e) ≠ p →
          regionLabel T Γ dir z e = regionLabel T Γ dir y e) ∧
        ∀ w ∉ W, z w = y w := by
  have hsep' : ∀ o, o = d ∨ o = Γ.flip d → Γ.face o ≠ Γ.face (Γ.flip o) ∧
      (Γ.face o = p ∨ Γ.face (Γ.flip o) = p) := by
    rintro o (rfl | rfl)
    · exact ⟨fun h => hsep (h.symm.trans hd), Or.inl hd⟩
    · rw [Γ.flip_flip]
      exact ⟨fun h => hsep (h.trans hd), Or.inr hd⟩
  obtain ⟨o, hod, hout⟩ : ∃ o, (o = d ∨ o = Γ.flip d) ∧ dir (Γ.edge o) = o := by
    by_cases h : dir (Γ.edge d) = d
    · exact ⟨d, Or.inl rfl, h⟩
    · exact ⟨Γ.flip d, Or.inr rfl, by rw [Γ.edge_flip_apply, hb.dir_edge_eq_flip h]⟩
  obtain ⟨hne, hside⟩ := hsep' o hod
  have hdgl : d ∈ gl := hp d hd
  have ho : o ∈ gl := by
    rcases hod with rfl | rfl
    exacts [hdgl, hR.flip_mem d hdgl]
  let a := regionLabel T Γ dir y o
  let L := loopNet T Γ dir W gl (faceLabel T Γ p (if Γ.face o = p then T.dual a else a))
  refine ⟨(T.qdim a : ℂ) • (labelProj T Γ dir o T.one * L).mulVec (Pi.single y 1), ?_, ?_⟩
  · have ha : (T.qdim a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (T.qdim_pos a).ne'
    have hy : (labelProj T Γ dir o a).mulVec (Pi.single y 1) = Pi.single y 1 := by
      funext z
      rw [labelProj, Matrix.mulVec_diagonal]
      by_cases hz : z = y
      · subst hz
        simp [a, regionLabel]
      · simp [hz]
    have key : P * labelProj T Γ dir o a =
        (T.qdim a : ℂ) • (P * (labelProj T Γ dir o T.one * L) * labelProj T Γ dir o a) := by
      have h1 := netPlaquette_mul_labelProj_mul_loopNet hb hΓ hK hR hp hout ho hne hside a
      have h2 : P * netPlaquette T Γ dir W gl p * (labelProj T Γ dir o T.one * L *
          labelProj T Γ dir o a) =
            (T.qdim a : ℂ)⁻¹ • (P * netPlaquette T Γ dir W gl p * labelProj T Γ dir o a) := by
        rw [mul_assoc P, mul_assoc P, ← Matrix.mul_smul, ← h1]
        simp only [L, mul_assoc]
      rw [hP] at h2
      rw [mul_assoc P, h2, smul_smul, mul_inv_cancel₀ ha, one_smul]
    conv_lhs => rw [← hy, Matrix.mulVec_mulVec, key]
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  · intro z hz
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, labelProj, Matrix.diagonal_mul] at hz
    obtain ⟨-, hz⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨hlab, hL⟩ := mul_ne_zero_iff.1 hz
    have hzo : regionLabel T Γ dir z o = T.one := by simpa [regionLabel] using hlab
    obtain ⟨hW, -⟩ := exists_bondFits_of_loopNet_ne_zero hb hΓ hL
    refine ⟨?_, fun e he h1 h2 => regionLabel_eq_of_loopNet_faceLabel_ne_zero hb hΓ hL he h1 h2,
      hW⟩
    rcases hod with rfl | rfl
    · exact hzo
    · rw [← regionLabel_flip_of_loopNet_ne_zero hb hΓ hR hL hdgl]
      exact hzo

end LatticeConjectures.LevinWenNet
