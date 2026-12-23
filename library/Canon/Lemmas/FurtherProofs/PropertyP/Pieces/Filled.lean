/-
Two pieces are glued along a common open part on which their frames belong to one spin structure.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Filling
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Glue
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Reframe

/-!
# Filling the ends of a piece

If a piece `W` fills the ends of a piece `V` which are not torus ends, the two are glued.  Their
frames need to belong to the same spin structure only.

## Main definitions

* `FurtherProofs.PropertyP.SpinTurn.target T`: the piece with the frame that `T` changes into the
  old one.

## Main results

* `FurtherProofs.PropertyP.Piece.IsFilling.exists_piece`: the two pieces as parts of one.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type} [Group G] {q : G → ℍ[ℝ]}

namespace SpinTurn

variable {X Y Z : Piece G q} (T : SpinTurn X)

/-- The piece `X` with the frame that `T` changes into the frame of `X`.  So the old frame is written
in the new one with the matrix of `T`, and the identity is a turn by `T` from `X` to this piece
(`isTurn_target`).  The new frame is the old one changed by the inverse matrix; it is not
`SpinTurn.frame T`. -/
def target : Piece G q :=
  X.reframe (e := fun i x => ∑ j, (T.matrix x)⁻¹ i j • X.frame j x)
    (isLocalFrameOn_sum_smul X.isLocalFrameOn (fun i j x => contMDiffAt_inv_apply
      (fun i j => T.contMDiff_matrix i j x) (T.det_matrix_ne_zero x) i j) fun x => by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact inv_pos.2 (T.det_matrix_pos x)).1
    ⟨X.isTwist.contMDiff_smul, X.isTwist.eq_one_of_smul_eq, fun g i x => by
      rw [map_sum, T.matrix_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [_root_.map_smul, X.isTwist.mfderiv_smul],
    X.isTwist.norm_eq_one, X.isTwist.mul⟩

theorem isTurn_target : T.IsTurn (Y := T.target) (id : X → X) := fun i x => by
  have h := sum_smul_sum_smul (T.matrix x) (T.matrix x)⁻¹ (fun j => X.frame j x) i
  rw [Matrix.mul_nonsing_inv _ (T.det_matrix_ne_zero x).isUnit] at h
  refine (congrArg (fun B => B (X.frame i x)) (mfderiv_id (M := X))).trans (Eq.trans ?_ h.symm)
  simp [Matrix.one_apply]

variable {T} in
theorem IsTurn.comp_isEmbedding {f : X → Y} (hT : T.IsTurn f) (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f)
    {l : Y → Z} (hl : Piece.IsEmbedding l) : T.IsTurn (l ∘ f) := fun i x => by
  rw [mfderiv_comp_apply x ((hl.contMDiff _).mdifferentiableAt (by simp))
    ((hf _).mdifferentiableAt (by simp)), hT, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [_root_.map_smul, hl.mfderiv_frame]
    rfl

/-- A change of the frame on an open subset extends if the homotopy is constant near its
complement. -/
theorem exists_extension {U : Opens X} {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U}
    (T : SpinTurn (X.restrict U hU)) {u v : X → ℍ[ℝ]} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u)
    (hu1 : ∀ x, ‖u x‖ = 1) (huG : ∀ (g : G) x, u (g • x) = u x)
    (hv : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ x, ‖v x‖ = 1)
    (hvG : ∀ (g : G) x, v (g • x) = v x) (hl : ∀ x (hx : x ∈ U), u x = T.left ⟨x, hx⟩)
    (hr : ∀ x (hx : x ∈ U), v x = T.right ⟨x, hx⟩)
    (hp : ∀ᶠ x in 𝓝ˢ (U : Set X)ᶜ, ∀ (hx : x ∈ U) t, T.path (t, ⟨x, hx⟩) = 1) :
    ∃ S : SpinTurn X, S.left = u ∧ S.right = v ∧
      ∀ x (hx : x ∈ U), S.matrix x = T.matrix ⟨x, hx⟩ := by
  classical
  let P : ℝ × X → Matrix (Fin 4) (Fin 4) ℝ := fun p =>
    if h : p.2 ∈ U then T.path (p.1, ⟨p.2, h⟩) else 1
  have hP : ∀ t x (hx : x ∈ U), P (t, x) = T.path (t, ⟨x, hx⟩) := fun t x hx => dif_pos hx
  have hP' : ∀ t x, x ∉ U → P (t, x) = 1 := fun t x hx => dif_neg hx
  have hUc : ∀ (a : G) (x : X), a • x ∈ U → x ∈ U := fun a x hx => by simpa using hU a⁻¹ _ hx
  let S : SpinTurn X :=
    { left := u
      right := v
      path := P
      contMDiff_left := hu
      contMDiff_right := hv
      contMDiff_path := fun i j ⟨t, x⟩ => by
        by_cases hx : x ∈ U
        · have h1 : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 4)) (𝓘(ℝ).prod (𝓡 4)) ∞
              (Prod.map (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
                (fun x : X.restrict U hU => Subtype.val (p := (· ∈ U)) x)) (t, ⟨x, hx⟩) :=
            ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap
              ((Piece.isEmbedding_val U hU).isLocalDiffeomorph ⟨x, hx⟩)
          exact h1.contMDiffAt_comp_iff.1 (((T.contMDiff_path i j).congr fun p =>
            congrArg (fun A => A i j) (hP p.1 p.2.1 p.2.2)).contMDiffAt)
        · refine (contMDiffAt_const (c := (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)).congr_of_eventuallyEq
            ?_
          filter_upwards [continuous_snd.continuousAt.eventually
            (hp.filter_mono (nhds_le_nhdsSet hx))] with p hp
          by_cases h1 : p.2 ∈ U
          · exact congrArg (fun A => A i j) ((hP p.1 p.2 h1).trans (hp h1 _))
          · exact congrArg (fun A => A i j) (hP' p.1 p.2 h1)
      norm_left := hu1
      norm_right := hv1
      det_ne_zero := fun ⟨t, x⟩ => by
        by_cases hx : x ∈ U
        · rw [hP t x hx]
          exact T.det_ne_zero _
        · rw [hP' t x hx, Matrix.det_one]
          exact one_ne_zero
      left_smul := huG
      right_smul := hvG
      path_smul := fun g t x => by
        by_cases hx : x ∈ U
        · rw [hP t x hx, hP t _ (hU g x hx)]
          exact T.path_smul g t ⟨x, hx⟩
        · rw [hP' t x hx, hP' t _ fun h => hx (hUc g x h)]
      path_zero := fun x => by
        by_cases hx : x ∈ U
        · rw [hP 0 x hx]
          exact T.path_zero _
        · exact hP' 0 x hx }
  refine ⟨S, rfl, rfl, fun x hx => ?_⟩
  show P (1, x) * pairTurn (u x) (v x) = _
  rw [hP 1 x hx, hl x hx, hr x hx]
  rfl

end SpinTurn

namespace Piece.IsFilling

variable {V W : Piece G q} {U : Opens W} {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U}
  {m : W.restrict U hU → V} {τ : V → ℝ} (hm : IsFilling m τ)
include hm

/-- **The ends are filled**: two pieces are glued if their frames belong to one spin structure.
The frame of `V` stays far out on the torus ends, up to rotations that do not depend on the time. -/
theorem exists_piece [Finite G] {κ : Type*} [Finite κ] {Φ : κ → TorusEnd V.frame G}
    (h : IsTorusTime τ Φ) (hd : ∀ z ∉ U, ∃ (y : W) (hy : y ∈ U), Joined z y ∧
      ∀ t, ∃ x, t < τ x ∧ Joined (m ⟨y, hy⟩) x) {T : SpinTurn (W.restrict U hU)} (hT : T.IsTurn m) :
    ∃ (Y : Piece G q) (ι : V → Y) (s : W → Y) (S : SpinTurn V) (R : SpinTurn W) (b : ℝ),
      IsPart ι ∧ IsPart s ∧ S.IsTurn ι ∧ R.IsTurn s ∧
      (∀ x (hx : x ∈ U), ι (m ⟨x, hx⟩) = s x ∧ R.left x = T.left ⟨x, hx⟩ * S.left (m ⟨x, hx⟩)) ∧
      (∀ x y, ι x = s y → ∃ hy : y ∈ U, m ⟨y, hy⟩ = x) ∧ (∀ z, z ∈ range ι ∨ z ∈ range s) ∧
      (∀ x, b < τ x → ∀ t, S.path (t, x) = 1) ∧ ∀ k t t' y, b < t → b < t' →
        S.left ((Φ k).toFun (t, y)) = S.left ((Φ k).toFun (t', y)) ∧
        S.right ((Φ k).toFun (t, y)) = S.right ((Φ k).toFun (t', y)) := by
  obtain ⟨g, w, r, hg, hg1, hgG, hw, hw1, hwG, hgw, hwt⟩ := hm.exists_unit_pair h hd
    T.contMDiff_left T.norm_left T.left_smul
  obtain ⟨g', w', r', hg', hg1', hgG', hw', hw1', hwG', hgw', hwt'⟩ := hm.exists_unit_pair h hd
    T.contMDiff_right T.norm_right T.right_smul
  have hUc : ∀ (a : G) (x : W), a • x ∈ U → x ∈ U := fun a x hx => by simpa using hU a⁻¹ _ hx
  obtain ⟨χ, L, hχ, hχG, hL, -, -, hχL, hχZ⟩ := W.isTwist.exists_cutoff hm.isCompact_compl
    (fun a x hx h => hx (hUc a x h)) isOpen_univ (subset_univ _) fun _ _ _ => trivial
  -- the frame of `V` is changed
  obtain ⟨p, hp, hdet, hpG, hpm, hp1⟩ := hm.isPart.exists_path
    (T.symm (g := (id : W.restrict U hU → W.restrict U hU)) contMDiff_id fun _ _ => rfl)
    (χ := fun x => χ x.1) (hχ.comp contMDiff_subtype_val) (fun a x => hχG a x.1)
    (K := {x | Subtype.val (p := (· ∈ U)) x ∈ L}) (hm.isClosed_image hL) fun x hx => hχL x.1 hx
  let S : SpinTurn V :=
    { left := w
      right := w'
      path := p
      contMDiff_left := hw
      contMDiff_right := hw'
      contMDiff_path := hp
      norm_left := hw1
      norm_right := hw1'
      det_ne_zero := fun p => (hdet p).ne'
      left_smul := hwG
      right_smul := hwG'
      path_smul := hpG
      path_zero := fun x => by
        by_cases h1 : ∃ y, m y = x
        · obtain ⟨y, rfl⟩ := h1
          rw [hpm, zero_mul]
          exact SpinTurn.path_zero _ y
        · exact hp1 0 x fun ⟨y, _, hy⟩ => h1 ⟨y, hy⟩ }
  let T' := S.comp hm.isPart.contMDiff hm.isPart.map_smul T
  have hT' : ∀ z : W.restrict U hU, χ z.1 = 1 → ∀ t, T'.path (t, z) = 1 := fun z hz t => by
    have h1 := pairTurn_mul_star (T.norm_left z) (T.norm_right z)
    have h2 : p (t, m z) = pairTurn (star (T.left z)) (star (T.right z)) * (T.path (t, z))⁻¹ *
        pairTurn (T.left z) (T.right z) := by
      rw [hpm, hz, mul_one]
      rfl
    show T.path (t, z) * (pairTurn (T.left z) (T.right z) * p (t, m z) *
      (pairTurn (T.left z) (T.right z))ᵀ) = 1
    rw [h2, transpose_pairTurn]
    simp only [mul_assoc]
    rw [h1, mul_one, ← mul_assoc (pairTurn _ _), h1, one_mul,
      Matrix.mul_nonsing_inv _ (T.det_ne_zero _).isUnit]
  obtain ⟨R, hRl, hRr, hRm⟩ := T'.exists_extension hg hg1 hgG hg' hg1' hgG' hgw hgw' (by
    filter_upwards [hχZ] with x hx hxU t using hT' ⟨x, hxU⟩ hx t)
  -- the two pieces are glued
  have hmf : ∀ (i : Fin 4) (x : W.restrict U hU), mfderiv (𝓡 4) (𝓡 4) m x
      (∑ j, (R.matrix x.1)⁻¹ i j • (W.restrict U hU).frame j x) =
        ∑ j, (S.matrix (m x))⁻¹ i j • V.frame j (m x) := fun i x => by
    have h1 : R.matrix x.1 = T.matrix x * S.matrix (m x) := (hRm x.1 x.2).trans
      (S.matrix_comp hm.isPart.contMDiff hm.isPart.map_smul T x)
    have h2 : (R.matrix x.1)⁻¹ * T.matrix x = (S.matrix (m x))⁻¹ := by
      rw [h1, Matrix.mul_inv_rev, mul_assoc,
        Matrix.nonsing_inv_mul _ (T.det_matrix_ne_zero x).isUnit, mul_one]
    rw [map_sum, ← h2, ← sum_smul_sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [_root_.map_smul, hT]
  have hj : IsEmbedding (X := R.target.restrict U hU) (Y := S.target) m :=
    ⟨hm.isPart.injective, hm.isPart.contMDiff, hm.isPart.map_smul, hmf⟩
  have hk : IsEmbedding (X := R.target.restrict U hU) (Y := R.target) (Subtype.val : U → W) :=
    isEmbedding_val (X := R.target) U hU
  obtain ⟨Y, l, s, hl, hs, hls, hls', hY⟩ := exists_glue hj hk (t := fun x : U => χ x - 1 / 2)
    (hm.isClosed_image (Q := {x | 0 ≤ χ x - 1 / 2}) (hL.of_isClosed_subset
      (isClosed_le continuous_const (hχ.continuous.sub continuous_const)) fun x hx => by
        by_contra h1
        have h2 : (0 : ℝ) ≤ χ x - 1 / 2 := hx
        rw [hχL x h1] at h2
        norm_num at h2)) (by
    have h1 : (Subtype.val : U → W) '' {x | χ x - 1 / 2 ≤ 0} = {x | χ x - 1 / 2 ≤ 0} := by
      refine subset_antisymm ?_ fun x hx => ⟨⟨x, not_not.1 fun h2 => ?_⟩, hx, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact hx
      · have h3 : χ x - 1 / 2 ≤ 0 := hx
        rw [hχZ.self_of_nhdsSet x h2] at h3
        norm_num at h3
    exact (congrArg IsClosed h1).mpr (isClosed_le (hχ.continuous.sub continuous_const)
      continuous_const))
  obtain ⟨b, hb⟩ := hm.exists_time_le h.contMDiff.continuous hL
  have hr : r ≤ max b (max r r') := le_max_of_le_right (le_max_left _ _)
  have hr' : r' ≤ max b (max r r') := le_max_of_le_right (le_max_right _ _)
  have hSl := S.isTurn_target.comp_isEmbedding (Z := Y) contMDiff_id hl
  have hRs := R.isTurn_target.comp_isEmbedding (Z := Y) contMDiff_id hs
  refine ⟨Y, l, s, S, R, max b (max r r'), hSl.isPart hl.injective hl.contMDiff hl.map_smul,
    hRs.isPart hs.injective hs.contMDiff hs.map_smul, hSl, hRs,
    fun x hx => ⟨hls ⟨x, hx⟩, by rw [hRl]; exact hgw x hx⟩, fun x y hxy => ?_, hY, fun x hx t => ?_,
    fun k t t' y ht ht' => ⟨hwt k t t' y (hr.trans_lt ht) (hr.trans_lt ht'),
      hwt' k t t' y (hr'.trans_lt ht) (hr'.trans_lt ht')⟩⟩
  · obtain ⟨z, rfl, rfl⟩ := hls' x y hxy
    exact ⟨z.2, rfl⟩
  · refine hp1 t x ?_
    rintro ⟨y, hy, rfl⟩
    exact not_lt.2 (hb y.1 y.2 hy) ((le_max_left _ _).trans_lt hx)

end Piece.IsFilling

end FurtherProofs.PropertyP
