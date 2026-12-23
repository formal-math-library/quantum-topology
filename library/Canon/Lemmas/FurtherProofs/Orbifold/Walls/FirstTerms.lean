/-
Perturbations near the beginning of the ends of a part of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.ExistsInside
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.EndWeights
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.EarlyEnds

/-!
# Perturbations which begin earlier on the ends

The perturbation of a part between walls is that of the slices late on the ends.  So it differs from
another perturbation with this property by one which lives near the beginning of the ends.

## Main results

* `FurtherProofs.Orbifold.WallPart.exists_endTerm`: the difference.
* `FurtherProofs.Orbifold.Passage.exists_endTerm`: the difference for the part between two walls.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

namespace WallPart

variable {κ : Type} {N : κ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r} {ε : κ → ℝ}
  {X : WallPart w ε}

omit [T2Space M] in
/-- The neighbourhoods of the walls are disjoint. -/
private theorem eq_of_mem_target (X : WallPart w ε) {k l : κ} {x : M} (hk : x ∈ (w k).map.target)
    (hl : x ∈ (w l).map.target) : k = l := by
  by_contra h
  exact disjoint_left.1 (X.isPiece.disjoint_core h) ((w k).target_subset hk)
    ((w l).target_subset hl)

section Times

variable {W : X.bundle.Ends N ε} {b : ℝ} (hr : 0 ≤ r) (hb' : b < 1)
  (hW : ∀ k t y, 0 < t →
    ((W.endAt k).map (ε k * t, y) : M) = (w k).map (ε k * endPlace r (t - b), y))
include hr hb' hW

omit [T2Space M] in
/-- The places of the points of the ends. -/
private theorem exists_place_eq {x : X.part} (hx : 0 < W.time x) :
    ∃ k, (x : M) ∈ (w k).map.target ∧ ε k * (w k).place x = endPlace r (W.time x - b) := by
  obtain ⟨k, t, ht, y, h1, h2⟩ : ∃ k t, 0 < t ∧ ∃ y, (W.endAt k).map (ε k * t, y) = x ∧
      W.time x = t := by
    obtain ⟨k, p, hp, h1⟩ := W.isEndSystem.exists_map_eq hx
    refine ⟨k, ε k * p.1, ((W.endAt k).mem_source_map p).1 hp, p.2, ?_, h1 ▸
      W.isEndSystem.apply_map k p hp⟩
    rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact h1
  have h3 := hW k t y ht
  rw [h1] at h3
  have h4 : (ε k * endPlace r (t - b), y) ∈ (w k).map.source := by
    rw [(w k).source_eq]
    refine ⟨?_, mem_univ _⟩
    have h4 := endPlace_mem hr (show -1 < t - b by linarith)
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;>
      constructor <;> simp only [h] <;> linarith [h4.1, h4.2]
  refine ⟨k, h3 ▸ (w k).map.map_source h4, ?_⟩
  rw [h2, h3, (w k).place_map h4, ← mul_assoc, W.sign_mul_self, one_mul]

omit [T2Space M] in
/-- The points near a wall are points of the end. -/
private theorem exists_map_eq (hb : 0 ≤ b) {k : κ} {q : ℝ} (hq : -(r + 3 + b) < ε k * q)
    (hq' : ε k * q < r + 3) : ∃ t, 0 < t ∧ endPlace r (t - b) = ε k * q ∧
      ∀ y, ((W.endAt k).map (ε k * t, y) : M) = (w k).map (q, y) := by
  have h1 : ε k * q ∈ (endPlace r).target := by
    rw [endPlace_target hr]
    constructor <;> linarith
  have h2 := (endPlace r).map_target h1
  rw [endPlace_source hr] at h2
  have h3 : -b < (endPlace r).symm (ε k * q) := by
    by_contra! h
    have h4 := (endPlace r).right_inv h1
    rw [endPlace_of_le hr (by linarith)] at h4
    linarith
  refine ⟨(endPlace r).symm (ε k * q) + b, by linarith, ?_, fun y => ?_⟩
  · rw [add_sub_cancel_right, (endPlace r).right_inv h1]
  · rw [hW k _ y (by linarith), add_sub_cancel_right, (endPlace r).right_inv h1, ← mul_assoc,
      W.sign_mul_self, one_mul]

end Times

/-- **Perturbations which begin earlier on the ends** than that of the part: the difference lives
near the beginning of the ends. -/
theorem exists_endTerm [Finite κ] (X : WallPart w ε) (hr : 0 < r) {φ : κ → ℝ → ℝ}
    (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) (h0 : ∀ k, ∀ a ≤ 1 / 4, φ k a = 0)
    (h1 : ∀ k a, 1 ≤ a → φ k a = 1) : ∃ P : Perturbation X.bundle,
      P.IsInside {x | ∃ k, -(ε k * (w k).place x) ∈ Icc (r + 1) (r + 31 / 8)} ∧
        ∀ {A}, X.bundle.IsConnection A → ∀ {k q y} (h : (w k).map (q, y) ∈ X.part), |q| < r + 4 →
          ∀ {B : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]},
            (∀ y (h : (w k).map (q, y) ∈ X.part), B y = WithLp.toLp 2 fun i => A ⟨_, h⟩ i.succ) →
              P.toFun A ⟨_, h⟩ = φ k (r + 33 / 8 + ε k * q) • liftForm ((N k).term.toFun B y) -
                X.late.toFun A ⟨_, h⟩ := by
  obtain ⟨W, -, hW⟩ := X.exists_areEarlyEnds hr.le (b := 15 / 16) (by norm_num) (by norm_num)
  have hE (k t y) (ht : 0 < t) : ((X.ends.endAt k).map (ε k * t, y) : M) =
      (w k).map (ε k * endPlace r (t - 0), y) := by rw [sub_zero, X.isPiece.coe_map_sign_mul k ht]
  have hε (k) (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have hm {s t : ℝ} (hs : -1 < s) (h : s ≤ t) : endPlace r s ≤ endPlace r t :=
    (strictMonoOn_endPlace hr.le).monotoneOn hs (hs.trans_le h) h
  -- the perturbation on the early ends
  obtain ⟨P, hPs, -, hPl, hP, -⟩ := W.exists_isWeightedTerm (fun k => (N k).term)
    (Z := fun _ => univ) (fun _ => isClosed_univ) (fun _ => dependsOn_univ _)
    (φ := fun k t => φ k (ε k * t + 3 / 16)) (R := 1 / 16) (R' := 13 / 16) (c := 1)
    (fun k => (hφ k).comp (by fun_prop)) (by norm_num) (fun k t ht => h0 k _ (by linarith))
    fun k t ht => h1 k _ (by linarith)
  have hPs' {x} (hx : x ∈ P.support) : 1 / 16 ≤ W.time x := by
    refine W.iUnion_image_subset isClosed_Ici (L := Ici (1 / 16)) (fun t ht => ?_)
      (fun k t ht => ?_) (hPs ▸ hx)
    · exact lt_of_lt_of_le (by norm_num) ht
    · show 1 / 16 ≤ ε k * t
      by_contra! h
      exact ht (h0 k _ (by linarith))
  have hs {k q} {y : (N k).Slice} (hq : |q| < r + 4) : (q, y) ∈ (w k).map.source := by
    rw [(w k).source_eq]
    exact ⟨abs_lt.1 hq, mem_univ _⟩
  have hlt {k q y} (h : (w k).map (q, y) ∈ X.part) (hq : |q| < r + 4) : ε k * q < r + 3 := by
    have h2 := X.isPiece.mem_iff.1 h k
    rwa [(w k).place_map (hs hq)] at h2
  have hPv {A} (hA : X.bundle.IsConnection A) {k q y} (h : (w k).map (q, y) ∈ X.part)
      (hq : |q| < r + 4) {B : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      (hB : ∀ y (h : (w k).map (q, y) ∈ X.part), B y = WithLp.toLp 2 fun i => A ⟨_, h⟩ i.succ) :
      P.toFun A ⟨_, h⟩ = φ k (r + 33 / 8 + ε k * q) • liftForm ((N k).term.toFun B y) := by
    rcases lt_or_ge (-(r + 3 + 15 / 16)) (ε k * q) with h2 | h2
    · obtain ⟨t, ht, h3, h4⟩ :=
        exists_map_eq hr.le (by norm_num) hW (by norm_num) h2 (hlt h hq)
      have h5 : (W.toEnd k).slice A (ε k * t) = B := funext fun y => by
        have h5 : (w k).map (q, y) ∈ X.part := h4 y ▸ Subtype.property _
        have h6 : (W.endAt k).map (ε k * t, y) = ⟨_, h5⟩ := Subtype.ext (h4 y)
        rw [hB y h5, ← h6]
        rfl
      have h6 : (W.endAt k).map (ε k * t, y) = ⟨_, h⟩ := Subtype.ext (h4 y)
      rw [← h6, ← h5]
      refine (hP k A hA (ε k * t) (show 0 < ε k * (ε k * t) by rwa [hε]) y).trans ?_
      refine congrArg (· • _) (?_ : φ k (ε k * (ε k * t) + 3 / 16) = _)
      rw [hε, ← h3]
      rcases le_or_gt (t - 15 / 16) (2 * r + 4) with h7 | h7
      · rw [endPlace_of_le hr.le h7]
        congr 1
        ring
      · have h8 := hm (by linarith) h7.le
        rw [endPlace_of_le hr.le le_rfl] at h8
        rw [h1 k _ (by linarith), h1 k _ (by linarith)]
    · rw [h0 k _ (by linarith), zero_smul]
      refine P.eq_zero fun h3 => ?_
      have h4 := hPs' h3
      obtain ⟨l, h5, h6⟩ := exists_place_eq hr.le (by norm_num) hW (by linarith)
      obtain rfl := X.eq_of_mem_target ((w k).map.map_source (hs hq)) h5
      rw [(w k).place_map (hs hq)] at h6
      have h7 := hm (by norm_num) (sub_le_sub_right h4 (15 / 16))
      rw [endPlace_of_le hr.le (by linarith)] at h7
      linarith
  -- the perturbation of the part, with averages at late times only
  obtain ⟨Q, -, hQ, hQJ⟩ := Perturbation.IsWithin.exists_majorant_eq (P := X.late)
    (C := {x | 1 ≤ X.ends.time x}) ⟨X.isLateTerm.le_time, fun {f g} hfg x hx =>
      X.isLateTerm.isLocalOver _ _ x fun y hy => hfg (hx.trans_eq hy.symm)⟩
    (isClosed_le continuous_const X.ends.isEndSystem.contMDiff.continuous)
  set D := P + (-1 : ℝ) • Q
  have hD (A x) : D.toFun A x = P.toFun A x - X.late.toFun A x := by
    show P.toFun A x + (-1 : ℝ) • Q.toFun A x = _
    rw [hQ, neg_one_smul, sub_eq_add_neg]
  set C : Set X.part := {x | ∃ k, -(ε k * (w k).place x) ∈ Icc (r + 1) (r + 31 / 8)}
  have hC : IsClosed C := by
    simp only [C, ofPred_exists]
    exact isClosed_iUnion_of_finite fun k => isClosed_Icc.preimage
      (continuous_const.mul ((w k).continuous_place.comp continuous_subtype_val)).neg
  have hD0 (A) (hA : X.bundle.IsConnection A) (x) (hx : x ∉ C) : D.toFun A x = 0 := by
    rw [hD]
    by_cases hk : ∃ k, (x : M) ∈ (w k).map.target
    · obtain ⟨k, hk⟩ := hk
      obtain ⟨x, hx'⟩ := x
      obtain ⟨⟨q, y⟩, hp, rfl⟩ : ∃ p ∈ (w k).map.source, (w k).map p = x :=
        ⟨_, (w k).map.map_target hk, (w k).map.right_inv hk⟩
      have hq : |q| < r + 4 := abs_lt.2 ((w k).source_eq ▸ hp).1
      have h2 : (w k).place ((w k).map (q, y)) = q := (w k).place_map hp
      rcases lt_or_ge (ε k * q) (-(r + 31 / 8)) with h3 | h3
      · obtain ⟨B, hB⟩ : ∃ B : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ],
            ∀ y (h : (w k).map (q, y) ∈ X.part), B y = WithLp.toLp 2 fun i => A ⟨_, h⟩ i.succ := by
          classical
          exact ⟨fun y => if h : (w k).map (q, y) ∈ X.part then
            WithLp.toLp 2 fun i => A ⟨_, h⟩ i.succ else 0, fun y h => dif_pos h⟩
        rw [hPv hA hx' hq hB, h0 k _ (by linarith), zero_smul, zero_sub, neg_eq_zero]
        refine X.late.eq_zero fun h4 => ?_
        have h5 := X.isLateTerm.le_time _ h4
        obtain ⟨l, h6, h7⟩ := exists_place_eq hr.le one_pos hE (by linarith)
        obtain rfl := X.eq_of_mem_target hk h6
        have h8 := hm (by norm_num) (sub_le_sub_right h5 0)
        rw [endPlace_of_le hr.le (by linarith), ← h7, h2] at h8
        linarith
      · have h4 : -(r + 1) < ε k * q := by
          by_contra! h
          exact hx ⟨k, by rw [h2]; constructor <;> linarith⟩
        obtain ⟨t, ht, h5, h6⟩ :=
          exists_map_eq hr.le one_pos hE le_rfl (by linarith) (hlt hx' hq)
        have h7 : 2 < t := by
          by_contra! h
          rw [endPlace_of_le hr.le (by linarith)] at h5
          linarith
        have h8 (y) (h : (w k).map (q, y) ∈ X.part) :
            (X.ends.endAt k).map (ε k * t, y) = ⟨_, h⟩ := Subtype.ext (h6 y)
        have h9 := X.isSliceTermAfter k A hA (ε k * t) y (show 2 < ε k * (ε k * t) by rwa [hε])
        rw [hPv hA hx' hq (B := (X.ends.toEnd k).slice A (ε k * t)) fun y h => by
          rw [← h8 y h]; rfl, h1 k _ (by linarith), one_smul, ← h8 y hx', sub_eq_zero]
        exact h9.symm
    · rw [P.eq_zero fun h => ?_, X.late.eq_zero fun h => ?_, sub_zero]
      · obtain ⟨k, h2, -⟩ := exists_place_eq hr.le one_pos hE
          (one_pos.trans_le (X.isLateTerm.le_time _ h))
        exact hk ⟨k, h2⟩
      · obtain ⟨k, h2, -⟩ := exists_place_eq hr.le (by norm_num) hW
          (lt_of_lt_of_le (by norm_num) (hPs' h))
        exact hk ⟨k, h2⟩
  obtain ⟨D', hDs, hDm, hD', -⟩ := D.exists_support_eq hD0
  -- the averages at such a point only use such points
  have hCt {k} {x : X.part} (hx : -(ε k * (w k).place x) ∈ Icc (r + 1) (r + 31 / 8)) :
      (x : M) ∈ (w k).map.target := by
    rw [(w k).mem_target_iff, abs_lt]
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;> rw [h] at hx <;>
      constructor <;> linarith [hx.1, hx.2]
  have hCC {W : X.bundle.Ends N ε} {b} (hb' : b < 1)
      (hW : ∀ k t y, 0 < t →
        ((W.endAt k).map (ε k * t, y) : M) = (w k).map (ε k * endPlace r (t - b), y)) {x y}
      (hx : x ∈ C) (hx0 : 0 < W.time x) (hxy : W.time y = W.time x) : y ∈ C := by
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, h3, h4⟩ := exists_place_eq hr.le hb' hW hx0
    obtain rfl := X.eq_of_mem_target (hCt hk) h3
    obtain ⟨m, -, h5⟩ := exists_place_eq hr.le hb' hW (hx0.trans_eq hxy.symm)
    exact ⟨m, by rwa [h5, hxy, ← h4]⟩
  have hDC : D'.IsWithin C := ⟨hDs.le, fun {f g} hfg x hx => by
    have hx0 : 0 < W.time x := by
      obtain ⟨k, hk⟩ := hx
      obtain ⟨x, hx'⟩ := x
      obtain ⟨⟨q, y⟩, hp, rfl⟩ : ∃ p ∈ (w k).map.source, (w k).map p = x :=
        ⟨_, (w k).map.map_target (hCt hk), (w k).map.right_inv (hCt hk)⟩
      have h2 : (w k).place ((w k).map (q, y)) = q := (w k).place_map hp
      rw [h2] at hk
      obtain ⟨t, ht, -, h3⟩ := exists_map_eq hr.le (by norm_num) hW (by norm_num)
        (show -(r + 3 + 15 / 16) < ε k * q by linarith [hk.2]) (by linarith [hk.1])
      have h4 : (W.endAt k).map (ε k * t, y) = ⟨_, hx'⟩ := Subtype.ext (h3 y)
      rw [← h4]
      exact ht.trans_eq ((W.isEndSystem.apply_map k (ε k * t, y) (((W.endAt k).mem_source_map _).2
        (ht.trans_eq (hε k t).symm))).trans (hε k t)).symm
    rw [hDm]
    refine congrArg₂ (· + ·) (hPl _ _ x fun y hy => hfg (hCC (by norm_num) hW hx hx0 hy))
      (congrArg (_ * ·) ?_)
    rw [hQJ, hQJ]
    by_cases h2 : 1 ≤ X.ends.time x
    · rw [indicator_of_mem (by exact h2), indicator_of_mem (by exact h2)]
      refine X.isLateTerm.isLocalOver _ _ x fun y hy => ?_
      have h3 : 1 ≤ X.ends.time y := h2.trans_eq hy.symm
      rw [indicator_of_mem (by exact h3), indicator_of_mem (by exact h3)]
      exact hfg (hCC one_pos hE hx (by linarith) hy)
    · rw [indicator_of_notMem (by exact h2), indicator_of_notMem (by exact h2)]⟩
  obtain ⟨R, hR, hR'⟩ := hDC.exists_isInside hC
  exact ⟨R, hR, fun {A} hA {k q y} h hq {B} hB => by rw [hR', hD' _ hA, hD, hPv hA h hq hB]⟩

end WallPart

namespace Passage

variable {n m : ℕ} {S : (Fin n → Fin (m + 2)) → FloerSlice} {B : Set (Fin n → Fin (m + 2))}
  {K : ∀ v : B, Wall F (S v).datum r} {v u : B}

/-- The connections on the slices of the two walls. -/
private theorem wallSlice_eq (p : Passage (K v) (K u)) {s : B} (hs : s = v ∨ s = u)
    (A : p.part → FormSpace) {q : ℝ} {y : (S s).Space} (h : (K s).map (q, y) ∈ p.part) :
    p.wallSlice s A q y = WithLp.toLp 2 fun i => A ⟨_, h⟩ i.succ := by
  rw [wallSlice, dif_pos h, if_pos hs]
  simp [Matrix.one_apply]

/-- **Perturbations which begin earlier on the ends** of the part between two walls: the difference
lives near the beginning of the ends. -/
theorem exists_endTerm (p : Passage (K v) (K u)) (hr : 0 < r) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ a ≤ 1 / 4, φ a = 0 ∧ ψ a = 0)
    (h1 : ∀ a, 1 ≤ a → φ a = 1 ∧ ψ a = 1) : ∃ P : Perturbation p.bundle,
      P.IsInside {x | (K v).place x ∈ Icc (r + 1) (r + 31 / 8) ∨
        -(K u).place x ∈ Icc (r + 1) (r + 31 / 8)} ∧ ∀ {A}, p.bundle.IsConnection A →
          (∀ {q y} (h : (K v).map (q, y) ∈ p.part), |q| < r + 4 →
            P.toFun A ⟨(K v).map (q, y), h⟩ = φ (r + 33 / 8 - q) •
              liftForm ((S v).datum.term.toFun (p.wallSlice v A q) y) -
                p.late.toFun A ⟨(K v).map (q, y), h⟩) ∧
          ∀ {q y} (h : (K u).map (q, y) ∈ p.part), |q| < r + 4 →
            P.toFun A ⟨(K u).map (q, y), h⟩ = ψ (r + 33 / 8 + q) •
              liftForm ((S u).datum.term.toFun (p.wallSlice u A q) y) -
                p.late.toFun A ⟨(K u).map (q, y), h⟩ := by
  obtain ⟨P, hP, hP'⟩ := p.toWallPart.exists_endTerm hr (φ := Sum.rec (fun _ => φ) fun _ => ψ)
    (Sum.rec (fun _ => hφ) fun _ => hψ)
    (Sum.rec (fun _ a ha => (h0 a ha).1) fun _ a ha => (h0 a ha).2)
    (Sum.rec (fun _ a ha => (h1 a ha).1) fun _ a ha => (h1 a ha).2)
  refine ⟨P, (congrArg P.IsInside (Set.ext fun x => ?_)).mpr hP, fun {A} hA =>
    ⟨fun {q y} h hq => ?_, fun {q y} h hq => ?_⟩⟩
  · rw [mem_ofPred_eq, mem_ofPred_eq, Sum.exists]
    show _ ↔ (∃ _ : Unit, -(-1 * (K v).place x) ∈ _) ∨ ∃ _ : Unit, -(1 * (K u).place x) ∈ _
    simp
  · have h2 : r + 33 / 8 - q = r + 33 / 8 + -1 * q := by ring
    rw [h2]
    exact hP' hA (k := .inl ()) h hq fun y h => p.wallSlice_eq (.inl rfl) A h
  · have h2 : r + 33 / 8 + q = r + 33 / 8 + 1 * q := by ring
    rw [h2]
    exact hP' hA (k := .inr ()) h hq fun y h => p.wallSlice_eq (.inr rfl) A h

end Passage

end FurtherProofs.Orbifold
