/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.TanglePictures
import Canon.Lemmas.Tangle.GraphBraid.Cable
import Canon.Lemmas.Tangle.Ribbon.SlabClass

/-!
# Framed tangles with a given bottom layer

A class of framed tangles between words has a member with given vertical strands on both sides, and
the composite with another class has a member whose lower part is a given framed tangle.

## Main definitions

* `FurtherTheorems.SLnInjective.vertPicture`: vertical strands over given places.

## Main results

* `FurtherTheorems.SLnInjective.isMember_id_graphBraid`: braids of graphs without crossings.
* `FurtherTheorems.SLnInjective.exists_beside`: a framed tangle between given vertical strands.
* `FurtherTheorems.SLnInjective.exists_above`: framed tangles under a common upper part.
-/

open scoped Manifold ContDiff
open Set Filter Topology Skein TangleB CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {W H : ℝ} {P : Fin n → ℝ → ℝ × ℝ}

/-- A braid of graphs whose strands are vertical near the faces has plain ends. -/
theorem isPlain_graphBraid (h : IsGraphBraid W H P) (d : Fin n → Bool) {ε : ℝ} (hε : 0 < ε)
    (hbot : ∀ i, ∀ z, z < ε → P i z = P i 0) (htop : ∀ i, ∀ z, H - ε < z → P i z = P i H) :
    IsPlain (FramedTangleB.graphBraid h (isGraphFraming_zero H) d) where
  straight i := by
    have hH := h.height_pos
    have hd : ∀ z, z < ε ∨ H - ε < z → deriv (P i) z = 0 := by
      intro z hz
      rcases hz with hz | hz
      · have : P i =ᶠ[𝓝 z] fun _ => P i 0 := by
          filter_upwards [Iio_mem_nhds hz] with y hy using hbot i y hy
        rw [this.deriv_eq, deriv_const]
      · have : P i =ᶠ[𝓝 z] fun _ => P i H := by
          filter_upwards [Ioi_mem_nhds hz] with y hy using htop i y hy
        rw [this.deriv_eq, deriv_const]
    have ha : ∀ t, (FramedTangleB.graphBraid h (isGraphFraming_zero H) d).arc i t = _ :=
      h.arc_apply (d i) i
    have hv : ∀ t, deriv ((FramedTangleB.graphBraid h (isGraphFraming_zero H) d).arc i) t = _ :=
      h.deriv_arc (d i) i
    have h0 := hd 0 (Or.inl hε)
    have h1 := hd H (Or.inr (by linarith))
    have hlt : ∀ t, |t| < ε / H → H * t < ε ∧ -ε < H * t := fun t ht => by
      have h2 := abs_lt.1 ht
      have h3 : H * t < H * (ε / H) := mul_lt_mul_of_pos_left h2.2 hH
      have h4 : H * -(ε / H) < H * t := mul_lt_mul_of_pos_left h2.1 hH
      rw [mul_div_cancel₀ _ hH.ne'] at h3
      rw [mul_neg, mul_div_cancel₀ _ hH.ne'] at h4
      exact ⟨h3, h4⟩
    refine ⟨⟨ε / H, div_pos hε hH, fun t ht => ?_⟩, ?_⟩
    · obtain ⟨h2, h3⟩ := hlt t ht
      rw [hv, hv, ha, ha, ha, ha]
      cases d i
      · simp only [Bool.false_eq_true, if_false, mul_zero, mul_one, h0, h1]
        rw [hbot i _ h2, htop i (H * (1 + t)) (by linarith)]
        constructor <;> ext <;> simp <;> ring
      · simp only [if_true, sub_zero, mul_one, sub_self, mul_zero, h0, h1]
        rw [htop i (H * (1 - t)) (by linarith), hbot i (H * (1 - (1 + t))) (by linarith)]
        constructor <;> ext <;> simp <;> ring
    · rw [hv, hv]
      cases d i <;> simp [h0, h1]
  vertical := h.hasVerticalEnds_tangle d hε hbot htop
  blackboard := (FramedTangleB.graphBraid_isBlackboard h d).hasBlackboardEnds

/-- **Braids of graphs without crossings** are members of the identity.  The list `L` has the
abscissas and directions of the strands on the bottom line. -/
theorem isMember_id_graphBraid (h : IsGraphBraid W H P) (d : Fin n → Bool)
    (hinj : ∀ z ∈ Icc (0 : ℝ) H, ∀ i k, (P i z).1 = (P k z).1 → i = k) {L : List (ℝ × Bool)}
    (hL : L.Pairwise fun a b => a.1 < b.1) (hm : ∀ a, a ∈ L ↔ ∃ i, a = ((P i 0).1, d i)) :
    FT.IsMember (𝟙 (FT.of (L.map Prod.snd)))
      (FramedTangleB.graphBraid h (isGraphFraming_zero H) d) := by
  have hX : (h.tangle d).IsMorseWord [] :=
    h.isMorseWord_tangle d [] List.Pairwise.nil (fun e he => absurd he List.not_mem_nil)
      (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
      (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
      (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
      fun z hz _ => hinj z hz
  have hb : (FramedTangleB.graphBraid h (isGraphFraming_zero H) d).botWord = L.map Prod.snd :=
    ((h.isLevelWord_tangle_of_list d ⟨le_rfl, h.height_pos.le⟩
      (hinj 0 ⟨le_rfl, h.height_pos.le⟩) hL hm).eq_botWord).symm
  have hS := FramedHom.isClassOf_strands_of_isMorseWord_nil
    (FramedTangleB.graphBraid_isBlackboard h d) hX
  rw [hb] at hS
  exact hS

/-- The vertical strands up to the height `H` over the abscissas of the entries of `L`, with their
directions: down for `true`. -/
def vertPicture (H : ℝ) (L : List (ℝ × Bool)) : Set (TangentPair (𝓡 3) Space) :=
  ⋃ a ∈ L, ⋃ z : Icc (0 : ℝ) H, upRay !₂[(z : ℝ), -a.1, 0] (dirSign (!a.2) • !₂[1, 0, 0])

/-- Vertical strands over the entries of two lists. -/
theorem vertPicture_append (H : ℝ) (L R : List (ℝ × Bool)) :
    vertPicture H (L ++ R) = vertPicture H L ∪ vertPicture H R := by
  simp only [vertPicture, List.mem_append, iUnion_or, iUnion_union_distrib]

/-- Moved vertical strands. -/
theorem shiftPair_image_vertPicture (x H : ℝ) (L : List (ℝ × Bool)) :
    shiftPair (boxCoord (x, 0, 0)) '' vertPicture H L =
      vertPicture H (L.map fun a => (a.1 + x, a.2)) := by
  simp only [vertPicture, image_iUnion, shiftPair_image_upRay]
  ext y
  simp only [mem_iUnion, List.mem_map, exists_prop]
  have e : ∀ (z : ℝ) (a : ℝ × Bool), (!₂[z, -a.1, 0] + boxCoord (x, 0, 0) : Space) =
      !₂[z, -(a.1 + x), 0] := fun z a => by
    ext i
    fin_cases i <;> simp [boxCoord_apply]
    ring
  constructor
  · rintro ⟨a, ha, z, hz⟩
    exact ⟨_, ⟨a, ha, rfl⟩, z, e z a ▸ hz⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, z, hz⟩
    exact ⟨a, ha, z, (e z a).symm ▸ hz⟩

/-- **Vertical strands over given places** are a member of the identity. -/
theorem exists_vertical_strands {L : List (ℝ × Bool)} (hL : L.Pairwise fun a b => a.1 < b.1)
    (hW : 0 < W) (hH : 0 < H) (hLW : ∀ a ∈ L, 0 < a.1 ∧ a.1 < W) :
    ∃ V : FramedTangleB L.length 0, V.width = W ∧ V.height = H ∧ IsPlain V ∧
      FT.IsMember (𝟙 (FT.of (L.map Prod.snd))) V ∧ tanglePicture V = vertPicture H L := by
  have hinj : ∀ i k : Fin L.length, (L.get i).1 = (L.get k).1 → i = k := fun i k =>
    get_injective_of_pairwise_fst_lt hL
  have h : IsGraphBraid W H fun (i : Fin L.length) (_ : ℝ) => ((L.get i).1, (0 : ℝ)) :=
    { width_pos := hW
      height_pos := hH
      contDiff := fun _ => contDiff_const
      mem := fun i _ _ => ⟨(hLW _ (L.get_mem i)).1, (hLW _ (L.get_mem i)).2, by norm_num,
        by norm_num⟩
      bot := fun _ => rfl
      top := fun _ => rfl
      inj := fun i k _ _ e => hinj i k (Prod.mk.inj e).1 }
  refine ⟨FramedTangleB.graphBraid h (isGraphFraming_zero H) fun i => (L.get i).2, rfl, rfl,
    isPlain_graphBraid h _ one_pos (fun _ _ _ => rfl) fun _ _ _ => rfl,
    isMember_id_graphBraid h _ (fun _ _ => hinj) hL fun a => ?_, ?_⟩
  · rw [List.mem_iff_get]
    exact exists_congr fun i => eq_comm
  · rw [tanglePicture_graphBraid, vertPicture]
    have e : ∀ (z x : ℝ), boxCoord (x, 0, z) = !₂[z, -x, 0] := fun z x => by
      ext i
      fin_cases i <;> simp [boxCoord_apply]
    simp only [e, deriv_const, Prod.fst_zero, Prod.snd_zero, neg_zero]
    ext y
    simp only [mem_iUnion, List.mem_iff_get, exists_prop]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, ⟨i, rfl⟩, hi⟩
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨i, hi⟩

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-- Framed tangles side by side are a member of the tensor product of their classes. -/
theorem isMember_tensor {u v u' v' : List Bool} {f : FT.of u ⟶ FT.of v} {g : FT.of u' ⟶ FT.of v'}
    {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂} {U : FramedTangleB a c}
    (hS : FT.IsMember f S) (hT : FT.IsMember g T) (h : S.IsTensor T U) :
    FT.IsMember (f ⊗ₘ g) U := by
  obtain ⟨hS, rfl⟩ := hS
  obtain ⟨hT, rfl⟩ := hT
  exact ⟨h.hasEnds hS hT, FramedHom.tensor_mk hS hT h (h.hasEnds hS hT)⟩

/-- **A framed tangle between given vertical strands.** -/
theorem exists_beside {T : FramedTangleB a c} (hT : IsPlain T) {u v : List Bool}
    {K : FT.of u ⟶ FT.of v} (hK : FT.IsMember K T) {L R : List (ℝ × Bool)}
    (hL : L.Pairwise fun a b => a.1 < b.1) (hR : R.Pairwise fun a b => a.1 < b.1) {X : ℝ}
    (hX : 0 < X) (hLX : ∀ a ∈ L, 0 < a.1 ∧ a.1 < X) (hXW : X + T.width < W)
    (hRW : ∀ a ∈ R, X + T.width < a.1 ∧ a.1 < W) :
    ∃ (a' c' : ℕ) (M : FramedTangleB a' c'), M.width = W ∧ M.height = T.height ∧ IsPlain M ∧
      FT.IsMember ((FT.of (L.map Prod.snd) ◁ K) ▷ FT.of (R.map Prod.snd)) M ∧
      tanglePicture M = vertPicture T.height L ∪
        shiftPair (boxCoord (X, 0, 0)) '' tanglePicture T ∪ vertPicture T.height R := by
  obtain ⟨V, hV1, hV2, hV3, hV4, hV5⟩ := exists_vertical_strands hL hX T.height_pos hLX
  obtain ⟨V', hV1', hV2', hV3', hV4', hV5'⟩ := exists_vertical_strands
    (L := R.map fun a => (a.1 - (X + T.width), a.2)) (W := W - (X + T.width))
    (List.pairwise_map.2 (hR.imp fun h => sub_lt_sub_right h _)) (by linarith) T.height_pos
    fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact ⟨sub_pos.2 (hRW b hb).1, sub_lt_sub_right (hRW b hb).2 _⟩
  have hM := FramedTangleB.isTensor_tensor V T hV2
  have hM' := FramedTangleB.isTensor_tensor (V.tensor T hV2) V' (hV2.trans hV2'.symm)
  have e : (V.tensor T hV2).width = X + T.width := by rw [← hV1]; rfl
  refine ⟨_, _, (V.tensor T hV2).tensor V' (hV2.trans hV2'.symm), ?_, hV2,
    (hV3.tensor hT hV2).tensor hV3' _, ?_, ?_⟩
  · show (V.tensor T hV2).width + V'.width = W
    rw [e, hV1']
    ring
  · have h := isMember_tensor (isMember_tensor hV4 hK hM) hV4' hM'
    rw [List.map_map] at h
    have h2 : (𝟙 (FT.of (L.map Prod.snd)) ⊗ₘ K) ⊗ₘ 𝟙 (FT.of (R.map Prod.snd)) =
        (FT.of (L.map Prod.snd) ◁ K) ▷ FT.of (R.map Prod.snd) := by
      rw [id_tensorHom, tensorHom_id]
    rw [← h2]
    exact h
  · rw [tanglePicture_of_isTensor hM', tanglePicture_of_isTensor hM, hV5, hV5', hV1, e,
      shiftPair_image_vertPicture, List.map_map]
    congr 2
    refine (List.map_congr_left fun a _ => ?_).trans (List.map_id R)
    exact Prod.ext (sub_add_cancel _ _) rfl

/-- **Framed tangles under a common upper part.**  Framed tangles with the same upper ends, members
of the classes `m i`, are the lower parts of members of the classes `m i ≫ g`, which have the upper
part in common. -/
theorem exists_above {ι : Type*} [Nonempty ι] {a c : ι → ℕ} {M : ∀ i, FramedTangleB (a i) (c i)}
    (hM : ∀ i, IsPlain (M i)) {u : ι → List Bool} {v w : List Bool}
    {m : ∀ i, FT.of (u i) ⟶ FT.of v} (hm : ∀ i, FT.IsMember (m i) (M i)) {h : ℝ}
    (hw : ∀ i, (M i).width = W) (hh : ∀ i, (M i).height = h)
    (ht : ∀ i j x y, ((x, 0, h), y) ∈ (M i).orientedCarrier →
      ((x, 0, h), y) ∈ (M j).orientedCarrier)
    (g : FT.of v ⟶ FT.of w) :
    ∃ (N K : ι → ℕ) (T : ∀ i, FramedTangleB (N i) (K i)) (U : Set (TangentPair (𝓡 3) Space))
      (h' : ℝ), h < h' ∧ (∀ x ∈ U, h ≤ x.1 0) ∧ ∀ i, IsPlain (T i) ∧ FT.IsMember (m i ≫ g) (T i) ∧
        (T i).width = W ∧ (T i).height = h' ∧ tanglePicture (T i) = tanglePicture (M i) ∪ U := by
  obtain ⟨_, _, G, hG⟩ := FramedHom.exists_isClassOf g
  have i₀ : ι := Classical.arbitrary ι
  obtain ⟨S, _, _, _, iS, -, hS, hP, -, -⟩ := FramedTangleB.exists_isotopic_isProduct_upper
    (T₁ := G) (T₂ := M i₀) (hG.1.1.trans (hm i₀).1.2.symm) (hM i₀).straight (hM i₀).vertical
    (hM i₀).blackboard
  have hG' : FramedHom.IsClassOf g S := hG.of_freeEndIsotopic iS.freeEndIsotopic
  have hS' : IsPlain S := ⟨hS.1, hS.2.1, hS.2.2⟩
  have hends : ∀ i x y, ((x, 0, 0), y) ∈ S.orientedCarrier ↔
      ((x, 0, (M i).height), y) ∈ (M i).orientedCarrier := fun i x y => by
    refine (hP.1.ends_iff x y).trans ?_
    rw [hh, hh]
    exact ⟨ht i₀ i x y, ht i i₀ x y⟩
  choose N K T hTs hTb hT using fun i => FramedTangleB.exists_isProduct (T₁ := S) (T₂ := M i)
    ((hP.1.width_eq.trans (hw i₀)).trans (hw i).symm) (hends i) hS'.straight (hM i).straight
    hS'.blackboard (hM i).blackboard
  refine ⟨N, K, T, shiftPair (boxCoord (0, 0, h)) '' tanglePicture S, S.height + h,
    lt_add_of_pos_left h S.height_pos, ?_, fun i => ⟨hS'.of_isProduct (hM i) (hT i) (hTs i) (hTb i),
      isMember_comp (hm i) hG' (hT i), ((hT i).1.width_right).trans (hw i), ?_, ?_⟩⟩
  · rintro _ ⟨_, ⟨p, q, f, hq, -, b, r, -, rfl⟩, rfl⟩
    have h1 := (S.snd_snd_mem_Icc_of_mem_orientedCarrier hq).1
    show h ≤ (boxCoord p + boxCoord (0, 0, h)) 0
    simpa [boxCoord_apply] using h1
  · rw [(hT i).1.height_eq, hh]
  · rw [tanglePicture_of_isProduct hS' (hM i) (hT i), hh]

end FurtherTheorems.SLnInjective
