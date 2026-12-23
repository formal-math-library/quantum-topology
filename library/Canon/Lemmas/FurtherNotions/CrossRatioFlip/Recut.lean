/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FockGoncharov.Atlas.Reconstruction
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange

/-!
# The flags of a framed local system after a diagonal exchange

Each of the two new triangles of a diagonal exchange is made of two halves of the old triangles. So
the flags at the corners of a new triangle are flags at corners of the old ones, and the parallel
transport inside a new triangle, from the middle of the square to one of its sides, is a parallel
transport inside an old one.

## Main definitions

* `FurtherNotions.CrossRatioFlip.IsRecut`: a triangle of one triangulation is made of two halves of
  triangles of another one.
* `FurtherNotions.CrossRatioFlip.flagAt`: the flags at the corners of a triangle, seen from the
  midpoint of a side.

## Main statements

* `FurtherNotions.CrossRatioFlip.isRecut_fst`, `FurtherNotions.CrossRatioFlip.isRecut_snd`: the two new
  triangles of a diagonal exchange.
* `FurtherNotions.CrossRatioFlip.IsRecut.flagAt_diag`,
  `FurtherNotions.CrossRatioFlip.IsRecut.flagAt_add_one`,
  `FurtherNotions.CrossRatioFlip.IsRecut.flagAt_add_two`: the flags of a new triangle at its sides.
-/

open CategoryTheory Filter FockGoncharov Surface Surface.DiagonalExchange Topology
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.CrossRatioFlip

/-! ### The two halves of a triangle -/

section Halves

/-- The half of the triangle next to the vertex `k + 1`, up to the median from `k + 2`. -/
def halfA (k : Fin 3) : Set idealTriangle :=
  {x | (x : Fin 3 → ℝ) k ≤ (x : Fin 3 → ℝ) (k + 1)}

/-- The half of the triangle next to the vertex `k`, up to the median from `k + 2`. -/
def halfB (k : Fin 3) : Set idealTriangle :=
  {x | (x : Fin 3 → ℝ) (k + 1) ≤ (x : Fin 3 → ℝ) k}

/-- The half next to the vertex `k + 1` is convex. -/
theorem trianglePath_mem_halfA {k : Fin 3} (x : idealTriangle) (hx : x ∈ halfA k)
    (y : idealTriangle) (hy : y ∈ halfA k) (t : unitInterval) : trianglePath x y t ∈ halfA k := by
  have h : ∀ i, (trianglePath x y t : Fin 3 → ℝ) i =
      (1 - (t : ℝ)) * (x : Fin 3 → ℝ) i + t * (y : Fin 3 → ℝ) i := fun _ => rfl
  simp only [halfA, Set.mem_ofPred_eq, h] at hx hy ⊢
  have h0 := t.2.1
  have h1 := t.2.2
  nlinarith

/-- The half next to the vertex `k` is convex. -/
theorem trianglePath_mem_halfB {k : Fin 3} (x : idealTriangle) (hx : x ∈ halfB k)
    (y : idealTriangle) (hy : y ∈ halfB k) (t : unitInterval) : trianglePath x y t ∈ halfB k := by
  have h : ∀ i, (trianglePath x y t : Fin 3 → ℝ) i =
      (1 - (t : ℝ)) * (x : Fin 3 → ℝ) i + t * (y : Fin 3 → ℝ) i := fun _ => rfl
  simp only [halfB, Set.mem_ofPred_eq, h] at hx hy ⊢
  have h0 := t.2.1
  have h1 := t.2.2
  nlinarith

/-- Points of the triangle tend to a vertex when their coordinate there tends to one. -/
theorem tendsto_vertex {α : Type*} {l : Filter α} {w : α → idealTriangle} {j : Fin 3}
    (h : Tendsto (fun t => (w t : Fin 3 → ℝ) j) l (𝓝 1)) :
    Tendsto w l (comap Subtype.val (𝓝 (Pi.single j 1 : Fin 3 → ℝ))) := by
  refine tendsto_comap_iff.2 (tendsto_pi_nhds.2 fun i => ?_)
  by_cases hi : i = j
  · subst hi
    rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hi]
    have h' : Tendsto (fun t => 1 - (w t : Fin 3 → ℝ) j) l (𝓝 0) := by
      simpa using h.const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
      (fun t => idealTriangle_nonneg (w t).2 i) fun t => ?_
    have h0 := idealTriangle_nonneg (w t).2
    have hs := idealTriangle_sum (w t).2 j
    show (w t : Fin 3 → ℝ) i ≤ 1 - (w t : Fin 3 → ℝ) j
    rcases fin_three_cases j i with rfl | rfl | rfl
    · exact absurd rfl hi
    · linarith [h0 (j + 2)]
    · linarith [h0 (j + 1)]

/-- The coordinates of the midpoint of a side. -/
theorem triangleMid_apply (j i : Fin 3) :
    (triangleMid j : Fin 3 → ℝ) i = if i = j + 2 then 0 else 1 / 2 := by
  simp only [triangleMid, sideAt]
  split_ifs <;> norm_num

/-- The midpoints of the sides `k` and `k + 1` in the half next to the vertex `k + 1`. -/
theorem pieceA_mid (k : Fin 3) :
    (triangleMid k ∈ halfA k ∧ pieceA k k (triangleMid k) = triangleMid k) ∧
      triangleMid (k + 1) ∈ halfA k ∧ pieceA k k (triangleMid (k + 1)) = triangleMid (k + 2) := by
  have h : triangleMid k ∈ halfA k := by
    simp only [halfA, Set.mem_ofPred_eq, triangleMid_apply]
    fin_cases k <;> simp
  have h' : triangleMid (k + 1) ∈ halfA k := by
    simp only [halfA, Set.mem_ofPred_eq, triangleMid_apply]
    fin_cases k <;> simp
  obtain ⟨h0, h1, h2⟩ := pieceA_coords k k h
  obtain ⟨h0', h1', h2'⟩ := pieceA_coords k k h'
  refine ⟨⟨h, ext_at k ?_ ?_ ?_⟩, h', ext_at k ?_ ?_ ?_⟩ <;>
    simp only [h0, h1, h2, h0', h1', h2', triangleMid_apply] <;> fin_cases k <;> simp

/-- The midpoints of the sides `k` and `k + 2` in the half next to the vertex `k`. -/
theorem pieceB_mid (k l : Fin 3) :
    (triangleMid k ∈ halfB k ∧ pieceB k l (triangleMid k) = triangleMid l) ∧
      triangleMid (k + 2) ∈ halfB k ∧ pieceB k l (triangleMid (k + 2)) = triangleMid (l + 1) := by
  have h : triangleMid k ∈ halfB k := by
    simp only [halfB, Set.mem_ofPred_eq, triangleMid_apply]
    fin_cases k <;> simp
  have h' : triangleMid (k + 2) ∈ halfB k := by
    simp only [halfB, Set.mem_ofPred_eq, triangleMid_apply]
    fin_cases k <;> simp
  obtain ⟨h0, h1, h2⟩ := pieceB_coords k l h
  obtain ⟨h0', h1', h2'⟩ := pieceB_coords k l h'
  refine ⟨⟨h, ext_at l ?_ ?_ ?_⟩, h', ext_at l ?_ ?_ ?_⟩ <;>
    simp only [h0, h1, h2, h0', h1', h2', triangleMid_apply] <;> fin_cases k <;> fin_cases l <;>
    simp

end Halves

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T T' : IdealTriangulation ↥((P : Set M)ᶜ) F E} {L : FramedLocalSystem K m P}

/-! ### Triangles made of two halves -/

/-- The face `f` of `T'` is made of two halves of faces of `T`: next to its side `k` the half of
the face `f` and the half of the face `g` which a new diagonal cuts out of the square that these
two faces form along the side `k` of `f` and the side `l` of `g`. -/
def IsRecut (T T' : IdealTriangulation ↥((P : Set M)ᶜ) F E) (f : F) (k : Fin 3) (g : F)
    (l : Fin 3) : Prop :=
  (∀ x ∈ halfA k, T'.faceMap f x = T.faceMap f (pieceA k k x)) ∧
    ∀ x ∈ halfB k, T'.faceMap f x = T.faceMap g (pieceB k l x)

/-- On a convex part of a face of `T'` that a continuous map carries into a face of `T`, the
transport inside the first face is that inside the second. -/
theorem transport_piece {f g : F} {φ : idealTriangle → idealTriangle} (hφ : Continuous φ)
    {s : Set idealTriangle} (hs : ∀ x ∈ s, ∀ y ∈ s, ∀ t, trianglePath x y t ∈ s)
    (h : ∀ x ∈ s, T'.faceMap f x = T.faceMap g (φ x)) {x y : idealTriangle} (hx : x ∈ s)
    (hy : y ∈ s) : classTransport L.localSystem (T'.faceClass f x y) =
      classTransport L.localSystem (T.faceClass g (φ x) (φ y)) := by
  have key : ∀ {a b a' b' : ↥((P : Set M)ᶜ)} (γ : Path a b) (γ' : Path a' b'),
      (∀ t, γ t = γ' t) → transport L.localSystem γ = transport L.localSystem γ' := by
    intro a b a' b' γ γ' e
    obtain rfl : a = a' := by simpa using e 0
    obtain rfl : b = b' := by simpa using e 1
    rw [show γ = γ' from Path.ext (funext e)]
  rw [← T.faceClass_eq g ((trianglePath x y).map hφ)]
  exact key _ _ fun t => h _ (hs x hx y hy t)

section Transport

variable {f g : F} {k l : Fin 3}

/-- The transport from the middle of the square to the side after the new diagonal. -/
theorem IsRecut.transport_add_one (h : IsRecut T T' f k g l) :
    classTransport L.localSystem (T'.faceClass f (triangleMid k) (triangleMid (k + 1))) =
      classTransport L.localSystem (T.faceClass f (triangleMid k) (triangleMid (k + 2))) := by
  obtain ⟨⟨m0, e0⟩, m1, e1⟩ := pieceA_mid k
  rw [transport_piece (continuous_pieceA k k) trianglePath_mem_halfA h.1 m0 m1, e0, e1]

/-- The transport from the middle of the square to the side before the new diagonal. -/
theorem IsRecut.transport_add_two (h : IsRecut T T' f k g l) :
    classTransport L.localSystem (T'.faceClass f (triangleMid k) (triangleMid (k + 2))) =
      classTransport L.localSystem (T.faceClass g (triangleMid l) (triangleMid (l + 1))) := by
  obtain ⟨⟨m0, e0⟩, m1, e1⟩ := pieceB_mid k l
  rw [transport_piece (continuous_pieceB k l) trianglePath_mem_halfB h.2 m0 m1, e0, e1]

end Transport

/-! ### The faces of a diagonal exchange -/

section Exchange

variable [DecidableEq F] {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- The first new triangle of a diagonal exchange. -/
theorem isRecut_fst (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    IsRecut T (T.diagonalExchange hf hd) f₁ k₁ f₂ k₂ := by
  constructor
  · intro x hx
    rw [T.diagonalExchange_faceMap, face_fst, if_pos (show (x : Fin 3 → ℝ) k₁ ≤ _ from hx)]
    rfl
  · intro x hx
    rw [T.diagonalExchange_faceMap, face_fst]
    split_ifs with h
    · obtain ⟨a1, a2, a3⟩ := pieceA_coords k₁ k₁ h
      obtain ⟨b1, b2, b3⟩ := pieceB_coords k₁ k₂ hx
      have he : (x : Fin 3 → ℝ) k₁ = (x : Fin 3 → ℝ) (k₁ + 1) := le_antisymm h hx
      exact congrArg T.toHomeomorph (mk_diag_eq hf hd (by rw [a3, he, sub_self])
        (by rw [b3, he, sub_self]) (by rw [b1, a2, he]) (by rw [b2, a1, he]))
    · rfl

/-- The second new triangle of a diagonal exchange. -/
theorem isRecut_snd (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    IsRecut T (T.diagonalExchange hf hd) f₂ k₂ f₁ k₁ := by
  constructor
  · intro x hx
    rw [T.diagonalExchange_faceMap, face_snd hf]
    split_ifs with h
    · obtain ⟨a1, a2, a3⟩ := pieceA_coords k₂ k₂ hx
      obtain ⟨b1, b2, b3⟩ := pieceB_coords k₂ k₁ h
      have he : (x : Fin 3 → ℝ) k₂ = (x : Fin 3 → ℝ) (k₂ + 1) := le_antisymm hx h
      exact congrArg T.toHomeomorph (mk_diag_eq hf hd (by rw [b3, he, sub_self])
        (by rw [a3, he, sub_self]) (by rw [b2, a1, he]) (by rw [b1, a2, he]))
    · rfl
  · intro x hx
    rw [T.diagonalExchange_faceMap, face_snd hf, if_pos (show (x : Fin 3 → ℝ) (k₂ + 1) ≤ _ from hx)]
    rfl

/-- The other faces do not change. -/
theorem faceMap_diagonalExchange_of_ne (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) {f : F}
    (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) (x : idealTriangle) :
    (T.diagonalExchange hf hd).faceMap f x = T.faceMap f x := by
  rw [T.diagonalExchange_faceMap, face_of_ne h₁ h₂]
  rfl

/-- The sides glued after the exchange are the sides glued before it, read through the permutation
of the sides. -/
theorem isMate_diagonalExchange (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    {q r : F × Fin 3} : (T.diagonalExchange hf hd).IsMate q r ↔
      T.IsMate (perm f₁ k₁ f₂ k₂ q) (perm f₁ k₁ f₂ k₂ r) := by
  refine and_congr (perm f₁ k₁ f₂ k₂).injective.ne_iff.symm ?_
  rw [← flipSide_eq k₁ k₂ T.side hf, ← flipSide_eq k₁ k₂ T.side hf]
  rfl

/-- The permutation of the sides fixes the two sides of the diagonal. -/
theorem perm_diag (hf : f₁ ≠ f₂) :
    perm f₁ k₁ f₂ k₂ (f₁, k₁) = (f₁, k₁) ∧ perm f₁ k₁ f₂ k₂ (f₂, k₂) = (f₂, k₂) := by
  have n1 : ∀ (f : F) (k : Fin 3), ((f, k) : F × Fin 3) ≠ (f, k + 1) := fun f k h =>
    fin_three_add_one_ne k (congrArg Prod.snd h).symm
  have n2 : ∀ (f : F) (k : Fin 3), ((f, k) : F × Fin 3) ≠ (f, k + 2) := fun f k h =>
    fin_three_add_two_ne k (congrArg Prod.snd h).symm
  exact ⟨perm_of_ne k₁ k₂ (n1 _ _) (n2 _ _) (fun h => hf (congrArg Prod.fst h))
      fun h => hf (congrArg Prod.fst h),
    perm_of_ne k₁ k₂ (fun h => hf (congrArg Prod.fst h).symm)
      (fun h => hf (congrArg Prod.fst h).symm) (n1 _ _) (n2 _ _)⟩

/-- The new diagonal is glued along the same two sides as the old one. -/
theorem isMate_diag (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    (T.diagonalExchange hf hd).IsMate (f₁, k₁) (f₂, k₂) := by
  rw [isMate_diagonalExchange, (perm_diag hf).1, (perm_diag hf).2]
  exact ⟨fun h => hf (congrArg Prod.fst h), hd⟩

end Exchange

/-! ### The flags at the corners -/

section Flags

variable [CompactSpace M] [T2Space M]

/-- The flag at a corner of a face of `T'` which a continuous map carries, on a convex part that
reaches the corner, into a face of `T`. -/
theorem isCornerFlag_piece {f g : F} {φ : idealTriangle → idealTriangle} (hφ : Continuous φ)
    {s : Set idealTriangle} (hs : ∀ x ∈ s, ∀ y ∈ s, ∀ t, trianglePath x y t ∈ s)
    (h : ∀ x ∈ s, T'.faceMap f x = T.faceMap g (φ x)) {i j : Fin 3} {u : ℝ → idealTriangle}
    (hu : Tendsto u (𝓝[>] 0) (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))))
    (hus : ∀ᶠ t in 𝓝[>] 0, u t ∈ s)
    (hφu : Tendsto (φ ∘ u) (𝓝[>] 0) (comap Subtype.val (𝓝 (Pi.single j 1 : Fin 3 → ℝ))))
    {y : idealTriangle} (hy : y ∈ s) {G : Flag K m} (hG : IsCornerFlag T L g j (φ y) G) :
    IsCornerFlag T' L f i y G := by
  obtain ⟨G', hG'⟩ := exists_isCornerFlag T' L f i y
  suffices G = G' from this ▸ hG'
  obtain ⟨p, hp, hG⟩ := isCornerFlag_iff.1 hG
  obtain ⟨p', hp', hG'⟩ := isCornerFlag_iff.1 hG'
  obtain rfl : p = p' := Subtype.ext (tendsto_nhds_unique (hp.comp hφu)
    ((hp'.comp hu).congr' (hus.mono fun t ht => congrArg Subtype.val (h _ ht))))
  obtain ⟨t, ht, h1, h2⟩ := (hus.and ((hφu.eventually hG).and (hu.eventually hG'))).exists
  rw [h1, h2, transport_piece hφ hs h ht hy, h _ ht]
  rfl

/-- The flags at the corners of a new face, seen from the middle of the square. -/
theorem IsRecut.isCornerFlag {f g : F} {k l : Fin 3} (h : IsRecut T T' f k g l) {a b d : Flag K m}
    (ha : IsCornerFlag T L f k (triangleMid k) a)
    (hb : IsCornerFlag T L g (l + 2) (triangleMid l) b)
    (hd : IsCornerFlag T L f (k + 2) (triangleMid k) d) :
    IsCornerFlag T' L f k (triangleMid k) b ∧ IsCornerFlag T' L f (k + 1) (triangleMid k) d ∧
      IsCornerFlag T' L f (k + 2) (triangleMid k) a := by
  obtain ⟨⟨mA, eA⟩, -⟩ := pieceA_mid k
  obtain ⟨⟨mB, eB⟩, -⟩ := pieceB_mid k l
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝 1) := by simpa using ht.const_sub 1
  have ht2 : Tendsto (fun t : ℝ => 1 - 2 * t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (ht.const_mul 2).const_sub 1
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 / 2 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨u, v, hu, hv, huv⟩ := exists_sidePoints_tendsto k k
  obtain ⟨_, w, _, hw, hww⟩ := exists_sidePoints_tendsto k (k + 1)
  rw [fin_three_add_one_add_one] at hw
  have e0 : ∀ t : ℝ, sideAt (k + 1) t k = 0 := fun t => by
    simpa [show k + 1 + 2 = k by fin_cases k <;> rfl] using sideAt_add_two (k + 1) t
  refine ⟨?_, ?_, ?_⟩
  · have hus : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ∈ halfB k := (hs.and huv).mono fun t ht => by
      simp only [halfB, Set.mem_ofPred_eq, ht.2.1, sideAt_self, sideAt_add_one]
      linarith [ht.1.2]
    refine isCornerFlag_piece (continuous_pieceB k l) trianglePath_mem_halfB h.2 hu hus
      (tendsto_vertex (ht2.congr' ((hus.and huv).mono fun t ht => ?_))) mB (eB ▸ hb)
    show 1 - 2 * t = (pieceB k l (u t) : Fin 3 → ℝ) (l + 2)
    rw [(pieceB_coords k l ht.1).2.2, ht.2.1, sideAt_self, sideAt_add_one]
    ring
  · have hus : ∀ᶠ t in 𝓝[>] (0 : ℝ), v t ∈ halfA k := (hs.and huv).mono fun t ht => by
      simp only [halfA, Set.mem_ofPred_eq, ht.2.2, sideAt_self, sideAt_add_one]
      linarith [ht.1.2]
    refine isCornerFlag_piece (continuous_pieceA k k) trianglePath_mem_halfA h.1 hv hus
      (tendsto_vertex (ht2.congr' ((hus.and huv).mono fun t ht => ?_))) mA (eA.symm ▸ hd)
    show 1 - 2 * t = (pieceA k k (v t) : Fin 3 → ℝ) (k + 2)
    rw [(pieceA_coords k k ht.1).2.2, ht.2.2, sideAt_self, sideAt_add_one]
    ring
  · have hus : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ halfA k := (hs.and hww).mono fun t ht => by
      simp only [halfA, Set.mem_ofPred_eq, ht.2.2, sideAt_self, e0]
      linarith [ht.1.1]
    refine isCornerFlag_piece (continuous_pieceA k k) trianglePath_mem_halfA h.1 hw hus
      (tendsto_vertex (ht1.congr' ((hus.and hww).mono fun t ht => ?_))) mA (eA.symm ▸ ha)
    show 1 - t = (pieceA k k (w t) : Fin 3 → ℝ) k
    rw [(pieceA_coords k k ht.1).1, ht.2.2, e0, zero_add, ← fin_three_add_one_add_one,
      sideAt_add_one]

variable (T L) in
/-- The flags at the corners of a triangle, seen from the midpoint of the side `q` and counted
from the start of that side. -/
def flagAt (q : F × Fin 3) (j : Fin 3) : Flag K m :=
  (exists_isCornerFlag T L q.1 (q.2 + j) (triangleMid q.2)).choose

variable (T L) in
/-- The defining property of `flagAt`. -/
theorem isCornerFlag_flagAt (q : F × Fin 3) (j : Fin 3) :
    IsCornerFlag T L q.1 (q.2 + j) (triangleMid q.2) (flagAt T L q j) :=
  (exists_isCornerFlag T L q.1 (q.2 + j) (triangleMid q.2)).choose_spec

variable (T L) in
/-- The flag at the start of a side. -/
theorem isCornerFlag_flagAt_zero (q : F × Fin 3) :
    IsCornerFlag T L q.1 q.2 (triangleMid q.2) (flagAt T L q 0) := by
  simpa only [add_zero] using isCornerFlag_flagAt T L q 0

/-- The flag at a corner is unique. -/
theorem flagAt_eq {q : F × Fin 3} {j : Fin 3} {G : Flag K m}
    (h : IsCornerFlag T L q.1 (q.2 + j) (triangleMid q.2) G) : flagAt T L q j = G :=
  (isCornerFlag_flagAt T L q j).unique h

/-- The flag at the start of a side is unique. -/
theorem flagAt_zero_eq {q : F × Fin 3} {G : Flag K m}
    (h : IsCornerFlag T L q.1 q.2 (triangleMid q.2) G) : flagAt T L q 0 = G :=
  (isCornerFlag_flagAt_zero T L q).unique h

/-- Glued sides have the same flags at their common corners. -/
theorem flagAt_mate {q r : F × Fin 3} (h : T.IsMate q r) : flagAt T L q 0 = flagAt T L r 1 := by
  exact (isCornerFlag_flagAt_zero T L q).eq_of_isMate h (isCornerFlag_flagAt T L r 1)

/-- The flags of a face that is the same for both triangulations. -/
theorem flagAt_congr {f : F} (h : ∀ x, T'.faceMap f x = T.faceMap f x) (i j : Fin 3) :
    flagAt T' L (f, i) j = flagAt T L (f, i) j := by
  obtain ⟨u, -, hu, -, -⟩ := exists_sidePoints_tendsto (i + j) i
  exact flagAt_eq (isCornerFlag_piece (s := Set.univ) continuous_id (fun _ _ _ _ _ => trivial)
    (fun x _ => h x) hu (Eventually.of_forall fun _ => trivial) hu trivial
    (isCornerFlag_flagAt T L (f, i) j))

/-- The flags seen from the midpoint of another side of the same face. -/
theorem flagAt_move {f : F} {i i' j j' : Fin 3} (h : i + j = i' + j') :
    flagAt T L (f, i') j' = classTransport L.localSystem
      (T.faceClass f (triangleMid i) (triangleMid i')) • flagAt T L (f, i) j := by
  refine flagAt_eq ?_
  rw [show ((f, i') : F × Fin 3).2 + j' = i + j from h.symm]
  exact (isCornerFlag_flagAt T L (f, i) j).move _

variable {f g : F} {k l : Fin 3}

/-- The flags of a new face, seen from the middle of the square. -/
theorem IsRecut.flagAt_diag (h : IsRecut T T' f k g l) :
    flagAt T' L (f, k) 0 = flagAt T L (g, l) 2 ∧ flagAt T' L (f, k) 1 = flagAt T L (f, k) 2 ∧
      flagAt T' L (f, k) 2 = flagAt T L (f, k) 0 := by
  obtain ⟨h1, h2, h3⟩ := h.isCornerFlag (isCornerFlag_flagAt_zero T L (f, k))
    (isCornerFlag_flagAt T L (g, l) 2) (isCornerFlag_flagAt T L (f, k) 2)
  exact ⟨flagAt_zero_eq h1, flagAt_eq h2, flagAt_eq h3⟩

/-- The flags of a new face at its side after the new diagonal, and those of the old face at the
same side: only the opposite corner has changed. -/
theorem IsRecut.flagAt_add_one (h : IsRecut T T' f k g l) : ∃ u : PGL(m, K),
    (flagAt T' L (f, k + 1) 0 = u • flagAt T L (f, k) 2 ∧
      flagAt T' L (f, k + 1) 1 = u • flagAt T L (f, k) 0 ∧
      flagAt T' L (f, k + 1) 2 = u • flagAt T L (g, l) 2) ∧
    flagAt T L (f, k + 2) 0 = u • flagAt T L (f, k) 2 ∧
      flagAt T L (f, k + 2) 1 = u • flagAt T L (f, k) 0 ∧
      flagAt T L (f, k + 2) 2 = u • flagAt T L (f, k) 1 := by
  obtain ⟨h0, h1, h2⟩ := h.flagAt_diag (L := L)
  refine ⟨_, ⟨?_, ?_, ?_⟩, flagAt_move (i := k) (by fin_cases k <;> rfl),
    flagAt_move (by fin_cases k <;> rfl), flagAt_move (by fin_cases k <;> rfl)⟩
  · rw [← h1, ← h.transport_add_one]
    exact flagAt_move (by fin_cases k <;> rfl)
  · rw [← h2, ← h.transport_add_one]
    exact flagAt_move (by fin_cases k <;> rfl)
  · rw [← h0, ← h.transport_add_one]
    exact flagAt_move (by fin_cases k <;> rfl)

/-- The flags of a new face at its side before the new diagonal, and those of the old face at the
same side: only the opposite corner has changed. -/
theorem IsRecut.flagAt_add_two (h : IsRecut T T' f k g l) (hm : T.IsMate (f, k) (g, l)) :
    ∃ u : PGL(m, K),
    (flagAt T' L (f, k + 2) 0 = u • flagAt T L (f, k) 0 ∧
      flagAt T' L (f, k + 2) 1 = u • flagAt T L (g, l) 2 ∧
      flagAt T' L (f, k + 2) 2 = u • flagAt T L (f, k) 2) ∧
    flagAt T L (g, l + 1) 0 = u • flagAt T L (f, k) 0 ∧
      flagAt T L (g, l + 1) 1 = u • flagAt T L (g, l) 2 ∧
      flagAt T L (g, l + 1) 2 = u • flagAt T L (f, k) 1 := by
  obtain ⟨h0, h1, h2⟩ := h.flagAt_diag (L := L)
  refine ⟨_, ⟨?_, ?_, ?_⟩, ?_, flagAt_move (i := l) (by fin_cases l <;> rfl), ?_⟩
  · rw [← h2, ← h.transport_add_two]
    exact flagAt_move (by fin_cases k <;> rfl)
  · rw [← h0, ← h.transport_add_two]
    exact flagAt_move (by fin_cases k <;> rfl)
  · rw [← h1, ← h.transport_add_two]
    exact flagAt_move (by fin_cases k <;> rfl)
  · rw [flagAt_mate hm]
    exact flagAt_move (by fin_cases l <;> rfl)
  · rw [← flagAt_mate hm.symm]
    exact flagAt_move (by fin_cases l <;> rfl)

end Flags

end FurtherNotions.CrossRatioFlip
