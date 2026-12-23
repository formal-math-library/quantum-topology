/-
The regular ideal octahedron in barycentric coordinates.
-/
import Canon.Lemmas.Hyperbolic.Borromean.KleinCoord
import Canon.Lemmas.Topology.FundamentalShadowLink.BlowUp
import Canon.Published2.ShadowBlock

/-!
# The regular ideal octahedron in barycentric coordinates

The octahedron `|k₀| + |k₁| + |k₂| ≤ 1` lies in the tetrahedron with the corners `(1, 1, 1)`,
`(1, -1, -1)`, `(-1, 1, -1)` and `(-1, -1, 1)`.  Its points are those at which the barycentric
coordinates are at most `1/2`, and its vertices are the middles of the edges of the tetrahedron.

## Main results

* `Published2.KleinOctahedron.isEmbedding_kleinCoord`: the Klein coordinates are an embedding.
* `Published2.KleinOctahedron.octahedronCoord`: the regular ideal octahedron in barycentric
  coordinates.
* `Published2.KleinOctahedron.octahedronHomeomorph`: the regular ideal octahedron and the truncated
  tetrahedron without its edges are homeomorphic, with the faces and truncation faces as the faces
  of the octahedron.
-/

open Hyperbolic Hyperbolic.IsBorromeanStructure Topology
open FundamentalShadowLink (octBelow blowUp blowUpHomeomorph blowUp_eq_zero_iff
  blowUp_eq_two_thirds_iff)

namespace Published2.KleinOctahedron

/-- The Klein coordinates are continuous. -/
theorem continuous_kleinCoord : Continuous kleinCoord := by
  have hc : Continuous fun p : UpperHalfSpace => ((p.z, p.t) : ℂ × ℝ) := continuous_subtype_val
  have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp hc
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp hc
  have hn : Continuous fun p : UpperHalfSpace => Complex.normSq p.z + p.t ^ 2 :=
    (Complex.continuous_normSq.comp hz).add (ht.pow 2)
  have h0 : ∀ p : UpperHalfSpace, Complex.normSq p.z + p.t ^ 2 + 1 ≠ 0 := fun p =>
    (by linarith [normSq_add_sq_pos p] : (0 : ℝ) < _).ne'
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact (continuous_const.mul (Complex.continuous_re.comp hz)).div (hn.add continuous_const) h0
  · exact (continuous_const.mul (Complex.continuous_im.comp hz)).div (hn.add continuous_const) h0
  · exact (hn.sub continuous_const).div (hn.add continuous_const) h0

/-- The Klein coordinates are an embedding of hyperbolic space into `ℝ³`. -/
theorem isEmbedding_kleinCoord : IsEmbedding kleinCoord := by
  have h2 : ∀ k : {k : Fin 3 → ℝ // ∑ j, k j ^ 2 < 1}, 0 < 1 - k.1 2 := fun k => by
    have hk := k.2
    rw [Fin.sum_univ_three] at hk
    nlinarith [sq_nonneg (k.1 0), sq_nonneg (k.1 1), sq_nonneg (k.1 2 + 1)]
  let g : {k : Fin 3 → ℝ // ∑ j, k j ^ 2 < 1} → UpperHalfSpace := fun k =>
    UpperHalfSpace.mk ⟨k.1 0 / (1 - k.1 2), k.1 1 / (1 - k.1 2)⟩
      (√(1 - ∑ j, k.1 j ^ 2) / (1 - k.1 2))
      (div_pos (Real.sqrt_pos.2 (sub_pos.2 k.2)) (h2 k))
  have hk : ∀ j, Continuous fun k : {k : Fin 3 → ℝ // ∑ j, k j ^ 2 < 1} => k.1 j := fun j =>
    (continuous_apply j).comp continuous_subtype_val
  have hd : Continuous fun k : {k : Fin 3 → ℝ // ∑ j, k j ^ 2 < 1} => 1 - k.1 2 :=
    continuous_const.sub (hk 2)
  have hg : Continuous g := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (((hk 0).div hd fun k => (h2 k).ne').prodMk ((hk 1).div hd fun k => (h2 k).ne'))
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        (continuous_finsetSum _ fun j _ => (hk j).pow 2))).div hd fun k => (h2 k).ne'
  have hl : Function.LeftInverse g fun p => ⟨kleinCoord p, sum_sq_kleinCoord_lt_one p⟩ := by
    intro p
    have hN := normSq_add_sq_pos p
    have e2 : 1 - kleinCoord p 2 = 2 / (Complex.normSq p.z + p.t ^ 2 + 1) := by
      rw [kleinCoord_two]
      field_simp
      ring
    refine UpperHalfSpace.ext (Complex.ext ?_ ?_) ?_
    · change kleinCoord p 0 / (1 - kleinCoord p 2) = p.z.re
      rw [e2, kleinCoord_zero]
      field_simp
    · change kleinCoord p 1 / (1 - kleinCoord p 2) = p.z.im
      rw [e2, kleinCoord_one]
      field_simp
    · change √(1 - ∑ j, kleinCoord p j ^ 2) / (1 - kleinCoord p 2) = p.t
      rw [e2, one_sub_sum_sq_kleinCoord, show 4 * p.t ^ 2 / (Complex.normSq p.z + p.t ^ 2 + 1) ^ 2 =
        (2 * p.t / (Complex.normSq p.z + p.t ^ 2 + 1)) ^ 2 by rw [div_pow]; ring, Real.sqrt_sq (by
          have := p.t_pos
          positivity)]
      field_simp
  exact IsEmbedding.subtypeVal.comp (hl.isEmbedding hg (continuous_kleinCoord.subtype_mk _))

/-- The Klein coordinates of the points of the regular ideal octahedron: an octahedron without its
vertices. -/
def kleinOctahedron : Set (Fin 3 → ℝ) :=
  {k | ∑ j, |k j| ≤ 1 ∧ ∀ j, |k j| < 1}

/-- The octahedron without its vertices lies in the open unit ball. -/
theorem sum_sq_lt_one {k : Fin 3 → ℝ} (hk : k ∈ kleinOctahedron) : ∑ j, k j ^ 2 < 1 := by
  have h1 (j : Fin 3) : k j ^ 2 ≤ |k j| := by
    rw [← sq_abs]
    nlinarith [hk.2 j, abs_nonneg (k j)]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans hk.1 |>.lt_of_ne fun h => ?_
  have h2 := (Finset.sum_eq_sum_iff_of_le fun j _ => h1 j).1
    (le_antisymm (Finset.sum_le_sum fun j _ => h1 j) (h ▸ hk.1))
  have h3 (j : Fin 3) : k j = 0 := by
    have h4 := h2 j (Finset.mem_univ j)
    rw [← sq_abs] at h4
    refine abs_eq_zero.1 (by_contra fun h5 => (hk.2 j).ne ?_)
    exact mul_left_cancel₀ h5 (by rw [mul_one, ← sq, h4])
  simp [h3] at h

/-- The Klein coordinates of a point of the regular ideal octahedron. -/
theorem kleinCoord_mem (x : ↥idealOctahedron) : kleinCoord x ∈ kleinOctahedron := by
  refine ⟨x.2, fun j => (sq_lt_one_iff_abs_lt_one _).1 ?_⟩
  exact (Finset.single_le_sum (f := fun j => kleinCoord x j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ j)).trans_lt (sum_sq_kleinCoord_lt_one x)

/-- The regular ideal octahedron in Klein coordinates. -/
noncomputable def kleinHomeomorph : ↥idealOctahedron ≃ₜ ↥kleinOctahedron :=
  IsHomeomorph.homeomorph (fun x => ⟨kleinCoord x, kleinCoord_mem x⟩) <| by
    refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨IsEmbedding.of_comp
      (Continuous.subtype_mk (continuous_kleinCoord.comp continuous_subtype_val) _)
      continuous_subtype_val (isEmbedding_kleinCoord.comp IsEmbedding.subtypeVal), fun k => ?_⟩
    obtain ⟨x, hx⟩ := exists_kleinCoord_eq (sum_sq_lt_one k.2)
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change ∑ j, |kleinCoord x j| ≤ 1
    rw [hx]
    exact k.2.1

/-! ### Barycentric coordinates -/

/-- The signs of the corners of the tetrahedron round the octahedron. -/
def corner : Fin 4 → Fin 3 → ℤˣ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The barycentric coordinates of a point `k` of `ℝ³` in the tetrahedron round the octahedron. -/
noncomputable def weights (k : Fin 3 → ℝ) (i : Fin 4) : ℝ :=
  (1 + ∑ j, ((corner i j : ℤ) : ℝ) * k j) / 4

/-- The point with the given barycentric coordinates. -/
noncomputable def unweights (q : Fin 4 → ℝ) (j : Fin 3) : ℝ :=
  ∑ i, ((corner i j : ℤ) : ℝ) * q i

/-- The points of the octahedron that are not vertices. -/
theorem weights_mem_octBelow {k : Fin 3 → ℝ} (hk : k ∈ kleinOctahedron) :
    weights k ∈ octBelow 1 := by
  obtain ⟨h1, h2⟩ := hk
  rw [Fin.sum_univ_three] at h1
  have a0 := abs_le.1 (le_refl |k 0|)
  have a1 := abs_le.1 (le_refl |k 1|)
  have a2 := abs_le.1 (le_refl |k 2|)
  have b0 := abs_lt.1 (h2 0)
  have b1 := abs_lt.1 (h2 1)
  have b2 := abs_lt.1 (h2 2)
  refine ⟨⟨fun i => ?_, ?_⟩, fun i j hij => ?_⟩
  · fin_cases i <;> simp [weights, corner, Fin.sum_univ_three] <;> constructor <;> linarith
  · simp [weights, corner, Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simp [weights, corner, Fin.sum_univ_three]; linarith

/-- The points of the octahedron that are not vertices. -/
theorem unweights_mem_kleinOctahedron {q : Fin 4 → ℝ} (hq : q ∈ octBelow 1) :
    unweights q ∈ kleinOctahedron := by
  obtain ⟨⟨hb, hs⟩, hp⟩ := hq
  have l0 := hb 0
  have l1 := hb 1
  have l2 := hb 2
  have l3 := hb 3
  have p01 := hp 0 1 (by decide)
  have p02 := hp 0 2 (by decide)
  have p03 := hp 0 3 (by decide)
  have p12 := hp 1 2 (by decide)
  have p13 := hp 1 3 (by decide)
  have p23 := hp 2 3 (by decide)
  rw [Fin.sum_univ_four] at hs
  have e0 : unweights q 0 = q 0 + q 1 - q 2 - q 3 := by
    simp [unweights, corner, Fin.sum_univ_four]; ring
  have e1 : unweights q 1 = q 0 - q 1 + q 2 - q 3 := by
    simp [unweights, corner, Fin.sum_univ_four]; ring
  have e2 : unweights q 2 = q 0 - q 1 - q 2 + q 3 := by
    simp [unweights, corner, Fin.sum_univ_four]; ring
  refine ⟨?_, fun j => ?_⟩
  · rw [Fin.sum_univ_three, e0, e1, e2]
    rcases abs_cases (q 0 + q 1 - q 2 - q 3) with ⟨e, -⟩ | ⟨e, -⟩ <;>
    rcases abs_cases (q 0 - q 1 + q 2 - q 3) with ⟨e', -⟩ | ⟨e', -⟩ <;>
    rcases abs_cases (q 0 - q 1 - q 2 + q 3) with ⟨e'', -⟩ | ⟨e'', -⟩ <;>
    rw [e, e', e''] <;> linarith
  · fin_cases j <;> dsimp <;> first
      | (rw [e0, abs_lt]; constructor <;> linarith)
      | (rw [e1, abs_lt]; constructor <;> linarith)
      | (rw [e2, abs_lt]; constructor <;> linarith)

/-- **The regular ideal octahedron in barycentric coordinates.** -/
noncomputable def octahedronCoord : ↥idealOctahedron ≃ₜ ↥(octBelow 1) :=
  kleinHomeomorph.trans
    { toFun := fun k => ⟨weights k, weights_mem_octBelow k.2⟩
      invFun := fun q => ⟨unweights q, unweights_mem_kleinOctahedron q.2⟩
      left_inv := fun k => Subtype.ext <| funext fun j => by
        fin_cases j <;> simp [unweights, weights, corner, Fin.sum_univ_four, Fin.sum_univ_three] <;>
          ring
      right_inv := fun q => Subtype.ext <| funext fun i => by
        have hq := q.2.1.2
        rw [Fin.sum_univ_four] at hq
        fin_cases i <;> simp [unweights, weights, corner, Fin.sum_univ_four, Fin.sum_univ_three] <;>
          linarith
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun _ =>
        (continuous_const.add (continuous_finsetSum _ fun j _ => continuous_const.mul
          ((continuous_apply j).comp continuous_subtype_val))).div_const 4) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ =>
        continuous_finsetSum _ fun i _ => continuous_const.mul
          ((continuous_apply i).comp continuous_subtype_val)) _ }

/-- The coordinate of a corner is a half on the face of the octahedron towards the corner. -/
theorem octahedronCoord_eq_half_iff (x : ↥idealOctahedron) (i : Fin 4) :
    (octahedronCoord x).1 i = 1 / 2 ↔ x.1 ∈ idealOctahedronFace (corner i) := by
  change (1 + ∑ j, ((corner i j : ℤ) : ℝ) * kleinCoord x j) / 4 = 1 / 2 ↔ _ ∧ _
  rw [and_iff_right x.2]
  constructor <;> intro h <;> linarith

/-- The coordinate of a corner is zero on the face of the octahedron away from the corner. -/
theorem octahedronCoord_eq_zero_iff (x : ↥idealOctahedron) (i : Fin 4) :
    (octahedronCoord x).1 i = 0 ↔ x.1 ∈ idealOctahedronFace (-corner i) := by
  change (1 + ∑ j, ((corner i j : ℤ) : ℝ) * kleinCoord x j) / 4 = 0 ↔ _ ∧ _
  have h : ∑ j, (((-corner i) j : ℤ) : ℝ) * kleinCoord x j =
      -∑ j, ((corner i j : ℤ) : ℝ) * kleinCoord x j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp
  rw [and_iff_right x.2, h]
  constructor <;> intro h <;> linarith

/-! ### The truncated tetrahedron -/

open ShadowBlock

/-- **The regular ideal octahedron is homeomorphic to the truncated tetrahedron without its
edges**. -/
noncomputable def octahedronHomeomorph : ↥idealOctahedron ≃ₜ openPiece :=
  (octahedronCoord.trans blowUpHomeomorph).trans
    { toFun := fun q => ⟨q.block, q.2.2⟩
      invFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (p := (· ∈ openPiece))
        FundamentalShadowLink.OpenPiece.continuous_block _
      continuous_invFun := Continuous.subtype_mk (f := fun p : openPiece => p.1.1)
        (continuous_subtype_val.comp continuous_subtype_val) _ }

/-- Four faces of the octahedron go to the truncation faces. -/
theorem octahedronHomeomorph_mem_triangle_iff (x : ↥idealOctahedron) (i : Fin 4) :
    (octahedronHomeomorph x).1 ∈ triangle i ↔ x.1 ∈ idealOctahedronFace (corner i) :=
  (blowUp_eq_two_thirds_iff (octahedronCoord x).2 i).trans (octahedronCoord_eq_half_iff x i)

/-- The four opposite faces of the octahedron go to the faces. -/
theorem octahedronHomeomorph_mem_hexagon_iff (x : ↥idealOctahedron) (i : Fin 4) :
    (octahedronHomeomorph x).1 ∈ hexagon i ↔ x.1 ∈ idealOctahedronFace (-corner i) :=
  (blowUp_eq_zero_iff (octahedronCoord x).2 i).trans (octahedronCoord_eq_zero_iff x i)

end Published2.KleinOctahedron
