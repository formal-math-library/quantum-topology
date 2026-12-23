/-
Matched ideal tetrahedra and the official gluings of ideal tetrahedra.
-/
import Canon.Lemmas.Links2.HyperbolicGluing
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.IdealGlue
import Canon.Lemmas.Links2.Proofs.Hyperbolic.ConvexHull
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellHat

/-!
# Matched ideal tetrahedra

The data `Canon.IdealGluing` of the proofs describe ideal tetrahedra with paired faces. The ideal
vertices are given by vectors of `ℂ²`, whose lengths record horospheres at the vertices. When the
data are matched, the tetrahedra, the face pairing and the matrices form an official gluing
`Published2.HyperbolicGluing`, whose matrices carry horospheres to horospheres.

## Main definitions

* `Published2.Links.IdealGluing.gluing`: the official gluing of matched ideal tetrahedra.

## Main results

* `Published2.Links.IdealGluing.isMatched_iff`: the conditions on the faces agree.
* `Published2.Links.IdealGluing.exists_gluing_eq_iff`: the official gluings that arise.
-/

noncomputable section

open Matrix
open Canon.IdealTetrahedron (IsIndependent nullForm nullSum closedCell coord pointCoord)
open Hyperbolic (moebiusAtInfinity moebius idealSimplex idealPointMatrix)
open Hyperbolic.UpperHalfSpace (toOther)
open Published2.IdealTetrahedron (face)
open VolumeConjecture.Expansion (vectorPoint ne_zero_of_isIndependent)
open scoped MatrixGroups OnePoint

namespace Published2.Links.IdealGluing

/-- The Möbius transformation of a matrix carries the point at infinity of a vector to that of the
product of the matrix with the vector. -/
theorem moebiusAtInfinity_vectorPoint (g : SL(2, ℂ)) {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    moebiusAtInfinity g (vectorPoint w) =
      vectorPoint ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) := by
  rw [vectorPoint, ← DecoratedSimplex.SignedVec.point_mk _
    (VolumeConjecture.Expansion.pair_ne_zero hw), Hyperbolic.moebiusAtInfinity_point,
    DecoratedSimplex.smul_mk, DecoratedSimplex.SignedVec.point_mk, vectorPoint]
  congr 1
  simp [DecoratedSimplex.act, mulVec, dotProduct, Fin.sum_univ_two]

/-- The null form of a nonzero vector is a positive multiple of the official null matrix of its
point at infinity. -/
theorem exists_nullForm_eq {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ nullForm w = c • idealPointMatrix (vectorPoint w) := by
  rw [← HyperbolicHull.idealPointMatrix_eq]
  exact IdealTetrahedron.exists_nullForm_eq hw

/-- The Hermitian matrix of a point is the official one. -/
theorem toHermitian_toOther (p : Hyperbolic.UpperHalfSpace) :
    (toOther p).toHermitian = Hyperbolic.HalfSpaceAux.herm p.z p.t := by
  rw [HermitianModel.toHermitian_toOther]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hyperbolic.HalfSpaceAux.herm, HermitianModel.toHermitian, div_eq_inv_mul]

/-- The weights of a point on the official null matrices of four vertices are positive multiples of
its coordinates on the null forms. -/
theorem exists_herm_eq_sum_iff {v : Fin 4 → Fin 2 → ℂ} (hv : IsIndependent v) :
    ∃ r : Fin 4 → ℝ, (∀ i, 0 < r i) ∧ ∀ (p : Hyperbolic.UpperHalfSpace) (c : Fin 4 → ℝ),
      Hyperbolic.HalfSpaceAux.herm p.z p.t = ∑ i, c i • idealPointMatrix (vectorPoint (v i)) ↔
        ∀ i, c i = pointCoord v (toOther p) i * r i := by
  choose r hr h using fun i =>
    exists_nullForm_eq (ne_zero_of_isIndependent hv i)
  refine ⟨r, hr, fun p c => ?_⟩
  have e : ∑ i, c i • idealPointMatrix (vectorPoint (v i)) = nullSum v fun i => c i / r i := by
    rw [Canon.IdealTetrahedron.nullSum_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h, smul_smul, div_mul_cancel₀ _ (hr i).ne']
  rw [e, ← toHermitian_toOther]
  constructor
  · intro hp i
    rw [pointCoord, hp, Canon.IdealTetrahedron.coord_nullSum hv, div_mul_cancel₀ _ (hr i).ne']
  · intro hc
    rw [← Canon.IdealTetrahedron.nullSum_coord hv
      (Canon.IdealTetrahedron.isHermitian_toHermitian (toOther p))]
    refine congrArg _ (funext fun i => ?_)
    rw [hc i, mul_div_cancel_right₀ _ (hr i).ne']
    rfl

/-- The closed ideal tetrahedron of the proofs is the official one. -/
theorem mem_idealSimplex_iff {v : Fin 4 → Fin 2 → ℂ} (hv : IsIndependent v)
    {p : Hyperbolic.UpperHalfSpace} :
    p ∈ idealSimplex (fun i => vectorPoint (v i)) ↔ toOther p ∈ closedCell v := by
  obtain ⟨r, hr, h⟩ := exists_herm_eq_sum_iff hv
  constructor
  · rintro ⟨c, hc, hp⟩ i
    exact nonneg_of_mul_nonneg_left ((h p c).1 hp i ▸ hc i) (hr i)
  · exact fun hp => ⟨_, fun i => mul_nonneg (hp i) (hr i).le, (h p _).2 fun _ => rfl⟩

/-- The points of a face are those with one coordinate zero. -/
theorem mem_face_iff {v : Fin 4 → Fin 2 → ℂ} (hv : IsIndependent v) {a : Fin 4}
    {p : Hyperbolic.UpperHalfSpace} : p ∈ face (fun i => vectorPoint (v i)) a ↔
      toOther p ∈ closedCell v ∧ pointCoord v (toOther p) a = 0 := by
  obtain ⟨r, hr, h⟩ := exists_herm_eq_sum_iff hv
  constructor
  · rintro ⟨c, hc, ha, hp⟩
    have hp' := (h p c).1 hp
    exact ⟨fun i => nonneg_of_mul_nonneg_left (hp' i ▸ hc i) (hr i),
      (mul_eq_zero.1 ((hp' a).symm.trans ha)).resolve_right (hr a).ne'⟩
  · rintro ⟨hp, ha⟩
    exact ⟨_, fun i => mul_nonneg (hp i) (hr i).le, mul_eq_zero_of_left ha _,
      (h p _).2 fun _ => rfl⟩

section

variable {v w : Fin 4 → Fin 2 → ℂ} {g : SL(2, ℂ)} {m : Equiv.Perm (Fin 4)} {a : Fin 4}

/-- The coordinates of a point after a tetrahedron is laid on a face of another one. -/
theorem pointCoord_smul (hv : IsIndependent v) (hw : IsIndependent w)
    (hg : ∀ b, b ≠ a → nullForm ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v b) = nullForm (w (m b)))
    (q : Canon.UpperHalfSpace3) (b : Fin 4) :
    pointCoord w (g • q) (m b) = (if b = a then 0 else pointCoord v q b) +
      pointCoord v q a * coord w (nullForm ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v a)) (m b) := by
  rw [pointCoord, Canon.UpperHalfSpace3.toHermitian_smul, ← Canon.IdealTetrahedron.nullSum_coord hv
    (Canon.IdealTetrahedron.isHermitian_toHermitian q), ← Canon.IdealTetrahedron.nullSum_mulVec,
    Canon.IdealTetrahedron.nullSum_eq_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    Finset.sum_congr rfl fun b hb => congrArg _ (hg b (Finset.ne_of_mem_erase hb))]
  simp only [map_add, map_sum, map_smul, Canon.IdealTetrahedron.coord_nullForm hw, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, m.injective.eq_iff, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
    ite_not]
  rfl

/-- A matrix that carries the null forms of three vertices to others also carries the points at
infinity. -/
theorem moebiusAtInfinity_eq (hv : IsIndependent v) (hw : IsIndependent w)
    (hg : ∀ b, b ≠ a → nullForm ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v b) = nullForm (w (m b)))
    (b : Fin 4) (hb : b ≠ a) :
    moebiusAtInfinity g (vectorPoint (v b)) = vectorPoint (w (m b)) := by
  have hw0 := ne_zero_of_isIndependent hw
  rw [moebiusAtInfinity_vectorPoint g (ne_zero_of_isIndependent hv b)]
  refine VolumeConjecture.Expansion.vectorPoint_eq_of_nullForm_eq (fun h => hw.ne_zero (m b) ?_)
    (hw0 _) (hg b hb)
  rw [← hg b hb, h]
  ext i j
  simp [Canon.IdealTetrahedron.nullForm_apply]

/-- A tetrahedron that is laid on a face of another one lies on the far side of this face exactly
when its last vertex has a negative coordinate there. -/
theorem image_inter_eq_face_iff (hv : IsIndependent v) (hw : IsIndependent w)
    (hg : ∀ b, b ≠ a → nullForm ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v b) = nullForm (w (m b))) :
    moebius g '' idealSimplex (fun i => vectorPoint (v i)) ∩
        idealSimplex (fun i => vectorPoint (w i)) = face (fun i => vectorPoint (w i)) (m a) ↔
      coord w (nullForm ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v a)) (m a) < 0 := by
  have hc := pointCoord_smul hv hw hg
  have hface : moebius g '' face (fun i => vectorPoint (v i)) a =
      face (fun i => vectorPoint (w i)) (m a) := by
    rw [IdealTetrahedron.moebius_image_face, ← IdealTetrahedron.face_comp_equiv]
    exact IdealTetrahedron.face_congr (moebiusAtInfinity_eq hv hw hg)
  set K := coord w (nullForm ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v a))
  constructor
  · intro h
    by_contra hK
    obtain ⟨ε, hε, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ b, 0 ≤ 1 + ε * K b := by
      have h2 : 0 < 1 + ∑ b, |K b| := by positivity
      refine ⟨(1 + ∑ b, |K b|)⁻¹, inv_pos.2 h2, fun b => ?_⟩
      have h1 : |K b| ≤ ∑ b, |K b| :=
        Finset.single_le_sum (fun b _ => abs_nonneg (K b)) (Finset.mem_univ b)
      have h3 : -1 ≤ K b / (1 + ∑ b, |K b|) := by
        rw [le_div_iff₀ h2]
        linarith [neg_abs_le (K b)]
      rw [inv_mul_eq_div]
      linarith
    set c : Fin 4 → ℝ := fun b => if b = a then ε else 1
    have hcpos : ∀ b, 0 < c b := fun b => by
      dsimp only [c]
      split_ifs
      exacts [hε, one_pos]
    have hpos := Canon.IdealTetrahedron.nullSum_pos (v := v) (fun b => (hcpos b).le) (hcpos 0)
      (hcpos 1) (sub_ne_zero.1 (Canon.IdealTetrahedron.vecDet_ne_zero hv (by decide)))
    obtain ⟨p, hp⟩ := toOther.surjective (Canon.IdealTetrahedron.cellPoint v c)
    obtain ⟨s, hs, hps⟩ : ∃ s : ℝ, 0 < s ∧ pointCoord v (toOther p) = s • c := by
      refine ⟨_, inv_pos.2 (Real.sqrt_pos.2 hpos.2), ?_⟩
      rw [hp, pointCoord, Canon.IdealTetrahedron.cellPoint,
        Canon.IdealTetrahedron.toHermitian_formPoint
          (Canon.IdealTetrahedron.isHermitian_nullSum v c) hpos.1 hpos.2, map_smul,
        Canon.IdealTetrahedron.coord_nullSum hv]
    have hpv : p ∈ idealSimplex fun i => vectorPoint (v i) :=
      (mem_idealSimplex_iff hv).2 fun b => by
        rw [hps]
        exact mul_nonneg hs.le (hcpos b).le
    have hpw : moebius g p ∈ idealSimplex fun i => vectorPoint (w i) := by
      refine (mem_idealSimplex_iff hw).2 fun l => ?_
      obtain ⟨b, rfl⟩ := m.surjective l
      rw [show moebius g p = g • p from rfl, Hyperbolic.UpperHalfSpace.toOther_smul, hc, hps]
      have ha : c a = ε := if_pos rfl
      rw [Pi.smul_apply, Pi.smul_apply, ha, smul_eq_mul, smul_eq_mul]
      split_ifs with hb
      · rw [hb, zero_add]
        exact mul_nonneg (mul_pos hs hε).le (not_lt.1 hK)
      · rw [show c b = 1 from if_neg hb, mul_assoc, ← mul_add]
        exact mul_nonneg hs.le (hεK _)
    have hpf := h.subset ⟨⟨p, hpv, rfl⟩, hpw⟩
    rw [← hface, (moebius g).injective.mem_set_image, mem_face_iff hv, hps] at hpf
    exact (mul_pos hs (hcpos a)).ne' hpf.2
  · intro hK
    refine Set.Subset.antisymm ?_ fun p hp => ⟨?_, IdealTetrahedron.face_subset _ _ hp⟩
    · rintro _ ⟨⟨p, hp, rfl⟩, hp'⟩
      rw [mem_idealSimplex_iff hv] at hp
      rw [mem_idealSimplex_iff hw] at hp'
      refine (mem_face_iff hw).2 ⟨hp', le_antisymm ?_ (hp' _)⟩
      rw [show moebius g p = g • p from rfl, Hyperbolic.UpperHalfSpace.toOther_smul, hc, if_pos rfl,
        zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (hp a) hK.le
    · rw [← hface] at hp
      exact Set.image_mono (IdealTetrahedron.face_subset _ _) hp

end

/-- Four nonzero vectors have independent null forms exactly when their points at infinity are the
vertices of an ideal tetrahedron. -/
theorem isIdealTetrahedron_iff {v : Fin 4 → Fin 2 → ℂ} (hv : ∀ i, v i ≠ 0) :
    Hyperbolic.IsIdealTetrahedron (idealSimplex fun i => vectorPoint (v i)) ↔
      IsIndependent v := by
  choose r hr h using fun i => exists_nullForm_eq (hv i)
  have e : (fun i => nullForm (v i)) =
      (fun i => Units.mk0 (r i) (hr i).ne') • fun i => idealPointMatrix (vectorPoint (v i)) :=
    funext h
  rw [IsIndependent, e, LinearIndependent.units_smul_iff]
  exact ⟨fun ⟨w, hw, h⟩ => Hyperbolic.linearIndependent_idealPointMatrix_of_idealSimplex_eq hw h,
    fun h => ⟨_, h, rfl⟩⟩

variable {ι : Type*} (D : Canon.IdealGluing ι)

/-- The official gluing of matched ideal tetrahedra. -/
def gluing (h : D.IsMatched) : HyperbolicGluing ι where
  toTetrahedralGluing := pairing D h
  idealVertex i a := vectorPoint (D.vertex i a)
  isIdealTetrahedron i := (isIdealTetrahedron_iff
    (ne_zero_of_isIndependent (h.independent i))).2 (h.independent i)
  pairing f := D.pairing f.1 f.2
  pairing_idealVertex f := moebiusAtInfinity_eq (h.independent _) (h.independent _)
    (h.nullForm_pairing f.1 f.2)
  image_inter f := (image_inter_eq_face_iff (h.independent _) (h.independent _)
    (h.nullForm_pairing f.1 f.2)).2 (h.opposite f.1 f.2)

/-- **The conditions on the faces agree**: ideal tetrahedra whose vertices are given by nonzero
vectors are matched in the sense of the proofs exactly when the same tetrahedra, face pairings and
matrices form an official gluing and the matrices also carry the horospheres at the vertices of each
face to those of the partner. The horospheres are those that the null forms of the vectors
describe. -/
theorem isMatched_iff (hv : ∀ i a, D.vertex i a ≠ 0) : D.IsMatched ↔
    (∃ G : HyperbolicGluing ι, (∀ i a, G.partner (i, a) = (D.neighbour i a, D.perm i a a)) ∧
      (∀ i a, G.vertexMap (i, a) = D.perm i a) ∧
      (∀ i a, G.idealVertex i a = vectorPoint (D.vertex i a)) ∧
      ∀ i a, G.pairing (i, a) = D.pairing i a) ∧
    ∀ i a b, b ≠ a → nullForm ((D.pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ D.vertex i b) =
      nullForm (D.vertex (D.neighbour i a) (D.perm i a b)) := by
  constructor
  · exact fun h => ⟨⟨gluing D h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
      h.nullForm_pairing⟩
  · rintro ⟨⟨G, hp, hm, hiv, hg⟩, hn⟩
    have hvert : G.idealVertex = fun i a => vectorPoint (D.vertex i a) :=
      funext fun i => funext (hiv i)
    have hind : ∀ i, IsIndependent (D.vertex i) := fun i =>
      (isIdealTetrahedron_iff (hv i)).1 (by
        have := G.isIdealTetrahedron i
        rwa [hvert] at this)
    refine ⟨hind, hn, fun i a => ?_, fun i a => ?_, fun i a => ?_, fun i a h => ?_⟩
    · refine (image_inter_eq_face_iff (hind i) (hind _) (hn i a)).1 ?_
      have := G.image_inter (i, a)
      rwa [hvert, hp, hg] at this
    · have := G.partner_partner (i, a)
      rw [hp i a, hp] at this
      exact congrArg Prod.fst this
    · have := G.vertexMap_partner (i, a)
      rwa [hp i a, hm, hm] at this
    · refine G.partner_ne (i, a) ?_
      rw [hp]
      exact Prod.ext h.1 h.2

/-- Every horosphere at a point at infinity is described by a vector. -/
theorem exists_vector (x : OnePoint ℂ) {c : ℝ} (hc : 0 < c) :
    ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ vectorPoint w = x ∧ nullForm w = c • idealPointMatrix x := by
  have hc' : ((√c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hc).ne'
  have hcc : ((√c : ℝ) : ℂ) * ((√c : ℝ) : ℂ) = c := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨![√c, 0], fun h => hc' (congrFun h 0), if_pos rfl, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Canon.IdealTetrahedron.nullForm_apply, hcc]
  | coe z =>
    refine ⟨![√c * z, √c], fun h => hc' (congrFun h 1), ?_, ?_⟩
    · exact (if_neg hc').trans (congrArg _ (mul_div_cancel_left₀ z hc'))
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Canon.IdealTetrahedron.nullForm_apply, ← hcc, Complex.normSq_eq_conj_mul_self] <;>
        ring

private theorem eq_of_eq {G G' : HyperbolicGluing ι} (hp : G.partner = G'.partner)
    (hm : G.vertexMap = G'.vertexMap) (hv : G.idealVertex = G'.idealVertex)
    (hg : G.pairing = G'.pairing) : G = G' := by
  obtain ⟨⟨p, m, _, _, _, _⟩, v, _, q, _, _⟩ := G
  obtain ⟨⟨p', m', _, _, _, _⟩, v', _, q', _, _⟩ := G'
  obtain rfl : p = p' := hp
  obtain rfl : m = m' := hm
  obtain rfl : v = v' := hv
  obtain rfl : q = q' := hg
  rfl

/-- **The official gluings that the proofs treat** are those with a choice of horospheres at the
ideal vertices that the face pairings carry to each other. A horosphere is given by a positive
multiple of the null matrix of its point at infinity. -/
theorem exists_gluing_eq_iff (G : HyperbolicGluing ι) : (∃ D h, gluing D h = G) ↔
    ∃ c : ι → Fin 4 → ℝ, (∀ i a, 0 < c i a) ∧ ∀ f a, a ≠ f.2 →
      (G.pairing f : Matrix (Fin 2) (Fin 2) ℂ) *
          (c f.1 a • idealPointMatrix (G.idealVertex f.1 a)) *
          (G.pairing f : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        c (G.partner f).1 (G.vertexMap f a) •
          idealPointMatrix (G.idealVertex (G.partner f).1 (G.vertexMap f a)) := by
  constructor
  · rintro ⟨D, h, rfl⟩
    choose c hc e using fun i a =>
      exists_nullForm_eq (ne_zero_of_isIndependent (h.independent i) a)
    refine ⟨c, hc, fun f a ha => ?_⟩
    have := h.nullForm_pairing f.1 f.2 a ha
    rwa [Canon.IdealTetrahedron.nullForm_mulVec, e, e] at this
  · rintro ⟨c, hc, h⟩
    choose w hw0 hw e using fun i a => exists_vector (G.idealVertex i a) (hc i a)
    let D : Canon.IdealGluing ι := ⟨w, fun i a => (G.partner (i, a)).1,
      fun i a => G.vertexMap (i, a), fun i a => G.pairing (i, a)⟩
    have hD : D.IsMatched := (isMatched_iff D hw0).2 ⟨⟨G, fun i a => Prod.ext rfl
      (G.vertexMap_self (i, a)).symm, fun _ _ => rfl, fun i a => (hw i a).symm, fun _ _ => rfl⟩,
      fun i a b hb => by
        rw [Canon.IdealTetrahedron.nullForm_mulVec, e, e]
        exact h (i, a) b hb⟩
    exact ⟨D, hD, eq_of_eq (funext fun f => Prod.ext rfl (G.vertexMap_self f)) rfl
      (funext fun i => funext (hw i)) rfl⟩

end Published2.Links.IdealGluing

end
