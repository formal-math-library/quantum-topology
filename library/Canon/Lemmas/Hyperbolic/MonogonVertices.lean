/-
The lifted faces of the punctured monogon in the fan, and their ideal vertices under the
developing map bent by a unit complex number.
-/
import Canon.Lemmas.Hyperbolic.PleatedExamples
import Canon.Lemmas.Hyperbolic.ShearBend

/-!
# The lifted faces of the punctured monogon and their ideal vertices

The punctured monogon is one ideal triangle with its sides `1` and `2` glued; its universal
cover is the fan of the ideal triangles with vertices `n`, `n + 1`, `∞`, and the lifts of its
face to the fan are the translates of the chart `fanChart` (`exists_eq_fanShift_fanChart`).  Two
lifts that meet along a lifted edge are consecutive translates (`fanShift_adjacent`).

For a unit complex number `u` the developing map `fanDev (bendMatrix u)` sends the `n`-th
triangle to the image of the ideal triangle with vertices `0`, `1`, `∞` under the `n`-th power
of `z ↦ u² z + 1`, an affine map of the plane at infinity.  The ideal vertices of two consecutive
triangles are therefore `c`, `c + m`, `∞` and `c + m`, `c + m + m u²`, `∞` for some `c` and some
`m ≠ 0` (`exists_fan_vertices`), and the cross-ratio of the four vertices of two lifted faces
that meet along a lifted edge is `u²`, from whichever side it is read (`exists_fan_crossRatio`).
The lemma `exists_fan_pair` gives one such pair with all its ideal vertices, and
`isPleatedSurface_fanDev_bendMatrix` is the pleated surface itself.
-/

open Matrix Topology ComplexConjugate

open scoped OnePoint

namespace Hyperbolic

namespace Pleated

open UpperHalfSpace Geodesic Surface Teichmuller

/-- The translates of the chart of the fan are lifts of the face of the punctured monogon. -/
theorem isFaceLift_fanShift_fanChart (n : ℤ) :
    IsFaceLift monogonTriangulation fanProj () fun y => fanShift n (fanChart y) := by
  have hc : Continuous fun q : fan => fanShift n q := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  refine ⟨hc.comp continuous_fanChart, fun y => ?_⟩
  have h1 : fanProj (fanShift n (fanChart y)) = fanProj (fanChart y) :=
    fanProj_eq_iff.mpr ⟨n, rfl⟩
  rw [h1]
  exact fanProjFun_fanChart y

/-- Every lift of the face of the punctured monogon to the fan is a translate of the chart of
the fan. -/
theorem exists_eq_fanShift_fanChart {J : idealTriangle → fan}
    (hJ : IsFaceLift monogonTriangulation fanProj () J) :
    ∃ n : ℤ, ∀ y, J y = fanShift n (fanChart y) := by
  have y₀ : idealTriangle := ⟨_, barycentre_mem_idealTriangle⟩
  have h0 : fanProj (J y₀) = fanProj (fanChart y₀) := by
    rw [hJ.2 y₀]
    exact (fanProjFun_fanChart y₀).symm
  obtain ⟨n, hn⟩ := fanProj_eq_iff.mp h0
  have hL := isFaceLift_fanShift_fanChart n
  have : PreconnectedSpace idealTriangle :=
    Subtype.preconnectedSpace convex_idealTriangle.isPreconnected
  have h := isCoveringMap_fanProj.eq_of_comp_eq hJ.1 hL.1
    (funext fun y => by
      show fanProj (J y) = fanProj (fanShift n (fanChart y))
      rw [hJ.2 y, hL.2 y]) y₀ hn.symm
  exact ⟨n, fun y => congrFun h y⟩

/-- On the translates of the chart of the fan the developing map is a power of the matrix after
the chart of the ideal triangle with vertices `0`, `1`, `∞`. -/
theorem fanDev_fanShift_fanChart {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : ∀ (t : ℝ) (ht : 0 < t), g • mk 0 t ht = mk 1 t ht) (n : ℤ) (y : idealTriangle) :
    fanDev g (fanShift n (fanChart y)) = g ^ n • triangleChart y := by
  have h := Set.mem_range_self (f := triangleChart) y
  rw [range_triangleChart] at h
  have h1 : ((0 : ℤ) : ℝ) ≤ (fanChart y).1.1 := by simpa [fanChart] using h.2.1
  have h2 : (fanChart y).1.1 ≤ ((0 : ℤ) : ℝ) + 1 := by simpa [fanChart] using h.2.2.1
  rw [fanDev_fanShift, fanDev_eq hg h1 h2, zpow_zero, one_smul, fanPoint_zero_fanChart]

/-- The chart of the fan sends the side `1` of the ideal triangle into the vertical line over
`1`. -/
theorem fanChart_fst_of_zero {y : idealTriangle} (hy : y.1 0 = 0) : (fanChart y).1.1 = 1 := by
  have hpos := add_pos_of_mem_idealTriangle y.2
  show (triangleChart y).z.re = 1
  show (((y.1 1 / (y.1 0 + y.1 1) : ℝ) : ℂ)).re = 1
  rw [Complex.ofReal_re, hy, zero_add]
  rw [hy, zero_add] at hpos
  exact div_self hpos.ne'

/-- The chart of the fan sends the side `2` of the ideal triangle into the vertical line over
`0`. -/
theorem fanChart_fst_of_one {y : idealTriangle} (hy : y.1 1 = 0) : (fanChart y).1.1 = 0 := by
  show (((y.1 1 / (y.1 0 + y.1 1) : ℝ) : ℂ)).re = 0
  rw [Complex.ofReal_re, hy, zero_div]

/-- Two translates of the chart of the fan that agree along two glued sides of the ideal
triangle are consecutive: across the side `1` lies the next triangle, which meets it along its
side `2`, and across the side `2` the previous one. -/
theorem fanShift_adjacent {k k' : Fin 3} (hne : k ≠ k')
    (hs : monogonSide () k = monogonSide () k') {n n' : ℤ}
    (hadj : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
      (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      monogonTriangulation.faceMap () y = monogonTriangulation.faceMap () y' →
        fanShift n (fanChart y) = fanShift n' (fanChart y')) :
    k = 1 ∧ k' = 2 ∧ n' = n + 1 ∨ k = 2 ∧ k' = 1 ∧ n = n' + 1 := by
  have hne' : (((), k) : Unit × Fin 3) ≠ ((), k') := fun h => hne (congrArg Prod.snd h)
  obtain ⟨y, y', hy, hy', hyy⟩ := exists_glued_points monogonTriangulation hne' hs
  have h1 := congrArg (fun q : fan => q.1.1) (hadj y y' hy hy' hyy)
  have h2 : (fanChart y).1.1 + n = (fanChart y').1.1 + n' := h1
  have key : k = 1 ∧ k' = 2 ∨ k = 2 ∧ k' = 1 := by
    revert hne hs
    fin_cases k <;> fin_cases k' <;> simp [monogonSide]
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Or.inl ⟨rfl, rfl, ?_⟩
    rw [fanChart_fst_of_zero hy, fanChart_fst_of_one hy'] at h2
    have : ((n' : ℤ) : ℝ) = ((n + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  · refine Or.inr ⟨rfl, rfl, ?_⟩
    rw [fanChart_fst_of_one hy, fanChart_fst_of_zero hy'] at h2
    have : ((n : ℤ) : ℝ) = ((n' + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this

/-- The powers of an upper triangular matrix of `SL(2, ℂ)` are upper triangular. -/
theorem zpow_lower_left_eq_zero {g : SpecialLinearGroup (Fin 2) ℂ} (hg : g 1 0 = 0) (n : ℤ) :
    (g ^ n) 1 0 = 0 := by
  let U : Subgroup (SpecialLinearGroup (Fin 2) ℂ) :=
    { carrier := {h | (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0}
      mul_mem' := fun {a b} ha hb => by
        have ha' : (a : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := ha
        have hb' : (b : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hb
        show ((a * b : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
        rw [(mul_entries a b).2.2.1, ha', hb']
        simp
      one_mem' := by
        show ((1 : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
        simp
      inv_mem' := fun {a} ha => by
        have ha' : (a : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := ha
        show ((a⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
        simp [Matrix.adjugate_fin_two, ha'] }
  exact U.zpow_mem (show g ∈ U from hg) n

/-- The ideal vertices of two consecutive triangles of the fan bent by the unit complex number
`u`: the images of the ideal triangle with vertices `0`, `1`, `∞` under the `n`-th and the
`n + 1`-st power of `z ↦ u² z + 1` have the ideal vertices `c`, `c + m`, `∞` and `c + m`,
`c + m + m u²`, `∞`, for some `c` and some `m ≠ 0`. -/
theorem exists_vertices_zpow_bendMatrix (u : ℂ) (hu : Complex.normSq u = 1) (n : ℤ) :
    ∃ c m : ℂ, m ≠ 0 ∧
      (∀ i, HasIdealVertex (fun y => bendMatrix u hu ^ n • triangleChart y) i
        (![((c : ℂ) : OnePoint ℂ), ((c + m : ℂ) : OnePoint ℂ), ∞] i)) ∧
      ∀ i, HasIdealVertex (fun y => bendMatrix u hu ^ (n + 1) • triangleChart y) i
        (![((c + m : ℂ) : OnePoint ℂ), ((c + m + m * u ^ 2 : ℂ) : OnePoint ℂ), ∞] i) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hcu : conj u ≠ 0 := (map_ne_zero _).mpr hu0
  have huc : u * conj u = 1 := by
    rw [Complex.mul_conj, hu]
    simp
  have hg0 : (bendMatrix u hu) 1 0 = 0 := by simp [bendMatrix]
  have hG := zpow_lower_left_eq_zero hg0 n
  have hdet := det_eq (bendMatrix u hu ^ n)
  rw [hG, mul_zero, sub_zero] at hdet
  have ha : (bendMatrix u hu ^ n) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hd : (bendMatrix u hu ^ n) 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  refine ⟨(bendMatrix u hu ^ n) 0 1 / (bendMatrix u hu ^ n) 1 1,
    (bendMatrix u hu ^ n) 0 0 / (bendMatrix u hu ^ n) 1 1, div_ne_zero ha hd, fun i => ?_,
    fun i => ?_⟩
  · fin_cases i
    · have h1 := hasIdealVertex_triangleChart_zero.smul_of_lower_left_eq_zero _ hG
      rw [OnePoint.map_some, mul_zero, zero_add] at h1
      exact h1
    · have h1 := hasIdealVertex_triangleChart_one.smul_of_lower_left_eq_zero _ hG
      have e : ((bendMatrix u hu ^ n) 0 0 * 1 + (bendMatrix u hu ^ n) 0 1) /
          (bendMatrix u hu ^ n) 1 1 = (bendMatrix u hu ^ n) 0 1 / (bendMatrix u hu ^ n) 1 1 +
          (bendMatrix u hu ^ n) 0 0 / (bendMatrix u hu ^ n) 1 1 := by
        field_simp
        ring
      rw [OnePoint.map_some, e] at h1
      exact h1
    · exact hasIdealVertex_triangleChart_two.smul_of_lower_left_eq_zero _ hG
  · have e00 : (bendMatrix u hu) 0 0 = u := by simp [bendMatrix]
    have e01 : (bendMatrix u hu) 0 1 = conj u := by simp [bendMatrix]
    have e11 : (bendMatrix u hu) 1 1 = conj u := by simp [bendMatrix]
    have hpow : ∀ y : idealTriangle, bendMatrix u hu ^ (n + 1) • triangleChart y =
        bendMatrix u hu ^ n • bendMatrix u hu • triangleChart y := fun y => by
      rw [zpow_add_one, mul_smul]
    fin_cases i
    · have h1 := (hasIdealVertex_triangleChart_zero.smul_of_lower_left_eq_zero _
        hg0).smul_of_lower_left_eq_zero _ hG
      have e : ((bendMatrix u hu ^ n) 0 0 * ((bendMatrix u hu 0 0 * 0 + bendMatrix u hu 0 1) /
          bendMatrix u hu 1 1) + (bendMatrix u hu ^ n) 0 1) / (bendMatrix u hu ^ n) 1 1 =
          (bendMatrix u hu ^ n) 0 1 / (bendMatrix u hu ^ n) 1 1 +
          (bendMatrix u hu ^ n) 0 0 / (bendMatrix u hu ^ n) 1 1 := by
        rw [e00, e01, e11]
        field_simp
        ring
      rw [OnePoint.map_some, OnePoint.map_some, e] at h1
      exact h1.congr hpow
    · have h1 := (hasIdealVertex_triangleChart_one.smul_of_lower_left_eq_zero _
        hg0).smul_of_lower_left_eq_zero _ hG
      have e : ((bendMatrix u hu ^ n) 0 0 * ((bendMatrix u hu 0 0 * 1 + bendMatrix u hu 0 1) /
          bendMatrix u hu 1 1) + (bendMatrix u hu ^ n) 0 1) / (bendMatrix u hu ^ n) 1 1 =
          (bendMatrix u hu ^ n) 0 1 / (bendMatrix u hu ^ n) 1 1 +
          (bendMatrix u hu ^ n) 0 0 / (bendMatrix u hu ^ n) 1 1 +
          (bendMatrix u hu ^ n) 0 0 / (bendMatrix u hu ^ n) 1 1 * u ^ 2 := by
        have e2 : (u * 1 + conj u) / conj u = 1 + u ^ 2 := by
          rw [div_eq_iff hcu]
          linear_combination (-u) * huc
        rw [e00, e01, e11, e2]
        field_simp
        ring
      rw [OnePoint.map_some, OnePoint.map_some, e] at h1
      exact h1.congr hpow
    · exact ((hasIdealVertex_triangleChart_two.smul_of_lower_left_eq_zero _
        hg0).smul_of_lower_left_eq_zero _ hG).congr hpow

/-- **The ideal vertices of two lifted faces of the punctured monogon that meet along a lifted
edge**, for the developing map of the fan bent by the unit complex number `u`.  The two lifts
are consecutive triangles of the fan, the first one before the second when they meet along the
side `1` of the first, and after it when they meet along its side `2`; the earlier triangle has
the ideal vertices `c`, `c + m`, `∞` at its corners `0`, `1`, `2`, and the later one the ideal
vertices `c + m`, `c + m + m u²`, `∞`, for some `c` and some `m ≠ 0`. -/
theorem exists_fan_vertices (u : ℂ) (hu : Complex.normSq u = 1) {k k' : Fin 3} (hne : k ≠ k')
    (hs : monogonSide () k = monogonSide () k') {J J' : idealTriangle → fan}
    (hJ : IsFaceLift monogonTriangulation fanProj () J)
    (hJ' : IsFaceLift monogonTriangulation fanProj () J')
    (hadj : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
      (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      monogonTriangulation.faceMap () y = monogonTriangulation.faceMap () y' → J y = J' y') :
    ∃ c m : ℂ, m ≠ 0 ∧
      (k = 1 ∧ k' = 2 ∧
        (∀ i, HasIdealVertex (fun y => fanDev (bendMatrix u hu) (J y)) i
          (![((c : ℂ) : OnePoint ℂ), ((c + m : ℂ) : OnePoint ℂ), ∞] i)) ∧
        (∀ i, HasIdealVertex (fun y => fanDev (bendMatrix u hu) (J' y)) i
          (![((c + m : ℂ) : OnePoint ℂ), ((c + m + m * u ^ 2 : ℂ) : OnePoint ℂ), ∞] i)) ∨
      k = 2 ∧ k' = 1 ∧
        (∀ i, HasIdealVertex (fun y => fanDev (bendMatrix u hu) (J' y)) i
          (![((c : ℂ) : OnePoint ℂ), ((c + m : ℂ) : OnePoint ℂ), ∞] i)) ∧
        ∀ i, HasIdealVertex (fun y => fanDev (bendMatrix u hu) (J y)) i
          (![((c + m : ℂ) : OnePoint ℂ), ((c + m + m * u ^ 2 : ℂ) : OnePoint ℂ), ∞] i)) := by
  obtain ⟨n, hn⟩ := exists_eq_fanShift_fanChart hJ
  obtain ⟨n', hn'⟩ := exists_eq_fanShift_fanChart hJ'
  have hdev : ∀ (m : ℤ) (y : idealTriangle),
      fanDev (bendMatrix u hu) (fanShift m (fanChart y)) = bendMatrix u hu ^ m • triangleChart y :=
    fun m y => fanDev_fanShift_fanChart (bendMatrix_smul u hu) m y
  have hadj' : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
      (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      monogonTriangulation.faceMap () y = monogonTriangulation.faceMap () y' →
        fanShift n (fanChart y) = fanShift n' (fanChart y') := fun y y' hy hy' hyy => by
    rw [← hn, ← hn']
    exact hadj y y' hy hy' hyy
  rcases fanShift_adjacent hne hs hadj' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨c, m, hm, h1, h2⟩ := exists_vertices_zpow_bendMatrix u hu n
    exact ⟨c, m, hm, Or.inl ⟨rfl, rfl, fun i => (h1 i).congr fun y => by rw [hn, hdev],
      fun i => (h2 i).congr fun y => by rw [hn', hdev]⟩⟩
  · obtain ⟨c, m, hm, h1, h2⟩ := exists_vertices_zpow_bendMatrix u hu n'
    exact ⟨c, m, hm, Or.inr ⟨rfl, rfl, fun i => (h1 i).congr fun y => by rw [hn', hdev],
      fun i => (h2 i).congr fun y => by rw [hn, hdev]⟩⟩

/-- The edge `1` of the punctured monogon is a boundary edge: it is only the side `0` of the
triangle. -/
theorem isBoundaryEdge_monogon_one : monogonTriangulation.IsBoundaryEdge 1 := by
  refine ⟨((), 0), rfl, ?_⟩
  rintro ⟨⟨⟩, k⟩ hk
  have hk' : monogonSide () k = 1 := hk
  fin_cases k <;> simp_all [monogonSide]

/-- The edge `0` of the punctured monogon is not a boundary edge: it is the sides `1` and `2` of
the triangle. -/
theorem not_isBoundaryEdge_monogon_zero : ¬ monogonTriangulation.IsBoundaryEdge 0 := by
  rintro ⟨q, -, hq⟩
  have h1 := hq ((), 1) rfl
  have h2 := hq ((), 2) rfl
  rw [← h2] at h1
  exact absurd (congrArg Prod.snd h1) (by decide)

/-- The developing map of the fan bent by the unit complex number `u`, with the homomorphism
that sends the generator of the fundamental group of the punctured monogon to a power of
`bendMatrix u`, is a pleated surface. -/
theorem isPleatedSurface_fanDev_bendMatrix (u : ℂ) (hu : Complex.normSq u = 1) :
    IsPleatedSurface monogonTriangulation fanProj fanBase (monogonHolonomy (bendMatrix u hu))
      (fanDev (bendMatrix u hu)) :=
  ⟨isCoveringMap_fanProj, isQuotientMap_fanProjFun.surjective, simplyConnectedSpace_fan,
    fun e x hx => fanDev_edge (bendMatrix_smul u hu) e x hx,
    fun x hx => fanDev_face (bendMatrix_smul u hu) x hx, rfl,
    fun _ _ a b h => fanDev_equivariant _ a b h⟩

/-- With the trivial homomorphism no map of the fan is a pleated surface on the punctured
monogon: a lifted face contains two distinct points of one fibre, which an equivariant map would
send to the same point. -/
theorem not_isPleatedSurface_fan_one (f : fan → UpperHalfSpace) :
    ¬ IsPleatedSurface monogonTriangulation fanProj fanBase
      (1 : FundamentalGroup (IdealRealization monogonSide) (fanProj fanBase) →*
        SpecialLinearGroup (Fin 2) ℂ) f := by
  rintro ⟨-, -, -, -, hface, h₀, heq⟩
  obtain ⟨q₁, q₂, hne, hpq, hm₁, hm₂⟩ := exists_ne_mem_closure_face_fanProj_eq
  have := simplyConnectedSpace_fan
  have h1 := heq q₁ q₂ (PathConnectedSpace.somePath fanBase q₁)
    (PathConnectedSpace.somePath fanBase q₂) hpq
  rw [MonoidHom.one_apply, one_smul] at h1
  have h2 := (hface fanBase fanBase_mem_compl_edges).1.injective
    (a₁ := ⟨q₁, hm₁⟩) (a₂ := ⟨q₂, hm₂⟩) h1.symm
  exact hne (congrArg Subtype.val h2)

/-- **The cross-ratio of two lifted faces of the punctured monogon along a lifted edge is
`u²`**, for the developing map of the fan bent by the unit complex number `u`.  Let `J` and `J'`
be lifts of the face that agree along the glued sides `k` and `k'`.  Then the developed face of
`J` has ideal vertices `zm`, `zp`, `zl` at its corners `k`, `k + 1`, `k + 2`, the developed face
of `J'` has the ideal vertex `zr` at its corner `k' + 2`, the points `zl` and `zr` are different
from `zp` and `zm`, and `-(zl - zp) (zr - zm) / ((zl - zm) (zr - zp)) = u²`. -/
theorem exists_fan_crossRatio (u : ℂ) (hu : Complex.normSq u = 1) {k k' : Fin 3} (hne : k ≠ k')
    (hs : monogonSide () k = monogonSide () k') {J J' : idealTriangle → fan}
    (hJ : IsFaceLift monogonTriangulation fanProj () J)
    (hJ' : IsFaceLift monogonTriangulation fanProj () J')
    (hadj : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
      (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      monogonTriangulation.faceMap () y = monogonTriangulation.faceMap () y' → J y = J' y') :
    ∃ zm zp zl zr : OnePoint ℂ,
      HasIdealVertex (fun y => fanDev (bendMatrix u hu) (J y)) k zm ∧
      HasIdealVertex (fun y => fanDev (bendMatrix u hu) (J y)) (k + 1) zp ∧
      HasIdealVertex (fun y => fanDev (bendMatrix u hu) (J y)) (k + 2) zl ∧
      HasIdealVertex (fun y => fanDev (bendMatrix u hu) (J' y)) (k' + 2) zr ∧
      zl ≠ zp ∧ zl ≠ zm ∧ zr ≠ zp ∧ zr ≠ zm ∧
      u ^ 2 = -(idealBracket zl zp * idealBracket zr zm) /
        (idealBracket zl zm * idealBracket zr zp) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨c, m, hm, ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩⟩ :=
    exists_fan_vertices u hu hne hs hJ hJ' hadj
  · refine ⟨((c + m : ℂ) : OnePoint ℂ), ∞, ((c : ℂ) : OnePoint ℂ),
      ((c + m + m * u ^ 2 : ℂ) : OnePoint ℂ), h1 1, h1 2, h1 0, h2 1, OnePoint.coe_ne_infty _,
      ?_, OnePoint.coe_ne_infty _, ?_, ?_⟩
    · rw [Ne, OnePoint.coe_eq_coe]
      intro h
      exact hm (by linear_combination -h)
    · rw [Ne, OnePoint.coe_eq_coe]
      intro h
      have h3 : m * u ^ 2 = 0 := by linear_combination h
      exact mul_ne_zero hm (pow_ne_zero 2 hu0) h3
    · rw [idealBracket_coe_infty, idealBracket_coe_coe, idealBracket_coe_coe,
        idealBracket_coe_infty, show c + m + m * u ^ 2 - (c + m) = m * u ^ 2 by ring,
        show c - (c + m) = -m by ring]
      field_simp
  · refine ⟨∞, ((c + m : ℂ) : OnePoint ℂ), ((c + m + m * u ^ 2 : ℂ) : OnePoint ℂ),
      ((c : ℂ) : OnePoint ℂ), h2 2, h2 0, h2 1, h1 0, ?_, OnePoint.coe_ne_infty _, ?_,
      OnePoint.coe_ne_infty _, ?_⟩
    · rw [Ne, OnePoint.coe_eq_coe]
      intro h
      have h3 : m * u ^ 2 = 0 := by linear_combination h
      exact mul_ne_zero hm (pow_ne_zero 2 hu0) h3
    · rw [Ne, OnePoint.coe_eq_coe]
      intro h
      exact hm (by linear_combination -h)
    · rw [idealBracket_coe_coe, idealBracket_coe_infty, idealBracket_coe_infty,
        idealBracket_coe_coe, show c + m + m * u ^ 2 - (c + m) = m * u ^ 2 by ring,
        show c - (c + m) = -m by ring]
      field_simp

/-- Two lifted faces of the punctured monogon that meet along a lifted edge, the side `1` of the
first and the side `2` of the second, with all their ideal vertices under the developing map of
the fan bent by the unit complex number `u`: the first has exactly the ideal vertices `c`,
`c + m`, `∞` at its corners `0`, `1`, `2`, and the second `c + m`, `c + m + m u²`, `∞`, for some
`c` and some `m ≠ 0`. -/
theorem exists_fan_pair (u : ℂ) (hu : Complex.normSq u = 1) :
    ∃ (J J' : idealTriangle → fan) (c m : ℂ), m ≠ 0 ∧
      IsFaceLift monogonTriangulation fanProj () J ∧
      IsFaceLift monogonTriangulation fanProj () J' ∧
      (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (1 + 2) = 0 → (y' : Fin 3 → ℝ) (2 + 2) = 0 →
        monogonTriangulation.faceMap () y = monogonTriangulation.faceMap () y' → J y = J' y') ∧
      (∀ i w, HasIdealVertex (fun y => fanDev (bendMatrix u hu) (J y)) i w ↔
        w = ![((c : ℂ) : OnePoint ℂ), ((c + m : ℂ) : OnePoint ℂ), ∞] i) ∧
      ∀ i w, HasIdealVertex (fun y => fanDev (bendMatrix u hu) (J' y)) i w ↔
        w = ![((c + m : ℂ) : OnePoint ℂ), ((c + m + m * u ^ 2 : ℂ) : OnePoint ℂ), ∞] i := by
  have hne : (((), 1) : Unit × Fin 3) ≠ ((), 2) := by decide
  have hs : monogonTriangulation.side () 1 = monogonTriangulation.side () 2 := rfl
  obtain ⟨J, J', hJ, hJ', hadj⟩ := exists_isFaceLift_pair monogonTriangulation
    isCoveringMap_fanProj isQuotientMap_fanProjFun.surjective hne hs
  obtain ⟨c, m, hm, ⟨-, -, h1, h2⟩ | ⟨h, -⟩⟩ :=
    exists_fan_vertices u hu (by decide : (1 : Fin 3) ≠ 2) rfl hJ hJ' hadj
  · exact ⟨J, J', c, m, hm, hJ, hJ', hadj,
      fun i w => ⟨fun h => h.unique (h1 i), fun h => h ▸ h1 i⟩,
      fun i w => ⟨fun h => h.unique (h2 i), fun h => h ▸ h2 i⟩⟩
  · exact absurd h (by decide)

end Pleated

end Hyperbolic
