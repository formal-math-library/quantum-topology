/-
The eight tetrahedra fill the octahedra of the canonical decomposition.
-/
import Canon.Lemmas.FurtherTheory.OctahedralKnot.Faces
import Canon.Lemmas.FurtherTheory.OctahedralKnot.Horoballs
import Canon.Lemmas.Hyperbolic.HoroballLightCone

/-!
# The filling of the octahedra

The horoball system of the one cusp has the translates of the octahedra as its canonical cells.
The four lifts around the diagonal of an octahedron form the regular triangulation with height
zero at the ends of the diagonal, and they are all lifts with vertices among its corners.  Two
octahedra with three common corners share one triangle, the side of one lift in each, and these
two are glued along it.  So the triangulation is subordinate, with empty bridges.

## Main results

* `FurtherTheory.OctahedralKnot.isSubordinate_of_placement`: the triangulation is
  subordinate to the canonical decomposition.
-/

noncomputable section

open Set Matrix
open scoped Manifold OnePoint
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_smul_left
  minkowskiPairing_smul_right)
open Hyperbolic Hyperbolic.UpperHalfSpace
open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping

namespace FurtherTheory.OctahedralKnot

/-- Positive multiples have one point. -/
theorem idealPoint_smul {v : Fin 4 → ℝ} (h : minkowskiPairing v v = 0) (h0 : 0 < v 0) {c : ℝ}
    (hc : 0 < c) : idealPoint (c • v) = idealPoint v := by
  obtain ⟨κ, hκ, e⟩ := exists_eq_smul_nullVector h h0
  exact idealPoint_eq_of_smul (mul_pos hc hκ) (by rw [mul_smul, ← e])

/-- The congruence by the matrices, on Hermitian matrices. -/
theorem lightConePoint_eq_herm (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    lightConePoint g = Turnover.herm (moebiusLinear g (nullVector ∞)) := by
  rw [herm_moebiusLinear, herm_nullVector, idealPointMatrix_infty]
  rfl

/-- The Hermitian matrix as a linear map. -/
def hermLinear : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := Turnover.herm
  map_add' x y := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Turnover.herm] <;> ring
  map_smul' c x := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Turnover.herm] <;> ring

/-- The vector of a matrix as a linear map. -/
def unhermLinear : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := unherm
  map_add' x y := by
    funext i
    fin_cases i <;> simp [unherm] <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [unherm] <;> ring

theorem unhermLinear_hermLinear (x : Fin 4 → ℝ) : unhermLinear (hermLinear x) = x :=
  Turnover.herm_injective (herm_unherm (conjTranspose_herm x))

end FurtherTheory.OctahedralKnot

namespace FurtherTheory.OctahedralKnot

/-! ### The combinatorics of one octahedron -/

theorem intPairing_eq_two_iff : ∀ n m : Fin 6,
    intPairing (intVertex n) (intVertex m) = 2 ↔ m = n + 3 := by
  decide

theorem intVertex_add_opposite : ∀ n : Fin 6, intVertex n + intVertex (n + 3) = ![2, 0, 0, 0] := by
  decide

theorem label_injective : ∀ t : Bool × Fin 4, Function.Injective (label t) := by
  decide +kernel

theorem eq_of_label_mem : ∀ (l : Bool) (k k' : Fin 4),
    (∀ a, ∃ a', label (l, k) a = label (l, k') a') → k = k' := by
  decide +kernel

/-- Every face of the octahedron is the side of one of the four tetrahedra. -/
theorem exists_face_side : ∀ (l : Bool) (C : Finset (Fin 6)), 3 ≤ C.card →
    (∀ n ∈ C, n + 3 ∉ C) →
      C.card = 3 ∧ ∃ k b : Fin 4, ∀ k' b' : Fin 4,
        (∀ a, a ≠ b' → label (l, k') a ∈ C) ↔ k' = k ∧ b' = b := by
  decide +kernel

/-- The diagonal is an edge of every tetrahedron. -/
theorem exists_label_diagonal : ∀ (t : Bool × Fin 4) (n : Fin 6),
    n = 0 ∨ n = 3 → ∃ a, label t a = n := by
  decide +kernel

/-- The height of a corner: zero on the diagonal, one on the equator. -/
def cornerHeight (n : Fin 6) : ℤ := if n = 0 ∨ n = 3 then 0 else 1

/-- The coordinates of the support of a tetrahedron of the heights. -/
def supportNormal (t : Bool × Fin 4) (i : Fin 4) : ℤ :=
  if i = 0 ∨ i = 1 then 0 else -(intVertex (label t 1) i + intVertex (label t 2) i)

theorem supportNormal_spec : ∀ (t : Bool × Fin 4) (m : Fin 6),
    intPairing (intVertex m) (supportNormal t) ≤ cornerHeight m ∧
      (intPairing (intVertex m) (supportNormal t) = cornerHeight m ↔ ∃ a, label t a = m) := by
  decide +kernel

/-- A set of at least four tight corners is one of the four tetrahedra. -/
theorem exists_eq_image_label : ∀ (l : Bool) (C : Finset (Fin 6)), 4 ≤ C.card →
    ¬(1 ∈ C ∧ 4 ∈ C) → ¬(2 ∈ C ∧ 5 ∈ C) → ∃ k, C = Finset.univ.image (label (l, k)) := by
  decide +kernel

theorem exists_equator : ∀ (l : Bool) (p q : Bool), ∃ k : Fin 4, ∀ m : Fin 6,
    (∃ a, label (l, k) a = m) ∨ m = (if p then 4 else 1) ∨ m = (if q then 5 else 2) := by
  decide +kernel

/-- A combination of the corners is one of the vertices of one tetrahedron. -/
theorem exists_wedge (l : Bool) {c : Fin 6 → ℝ} (hc : ∀ n, 0 ≤ c n) :
    ∃ (k : Fin 4) (d : Fin 4 → ℝ), (∀ a, 0 ≤ d a) ∧
      ∑ n, c n • axisVector n = ∑ a, d a • axisVector (label (l, k) a) := by
  classical
  obtain ⟨k, hk⟩ := exists_equator l (decide (c 4 ≤ c 1)) (decide (c 5 ≤ c 2))
  set e := min (c 1) (c 4) + min (c 2) (c 5)
  set D : Fin 6 → ℝ := ![c 0 + e, c 1 - min (c 1) (c 4), c 2 - min (c 2) (c 5), c 3 + e,
    c 4 - min (c 1) (c 4), c 5 - min (c 2) (c 5)]
  have hD : ∀ m, 0 ≤ D m := by
    have := hc 0
    have := hc 3
    have := le_min (hc 1) (hc 4)
    have := le_min (hc 2) (hc 5)
    intro m
    fin_cases m <;> simp [D, e] <;> linarith
  have hD0 : ∀ m, m ∉ Finset.univ.image (label (l, k)) → D m = 0 := by
    intro m hm
    rcases hk m with ⟨a, ha⟩ | rfl | rfl
    · exact absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩) hm
    · by_cases h : c 4 ≤ c 1 <;> simp [D, h]
      exact sub_eq_zero.2 (min_eq_left (not_le.1 h).le).symm
    · by_cases h : c 5 ≤ c 2 <;> simp [D, h]
      exact sub_eq_zero.2 (min_eq_left (not_le.1 h).le).symm
  refine ⟨k, fun a => D (label (l, k) a), fun a => hD _, ?_⟩
  trans ∑ m, D m • axisVector m
  · funext i
    fin_cases i <;>
      simp [Fin.sum_univ_six, axisVector, intVertex, D, e] <;> ring
  · refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_).symm.trans
      (Finset.sum_image fun a _ b _ h => label_injective (l, k) h)
    rw [hD0 m hm, zero_smul]

variable {F : FittedDecoration triangulation fun _ => (1 + Complex.I) / 2}
  {G : triangulation.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  {S₀ : CompleteStructure (InteriorSpace triangulation)}
  {γ γ' g g' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

namespace IsOctahedralPlacement

variable (hO : IsOctahedralPlacement F G S₀)
include hO

theorem pairing_corner (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (l : Bool)
    (n m : Fin 6) : 2 * minkowskiPairing (corner F G γ l n) (corner F G γ l m) =
      (intPairing (intVertex n) (intVertex m) : ℤ) := by
  rw [corner, corner, minkowskiPairing_linearOf, minkowskiPairing_frame hO.pairing_vec,
    ← minkowskiPairing_intCast]
  show 2 * (1 / 2 * minkowskiPairing (axisVector n) (axisVector m)) = _
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  rfl

omit hO in
/-- The centre is between two opposite corners. -/
theorem two_smul_centre (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (l : Bool)
    (n : Fin 6) : corner F G γ l n + corner F G γ l (n + 3) = (2 : ℝ) • centre F G γ l := by
  rw [corner, corner, centre, ← map_add, ← map_add, ← map_smul, ← map_smul]
  congr 2
  funext i
  have h := congrFun (intVertex_add_opposite n) i
  simp only [Pi.add_apply] at h
  simp only [Pi.add_apply, axisVector, ← Int.cast_add, h]
  fin_cases i <;> simp

/-- **Placed vectors over one point are equal.** -/
theorem eq_of_idealPoint_eq (hg : g ∈ S₀.Γ) (hg' : g' ∈ S₀.Γ) {t t' : Bool × Fin 4} {a a' : Fin 4}
    (h : idealPoint (placed F G g t a) = idealPoint (placed F G g' t' a')) :
    placed F G g t a = placed F G g' t' a' := by
  have key : ∀ {g g' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}, g ∈ S₀.Γ →
      g' ∈ S₀.Γ → ∀ {t t' : Bool × Fin 4} {a a' : Fin 4} (κ : ℝ),
      placed F G g t a = κ • placed F G g' t' a' → ∃ n : ℤ, κ = n := by
    intro g g' hg hg' t t' a a' κ e
    obtain ⟨γ, hγ, -, hc⟩ := hO.exists_forall_placed_eq hg' t'
    obtain ⟨z, -, -, hz⟩ := hO.exists_coord γ hγ g hg (t'.1, 0) t a
    have h1 := hO.two_mul_pairing_centre γ t'.1 fun i => (z i : ℝ)
    rw [hz, e, hc, minkowskiPairing_smul_left, ← mul_assoc, mul_comm 2 κ, mul_assoc,
      hO.height_corner, mul_one] at h1
    exact ⟨z 0, h1⟩
  obtain ⟨κ, hκ, e⟩ := exists_eq_smul_nullVector (placed_null g t a) (placed_zero_pos g t a)
  obtain ⟨μ, hμ, e'⟩ := exists_eq_smul_nullVector (placed_null g' t' a') (placed_zero_pos g' t' a')
  have h1 : placed F G g t a = (κ / μ) • placed F G g' t' a' := by
    rw [e', h] at *
    rw [e, smul_smul, div_mul_cancel₀ _ hμ.ne']
  have h2 : placed F G g' t' a' = (μ / κ) • placed F G g t a := by
    rw [h1, smul_smul, div_mul_div_cancel₀ hκ.ne', div_self hμ.ne', one_smul]
  obtain ⟨m, hm⟩ := key hg hg' _ h1
  obtain ⟨m', hm'⟩ := key hg' hg _ h2
  have hmul : m * m' = 1 := by
    have : (m : ℝ) * m' = 1 := by
      rw [← hm, ← hm', div_mul_div_cancel₀ hμ.ne', div_self hκ.ne']
    exact_mod_cast this
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) ≤ m := hm ▸ (div_pos hκ hμ).le
    exact_mod_cast this
  rw [h1, hm, Int.eq_one_of_mul_eq_one_right hm0 hmul, Int.cast_one, one_smul]

theorem eq_of_idealPoint_corner (hg : g ∈ S₀.Γ) {t : Bool × Fin 4} {a : Fin 4} (hγ : γ ∈ S₀.Γ)
    {l : Bool} {n : Fin 6} (h : idealPoint (placed F G g t a) = idealPoint (corner F G γ l n)) :
    placed F G g t a = corner F G γ l n := by
  obtain ⟨g', hg', k, b, e⟩ := hO.exists_placed_eq_corner hγ l n
  rw [← e] at h ⊢
  exact hO.eq_of_idealPoint_eq hg hg' h

theorem corner_eq_of_idealPoint_eq (hγ : γ ∈ S₀.Γ) (hγ' : γ' ∈ S₀.Γ) {l l' : Bool} {n m : Fin 6}
    (h : idealPoint (corner F G γ l n) = idealPoint (corner F G γ' l' m)) :
    corner F G γ l n = corner F G γ' l' m := by
  obtain ⟨g, hg, k, a, e⟩ := hO.exists_placed_eq_corner hγ l n
  rw [← e] at h ⊢
  exact hO.eq_of_idealPoint_corner hg hγ' h

theorem injective_corner (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (l : Bool) :
    Function.Injective (corner F G γ l) := by
  intro n m h
  have hk : ∀ n m : Fin 6, intPairing (intVertex n) (intVertex n) =
      intPairing (intVertex m) (intVertex n) → (∀ p, intPairing (intVertex n) (intVertex p) =
        intPairing (intVertex m) (intVertex p)) → n = m := by decide
  have hp : ∀ p, intPairing (intVertex n) (intVertex p) =
      intPairing (intVertex m) (intVertex p) := fun p => by
    have := hO.pairing_corner γ l n p
    rw [h, hO.pairing_corner] at this
    exact_mod_cast this.symm
  exact hk n m (hp n) hp

/-- Two octahedra with one centre have the same corners. -/
theorem cornerSet_subset (hγ : γ ∈ S₀.Γ) (hγ' : γ' ∈ S₀.Γ) {l l' : Bool}
    (h : centre F G γ l = centre F G γ' l') : cornerSet F G γ l ⊆ cornerSet F G γ' l' := by
  rintro _ ⟨n, rfl⟩
  obtain ⟨g, hg, k, a, e⟩ := hO.exists_placed_eq_corner hγ l n
  obtain ⟨m, hm⟩ := (hO.one_le_height hγ' l' hg (l, k) a).2 (by rw [← h, e, hO.height_corner])
  exact ⟨m, congrArg idealPoint (hm.symm.trans e)⟩

end IsOctahedralPlacement

variable [ChartedSpace (EuclideanHalfSpace 3) (GluedSpace pairing glueMap fun _ _ => True)]
  {S : CompleteStructure ↥((𝓡∂ 3).interior (GluedSpace pairing glueMap fun _ _ => True))}

variable (F G) in
/-- The ideal vertices of the lifts, given their translations. -/
def vertexPoint (deck : triangulation.Lift S → Hyperbolic.UpperHalfSpace ≃ᵢ
    Hyperbolic.UpperHalfSpace) (L : triangulation.Lift S) (a : Fin 4) : OnePoint ℂ :=
  idealPoint (placed F G (deck L) L.tet a)

variable (hO : IsOctahedralPlacement F G S₀)
  (hproj : ∀ p, (S.proj p : GluedSpace pairing glueMap fun _ _ => True) = (S₀.proj p).1)
  (hΓ : S.Γ = S₀.Γ)
  {deck : triangulation.Lift S → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  (hdeck : ∀ L, IsDeckMap F G L (deck L))
include hO hproj hΓ hdeck

omit hO hproj in
theorem deck_mem (L : triangulation.Lift S) : deck L ∈ S₀.Γ := hΓ ▸ (hdeck L).1

/-- The lift of a tetrahedron of the layer in an octahedron. -/
theorem exists_octLift (hγ : γ ∈ S₀.Γ) (l : Bool) (k : Fin 4) :
    ∃ L : triangulation.Lift S, L.tet = (l, k) ∧
      ∀ a, placed F G (deck L) L.tet a = corner F G γ l (label (l, k) a) := by
  obtain ⟨δ, hδ, e⟩ := hO.exists_sameFrame l k
  have hm : γ * δ ∈ S.Γ := hΓ.symm ▸ S₀.Γ.mul_mem hγ hδ
  obtain ⟨L, ht, hL⟩ := exists_isDeckMap (F := F) hO.isPlacement hproj hm (l, k)
  refine ⟨L, ht, fun a => ?_⟩
  rw [(existsUnique_deckMap hO.isPlacement hproj L).unique (hdeck L) hL, ht, placed, corner, ← e,
    LinearMap.comp_apply, frame_axisVector, linearOf_mul, LinearMap.comp_apply]

/-- **The lifts with vertices among the corners of an octahedron** are the four around its
diagonal. -/
theorem placed_eq_of_subset (hγ : γ ∈ S₀.Γ) {l : Bool} {L : triangulation.Lift S}
    (h : range (vertexPoint F G deck L) ⊆ cornerSet F G γ l) :
    L.tet.1 = l ∧ ∀ a, placed F G (deck L) L.tet a = corner F G γ l (label L.tet a) := by
  have hn : ∀ a, ∃ n, placed F G (deck L) L.tet a = corner F G γ l n := fun a => by
    obtain ⟨n, hn⟩ := h ⟨a, rfl⟩
    exact ⟨n, hO.eq_of_idealPoint_corner (deck_mem hΓ hdeck L) hγ hn.symm⟩
  choose n hn using hn
  let x : puncturedTetrahedron := ⟨middle.1, middle.2⟩
  obtain ⟨s, hs, hsv⟩ := exists_sheetVector_map (hdeck L) x
  let c : Fin 6 → ℝ := fun m => ∑ a, if n a = m then s * weight middle a else 0
  have hc : ∀ m, 0 ≤ c m := fun m => Finset.sum_nonneg fun a _ => by
    split_ifs
    exacts [mul_nonneg hs.le (weight_nonneg _ _), le_rfl]
  obtain ⟨k, d, hd, hsum⟩ := exists_wedge l hc
  obtain ⟨K, hK, hKv⟩ := exists_octLift hO hproj hΓ hdeck hγ l k
  have hX : sheetVector (L.map x) = ∑ a, d a • placed F G (deck K) K.tet a := by
    have h1 : sheetVector (L.map x) = linearOf γ (frame F G (l, 0) (∑ m, c m • axisVector m)) := by
      simp only [c, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, map_sum, map_smul]
      rw [hsv, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul]
      exact congrArg _ (hn a)
    rw [h1, hsum, map_sum, map_sum]
    simp only [map_smul, hKv]
    rfl
  obtain ⟨y, hy⟩ := exists_map_eq (hdeck K) hd hX
  obtain ⟨ht, hxy⟩ := eq_of_interiorPoint_eq isOrientedIdeal.1
    (fun a => by show (0 : ℝ) < 1 / 4; norm_num) (interiorPoint_eq_of_map_eq isOrientedIdeal.1 hy.symm)
  have hyx : y = x := Subtype.ext (congrArg Subtype.val hxy).symm
  subst hyx
  obtain rfl := eq_of_map_eq ht.symm hy.symm
  refine ⟨by rw [hK], fun a => ?_⟩
  rw [hKv, hK]

omit hproj in
/-- The lifts are positive. -/
theorem isPositive_vertexPoint (L : triangulation.Lift S) :
    IsPositiveTetrahedron (vertexPoint F G deck L) :=
  hO.isPositive_placed (deck_mem hΓ hdeck L) L.tet

theorem isSolidIn_iff (hγ : γ ∈ S₀.Γ) {l : Bool} {L : triangulation.Lift S} :
    IsSolidIn (vertexPoint F G deck) (cornerSet F G γ l) L ↔
      L.tet.1 = l ∧ ∀ a, placed F G (deck L) L.tet a = corner F G γ l (label L.tet a) := by
  refine ⟨fun h => placed_eq_of_subset hO hproj hΓ hdeck hγ h.1, fun h => ⟨?_, ?_⟩⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨label L.tet a, by rw [vertexPoint, h.2]⟩
  · exact isPositive_vertexPoint hO hΓ hdeck L

/-- Solid lifts of one octahedron with one tetrahedron are equal. -/
theorem eq_of_solid (hγ : γ ∈ S₀.Γ) {l : Bool} {L L' : triangulation.Lift S}
    (h : IsSolidIn (vertexPoint F G deck) (cornerSet F G γ l) L)
    (h' : IsSolidIn (vertexPoint F G deck) (cornerSet F G γ l) L') (ht : L'.tet = L.tet) :
    L = L' := by
  have e : ∀ t, L'.tet = t → L.tet = t → L.map ⟨middle.1, middle.2⟩ = L'.map ⟨middle.1, middle.2⟩ := by
    intro t h1 h2
    obtain ⟨s, hs, hv⟩ := exists_sheetVector_map (hdeck L) ⟨middle.1, middle.2⟩
    obtain ⟨s', hs', hv'⟩ := exists_sheetVector_map (hdeck L') ⟨middle.1, middle.2⟩
    have hp := ((isSolidIn_iff hO hproj hΓ hdeck hγ).1 h).2
    have hp' := ((isSolidIn_iff hO hproj hΓ hdeck hγ).1 h').2
    simp only [placed] at hp hp'
    simp only [hp, hp'] at hv hv'
    rw [h2] at hv
    rw [h1] at hv'
    have he : sheetVector (L'.map ⟨middle.1, middle.2⟩) =
        (s' / s) • sheetVector (L.map ⟨middle.1, middle.2⟩) := by
      rw [hv, hv', smul_smul, div_mul_cancel₀ _ hs.ne']
    have h1' := sheetVector_self (L'.map ⟨middle.1, middle.2⟩)
    rw [he, minkowskiPairing_smul_left, minkowskiPairing_smul_right, sheetVector_self, mul_one]
      at h1'
    have : s' / s = 1 := by nlinarith [div_pos hs' hs]
    rw [this, one_smul] at he
    exact (sheetVector_injective he).symm
  exact eq_of_map_eq ht (e _ ht rfl)

/-- **The four lifts triangulate the octahedron regularly.** -/
theorem isTriangulatedCell_cornerSet (hγ : γ ∈ S₀.Γ) (l : Bool) :
    IsTriangulatedCell (vertexPoint F G deck) (cornerSet F G γ l) := by
  classical
  have hnull : ∀ n, minkowskiPairing (corner F G γ l n) (corner F G γ l n) = 0 ∧
      0 < corner F G γ l n 0 := hO.corner_null hγ l
  set kp : Fin 6 → Fin 3 → ℝ := fun n => kleinPoint (idealPoint (corner F G γ l n))
  have hinj : Function.Injective kp := by
    intro n m e
    simp only [kp, kleinPoint_idealPoint (hnull _).1 (hnull _).2] at e
    refine hO.injective_corner γ l (hO.corner_eq_of_idealPoint_eq hγ hγ ?_)
    have hm : corner F G γ l n =
        (corner F G γ l n 0 / corner F G γ l m 0) • corner F G γ l m := by
      have h0 := (hnull n).2.ne'
      have h0' := (hnull m).2.ne'
      funext i
      have e1 := congrFun e 0
      have e2 := congrFun e 1
      have e3 := congrFun e 2
      simp at e1 e2 e3
      field_simp at e1 e2 e3
      fin_cases i <;> simp <;> field_simp <;> linarith
    rw [hm]
    exact idealPoint_smul (hnull m).1 (hnull m).2 (div_pos (hnull n).2 (hnull m).2)
  -- affine functions are linear forms on the vectors
  let ι : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun x => ![0, x 0, x 1, x 2]
      map_add' := fun x y => by funext i; fin_cases i <;> simp
      map_smul' := fun c x => by funext i; fin_cases i <;> simp }
  let π : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x => ![x 1, x 2, x 3]
      map_add' := fun x y => by funext i; fin_cases i <;> simp
      map_smul' := fun c x => by funext i; fin_cases i <;> simp }
  have hkp : ∀ n, kp n = (corner F G γ l n 0)⁻¹ • π (corner F G γ l n) := fun n =>
    kleinPoint_idealPoint (hnull n).1 (hnull n).2
  let toForm : ((Fin 3 → ℝ) →ᵃ[ℝ] ℝ) → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun f =>
    f.linear.comp π + f 0 • LinearMap.proj 0
  have hto : ∀ f n, toForm f (corner F G γ l n) = corner F G γ l n 0 * f (kp n) := fun f n => by
    have hf : f (kp n) = f.linear (kp n) + f 0 := congrFun f.decomp (kp n)
    have h0 := (hnull n).2.ne'
    rw [hf, hkp, map_smul]
    simp [toForm]
    field_simp
  let η : (Fin 3 → ℝ) → ℝ :=
    Function.extend kp (fun n => (cornerHeight n : ℝ) / corner F G γ l n 0) 0
  have hη : ∀ n, η (kp n) = (cornerHeight n : ℝ) / corner F G γ l n 0 := fun n =>
    hinj.extend_apply _ _ n
  have hA : kleinPoint '' cornerSet F G γ l = range kp := by rw [cornerSet, ← range_comp]; rfl
  have hspan : affineSpan ℝ (range kp) = ⊤ := hA ▸ hO.affineSpan_cornerSet hγ l
  have hfacet : ∀ R, Geometry.IsLowerFacet (range kp) η R ↔
      ∃ k, R = kp '' range (label (l, k)) := by
    intro R
    constructor
    · rintro ⟨f, hle, rfl, hR⟩
      set C : Finset (Fin 6) := Finset.univ.filter fun n => f (kp n) = η (kp n) with hC
      have hRC : {p ∈ range kp | f p = η p} = kp '' C := by
        ext p
        constructor
        · rintro ⟨⟨n, rfl⟩, h⟩
          exact ⟨n, by simp [C, h], rfl⟩
        · rintro ⟨n, hn, rfl⟩
          exact ⟨⟨n, rfl⟩, by simpa [C] using hn⟩
      rw [hRC, hspan] at hR
      have hcard : 4 ≤ C.card := by
        by_contra hlt
        rcases C.eq_empty_or_nonempty with hC0 | hC0
        · simp [hC0] at hR
        have h1 := finrank_vectorSpan_image_finset_le (k := ℝ) (n := C.card - 1) kp C
          (by have := hC0.card_pos; omega)
        rw [← direction_affineSpan, Finset.coe_image, hR, AffineSubspace.direction_top,
          finrank_top, Module.finrank_fin_fun] at h1
        omega
      have hopp : ∀ n, n ≠ 0 → n ≠ 3 → n + 3 ≠ 0 → n + 3 ≠ 3 → ¬(n ∈ C ∧ n + 3 ∈ C) := by
        rintro n h0 h3 h0' h3' ⟨hn, hn'⟩
        have val : ∀ m ∈ C, m ≠ 0 → m ≠ 3 → toForm f (corner F G γ l m) = 1 := fun m hm h0 h3 => by
          rw [hto, (Finset.mem_filter.1 hm).2, hη, cornerHeight,
            if_neg (by tauto), Int.cast_one, mul_one_div_cancel (hnull m).2.ne']
        have e : toForm f (corner F G γ l n) + toForm f (corner F G γ l (n + 3)) =
            toForm f (corner F G γ l 0) + toForm f (corner F G γ l (0 + 3)) := by
          rw [← map_add, ← map_add, IsOctahedralPlacement.two_smul_centre,
            IsOctahedralPlacement.two_smul_centre]
        have low : ∀ m, cornerHeight m = 0 → toForm f (corner F G γ l m) ≤ 0 := fun m hm => by
          have := hle _ ⟨m, rfl⟩
          rw [hη, hm, Int.cast_zero, zero_div] at this
          rw [hto]
          exact mul_nonpos_of_nonneg_of_nonpos (hnull m).2.le this
        rw [val n hn h0 h3, val _ hn' h0' h3'] at e
        linarith [low 0 rfl, low (0 + 3) rfl]
      obtain ⟨k, hk⟩ := exists_eq_image_label l C hcard
        (hopp 1 (by decide) (by decide) (by decide) (by decide))
        (hopp 2 (by decide) (by decide) (by decide) (by decide))
      exact ⟨k, by rw [hRC, hk, Finset.coe_image, Finset.coe_univ, image_univ]⟩
    · rintro ⟨k, rfl⟩
      set w : Fin 4 → ℝ := fun i => (supportNormal (l, k) i : ℝ)
      let Λ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun v => 2 * minkowskiPairing v (linearOf γ (frame F G (l, 0) w))
          map_add' := fun v v' => by rw [UpperHalfSpace.minkowskiPairing_add_left, mul_add]
          map_smul' := fun c v => by
            rw [minkowskiPairing_smul_left, RingHom.id_apply, smul_eq_mul]; ring }
      have hΛ : ∀ m, Λ (corner F G γ l m) = (intPairing (intVertex m) (supportNormal (l, k)) : ℤ) := by
        intro m
        show 2 * minkowskiPairing _ _ = _
        rw [corner, minkowskiPairing_linearOf, minkowskiPairing_frame hO.pairing_vec,
          ← minkowskiPairing_intCast]
        show 2 * (1 / 2 * minkowskiPairing (axisVector m) w) = _
        rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
        rfl
      let e₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
      let f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
        (Λ.comp ι).toAffineMap + AffineMap.const ℝ (Fin 3 → ℝ) (Λ e₀)
      have hf : ∀ m, f (kp m) =
          (intPairing (intVertex m) (supportNormal (l, k)) : ℤ) / corner F G γ l m 0 := fun m => by
        have h0 := (hnull m).2.ne'
        have hd : corner F G γ l m = ι (π (corner F G γ l m)) + corner F G γ l m 0 • e₀ := by
          funext i
          fin_cases i <;> simp [ι, π, e₀]
        rw [← hΛ m]
        conv_rhs => arg 1; rw [hd, map_add, map_smul]
        show Λ (ι (kp m)) + Λ e₀ = _
        rw [hkp, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        field_simp
      refine ⟨f, ?_, Set.ext fun p => ⟨?_, ?_⟩, ?_⟩
      · rintro _ ⟨m, rfl⟩
        rw [hf, hη]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (supportNormal_spec (l, k) m).1) (hnull m).2.le
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        refine ⟨⟨_, rfl⟩, ?_⟩
        rw [hf, hη, (supportNormal_spec (l, k) _).2.2 ⟨a, rfl⟩]
      · rintro ⟨⟨m, rfl⟩, hm⟩
        rw [hf, hη, div_left_inj' (hnull m).2.ne', Int.cast_inj] at hm
        obtain ⟨a, ha⟩ := (supportNormal_spec (l, k) m).2.1 hm
        exact ⟨m, ⟨a, ha⟩, rfl⟩
      · obtain ⟨L, hL, hLv⟩ := exists_octLift hO hproj hΓ hdeck hγ l k
        have h := affineIndependent_of_isPositiveTetrahedron
          (isPositive_vertexPoint hO hΓ hdeck L)
        rw [hspan, ← range_comp, show kp ∘ label (l, k) = kleinPoint ∘ vertexPoint F G deck L from
          funext fun a => by simp only [Function.comp_apply, kp, vertexPoint, hLv]]
        exact h.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
  have hsolid : ∀ L, IsSolidIn (vertexPoint F G deck) (cornerSet F G γ l) L →
      kleinPoint '' range (vertexPoint F G deck L) = kp '' range (label (l, L.tet.2)) := fun L hL => by
    obtain ⟨h1, h2⟩ := (isSolidIn_iff hO hproj hΓ hdeck hγ).1 hL
    rw [← range_comp, ← range_comp]
    congr 1
    funext a
    simp only [Function.comp_apply, kp, vertexPoint, h2, ← h1, Prod.mk.eta]
  refine ⟨⟨(finite_range _).image _, η, fun R hR => ?_, ?_⟩, fun L hL L' hL' e => ?_⟩
  · obtain ⟨k, rfl⟩ := (hfacet R).1 (hA ▸ hR)
    obtain ⟨L, hL, hLv⟩ := exists_octLift hO hproj hΓ hdeck hγ l k
    rw [← range_comp, show kp ∘ label (l, k) = kleinPoint ∘ vertexPoint F G deck L from
      funext fun a => by simp only [Function.comp_apply, kp, vertexPoint, hLv]]
    exact (affineIndependent_of_isPositiveTetrahedron
      (isPositive_vertexPoint hO hΓ hdeck L)).range
  · ext R
    rw [mem_ofPred_eq, mem_ofPred_eq, hA, hfacet]
    constructor
    · rintro ⟨L, hL, rfl⟩
      exact ⟨_, hsolid L hL⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨L, hL, hLv⟩ := exists_octLift hO hproj hΓ hdeck hγ l k
      have hs : IsSolidIn (vertexPoint F G deck) (cornerSet F G γ l) L :=
        (isSolidIn_iff hO hproj hΓ hdeck hγ).2
          ⟨by rw [hL], fun a => (hLv a).trans (by rw [hL])⟩
      exact ⟨L, hs, by rw [hsolid L hs, hL]⟩
  · obtain ⟨h1, h2⟩ := (isSolidIn_iff hO hproj hΓ hdeck hγ).1 hL
    obtain ⟨h1', h2'⟩ := (isSolidIn_iff hO hproj hΓ hdeck hγ).1 hL'
    refine eq_of_solid hO hproj hΓ hdeck hγ hL hL' (Prod.ext (h1'.trans h1.symm) ?_)
    refine (eq_of_label_mem l _ _ fun a => ?_).symm
    obtain ⟨a', ha'⟩ := e.subset (mem_range_self a)
    refine ⟨a', ?_⟩
    simp only [vertexPoint, h2, h2'] at ha'
    have := hO.injective_corner γ l (hO.corner_eq_of_idealPoint_eq hγ hγ ha'.symm)
    rw [show (l, L.tet.2) = L.tet from Prod.ext h1.symm rfl,
      show (l, L'.tet.2) = L'.tet from Prod.ext h1'.symm rfl]
    exact this

/-- A solid lift with three corners at a common face of two octahedra is glued to the one of the
other octahedron. -/
theorem exists_bridge (hγ : γ ∈ S₀.Γ) (hγ' : γ' ∈ S₀.Γ) {l l' : Bool}
    (hne : cornerSet F G γ l ≠ cornerSet F G γ' l')
    (h3 : 3 ≤ (cornerSet F G γ l ∩ cornerSet F G γ' l').ncard) :
    IsBridge (vertexPoint F G deck) (cornerSet F G γ l) (cornerSet F G γ' l') [] := by
  classical
  -- one side of one lift, in each of the octahedra
  have side : ∀ {γ γ'}, γ ∈ S₀.Γ → γ' ∈ S₀.Γ → ∀ {l l' : Bool},
      cornerSet F G γ l ≠ cornerSet F G γ' l' →
      3 ≤ (cornerSet F G γ l ∩ cornerSet F G γ' l').ncard →
      ∃ (L : triangulation.Lift S) (b : Fin 4),
        sidesAlong (vertexPoint F G deck) (cornerSet F G γ l) (cornerSet F G γ' l') = {(L, b)} ∧
        cornerSet F G γ l ∩ cornerSet F G γ' l' = sideVertices (vertexPoint F G deck) (L, b) := by
    intro γ γ' hγ hγ' l l' hne h3
    set P' := cornerSet F G γ' l'
    set C : Finset (Fin 6) := Finset.univ.filter fun n => idealPoint (corner F G γ l n) ∈ P'
    have hmem : ∀ n, n ∈ C ↔ idealPoint (corner F G γ l n) ∈ P' := fun n => by simp [C]
    have hI : cornerSet F G γ l ∩ P' = (fun n => idealPoint (corner F G γ l n)) '' C := by
      ext p
      constructor
      · rintro ⟨⟨n, rfl⟩, hn⟩
        exact ⟨n, (hmem n).2 hn, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨⟨n, rfl⟩, (hmem n).1 hn⟩
    have hinj : Function.Injective fun n => idealPoint (corner F G γ l n) := fun n m e =>
      hO.injective_corner γ l (hO.corner_eq_of_idealPoint_eq hγ hγ e)
    have hopp : ∀ n ∈ C, n + 3 ∉ C := by
      intro n hn hn'
      obtain ⟨m, hm⟩ := (hmem n).1 hn
      obtain ⟨m', hm'⟩ := (hmem _).1 hn'
      have e := hO.corner_eq_of_idealPoint_eq hγ' hγ hm
      have e' := hO.corner_eq_of_idealPoint_eq hγ' hγ hm'
      obtain rfl : m' = m + 3 := (intPairing_eq_two_iff m m').1 (by
        have := hO.pairing_corner γ' l' m m'
        rw [e, e', hO.pairing_corner, (intPairing_eq_two_iff n (n + 3)).2 rfl] at this
        exact_mod_cast this.symm)
      have hc : centre F G γ l = centre F G γ' l' := by
        refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
        show (2 : ℝ) • _ = (2 : ℝ) • _
        rw [← IsOctahedralPlacement.two_smul_centre γ l n,
          ← IsOctahedralPlacement.two_smul_centre γ' l' m, e, e']
      exact hne (Subset.antisymm (hO.cornerSet_subset hγ hγ' hc)
        (hO.cornerSet_subset hγ' hγ hc.symm))
    obtain ⟨hC3, k, b, hkb⟩ := exists_face_side l C (by
      rwa [hI, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset] at h3) hopp
    obtain ⟨L, hL, hLv⟩ := exists_octLift hO hproj hΓ hdeck hγ l k
    have hsL : IsSolidIn (vertexPoint F G deck) (cornerSet F G γ l) L :=
      (isSolidIn_iff hO hproj hΓ hdeck hγ).2
        ⟨by rw [hL], fun a => (hLv a).trans (by rw [hL])⟩
    have hv : ∀ a, vertexPoint F G deck L a = idealPoint (corner F G γ l (label (l, k) a)) :=
      fun a => by rw [vertexPoint, hLv]
    have hall : ∀ a, a ≠ b → label (l, k) a ∈ C := (hkb k b).2 ⟨rfl, rfl⟩
    refine ⟨L, b, Set.ext fun ⟨K, c⟩ => ⟨fun hK => ?_, ?_⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := (isSolidIn_iff hO hproj hΓ hdeck hγ).1 hK.1
      have hK' : K.tet = (l, K.tet.2) := Prod.ext h1 rfl
      obtain ⟨hk, rfl⟩ := (hkb K.tet.2 c).1 fun a ha => by
        rw [hmem, ← hK', ← h2]
        exact hK.2 a ha
      exact Prod.ext (eq_of_solid hO hproj hΓ hdeck hγ hK.1 hsL
        (hL.trans (by rw [← hk]; exact hK'.symm))) rfl
    · rintro ⟨⟩
      exact ⟨hsL, fun a ha => by rw [hv]; exact (hmem _).1 (hall a ha)⟩
    · rw [hI]
      refine (Set.eq_of_subset_of_ncard_le (fun p hp => ?_) ?_ (C.finite_toSet.image _)).symm
      · obtain ⟨a, ha, rfl⟩ := hp
        exact ⟨_, hall a ha, (hv a).symm⟩
      · rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hC3, sideVertices,
          Set.ncard_image_of_injective _ (injective_of_isPositiveTetrahedron
            (isPositive_vertexPoint hO hΓ hdeck L)), ncard_ne]
  obtain ⟨L, b, hX, hF⟩ := side hγ hγ' hne h3
  obtain ⟨K, c, hY, hF'⟩ := side hγ' hγ hne.symm (by rwa [inter_comm])
  rw [inter_comm] at hF'
  set v := vertexPoint F G deck
  have hL := hX.symm.subset (mem_singleton (L, b))
  have hK := hY.symm.subset (mem_singleton (K, c))
  have hpos := isPositive_vertexPoint hO hΓ hdeck
  have hiL := injective_of_isPositiveTetrahedron (hpos L)
  have hiK := injective_of_isPositiveTetrahedron (hpos K)
  -- the common vertices match the sides
  have hmatch : ∀ a, a ≠ b → ∃ a', a' ≠ c ∧ v K a' = v L a := fun a ha => by
    obtain ⟨a', ha', e⟩ : v L a ∈ sideVertices v (K, c) := hF' ▸ hF.symm ▸ ⟨a, ha, rfl⟩
    exact ⟨a', ha', e⟩
  choose m hm1 hm2 using hmatch
  let σ₀ : Fin 4 → Fin 4 := fun a => if ha : a = b then c else m a ha
  have hσ₀ : Function.Injective σ₀ := fun x y e => by
    simp only [σ₀] at e
    split_ifs at e with hx hy hy
    · rw [hx, hy]
    · exact absurd e.symm (hm1 y hy)
    · exact absurd e (hm1 x hx)
    · exact hiL ((hm2 x hx).symm.trans ((congrArg (v K) e).trans (hm2 y hy)))
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.1 hσ₀)
  have hσ : ∀ a, a ≠ b → placed F G (deck K) K.tet (σ a) = placed F G (deck L) L.tet a :=
    fun a ha => hO.eq_of_idealPoint_eq (deck_mem hΓ hdeck K) (deck_mem hΓ hdeck L) (by
      show v K (σ₀ a) = v L a
      simp only [σ₀, dif_neg ha, hm2])
  rcases eq_or_isGlued isOrientedIdeal.1 (hdeck L) (hdeck K) hσ with rfl | ⟨hg, hnb⟩
  · exfalso
    obtain ⟨h1, h2⟩ := (isSolidIn_iff hO hproj hΓ hdeck hγ).1 hL.1
    obtain ⟨h1', h2'⟩ := (isSolidIn_iff hO hproj hΓ hdeck hγ').1 hK.1
    obtain ⟨a₀, ha₀⟩ := exists_label_diagonal L.tet 0 (Or.inl rfl)
    obtain ⟨a₃, ha₃⟩ := exists_label_diagonal L.tet (0 + 3) (Or.inr rfl)
    have hc : centre F G γ l = centre F G γ' l' := by
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      show (2 : ℝ) • _ = (2 : ℝ) • _
      rw [← IsOctahedralPlacement.two_smul_centre γ l 0,
        ← IsOctahedralPlacement.two_smul_centre γ' l' 0, ← ha₃, ← ha₀, ← h2, ← h2, ← h2', ← h2']
    exact hne (Subset.antisymm (hO.cornerSet_subset hγ hγ' hc)
      (hO.cornerSet_subset hγ' hγ hc.symm))
  · rw [IsBridge, hX, hY]
    refine IsLayered.nil (isPolygonTriangulation_singleton (hpos L) hF)
      (isPolygonTriangulation_singleton (hpos K) hF') ?_
    rintro _ rfl
    refine ⟨_, rfl, hg, ?_, hF.symm.trans hF'⟩
    rw [hnb]
    exact dif_pos rfl

omit hproj hdeck in
/-- The canonical cells are the translates of the octahedra. -/
theorem isCanonicalCell_iff {g₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hg₀ : moebiusLinear g₀ (nullVector ∞) = (2 : ℝ) • placed F G 1 (false, 0) 0)
    (hsys : S.IsEqualVolumeSystem fun _ : Fin 1 => g₀) (P : Set (OnePoint ℂ)) :
    S.IsCanonicalCell (fun _ : Fin 1 => g₀) P ↔ ∃ γ ∈ S₀.Γ, ∃ l, P = cornerSet F G γ l := by
  have hle : S.Γ ≤ moebius.range := hΓ.symm ▸ hO.group_le
  have hpt : ∀ h : Matrix.SpecialLinearGroup (Fin 2) ℂ, moebius h ∈ S.Γ →
      moebiusLinear (h * g₀) (nullVector ∞) = (2 : ℝ) • placed F G (moebius h) (false, 0) 0 ∧
        lightConePoint (h * g₀) = hermLinear ((2 : ℝ) • placed F G (moebius h) (false, 0) 0) ∧
        moebiusAtInfinity (h * g₀) ∞ = idealPoint (placed F G (moebius h) (false, 0) 0) := by
    intro h _
    have h1 : moebiusLinear (h * g₀) (nullVector ∞) =
        (2 : ℝ) • placed F G (moebius h) (false, 0) 0 := by
      rw [← linearOf_moebius, map_mul, linearOf_mul, LinearMap.comp_apply, linearOf_moebius g₀,
        hg₀, placed, linearOf_one, LinearMap.id_apply, map_smul]
      rfl
    refine ⟨h1, by rw [lightConePoint_eq_herm, h1]; rfl, ?_⟩
    obtain ⟨κ, hκ, e⟩ := exists_smul_nullVector (h * g₀) ∞
    rw [← idealPoint_smul (IsOctahedralPlacement.placed_null (F := F) (G := G) (moebius h) (false, 0) 0)
      (IsOctahedralPlacement.placed_zero_pos _ _ _) two_pos, ← h1]
    exact (idealPoint_eq_of_smul hκ e).symm
  -- every placed vertex is a translate of the first
  have horb : ∀ g ∈ S₀.Γ, ∀ t a, ∃ h, moebius h ∈ S.Γ ∧
      placed F G (moebius h) (false, 0) 0 = placed F G g t a := by
    intro g hg t a
    obtain ⟨k, hk, e⟩ := hO.isPlacement.exists_carry isOrientedIdeal.2
      (Subsingleton.elim (triangulation.cuspAt t a) (triangulation.cuspAt (false, 0) 0))
    have hm : g * k⁻¹ ∈ S₀.Γ := S₀.Γ.mul_mem hg (S₀.Γ.inv_mem hk)
    obtain ⟨h, hh⟩ := hO.group_le hm
    refine ⟨h, hh.symm ▸ hΓ.symm ▸ hm, ?_⟩
    rw [placed, hh, ← e, ← LinearMap.comp_apply, ← linearOf_mul, ← mul_assoc,
      inv_mul_cancel_right, linearOf_mul, LinearMap.comp_apply]
    rfl
  rw [CompleteStructure.IsCanonicalCell, and_iff_right hsys]
  constructor
  · rintro ⟨L, hL, rfl, hspan⟩
    rw [CompleteStructure.forall_horoballOrbit_iff hle _ fun N => 1 ≤ L N] at hL
    set Λ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := (2 : ℝ) • (L.comp hermLinear) with hΛdef
    have hval : ∀ v, Λ v = L (hermLinear ((2 : ℝ) • v)) := fun v => by
      simp [Λ, map_smul]
    refine IsOctahedralPlacement.exists_cell_eq hO Λ (fun g hg t a => ?_) ?_ hspan
    · obtain ⟨h, hh, e⟩ := horb g hg t a
      rw [← e, hval, ← (hpt h hh).2.1]
      exact hL 0 h hh
    · rw [CompleteStructure.setOf_horoballOrbit_eq hle _ fun N => L N = 1]
      ext p
      constructor
      · rintro ⟨i, h, hh, rfl, h1⟩
        refine ⟨moebius h, hΓ ▸ hh, (false, 0), 0, ?_, (hpt h hh).2.2.symm⟩
        rw [hval, ← (hpt h hh).2.1]
        exact h1
      · rintro ⟨g, hg, t, a, h1, rfl⟩
        obtain ⟨h, hh, e⟩ := horb g hg t a
        refine ⟨0, h, hh, (hpt h hh).2.2.trans (by rw [e]), ?_⟩
        rw [(hpt h hh).2.1, ← hval, e]
        exact h1
  · rintro ⟨γ, hγ, l, rfl⟩
    let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun N => minkowskiPairing (unhermLinear N) (centre F G γ l)
        map_add' := fun N N' => by rw [map_add, UpperHalfSpace.minkowskiPairing_add_left]
        map_smul' := fun c N => by
          rw [map_smul, minkowskiPairing_smul_left, RingHom.id_apply, smul_eq_mul] }
    have hL : ∀ h, moebius h ∈ S.Γ → L (lightConePoint (h * g₀)) =
        2 * minkowskiPairing (placed F G (moebius h) (false, 0) 0) (centre F G γ l) := fun h hh => by
      show minkowskiPairing (unhermLinear _) _ = _
      rw [(hpt h hh).2.1, unhermLinear_hermLinear, minkowskiPairing_smul_left]
    refine ⟨L, ?_, ?_, hO.affineSpan_cornerSet hγ l⟩
    · rw [CompleteStructure.forall_horoballOrbit_iff hle _ fun N => 1 ≤ L N]
      intro i h hh
      rw [hL h hh]
      exact (hO.one_le_height hγ l (hΓ ▸ hh) _ _).1
    · rw [CompleteStructure.setOf_horoballOrbit_eq hle _ fun N => L N = 1]
      ext p
      constructor
      · rintro ⟨n, rfl⟩
        obtain ⟨g, hg, k, a, e⟩ := hO.exists_placed_eq_corner hγ l n
        obtain ⟨h, hh, e'⟩ := horb g hg (l, k) a
        refine ⟨0, h, hh, (hpt h hh).2.2.trans (by rw [e', e]), ?_⟩
        rw [hL h hh, e', e, hO.height_corner]
      · rintro ⟨i, h, hh, rfl, h1⟩
        rw [hL h hh] at h1
        obtain ⟨n, hn⟩ := (hO.one_le_height hγ l (hΓ ▸ hh) _ _).2 h1
        exact ⟨n, by rw [(hpt h hh).2.2, hn]⟩

omit hdeck in
/-- **The triangulation of a placement of octahedra is subordinate.** -/
theorem isSubordinate_of_placement {g₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hg₀ : moebiusLinear g₀ (nullVector ∞) = (2 : ℝ) • placed F G 1 (false, 0) 0)
    (hsys : S.IsEqualVolumeSystem fun _ : Fin 1 => g₀) : triangulation.IsSubordinate S := by
  choose deck hdeck using fun L : triangulation.Lift S =>
    (existsUnique_deckMap (F := F) hO.isPlacement hproj L).exists
  have hcell := isCanonicalCell_iff hO hΓ hg₀ hsys
  refine ⟨isOrientedIdeal, 1, fun _ => g₀, vertexPoint F G deck, hsys,
    fun L => hasIdealVertices_of_deckMap (hdeck L), ?_, ?_, fun L => Or.inl ?_⟩
  · intro P hP
    obtain ⟨γ, hγ, l, rfl⟩ := (hcell P).1 hP
    exact isTriangulatedCell_cornerSet hO hproj hΓ hdeck hγ l
  · intro P hP P' hP' hne h3
    obtain ⟨γ, hγ, l, rfl⟩ := (hcell P).1 hP
    obtain ⟨γ', hγ', l', rfl⟩ := (hcell P').1 hP'
    exact ⟨[], exists_bridge hO hproj hΓ hdeck hγ hγ' hne h3⟩
  · obtain ⟨γ, hγ, -, h⟩ := hO.exists_forall_placed_eq (deck_mem hΓ hdeck L) L.tet
    exact ⟨_, (hcell _).2 ⟨γ, hγ, L.tet.1, rfl⟩,
      (isSolidIn_iff hO hproj hΓ hdeck hγ).2 ⟨rfl, h⟩⟩

end FurtherTheory.OctahedralKnot

end
