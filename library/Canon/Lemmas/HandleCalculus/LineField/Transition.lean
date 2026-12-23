/-
Transitions between positive cubes along a common sheet.
-/
import Canon.Lemmas.HandleCalculus.LineField.PlaneTransition
import Canon.Lemmas.Topology.PiecewiseLinear.SignedVolumeLaws
import Canon.Topology.PiecewiseLinear.Shadow.Gleam
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Transitions between positive cubes

Two embedded cubes differ, where both are defined, by a map that is affine on finitely many
polyhedral pieces; if both cubes are positive the determinants are positive.  If moreover the
transition is affine on the plane of the sheet, which it preserves, then along the sheet the
second normal coordinate is the first to the power `1` or `-1`, the sign of the map of the plane,
times the exponential of a continuous function.

## Main results

* `HandleCalculus.LineField.exists_pieces`: the pieces of a transition.
* `HandleCalculus.LineField.det_pos_of_isPositiveCube`: positivity of their determinants.
* `HandleCalculus.LineField.exists_normalCoord_transition`: the normal coordinates.
-/

noncomputable section

open Set Metric Geometry Geometry.SimplicialComplex Topology
open scoped Real

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The complexes on whose faces an embedded cube is affine. -/
theorem exists_affine_faces {g : (Fin n → ℝ) → E} (hg : IsPLEmbeddingOn (Icc (-1) 1) g) :
    ∃ S : SimplicialComplex ℝ (Fin n → ℝ), S.faces.Finite ∧ S.space = Icc (-1) 1 ∧
      ∀ s ∈ S.faces, ∃ a : (Fin n → ℝ) →ᵃ[ℝ] E,
        ∀ x ∈ convexHull ℝ (s : Set (Fin n → ℝ)), g x = a x := by
  obtain ⟨-, T, hT, -, S, hS, hST, hS'⟩ := hg
  refine ⟨S, hS, hST.trans hT, fun s hs => ?_⟩
  obtain ⟨a, ha⟩ := hS' s hs
  exact ⟨a, fun x hx => ha ⟨x, hST ▸ S.convexHull_subset_space hs hx⟩ hx⟩

/-- Every direction at a point of an open set has a nonzero multiple that stays in it. -/
theorem exists_smul_add_mem {O : Set (Fin n → ℝ)} (hO : IsOpen O) {q : Fin n → ℝ} (hq : q ∈ O)
    (v : Fin n → ℝ) : ∃ s : ℝ, s ≠ 0 ∧ s • v + q ∈ O := by
  have hc : Continuous fun s : ℝ => s • v + q := by fun_prop
  obtain ⟨s, hs, hs0⟩ := ((((hc.tendsto' 0 q (by simp)).eventually (hO.mem_nhds hq)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  exact ⟨s, hs0, hs⟩

/-- An affine map of `ℝⁿ` multiplies signed volumes by its determinant. -/
theorem standardVolume_affineMap (L : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ)
    (p : Fin (n + 1) → Fin n → ℝ) :
    Orientation.standardVolume (fun i => L (p i)) =
      LinearMap.det L.linear * Orientation.standardVolume p := by
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of (Fin.cons (Fin.cons 1 (L 0)) fun k => Fin.cons 0 (L.linear (Pi.single k 1)))
  have hN : N.det = LinearMap.det L.linear := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, N, Matrix.of_apply, Fin.cons_zero, one_mul, Fin.cons_succ,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
    rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose]
    congr 1
  rw [Orientation.standardVolume, Orientation.standardVolume, ← hN, mul_comm, ← Matrix.det_mul]
  congr 1
  ext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Matrix.mul_apply, N, Fin.sum_univ_succ]
  · have h := congrFun (congrFun L.decomp (p i)) k
    simp only [Pi.add_apply] at h
    conv at h => rhs; arg 1; rw [pi_eq_sum_univ' (p i), map_sum]
    simp [Matrix.mul_apply, N, Fin.sum_univ_succ, h, Finset.sum_apply, add_comm]

/-- Points of `ℝⁿ` with a nonzero signed volume are affinely independent. -/
theorem affineIndependent_of_standardVolume_ne_zero {p : Fin (n + 1) → Fin n → ℝ}
    (h : Orientation.standardVolume p ≠ 0) : AffineIndependent ℝ p := by
  rw [affineIndependent_iff_of_fintype]
  intro b hb hsum i
  rw [Finset.weightedVSub_eq_linear_combination _ hb] at hsum
  by_contra hi
  refine h (Matrix.exists_vecMul_eq_zero_iff.1 ⟨b, fun e => hi (by simp [e]), funext fun l => ?_⟩)
  refine Fin.cases ?_ (fun k => ?_) l
  · simpa [Matrix.vecMul, dotProduct] using hb
  · simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun hsum k

/-- An affine map that is injective on a nonempty open set has an injective linear part. -/
theorem injective_linear_of_injOn {a : (Fin n → ℝ) →ᵃ[ℝ] E} {O : Set (Fin n → ℝ)}
    (hO : IsOpen O) (hne : O.Nonempty) (hinj : InjOn a O) : Function.Injective a.linear := by
  obtain ⟨q, hq⟩ := hne
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨t, ht0, ht⟩ := exists_smul_add_mem hO hq v
  have he := hinj ht hq (by rw [← vadd_eq_add, a.map_vadd, map_smul, hv, smul_zero, zero_vadd])
  simpa [smul_eq_zero, ht0] using he

/-- Two embedded cubes differ by a map which is affine on finitely many polyhedral pieces. -/
theorem exists_pieces {g g' : (Fin n → ℝ) → E} (hg : IsPLEmbeddingOn (Icc (-1) 1) g)
    (hg' : IsPLEmbeddingOn (Icc (-1) 1) g') :
    ∃ (m : ℕ) (C : Fin m → Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ))
      (A : Fin m → (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ),
      ∀ U : Set (Fin n → ℝ), IsOpen U → U ⊆ Icc (-1) 1 → MapsTo g U (g' '' Icc (-1) 1) →
        (∀ p ∈ U, ∃ i, ∀ l ∈ C i, 0 ≤ l p) ∧
          ∀ i, ∀ p ∈ U, (∀ l ∈ C i, 0 ≤ l p) →
            Function.invFunOn g' (Icc (-1) 1) (g p) = A i p := by
  classical
  obtain ⟨S, hS, hSs, hSa⟩ := exists_affine_faces hg
  obtain ⟨S', hS', hS's, hS'a⟩ := exists_affine_faces hg'
  choose a ha using fun t : S.faces => hSa t t.2
  choose a' ha' using fun t : S'.faces => hS'a t t.2
  let Z : S.faces × S'.faces → Set (Fin n → ℝ) := fun i =>
    convexHull ℝ (i.1.1 : Set (Fin n → ℝ)) ∩
      a i.1 ⁻¹' (a' i.2 '' convexHull ℝ (i.2.1 : Set (Fin n → ℝ)))
  have hZ : ∀ i, IsClosed (Z i) := fun i =>
    (i.1.1.finite_toSet.isClosed_convexHull ℝ).inter
      (((i.2.1.finite_toSet.isCompact_convexHull ℝ).image
        (a' i.2).continuous_of_finiteDimensional).isClosed.preimage
          (a i.1).continuous_of_finiteDimensional)
  let I := {i : S.faces × S'.faces // (interior (Z i)).Nonempty}
  -- the description of a piece with interior
  have key : ∀ i : I, ∃ (C : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ))
      (A : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ), ∀ p, ((∀ l ∈ C, 0 ≤ l p) ↔ p ∈ Z i.1) ∧
        (p ∈ Z i.1 → Function.invFunOn g' (Icc (-1) 1) (g p) = A p) := by
    rintro ⟨⟨t, t'⟩, hne⟩
    have hcube : convexHull ℝ (t.1 : Set (Fin n → ℝ)) ⊆ Icc (-1) 1 :=
      hSs ▸ S.convexHull_subset_space t.2
    have hcube' : convexHull ℝ (t'.1 : Set (Fin n → ℝ)) ⊆ Icc (-1) 1 :=
      hS's ▸ S'.convexHull_subset_space t'.2
    have hint : interior (Z (t, t')) ⊆ Z (t, t') := interior_subset
    have hinj : InjOn (a t) (interior (Z (t, t'))) := fun x hx y hy e =>
      hg.1 (hcube (hint hx).1) (hcube (hint hy).1)
        (by rw [ha t x (hint hx).1, ha t y (hint hy).1, e])
    have hal : Function.Injective (a t).linear :=
      injective_linear_of_injOn isOpen_interior hne hinj
    obtain ⟨q₀, hq₀⟩ := hne
    obtain ⟨x₀, hx₀, hx₀q⟩ := (hint hq₀).2
    have hrange : LinearMap.range (a t).linear ≤ LinearMap.range (a' t').linear := by
      rintro _ ⟨v, rfl⟩
      obtain ⟨s, hs0, hs⟩ := exists_smul_add_mem isOpen_interior hq₀ v
      obtain ⟨x, -, hx⟩ := (hint hs).2
      refine ⟨s⁻¹ • (x - x₀), ?_⟩
      rw [map_smul, ← vsub_eq_sub x, AffineMap.linearMap_vsub, hx, hx₀q,
        ← AffineMap.linearMap_vsub, vsub_eq_sub, add_sub_cancel_right, map_smul, smul_smul,
        inv_mul_cancel₀ hs0, one_smul]
    have hal' : LinearMap.ker (a' t').linear = ⊥ := by
      refine Submodule.finrank_eq_zero.1 ?_
      have h1 := LinearMap.finrank_range_add_finrank_ker (a' t').linear
      have h2 := Submodule.finrank_mono hrange
      rw [LinearMap.finrank_range_of_inj hal] at h2
      omega
    obtain ⟨ℓ, hℓ⟩ := (a' t').linear.exists_leftInverse_of_injective hal'
    let L : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ :=
      ℓ.toAffineMap.comp (a t - AffineMap.const ℝ _ (a' t' 0))
    have hLval : ∀ q, L q = ℓ (a t q - a' t' 0) := fun q => rfl
    have hdec : ∀ x, a' t' x = (a' t').linear x + a' t' 0 := fun x => by
      simpa using congrFun (a' t').decomp x
    have hLl : ∀ x q, a' t' x = a t q → L q = x := fun x q e => by
      rw [hLval, ← e, hdec x, add_sub_cancel_right]
      exact LinearMap.congr_fun hℓ x
    have hLr : ∀ q, a' t' (L q) = a t q := fun q => by
      obtain ⟨y, hy⟩ := hrange ⟨q - q₀, rfl⟩
      have : a' t' (y + x₀) = a t q := by
        rw [← vadd_eq_add, AffineMap.map_vadd, hy, hx₀q, ← AffineMap.map_vadd, vadd_eq_add,
          sub_add_cancel]
      rw [hLl _ _ this, this]
    -- both faces have interior
    have hspan : affineSpan ℝ (t.1 : Set (Fin n → ℝ)) = ⊤ :=
      interior_convexHull_nonempty_iff_affineSpan_eq_top.1
        ⟨q₀, interior_mono inter_subset_left hq₀⟩
    have hLinj : Function.Injective L := fun x y e => by
      have := congrArg (a' t') e
      rw [hLr, hLr] at this
      exact (AffineMap.linear_injective_iff (a t)).1 hal this
    have hLopen : IsOpenMap L := by
      have hli := (AffineMap.linear_injective_iff L).2 hLinj
      exact AffineMap.isOpenMap_linear_iff.1
        (LinearMap.isOpenMap_of_finiteDimensional _
          (LinearMap.injective_iff_surjective.1 hli))
    have hspan' : affineSpan ℝ (t'.1 : Set (Fin n → ℝ)) = ⊤ := by
      refine interior_convexHull_nonempty_iff_affineSpan_eq_top.1 ⟨L q₀, mem_interior.2
        ⟨L '' interior (Z (t, t')), ?_, hLopen _ isOpen_interior, mem_image_of_mem L hq₀⟩⟩
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨x, hx, hxq⟩ := (hint hq).2
      rwa [hLl x q hxq]
    let b : AffineBasis t.1 ℝ (Fin n → ℝ) :=
      ⟨fun x => x.1, S.indep t.2, by rwa [Subtype.range_coe_subtype]⟩
    let b' : AffineBasis t'.1 ℝ (Fin n → ℝ) :=
      ⟨fun x => x.1, S'.indep t'.2, by rwa [Subtype.range_coe_subtype]⟩
    have hb : convexHull ℝ (t.1 : Set (Fin n → ℝ)) = {p | ∀ i, 0 ≤ b.coord i p} := by
      rw [← b.convexHull_eq_nonneg_coord]
      congr 1
      exact Subtype.range_coe_subtype.symm
    have hb' : convexHull ℝ (t'.1 : Set (Fin n → ℝ)) = {p | ∀ i, 0 ≤ b'.coord i p} := by
      rw [← b'.convexHull_eq_nonneg_coord]
      congr 1
      exact Subtype.range_coe_subtype.symm
    refine ⟨Finset.univ.image b.coord ∪ Finset.univ.image (fun i => (b'.coord i).comp L), L,
      fun p => ⟨?_, fun hp => ?_⟩⟩
    · have hmem : p ∈ Z (t, t') ↔ p ∈ convexHull ℝ (t.1 : Set (Fin n → ℝ)) ∧
          L p ∈ convexHull ℝ (t'.1 : Set (Fin n → ℝ)) := by
        refine and_congr_right fun _ => ⟨fun ⟨x, hx, hxp⟩ => by rwa [hLl x p hxp],
          fun h => ⟨L p, h, hLr p⟩⟩
      rw [hmem, hb, hb']
      refine ⟨fun h => ⟨fun i => h _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))), fun i => ?_⟩, ?_⟩
      · exact h _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun i => (b'.coord i).comp L) (Finset.mem_univ i)))
      · rintro ⟨h1, h2⟩ l hl
        simp only [Finset.mem_union, Finset.mem_image] at hl
        rcases hl with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
        · exact h1 i
        · exact h2 i
    · obtain ⟨hp1, x, hx, hxp⟩ := hp
      rw [hLl x p hxp, ha t p hp1, ← hxp, ← ha' t' x hx]
      exact hg'.1.leftInvOn_invFunOn (hcube' hx)
  choose C A hCA using key
  have : Finite S.faces := hS.to_subtype
  have : Finite S'.faces := hS'.to_subtype
  have : Fintype (S.faces × S'.faces) := Fintype.ofFinite _
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, C ∘ e, A ∘ e, fun U hU hUc hUg => ⟨fun p hp => ?_, fun i p _ hl =>
    (hCA (e i) p).2 ((hCA (e i) p).1.1 hl)⟩⟩
  by_contra hcon
  have hgood : p ∉ ⋃ i : I, Z i.1 := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hcon ⟨e.symm i, fun l hl => (hCA i p).1.2 hi l (by simpa using hl)⟩
  obtain ⟨i, -, q, hq⟩ := Complex.exists_interior_inter_nonempty hZ Finset.univ
    (U := U \ ⋃ i : I, Z i.1) (hU.sdiff (isClosed_iUnion_of_finite fun i : I => hZ i.1))
    ⟨p, hp, hgood⟩ fun x hx => by
      obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 (hSs.ge (hUc hx.1))
      obtain ⟨y, hy, hyx⟩ := hUg hx.1
      obtain ⟨t', ht', hyt⟩ := SimplicialComplex.mem_space_iff.1 (hS's.ge hy)
      exact ⟨(⟨t, ht⟩, ⟨t', ht'⟩), Finset.mem_univ _, hxt, y, hyt,
        by rw [← ha' ⟨t', ht'⟩ y hyt, hyx, ha ⟨t, ht⟩ x hxt]⟩
  exact (interior_subset hq).1.2 (mem_iUnion.2
    ⟨⟨i, q, interior_mono inter_subset_right hq⟩, (interior_subset hq).2⟩)

variable [DecidableEq E] {K : SimplicialComplex ℝ E} {ω : K.Orientation n}

/-- The transition between positive cubes has positive determinant wherever it is affine. -/
theorem det_pos_of_isPositiveCube {g g' : (Fin n → ℝ) → E} (hg : ω.IsPositiveCube g)
    (hg' : ω.IsPositiveCube g') {O : Set (Fin n → ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    (hOc : O ⊆ Icc (-1) 1) {L : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ}
    (hL : ∀ q ∈ O, L q ∈ Icc (-1 : Fin n → ℝ) 1 ∧ g' (L q) = g q) :
    0 < LinearMap.det L.linear := by
  classical
  obtain ⟨S, hS, hSs, hSa⟩ := exists_affine_faces hg.1
  obtain ⟨S', hS', hS's, hS'a⟩ := exists_affine_faces hg'.1
  have hLi : Function.Injective L.linear := injective_linear_of_injOn hO hne fun x hx y hy e =>
    hg.1.1 (hOc hx) (hOc hy) (by rw [← (hL x hx).2, ← (hL y hy).2, e])
  -- an open part in one face of each complex
  have : Finite S.faces := hS.to_subtype
  have : Finite S'.faces := hS'.to_subtype
  have : Fintype (S.faces × S'.faces) := Fintype.ofFinite _
  obtain ⟨⟨t, t'⟩, -, hint⟩ := Complex.exists_interior_inter_nonempty
    (Q := fun i : S.faces × S'.faces => convexHull ℝ (i.1.1 : Set (Fin n → ℝ)) ∩
      L ⁻¹' convexHull ℝ (i.2.1 : Set (Fin n → ℝ)))
    (fun i => (i.1.1.finite_toSet.isClosed_convexHull ℝ).inter
      ((i.2.1.finite_toSet.isClosed_convexHull ℝ).preimage L.continuous_of_finiteDimensional))
    Finset.univ hO hne fun x hx => by
      obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 (hSs.ge (hOc hx))
      obtain ⟨t', ht', hyt⟩ := SimplicialComplex.mem_space_iff.1 (hS's.ge (hL x hx).1)
      exact ⟨(⟨t, ht⟩, ⟨t', ht'⟩), Finset.mem_univ _, hxt, hyt⟩
  obtain ⟨a, ha⟩ := hSa t t.2
  obtain ⟨a', ha'⟩ := hS'a t' t'.2
  -- an open part going into one oriented simplex
  obtain ⟨U, hU, hgU⟩ := hg.2.1
  obtain ⟨u, hu, hintu⟩ := Complex.exists_interior_inter_nonempty
    (Q := fun u : Fin (n + 1) → E => a ⁻¹' convexHull ℝ (range u))
    (fun u => ((finite_range u).isClosed_convexHull ℝ).preimage a.continuous_of_finiteDimensional)
    U isOpen_interior hint fun x hx => by
      obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 (hgU ⟨x, hOc (interior_subset hx).1, rfl⟩)
      exact ⟨u, hu, by rw [mem_preimage, ← ha x (interior_subset hx).2.1]; exact hxu⟩
  obtain ⟨q, hq⟩ := hintu
  obtain ⟨τ, hτ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior q hq
  let v : Fin (n + 1) → Fin n → ℝ := Fin.cons 0 fun k => Pi.single k 1
  let p : Fin (n + 1) → Fin n → ℝ := fun i => q + (τ / 2) • v i
  have hp : ∀ i, p i ∈ ball q τ := fun i => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ‖v i‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => by
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [v]
      · by_cases hlk : l = k <;> simp [v, hlk]
    nlinarith [norm_nonneg (v i)]
  have hvol : Orientation.standardVolume p ≠ 0 := by
    have h1 : rowsDet v = 1 := by
      rw [rowsDet, Matrix.det_of_isLowerTriangular]
      · refine Finset.prod_eq_one fun i _ => ?_
        refine Fin.cases ?_ (fun k => ?_) i <;> simp [v]
      · intro i j hij
        revert hij
        refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j <;> intro hij
        · simp at hij
        · simp [v]
        · exact absurd (OrderDual.toDual_lt_toDual.1 hij) (Fin.not_lt.2 (Fin.zero_le _))
        · have : l ≠ k := fun e => by simp [e] at hij
          simp [v, this]
    rw [show Orientation.standardVolume p = rowsDet p from rfl, rowsDet_homothety, h1, mul_one]
    exact pow_ne_zero _ (by positivity)
  have hpQ : ∀ i, p i ∈ convexHull ℝ (t.1 : Set (Fin n → ℝ)) ∧
      L (p i) ∈ convexHull ℝ (t'.1 : Set (Fin n → ℝ)) ∧ a (p i) ∈ convexHull ℝ (range u) ∧
      p i ∈ O := fun i =>
    have h := interior_subset (hball (hp i))
    ⟨(interior_subset h.1).2.1, (interior_subset h.1).2.2, h.2, (interior_subset h.1).1⟩
  have hcube : ∀ i, p i ∈ Icc (-1 : Fin n → ℝ) 1 ∧ L (p i) ∈ Icc (-1 : Fin n → ℝ) 1 := fun i =>
    ⟨hOc (hpQ i).2.2.2, (hL _ (hpQ i).2.2.2).1⟩
  obtain ⟨c, hc⟩ := Orientation.exists_hasSignedVolume ω (u := u) (hU u hu)
    (p := fun i => g (p i)) fun i => by rw [ha _ (hpQ i).1]; exact (hpQ i).2.2.1
  have haff : ∀ {f : (Fin n → ℝ) → E} {f' : (Fin n → ℝ) →ᵃ[ℝ] E} {s : Finset (Fin n → ℝ)}
      {r : Fin (n + 1) → Fin n → ℝ}, (∀ x ∈ convexHull ℝ (s : Set (Fin n → ℝ)), f x = f' x) →
      (∀ i, r i ∈ convexHull ℝ (s : Set (Fin n → ℝ))) → ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)),
        f (∑ i, w i • r i) = ∑ i, w i • f (r i) := by
    intro f f' s r hf hr w hw
    rw [hf _ (combination_mem (convex_convexHull ℝ _) hr hw),
      Finset.sum_congr rfl fun i _ => show w i • f (r i) = w i • f' (r i) by rw [hf _ (hr i)],
      ← Finset.affineCombination_eq_linear_combination _ _ _ hw.2,
      Finset.map_affineCombination _ _ _ hw.2,
      Finset.affineCombination_eq_linear_combination _ _ _ hw.2]
    rfl
  have h1 := hg.2.2 p c (fun i => (hcube i).1) (haff ha fun i => (hpQ i).1) hc
  have h2 := hg'.2.2 (fun i => L (p i)) c (fun i => (hcube i).2)
    (haff ha' fun i => (hpQ i).2.1) (by simpa only [(hL _ (hpQ _).2.2.2).2] using hc)
  have hc0 : c ≠ 0 := by
    refine hc.ne_zero_iff.2 (affineIndependent_of_combinations (p := p) (q := fun i => g (p i))
      (affineIndependent_of_standardVolume_ne_zero hvol) fun w hw w' hw' e => ?_)
    exact hg.1.1 (combination_mem (convex_Icc _ _) (fun i => (hcube i).1) hw)
        (combination_mem (convex_Icc _ _) (fun i => (hcube i).1) hw')
        (by rw [haff ha (fun i => (hpQ i).1) w hw, haff ha (fun i => (hpQ i).1) w' hw']; exact e)
  rw [standardVolume_affineMap] at h2
  have hdet : LinearMap.det L.linear ≠ 0 :=
    (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2
      ⟨hLi, LinearMap.injective_iff_surjective.1 hLi⟩)).ne_zero
  have hpos : 0 < Orientation.standardVolume p * c := h1.lt_of_ne' (mul_ne_zero hvol hc0)
  exact lt_of_le_of_ne (by nlinarith) hdet.symm

/-- The plane coordinate and the normal coordinate of a point of a chart. -/
def sheetCoord : (Fin 4 → ℝ) ≃ₗ[ℝ] ℂ × ℂ where
  toFun q := (⟨q 0, q 1⟩, normalCoord q)
  map_add' x y := by ext <;> simp [normalCoord, Complex.ext_iff]
  map_smul' c x := by ext <;> simp [normalCoord, Complex.ext_iff]
  invFun p := ![p.1.re, p.1.im, p.2.re, p.2.im]
  left_inv q := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> simp [normalCoord]

/-- The second coordinate is the normal one. -/
@[simp]
theorem sheetCoord_snd (q : Fin 4 → ℝ) : (sheetCoord q).2 = normalCoord q := rfl

/-- The normal coordinate is continuous. -/
theorem continuous_normalCoord : Continuous normalCoord :=
  continuous_snd.comp sheetCoord.toLinearMap.continuous_of_finiteDimensional

/-- **The normal coordinates along a common sheet.**  If the transition between two positive cubes
is the invertible affine map `a` on the plane of the sheet, then near a convex compact part of the
plane the new normal coordinate is the old one to the power `1` or `-1`, the sign of `a`, times
the exponential of a continuous function. -/
theorem exists_normalCoord_transition {K : SimplicialComplex ℝ E} {ω : K.Orientation 4}
    {g g' : (Fin 4 → ℝ) → E} (hg : ω.IsPositiveCube g) (hg' : ω.IsPositiveCube g')
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hUc : U ⊆ Icc (-1) 1)
    (hUg : MapsTo g U (g' '' Icc (-1) 1)) (a : ℂ →ᵃ[ℝ] ℂ) (ha : LinearMap.det a.linear ≠ 0)
    (hplane : ∀ q ∈ U, normalCoord q = 0 →
      sheetCoord (Function.invFunOn g' (Icc (-1) 1) (g q)) = (a (sheetCoord q).1, 0))
    {P : Set ℂ} (hP : IsCompact P) (hPc : Convex ℝ P) (hPi : (interior P).Nonempty)
    (hPU : ∀ u ∈ P, sheetCoord.symm (u, 0) ∈ U) :
    ∃ r > 0, ∃ l : ℂ × ℂ → ℂ, ContinuousOn l (P ×ˢ (ball 0 r \ {0})) ∧
      ∀ p ∈ P ×ˢ (ball (0 : ℂ) r \ {0}), sheetCoord.symm p ∈ U ∧
        normalCoord (Function.invFunOn g' (Icc (-1) 1) (g (sheetCoord.symm p))) =
          p.2 ^ (if 0 < LinearMap.det a.linear then 1 else -1 : ℤ) * Complex.exp (l p) := by
  classical
  let e := (sheetCoord : (Fin 4 → ℝ) ≃ₗ[ℝ] ℂ × ℂ)
  let H : ℂ × ℂ → ℂ × ℂ := fun p => e (Function.invFunOn g' (Icc (-1) 1) (g (e.symm p)))
  let U₁ : Set (ℂ × ℂ) := e.symm ⁻¹' U
  have hec : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have hec' : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hU₁ : IsOpen U₁ := hU.preimage hec
  have hgH : ∀ p ∈ U₁, g' (e.symm (H p)) = g (e.symm p) := fun p hp => by
    rw [LinearEquiv.symm_apply_apply]
    exact Function.invFunOn_eq (hUg hp)
  have hinj : InjOn H U₁ := fun x hx y hy h => e.symm.injective
    (hg.1.1 (hUc hx) (hUc hy) (by rw [← hgH x hx, ← hgH y hy, h]))
  have hHc : ContinuousOn H U₁ := hec'.comp_continuousOn
    ((hg'.1.continuousOn_invFunOn isCompact_Icc).comp
      ((hg.1.continuousOn.mono hUc).comp hec.continuousOn fun p hp => hp) fun p hp => hUg hp)
  have hpl : ∀ u, (u, (0 : ℂ)) ∈ U₁ → H (u, 0) = (a u, 0) := fun u hu => by
    have h := hplane _ hu (by rw [← sheetCoord_snd, LinearEquiv.apply_symm_apply])
    rwa [LinearEquiv.apply_symm_apply] at h
  -- off the plane the new normal coordinate has no zero
  let aE := LinearMap.equivOfDetNeZero a.linear ha
  let b : ℂ → ℂ := fun w => aE.symm (w - a 0)
  have hb : ∀ u, b (a u) = u := fun u => by
    simp only [b, show a u - a 0 = a.linear u by rw [congrFun a.decomp u]; simp]
    exact aE.symm_apply_apply u
  have hab : ∀ w, a (b w) = w := fun w => by
    rw [congrFun a.decomp (b w), Pi.add_apply]
    exact (congrArg (· + a 0) (aE.apply_symm_apply (w - a 0))).trans (sub_add_cancel _ _)
  have hbc : Continuous b :=
    aE.symm.toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  let V : Set (ℂ × ℂ) := U₁ ∩ (fun p => (b (H p).1, (0 : ℂ))) ⁻¹' U₁
  have hV : IsOpen V := (((hbc.comp continuous_fst).comp_continuousOn hHc).prodMk
    continuousOn_const).isOpen_inter_preimage hU₁ hU₁
  have hV0 : ∀ p ∈ V, p.2 ≠ 0 → (H p).2 ≠ 0 := fun p hp hp0 h0 => by
    refine hp0 (congrArg Prod.snd (hinj hp.1 hp.2 ?_))
    rw [hpl _ hp.2, hab, ← h0]
  obtain ⟨Y, Z, -, hZ, hYP, hZ0, hYZ⟩ := generalized_tube_lemma hP
    (isCompact_singleton (x := (0 : ℂ))) hV (by
      rintro ⟨u, v⟩ ⟨hu, rfl : v = 0⟩
      refine ⟨hPU u hu, ?_⟩
      show (b (H (u, 0)).1, (0 : ℂ)) ∈ U₁
      rw [hpl u (hPU u hu), hb]
      exact hPU u hu)
  obtain ⟨r, hr, hrZ⟩ := Metric.isOpen_iff.1 hZ 0 (hZ0 rfl)
  have hsub : P ×ˢ (ball (0 : ℂ) r \ {0}) ⊆ V := fun p hp => hYZ ⟨hYP hp.1, hrZ hp.2.1⟩
  obtain ⟨m, l, hl, hlm⟩ := Complex.exists_zpow_mul_exp hPc hr (F := fun p => (H p).2)
    (continuous_snd.comp_continuousOn (hHc.mono fun p hp => (hsub hp).1))
    fun p hp => hV0 p (hsub hp) hp.2.2
  -- the power from the turning over one point of the plane
  obtain ⟨k, C, A, hCA⟩ := exists_pieces hg.1 hg'.1
  obtain ⟨hcov, hval⟩ := hCA U hU hUc hUg
  let C₁ : Fin k → Finset ((ℂ × ℂ) →ᵃ[ℝ] ℝ) := fun i =>
    (C i).image fun f => f.comp e.symm.toLinearMap.toAffineMap
  let A₁ : Fin k → (ℂ × ℂ) →ᵃ[ℝ] ℂ × ℂ := fun i =>
    e.toLinearMap.toAffineMap.comp ((A i).comp e.symm.toLinearMap.toAffineMap)
  have hC₁ : ∀ i p, (∀ f ∈ C₁ i, 0 ≤ f p) ↔ ∀ f ∈ C i, 0 ≤ f (e.symm p) := fun i p => by
    simp [C₁]
  obtain ⟨u₀, hu₀, hturn⟩ := Complex.exists_hasTurning_normal C₁ A₁ (H := H) hU₁
    (fun p hp => (hcov _ hp).imp fun i h => (hC₁ i p).2 h)
    (fun i p hp h => congrArg e (hval i _ hp ((hC₁ i p).1 h))) hinj
    (fun i hint => by
      have hd := det_pos_of_isPositiveCube hg hg'
        (O := e ⁻¹' interior (U₁ ∩ {p | ∀ f ∈ C₁ i, 0 ≤ f p})) (isOpen_interior.preimage hec')
        (hint.elim fun p hp => ⟨e.symm p, by simpa using hp⟩)
        (fun q hq => hUc (by simpa [U₁] using (interior_subset hq).1)) (L := A i)
        (fun q hq => by
          obtain ⟨hq1, hq2⟩ := interior_subset hq
          have hqU : q ∈ U := by simpa [U₁] using hq1
          rw [← hval i q hqU (by simpa using (hC₁ i (e q)).1 hq2)]
          exact ⟨Function.invFunOn_mem (hUg hqU), Function.invFunOn_eq (hUg hqU)⟩)
      exact hd.trans_eq (LinearMap.det_conj (A i).linear e).symm)
    a ha hpl isOpen_interior hPi fun u hu => hPU u (interior_subset hu)
  obtain ⟨s, hs, hsr⟩ := (hturn.and (Ioo_mem_nhdsGT hr)).exists
  have h0 : (H (u₀, 0)).2 = 0 := by rw [hpl _ (hPU _ (interior_subset hu₀))]
  have hcirc : ∀ t : unitInterval, (u₀, Complex.smallCircle 0 s t) ∈ P ×ˢ (ball (0 : ℂ) r \ {0}) :=
    fun t => by
      have hn := Complex.norm_smallCircle_sub (0 : ℂ) hsr.1.le t
      rw [sub_zero] at hn
      exact ⟨interior_subset hu₀, by simpa [hn] using hsr.2,
        fun h => hsr.1.ne' (by rw [← hn, show Complex.smallCircle 0 s t = 0 from h, norm_zero])⟩
  have hlog := Complex.logChange_zpow_mul_exp (S := P ×ˢ (ball (0 : ℂ) r \ {0}))
    (fun p hp => hp.2.2) hl hlm (γ := fun t => (u₀, Complex.smallCircle 0 s t))
    (continuous_const.prodMk (Complex.continuous_smallCircle.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))) hcirc
  simp only [h0, sub_zero] at hs
  have hone : Complex.logChange (fun t => Complex.smallCircle 0 s t) = 2 * π * Complex.I := by
    rw [show (fun t => Complex.smallCircle 0 s t) =
        fun t : unitInterval => (s : ℂ) * Complex.exp (2 * π * Complex.I * t) from
        funext fun t => by simp [Complex.smallCircle],
      Complex.logChange_const_mul (Complex.ofReal_ne_zero.2 hsr.1.ne') (by fun_prop)
        fun _ => Complex.exp_ne_zero _, Complex.logChange_exp_two_pi]
  rw [hs, hone, Complex.smallCircle_zero_eq_one, sub_self, add_zero] at hlog
  have hm : ((m : ℝ) : ℂ) = (Real.sign (LinearMap.det a.linear) : ℂ) := by
    have := mul_right_cancel₀ Complex.two_pi_I_ne_zero hlog
    rw [this]; norm_cast
  have hm' : (m : ℝ) = Real.sign (LinearMap.det a.linear) := Complex.ofReal_inj.1 hm
  refine ⟨r, hr, l, hl, fun p hp => ⟨(hsub hp).1, ?_⟩⟩
  have hmε : m = if 0 < LinearMap.det a.linear then 1 else -1 := by
    split_ifs with h
    · rw [Real.sign_of_pos h] at hm'; exact_mod_cast hm'
    · rw [Real.sign_of_neg (lt_of_le_of_ne (not_lt.1 h) ha)] at hm'; exact_mod_cast hm'
  rw [← hmε]
  exact hlm p hp

end HandleCalculus.LineField

end
