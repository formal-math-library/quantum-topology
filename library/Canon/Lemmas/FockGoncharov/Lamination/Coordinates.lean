/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FockGoncharov.Lamination.Copies
import Canon.Lemmas.FockGoncharov.Lamination.HoleLoops
import Canon.Lemmas.Surface.NormalRealisation.Exists

/-!
# The edge coordinates are coordinates on the space of laminations

A rational `A`-lamination on a triangulated surface is determined by its coordinates, and every
family of rational numbers on the edges is the family of the coordinates of a lamination (Fock and
Goncharov, 12.1). For the uniqueness, loops around the holes are added until all weights are
positive, and the curves are replaced by parallel copies of weight one. Two normal curve systems
with the same edge numbers consist of homotopic curves. For the existence, a large constant is added
to the coordinates, a normal curve system with these edge numbers is drawn, and loops around the
holes with negative weights take the constant away.

## Main statements

* `FockGoncharov.ALamination.mk_eq_mk_of_coord_eq`: the coordinates determine the lamination.
* `FockGoncharov.ALamination.exists_coord_eq`: the coordinates may be prescribed.
-/

open scoped Manifold ContDiff
open Set

namespace FockGoncharov

universe u v t

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type v} {E : Type t} {lam : Surface.IdealTriangulation S F E}

namespace WeightedCurves

/-- The sum over the curves of a collection that is numbered by a finite type. -/
theorem sum_ofFintype {ι : Type*} [Fintype ι] {c : ι → ℝ → S} {w : ι → ℚ}
    (hc : ∀ i, Surface.IsCurveSystem fun _ : Fin 1 => c i)
    (hd : Pairwise (Function.onFun Disjoint fun i => range (c i)))
    (hb : ∀ i, ¬ Surface.BoundsSmoothDisk (range (c i)))
    (hw : ∀ i, ¬ Surface.IsPeripheralLoop (range (c i)) → 0 < w i) (N : (ℝ → S) → ℚ) :
    ∑ j, (ofFintype c w hc hd hb hw).weight j * N ((ofFintype c w hc hd hb hw).curve j) =
      ∑ i, w i * N (c i) :=
  Equiv.sum_comp (Fintype.equivFin ι).symm fun i => w i * N (c i)

/-- The curves of a collection sweep out a compact subset of the surface. -/
theorem isCompact_iUnion_range (L : WeightedCurves S) : IsCompact (⋃ i, range (L.curve i)) :=
  isCompact_iUnion fun i => (L.isCurveSystem.isSmoothSimpleClosedCurve i).isCompact

/-- The total weights after a multiplication of all weights. -/
theorem total_scale (L : WeightedCurves S) {q : ℚ} (hq : 0 < q) (γ : ℝ → S) :
    (L.scale q hq).total γ = q * L.total γ := by
  classical
  rw [total, total, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_ite_zero _ _ _).symm

/-- The coordinates after a multiplication of all weights. -/
theorem coord_scale (L : WeightedCurves S) {q : ℚ} (hq : 0 < q) (e : E) :
    (L.scale q hq).coord lam e = q * L.coord lam e := by
  rw [coord, coord, mul_div_assoc', Finset.mul_sum]
  exact congrArg (· / 2) (Finset.sum_congr rfl fun i _ => mul_assoc _ _ _)

variable [BoundarylessManifold (𝓡∂ 2) S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The edge numbers of a normal curve system are the sums of those of its curves. -/
theorem _root_.Surface.IdealTriangulation.IsNormalSystem.ncard_eq_sum
    (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ} {γ : Fin n → ℝ → S} (hγ : lam.IsNormalSystem γ) (e : E) :
    ((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard = ∑ i, edgeNumber lam (γ i) e := by
  rw [iUnion_inter, ncard_iUnion_of_finite, finsum_eq_sum_of_fintype]
  · exact Finset.sum_congr rfl fun i _ => (edgeNumber_eq_ncard h hγ i e).symm
  · exact fun i => (Surface.IdealTriangulation.finite_iUnion_range_inter_iUnion_edgeSet
      hγ.toIsCurveSystem hγ.isEdgeTransverse).subset
      (inter_subset_inter (subset_iUnion (fun i => range (γ i)) i) (subset_iUnion lam.edgeSet e))
  · exact fun i j hij => (hγ.pairwise_disjoint_range hij).mono inter_subset_left inter_subset_left

open Classical in
/-- **Addition of loops around the holes.** Let `ℓ` be the loops around the holes. A collection of
curves with integers as weights becomes a normal curve system when sufficiently many copies of these
loops are added. -/
theorem exists_isNormalSystem_add [Fintype lam.Vertex] (h : lam.IsSmooth (𝓡∂ 2) o)
    {ℓ : lam.Vertex → ℝ → S} (hper : ∀ γ : ℝ → S, Surface.IsCurveSystem (fun _ : Fin 1 => γ) →
      Surface.IsPeripheralLoop (range γ) → ∃ v, UnorientedHomotopic γ (ℓ v))
    (hloops : ∀ K : Set S, IsCompact K → ∃ c : lam.Vertex → ℝ → S,
      (∀ v, Surface.IsCurveSystem (fun _ : Fin 1 => c v) ∧
        Surface.IsPeripheralLoop (range (c v)) ∧ ¬ Surface.BoundsSmoothDisk (range (c v)) ∧
        Disjoint (range (c v)) K ∧ UnorientedHomotopic (c v) (ℓ v)) ∧
      Pairwise (Function.onFun Disjoint fun v => range (c v)))
    (L : WeightedCurves S) (z : Fin L.size → ℤ) (hz : ∀ i, L.weight i = z i) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (m : ℕ) (η : Fin m → ℝ → S), lam.IsNormalSystem η ∧
      ∀ N : (ℝ → S) → ℚ, (∀ γ γ', UnorientedHomotopic γ γ' → N γ = N γ') →
        ∑ j, N (η j) = ∑ i, L.weight i * N (L.curve i) + n * ∑ v, N (ℓ v) := by
  let P (i : Fin L.size) : Prop := Surface.IsPeripheralLoop (range (L.curve i))
  -- the hole that a curve surrounds, and the total weight of the curves around a hole
  choose v hv using fun i : {i // P i} => hper _ (L.isCurveSystem_single i) i.2
  let W (u : lam.Vertex) : ℤ := ∑ i : {i // P i}, if v i = u then z i else 0
  refine ⟨∑ u, (W u).natAbs, fun n hn => ?_⟩
  have hW (u : lam.Vertex) : 0 ≤ n + W u := by
    have h1 : (W u).natAbs ≤ n :=
      (Finset.single_le_sum (fun u _ => Nat.zero_le (W u).natAbs) (Finset.mem_univ u)).trans hn
    omega
  obtain ⟨c, hc, hd⟩ := hloops _ L.isCompact_iUnion_range
  have hdis (i : Fin L.size) (u : lam.Vertex) : Disjoint (range (L.curve i)) (range (c u)) :=
    ((hc u).2.2.2.1.mono_right (subset_iUnion (fun i => range (L.curve i)) i)).symm
  -- the curves that do not surround a hole, and the loops
  let M : WeightedCurves S := ofFintype (ι := {i // ¬ P i} ⊕ lam.Vertex)
    (Sum.elim (fun i => L.curve i) c) (Sum.elim (fun i => L.weight i) fun u => (n + W u : ℤ))
    (Sum.rec (fun i => L.isCurveSystem_single i) fun u => (hc u).1)
    (by
      rintro (i | i) (j | j) hij
      · exact L.isCurveSystem.pairwise_disjoint_range fun e => hij (by rw [Subtype.ext e])
      · exact hdis i j
      · exact (hdis j i).symm
      · exact hd fun e => hij (by rw [e]))
    (Sum.rec (fun i => L.not_boundsSmoothDisk i) fun u => (hc u).2.2.1)
    (Sum.rec (fun i hi => L.weight_pos i hi) fun u hu => absurd (hc u).2.1 hu)
  have hm (j : Fin M.size) : ∃ m : ℕ, M.weight j = m := by
    change ∃ m : ℕ, Sum.elim _ _ ((Fintype.equivFin ({i // ¬ P i} ⊕ lam.Vertex)).symm j) = (m : ℚ)
    rcases (Fintype.equivFin ({i // ¬ P i} ⊕ lam.Vertex)).symm j with i | u
    · refine ⟨(z i).toNat, ?_⟩
      have h1 := L.weight_pos i i.2
      rw [hz] at h1
      have h2 : 0 < z i := by exact_mod_cast h1
      rw [Sum.elim_inl, hz]
      exact_mod_cast (Int.toNat_of_nonneg h2.le).symm
    · refine ⟨(n + W u).toNat, ?_⟩
      rw [Sum.elim_inr]
      exact_mod_cast (Int.toNat_of_nonneg (hW u)).symm
  choose m hm using hm
  obtain ⟨k, η, hη, hN⟩ := M.exists_isNormalSystem h m hm
  refine ⟨k, η, hη, fun N hNN => ?_⟩
  refine (hN N hNN).trans ((sum_ofFintype _ _ _ _ N).trans ?_)
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, fun u => hNN _ _ (hc u).2.2.2.2]
  have h1 : ∑ u, (W u : ℚ) * N (ℓ u) = ∑ i : {i // P i}, L.weight i * N (L.curve i) := by
    simp only [W, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (v i), if_pos rfl, hz, hNN _ _ (hv i)]
    · exact fun u _ hu => by rw [if_neg hu.symm, Int.cast_zero, zero_mul]
    · exact fun hi => absurd (Finset.mem_univ _) hi
  rw [← Fintype.sum_subtype_add_sum_subtype P, ← h1, Finset.mul_sum]
  push_cast
  simp only [add_mul, Finset.sum_add_distrib]
  ring

end WeightedCurves

namespace ALamination

open WeightedCurves

/-- Finitely many rational numbers have a common denominator. -/
theorem exists_nat_mul_eq_int {ι : Type*} [Finite ι] (w : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ z : ℤ, d * w i = z := by
  have := Fintype.ofFinite ι
  refine ⟨∏ i, (w i).den, Finset.prod_pos fun i _ => (w i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (w i).den) (Finset.mem_univ i)
  refine ⟨k * (w i).num, ?_⟩
  rw [hk]
  push_cast
  rw [mul_comm ((w i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

variable [BoundarylessManifold (𝓡∂ 2) S] [ConnectedSpace S] {o : Manifold.Orientation (𝓡∂ 2) S}

open Classical in
/-- **The coordinates determine the lamination.** Two taut collections of weighted curves with the
same coordinates are the same lamination. -/
theorem mk_eq_mk_of_coord_eq (h : lam.IsSmooth (𝓡∂ 2) o) {L L' : WeightedCurves S}
    (hL : L.IsTaut lam) (hL' : L'.IsTaut lam) (hc : L.coord lam = L'.coord lam) :
    mk L = mk L' := by
  have := lam.finite_faces
  have : Finite lam.Vertex := inferInstanceAs (Finite (Quot _))
  have := Fintype.ofFinite lam.Vertex
  obtain ⟨ℓ, hℓ, hper, hloops⟩ := exists_holeLoops h
  -- the weights may be taken to be integers
  obtain ⟨d, hd, hz⟩ := exists_nat_mul_eq_int (Sum.elim L.weight L'.weight)
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  choose z hz using hz
  obtain ⟨n₁, h₁⟩ := (L.scale d hd').exists_isNormalSystem_add h hper hloops (fun i => z (.inl i))
    fun i => hz (.inl i)
  obtain ⟨n₂, h₂⟩ := (L'.scale d hd').exists_isNormalSystem_add h hper hloops
    (fun i => z (.inr i)) fun i => hz (.inr i)
  obtain ⟨m, η, hη, hN⟩ := h₁ (max n₁ n₂) (le_max_left _ _)
  obtain ⟨m', η', hη', hN'⟩ := h₂ (max n₁ n₂) (le_max_right _ _)
  -- the two normal curve systems have the same edge numbers
  have hk (e : E) : ((⋃ i, range (η i)) ∩ lam.edgeSet e).ncard =
      ((⋃ i, range (η' i)) ∩ lam.edgeSet e).ncard := by
    have hNe (γ γ' : ℝ → S) (hγ : UnorientedHomotopic γ γ') :
        (edgeNumber lam γ e : ℚ) = edgeNumber lam γ' e := congrArg _ (edgeNumber_congr h hγ e)
    have e1 := hN (fun γ => edgeNumber lam γ e) hNe
    have e2 := hN' (fun γ => edgeNumber lam γ e) hNe
    have e3 : ∑ i, (L.scale d hd').weight i * (edgeNumber lam ((L.scale d hd').curve i) e : ℚ) =
        ∑ i, (L'.scale d hd').weight i * (edgeNumber lam ((L'.scale d hd').curve i) e : ℚ) := by
      have hs : (L.scale d hd').IsTaut lam := hL
      have hs' : (L'.scale d hd').IsTaut lam := hL'
      have := (coord_scale L hd' e).trans ((congrArg ((d : ℚ) * ·) (congrFun hc e)).trans
        (coord_scale L' hd' e).symm)
      rwa [hs.coord_eq h, hs'.coord_eq h, div_left_inj' two_ne_zero] at this
    rw [hη.ncard_eq_sum h, hη'.ncard_eq_sum h]
    exact_mod_cast e1.trans ((congrArg (· + _) e3).trans e2.symm)
  obtain ⟨σ, ε, hε, hH⟩ := hη.exists_equiv_loopHomotopic h hη' hk
  -- so they have as many curves in every homotopy class
  refine mk_eq_mk_iff.2 fun γ => ?_
  have hNγ (δ δ' : ℝ → S) (hδ : UnorientedHomotopic δ δ') :
      (if UnorientedHomotopic δ γ then 1 else 0 : ℚ) = if UnorientedHomotopic δ' γ then 1 else 0 :=
    if_congr hδ.congr_left rfl rfl
  have e1 := hN _ hNγ
  have e2 := hN' _ hNγ
  rw [← Equiv.sum_comp σ, ← Finset.sum_congr rfl fun i _ => hNγ _ _ ⟨ε i, hε i, hH i⟩, e1,
    add_left_inj] at e2
  simp only [mul_ite, mul_one, mul_zero] at e2
  exact mul_left_cancel₀ hd'.ne'
    ((total_scale L hd' γ).symm.trans (e2.trans (total_scale L' hd' γ)))

/-- Every family of integers on the edges is the family of the coordinates of a lamination with
integers as weights. -/
theorem exists_coord_eq_int (h : lam.IsSmooth (𝓡∂ 2) o) (a : E → ℤ) :
    ∃ L L' : WeightedCurves S, (∀ i, ∃ z : ℤ, L.weight i = z) ∧ mk L = mk L' ∧ L'.IsTaut lam ∧
      ∀ e, L'.coord lam e = a e := by
  have := lam.finite_faces
  have := Fintype.ofFinite F
  have : Finite lam.Vertex := inferInstanceAs (Finite (Quot _))
  have := Fintype.ofFinite lam.Vertex
  obtain ⟨ℓ, hℓ, -, hloops⟩ := exists_holeLoops h
  -- a normal curve system whose edge numbers are the coordinates up to a constant
  let b (p : F × Fin 3) : ℤ :=
    a (lam.side p.1 p.2) + a (lam.side p.1 (p.2 + 2)) - a (lam.side p.1 (p.2 + 1))
  let n : ℕ := ∑ p, (b p).natAbs
  have hb (p : F × Fin 3) : 0 ≤ b p + n := by
    have h1 : (b p).natAbs ≤ n :=
      Finset.single_le_sum (fun p _ => Nat.zero_le (b p).natAbs) (Finset.mem_univ p)
    omega
  obtain ⟨C, m, γ, hγ, rfl, hk⟩ := Surface.IdealTriangulation.exists_isNormalCurve_of_cornerNumbers
    h (k := fun e => 2 * (a e + n)) (fun f j => (b (f, j) + n).toNat) fun f j => by
      rw [Int.toNat_of_nonneg (hb _), Int.toNat_of_nonneg (hb _)]
      have h3 : j + 1 + 2 = j := by rw [add_assoc]; exact add_eq_left.2 rfl
      have h2 : j + 1 + 1 = j + 2 := by rw [add_assoc]; rfl
      simp only [b, h3, h2]
      ring
  -- loops around the holes with negative weights take the constant away
  obtain ⟨c, hc, hd⟩ := hloops (⋃ i, range (γ i)) <|
    isCompact_iUnion fun i => (hγ.isSmoothSimpleClosedCurve i).isCompact
  have hdis (i : Fin m) (u : lam.Vertex) : Disjoint (range (γ i)) (range (c u)) :=
    ((hc u).2.2.2.1.mono_right (subset_iUnion (fun i => range (γ i)) i)).symm
  have hcs : ∀ i : Fin m ⊕ lam.Vertex, Surface.IsCurveSystem fun _ : Fin 1 => Sum.elim γ c i :=
    Sum.rec (fun i => hγ.toIsCurveSystem.comp_injective
      (Function.injective_of_subsingleton fun _ : Fin 1 => i)) fun u => (hc u).1
  have hpd : Pairwise (Function.onFun Disjoint fun i => range (Sum.elim γ c i)) := by
    rintro (i | i) (j | j) hij
    · exact hγ.pairwise_disjoint_range fun e => hij (by rw [e])
    · exact hdis i j
    · exact (hdis j i).symm
    · exact hd fun e => hij (by rw [e])
  have hbd : ∀ i, ¬ Surface.BoundsSmoothDisk (range (Sum.elim γ c i)) :=
    Sum.rec (fun i => hγ.not_boundsSmoothDisk_range h i) fun u => (hc u).2.2.1
  have hpos : ∀ i, ¬ Surface.IsPeripheralLoop (range (Sum.elim γ c i)) →
      0 < Sum.elim (fun _ => (1 : ℚ)) (fun _ => -n) i :=
    Sum.rec (fun i _ => one_pos) fun u hu => absurd (hc u).2.1 hu
  let L := ofFintype (Sum.elim γ c) (Sum.elim (fun _ => (1 : ℚ)) fun _ => -n) hcs hpd hbd hpos
  obtain ⟨L', hL', he⟩ := exists_isTaut h L
  refine ⟨L, L', fun j => ?_, he, hL', fun e => ?_⟩
  · change ∃ z : ℤ, Sum.elim _ _ ((Fintype.equivFin (Fin m ⊕ lam.Vertex)).symm j) = (z : ℚ)
    rcases (Fintype.equivFin (Fin m ⊕ lam.Vertex)).symm j with i | u
    · exact ⟨1, by simp⟩
    · exact ⟨-n, by simp⟩
  · have hNe (γ γ' : ℝ → S) (hγ : UnorientedHomotopic γ γ') :
        (edgeNumber lam γ e : ℚ) = edgeNumber lam γ' e := congrArg _ (edgeNumber_congr h hγ e)
    have hs : ∑ i, (edgeNumber lam (γ i) e : ℚ) = 2 * (a e + n) := by
      have := hk e
      rw [hγ.ncard_eq_sum h] at this
      exact_mod_cast this.symm
    have hv : ∑ v, (edgeNumber lam (c v) e : ℚ) = 2 := by
      rw [Finset.sum_congr rfl fun v _ => hNe _ _ (hc v).2.2.2.2]
      exact_mod_cast hℓ e
    rw [hL'.coord_eq h, ← sum_eq_of_mk_eq he hNe,
      (sum_ofFintype hcs hpd hbd hpos fun γ => (edgeNumber lam γ e : ℚ)), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, ← Finset.mul_sum, hs, hv]
    ring

/-- **The coordinates may be prescribed.** Every family of rational numbers on the edges is the
family of the coordinates of a taut collection of weighted curves. -/
theorem exists_coord_eq (h : lam.IsSmooth (𝓡∂ 2) o) (a : E → ℚ) :
    ∃ L : WeightedCurves S, L.IsTaut lam ∧ L.coord lam = a := by
  have := lam.finite_faces
  have : Finite E := Finite.of_surjective (fun p : F × Fin 3 => lam.side p.1 p.2) fun e => by
    obtain ⟨f, k, hk⟩ := lam.side_surjective e
    exact ⟨(f, k), hk⟩
  obtain ⟨d, hd, hz⟩ := exists_nat_mul_eq_int a
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  choose z hz using hz
  obtain ⟨-, L, -, -, hL, hc⟩ := exists_coord_eq_int h z
  refine ⟨L.scale (d : ℚ)⁻¹ (inv_pos.2 hd'), hL, funext fun e => ?_⟩
  rw [coord_scale, hc, ← hz, inv_mul_cancel_left₀ hd'.ne']

end ALamination

end FockGoncharov
