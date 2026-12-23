/-
Planes and symmetries under the map of two bent surfaces.
-/
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Canon.Lemmas.Kleinian.Gluing.Pairing.Feet

/-!
# Equivariance of the map of bent surfaces

The map of two bent surfaces with one complex carries the circle of a plane outside `A` into the
circle of its plane.  If an isometry permutes the planes of the first family and the cells, and
one does the same in the same way on the second, the map carries the one to the other.

## Main results

* `Kleinian.Gluing.Pairing.IsMatched.idealValue_pairMap_eq_zero`: the circles.
* `Kleinian.Gluing.Pairing.IsMatched.pairMap_sphereMap`: equivariance.
-/

open Set
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

variable {ι V : Type*}

/-- An isometry permuting the planes, the set `A` and the cells of a complex, with their
vectors. -/
structure IsComplexSymmetry (P : RightAngledWalls ι) (A : Set ι) (S : Set (Finset V))
    (pos : V → Fin 4 → ℝ) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (σ : ι ≃ ι) (τ : V ≃ V) :
    Prop where
  /-- The planes are permuted. -/
  value : ∀ i p, (P.wall (σ i)).value (g p) = (P.wall i).value p
  /-- The set is kept. -/
  mem_iff : ∀ i, σ i ∈ A ↔ i ∈ A
  /-- The cells are permuted. -/
  map_mem : ∀ s ∈ S, s.map τ.toEmbedding ∈ S
  /-- Their vertices are moved. -/
  pos_eq : ∀ s ∈ S, ∀ v ∈ s, pos (τ v) = lorentzMap g (pos v)

namespace IsComplexSymmetry

variable {P : RightAngledWalls ι} {A : Set ι} {S : Set (Finset V)} {pos : V → Fin 4 → ℝ}
  {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} {σ : ι ≃ ι} {τ : V ≃ V}
  (h : IsComplexSymmetry P A S pos g σ τ)
include h

/-- The vector of a moved plane. -/
theorem normalVector_eq (i : ι) :
    (P.wall (σ i)).normalVector = lorentzMap g (P.wall i).normalVector :=
  Wall.normalVector_eq_lorentzMap (h.value i)

/-- Weights move with the cells. -/
theorem mapDomain_mem {c : V →₀ ℝ} (hc : c ∈ coords S) :
    Finsupp.mapDomain τ c ∈ coords S ∧
      point pos (Finsupp.mapDomain τ c) = lorentzMap g (point pos c) := by
  classical
  obtain ⟨hc0, s, hs, hcs⟩ := hc
  refine ⟨⟨fun v => ?_, s.map τ.toEmbedding, h.map_mem s hs, ?_⟩, ?_⟩
  · rw [← τ.apply_symm_apply v, Finsupp.mapDomain_apply τ.injective]
    exact hc0 _
  · refine Finsupp.mapDomain_support.trans ?_
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_map_of_mem _ (hcs hu)
  · rw [point, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun v hv => ?_
    rw [map_smul, Function.comp_apply, h.pos_eq s hs v (hcs hv)]

/-- The weights of a moved vector. -/
theorem capWeight_lorentzMap (X : Fin 4 → ℝ) (i : ι) :
    P.capWeight A (lorentzMap g X) (σ i) = P.capWeight A X i := by
  by_cases hi : i ∈ A
  · rw [RightAngledWalls.capWeight, RightAngledWalls.capWeight,
      indicator_of_mem ((h.mem_iff i).2 hi), indicator_of_mem hi, h.normalVector_eq,
      lorentz_lorentzMap]
  · rw [RightAngledWalls.capWeight, RightAngledWalls.capWeight,
      indicator_of_notMem (fun e => hi ((h.mem_iff i).1 e)), indicator_of_notMem hi]

/-- The foot of a moved vector. -/
theorem capFoot_lorentzMap (X : Fin 4 → ℝ) :
    P.capFoot A (lorentzMap g X) = lorentzMap g (P.capFoot A X) := by
  rw [RightAngledWalls.capFoot, RightAngledWalls.capFoot, map_sub, ← finsum_comp_equiv σ]
  congr 1
  rw [show lorentzMap g (∑ᶠ i, P.capWeight A X i • (P.wall i).normalVector) =
      ∑ᶠ i, lorentzMap g (P.capWeight A X i • (P.wall i).normalVector) from
    (lorentzMap g).toAddEquiv.map_finsum _]
  exact finsum_congr fun i => by rw [h.capWeight_lorentzMap, h.normalVector_eq, map_smul]

end IsComplexSymmetry

namespace IsMatched

variable {P P' : RightAngledWalls ι} {A : Set ι} {S : Set (Finset V)}
  {pos pos' : V → Fin 4 → ℝ} (h : IsMatched P P' A S pos pos')
include h

/-- A null vector on a plane outside `A` goes to one on its plane. -/
theorem lorentz_liftMap_eq_zero {X : Fin 4 → ℝ} (hX : X ∈ capLifts P A) {i : ι} (hi : i ∉ A)
    (h0 : lorentz (P.wall i).normalVector X = 0) :
    lorentz (P'.wall i).normalVector (liftMap P P' A S pos pos' X) = 0 := by
  classical
  obtain ⟨hn, hpos⟩ := hX.1
  have hY := capFoot_mem_feetDomain hX
  obtain ⟨hY', hnull, hzero⟩ := h.feetMap_mem hY
  have horth : ∀ j, P.capWeight A X j ≠ 0 → i ≠ j ∧ (P.wall i).inner (P.wall j) = 0 := fun j hj => by
    obtain ⟨hjA, hjneg⟩ := RightAngledWalls.capWeight_ne_zero hj
    have hij : i ≠ j := fun e => hi (e ▸ hjA)
    refine ⟨hij, (P.inner_eq_zero_or_le i j hij).resolve_right fun hle => ?_⟩
    linarith [P.lorentz_add_nonneg hle hn hpos]
  have hYi : lorentz (P.wall i).normalVector (P.capFoot A X) = 0 := by
    rw [RightAngledWalls.lorentz_normalVector_capFoot hn hpos, h0,
      finsum_eq_zero_of_forall_eq_zero fun j => ?_, sub_zero]
    rcases eq_or_ne (P.capWeight A X j) 0 with hj | hj
    · rw [hj, zero_mul]
    · rw [(horth j hj).2, mul_zero]
  have hY'i := (hzero i).2 hYi
  set T := (RightAngledWalls.finite_support_capWeight (P := P) A hn hpos).toFinset
  have hT : Function.support (P.capWeight A X) ⊆ T := (Finite.coe_toFinset _).symm.subset
  rw [liftMap, map_add, hY'i, zero_add, map_smul, finsum_eq_sum_of_support_subset _
    (subset_trans (fun j hj => fun e => hj (by simp [e])) hT), map_sum, Finset.sum_eq_zero,
    smul_zero]
  intro j hj
  have hj' : P.capWeight A X j ≠ 0 := (Finite.mem_toFinset _).1 hj
  have hneg := RightAngledWalls.lorentz_capFoot_self_neg hn hpos hj'
  have hY'le : lorentz (feetMap S pos pos' (P.capFoot A X))
      (feetMap S pos pos' (P.capFoot A X)) ≤ 0 := hY'.2.2.elim (fun h => h.1.le) fun h => h.1.le
  rw [map_smul, ← Wall.inner_eq_lorentz, inner_eq_zero_of_feet
    (lt_of_le_of_ne hY'le fun e => hneg.ne (hnull.1 e)) hY'.1 (horth j hj').1 hY'i
    ((hzero j).2 (RightAngledWalls.lorentz_capFoot_eq_zero hn hpos hj')), smul_zero]

/-- **Circles of the other planes go to their circles.** -/
theorem idealValue_pairMap_eq_zero {x : OnePoint ℂ} (hx : x ∈ chamberDomain P A) {i : ι}
    (hi : i ∉ A) (h0 : (P.wall i).idealValue x = 0) :
    (P'.wall i).idealValue (pairMap P P' A S pos pos' x) = 0 := by
  obtain ⟨c, hc, e⟩ := unitLift_eq_smul x
  have hX := unitLift_mem_capLifts hx
  have hzero := h.lorentz_liftMap_eq_zero hX hi (by
    rw [Wall.idealValue_eq_lorentz] at h0
    rw [e, map_smul, smul_eq_mul, show lorentz (P.wall i).normalVector (nullLift x) = 0 by linarith,
      mul_zero])
  obtain ⟨d, hd, he⟩ := exists_smul_nullLift (h.liftMap_spec hX).1.1.1 (h.liftMap_spec hX).1.1.2
  rw [he, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hd.ne'] at hzero
  show (P'.wall i).idealValue (nullPoint _) = 0
  rw [Wall.idealValue_eq_lorentz, hzero, mul_zero]

variable {g g' : UpperHalfSpace ≃ᵢ UpperHalfSpace} {σ : ι ≃ ι} {τ : V ≃ V}
  (hg : IsComplexSymmetry P A S pos g σ τ) (hg' : IsComplexSymmetry P' A S pos' g' σ τ)
include hg hg'

/-- The map of the feet is equivariant. -/
theorem feetMap_lorentzMap {v : Fin 4 → ℝ} (hv : v ∈ feetDomain P A) :
    feetMap S pos pos' (lorentzMap g v) = lorentzMap g' (feetMap S pos pos' v) := by
  obtain ⟨c, hc, rfl, e⟩ := h.exists_coords hv
  obtain ⟨hm, hp⟩ := hg.mapDomain_mem hc
  rw [e, ← (hg'.mapDomain_mem hc).2, ← hp, feetMap, h.left.injOn.leftInvOn_invFunOn hm]

/-- **Equivariance.** -/
theorem pairMap_sphereMap {x : OnePoint ℂ} (hx : x ∈ chamberDomain P A)
    (hgx : sphereMap g x ∈ chamberDomain P A) :
    pairMap P P' A S pos pos' (sphereMap g x) = sphereMap g' (pairMap P P' A S pos pos' x) := by
  have hX := unitLift_mem_capLifts hx
  set X := unitLift x
  obtain ⟨c, hc, e⟩ := unitLift_eq_smul x
  obtain ⟨k, hk, ek⟩ := exists_nullLift_sphereMap g x
  obtain ⟨d, hd, ed⟩ := unitLift_eq_smul (sphereMap g x)
  have hΛ : lorentzMap g X = (c * k) • nullLift (sphereMap g x) := by
    show lorentzMap g (unitLift x) = _
    rw [e, map_smul, ek, smul_smul]
  have hmem : lorentzMap g X ∈ capLifts P A := by
    refine ⟨⟨by rw [lorentz_lorentzMap]; exact hX.1.1, ?_⟩, ?_⟩
    · rw [hΛ]
      exact mul_pos (mul_pos hc hk) (nullLift_zero_pos _)
    · rwa [hΛ, nullPoint_smul (mul_pos hc hk).ne', nullPoint_nullLift]
  have hu : unitLift (sphereMap g x) = (d / (c * k)) • lorentzMap g X := by
    rw [hΛ, smul_smul, div_mul_cancel₀ _ (mul_pos hc hk).ne', ed]
  have hlift : liftMap P P' A S pos pos' (lorentzMap g X) =
      lorentzMap g' (liftMap P P' A S pos pos' X) := by
    rw [liftMap, liftMap, hg.capFoot_lorentzMap,
      h.feetMap_lorentzMap hg hg' (capFoot_mem_feetDomain hX), lorentz_lorentzMap,
      lorentz_lorentzMap, map_add, map_smul, ← finsum_comp_equiv σ]
    congr 2
    rw [show lorentzMap g' (∑ᶠ i, P.capWeight A X i • (P'.wall i).normalVector) =
        ∑ᶠ i, lorentzMap g' (P.capWeight A X i • (P'.wall i).normalVector) from
      (lorentzMap g').toAddEquiv.map_finsum _]
    exact finsum_congr fun i => by rw [hg.capWeight_lorentzMap, hg'.normalVector_eq, map_smul]
  show nullPoint (liftMap P P' A S pos pos' (unitLift (sphereMap g x))) = _
  rw [hu, h.liftMap_smul hmem (div_pos hd (mul_pos hc hk)),
    nullPoint_smul (div_pos hd (mul_pos hc hk)).ne', hlift]
  obtain ⟨d', hd', he'⟩ := exists_smul_nullLift (h.liftMap_spec hX).1.1.1 (h.liftMap_spec hX).1.1.2
  show nullPoint (lorentzMap g' (liftMap P P' A S pos pos' X)) =
    sphereMap g' (nullPoint (liftMap P P' A S pos pos' X))
  conv_lhs => rw [he']
  rw [map_smul, nullPoint_smul hd'.ne', nullPoint_lorentzMap]

end IsMatched

end Kleinian.Gluing.Pairing
