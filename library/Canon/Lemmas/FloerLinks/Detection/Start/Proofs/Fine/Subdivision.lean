/-
Lemmas only: a two-sided set of cubes after subdividing the lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineRegular
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.SideValue
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.SignedInterface
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.SignedLayoutEdges

/-!
# Subdivided interfaces

The cubes into which those of a two-sided set are subdivided again form a two-sided set: at a
fine vertex the picture is that at the coarse vertex, seen from the axes on which the fine vertex
lies on coarse planes.  Their rounded share at full overlap in the fine lattice is that of the
coarse set with overlap one `M`th.

## Main results

* `FloerLinks.Lattice.isExposed_fineCubes_iff`
* `FloerLinks.Lattice.IsTwoSided.fineCubes`
* `FloerLinks.Lattice.sideValue_fineCubes`
-/

noncomputable section

open Grid.Cubical Finset
open FloerLinks.Detection (outerFaces mem_outerFaces)

namespace FloerLinks.Lattice

variable {N M : ℕ} {P : Finset Vertex} {v : Vertex} {o : Octant} {p : Plane}

/-- The two coordinates of a vertex agree. -/
theorem onCoarse_iff {v : Vertex} {p : Plane} : OnCoarse M v p ↔ (M : ℤ) ∣ normalCoord p v := by
  cases p <;> rfl

/-- A fine cube is in the subdivided set exactly when its coarse cube is in the set. -/
theorem mem_fineCubes (hM : 0 < M) {c : Vertex} :
    c ∈ fineCubes M P ↔ coarseCube M c ∈ P := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  simp only [fineCubes, mem_biUnion, mem_image, mem_product, mem_range]
  constructor
  · rintro ⟨C, hC, ⟨i, j, k⟩, ⟨hi, hj, hk⟩, rfl⟩
    have e : ∀ (a : ℤ) (b : ℕ), b < M → ((M : ℤ) * a + b) / M = a := fun a b hb => by
      rw [Int.add_comm, Int.add_mul_ediv_left _ _ hM'.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hb), zero_add]
    rwa [coarseCube, e _ _ hi, e _ _ hj, e _ _ hk]
  · intro h
    have hlt : ∀ a : ℤ, (a % M).toNat < M := fun a => by
      have := Int.emod_lt_of_pos a hM'
      have := Int.emod_nonneg a hM'.ne'
      omega
    have he : ∀ a : ℤ, (M : ℤ) * (a / M) + ((a % M).toNat : ℤ) = a := fun a => by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg a hM'.ne')]
      exact Int.mul_ediv_add_emod a M
    exact ⟨_, h, ((c.x % M).toNat, (c.y % M).toNat, (c.z % M).toNat),
      ⟨hlt _, hlt _, hlt _⟩, Vertex.ext (he _) (he _) (he _)⟩

/-- The octants at a fine vertex have the sides of their coarse octants. -/
theorem octantCube_mem_fineCubes (hM : 0 < M) :
    octantCube v o ∈ fineCubes M P ↔
      octantCube (coarseCube M v) (coarseOctant M v o) ∈ P := by
  rw [mem_fineCubes hM, coarseCube_octantCube hM]

/-- **Exposure after subdividing** is exposure of the coarse octant on a coarse plane. -/
theorem isExposed_fineCubes_iff (hM : 0 < M) :
    IsExposed (↑(outerFaces (fineCubes M P)) : Set Square) v o p ↔
      OnCoarse M v p ∧
        IsExposed (↑(outerFaces P) : Set Square) (coarseCube M v) (coarseOctant M v o) p := by
  rw [isExposed_outerFaces_iff, isExposed_outerFaces_iff, octantCube_mem_fineCubes hM,
    octantCube_mem_fineCubes hM]
  by_cases h : OnCoarse M v p
  · rw [coarseOctant_flip_of_on h, and_iff_right h]
  · rw [coarseOctant_flip_of_not_on h]
    simp [h]

/-- On the axes off the coarse planes an octant is joined to its coarse octant. -/
theorem sameSector_coarseOctant_fineCubes (hM : 0 < M) (v : Vertex) (o : Octant) :
    SameSector (↑(outerFaces (fineCubes M P)) : Set Square) v o (coarseOctant M v o) := by
  classical
  have hstep : ∀ (a : Octant) (q : Plane),
      SameSector (↑(outerFaces (fineCubes M P)) : Set Square) v a
        (if ¬OnCoarse M v q ∧ a.side q = false then a.flip q else a) := fun a q => by
    split_ifs with h
    · exact SameSector.flip fun he => h.1 ((isExposed_fineCubes_iff hM).1 he).1
    · exact .refl
  refine Eq.subst (motive := fun b => SameSector _ v o b) ?_
    (((hstep o .yz).trans (hstep _ .xz)).trans (hstep _ .xy))
  obtain ⟨a, b, c⟩ := o
  simp only [coarseOctant, OnCoarse, coordinate]
  cases a <;> cases b <;> cases c <;> by_cases hx : (M : ℤ) ∣ v.x <;>
    by_cases hy : (M : ℤ) ∣ v.y <;> by_cases hz : (M : ℤ) ∣ v.z <;>
      simp [hx, hy, hz, Octant.side, Octant.flip]

/-- The coarse octant of a coarse octant is itself. -/
theorem coarseOctant_of_upper (h : ∀ q, ¬OnCoarse M v q → o.side q = true) :
    coarseOctant M v o = o := by
  refine Octant.ext_side fun q => ?_
  by_cases hq : OnCoarse M v q
  · exact side_coarseOctant_of_on hq
  · rw [h q hq]
    cases q <;> simp_all [OnCoarse, coordinate, coarseOctant, Octant.side]

/-- **Subdividing keeps a set two-sided.** -/
theorem IsTwoSided.fineCubes (hP : IsTwoSided P) (hM : 0 < M) :
    IsTwoSided (Lattice.fineCubes M P) := by
  have hmem : ∀ v o o', SameSector (↑(outerFaces (Lattice.fineCubes M P)) : Set Square) v o o' →
      (octantCube v o ∈ Lattice.fineCubes M P ↔ octantCube v o' ∈ Lattice.fineCubes M P) :=
    fun v o o' hs => by
    induction hs with
    | refl => rfl
    | @tail a b _ hab ih =>
      obtain ⟨q, hq, rfl⟩ := hab
      rw [isExposed_outerFaces_iff, not_not] at hq
      exact ih.trans hq.symm
  refine ⟨fun v o o' p hs he he' => ?_, fun v o o' => ⟨hmem v o o', fun h => ?_⟩⟩
  · rw [isExposed_fineCubes_iff hM] at he he'
    have h := hmem v o o' hs
    rw [octantCube_mem_fineCubes hM, octantCube_mem_fineCubes hM, ← hP.sameSector] at h
    have := hP.acute _ _ _ p h he.2 he'.2
    rwa [side_coarseOctant_of_on he.1, side_coarseOctant_of_on he.1] at this
  rw [octantCube_mem_fineCubes hM, octantCube_mem_fineCubes hM, ← hP.sameSector] at h
  have hup : ∀ (a : Octant) q, ¬OnCoarse M v q → (coarseOctant M v a).side q = true := fun a q
      hq => by
    cases q <;> simp_all [OnCoarse, coordinate, coarseOctant, Octant.side]
  refine (sameSector_coarseOctant_fineCubes hM v o).trans (Relation.ReflTransGen.trans ?_
    (sameSector_coarseOctant_fineCubes hM v o').symm)
  refine (hP.acute _).induction_toward h
    (P := fun a b => (∀ q, ¬OnCoarse M v q → a.side q = true ∧ b.side q = true) →
      SameSector (↑(outerFaces (Lattice.fineCubes M P)) : Set Square) v a b)
    (fun _ _ => .refl) ?_ ?_ fun q hq => ⟨hup o q hq, hup o' q hq⟩
  · intro a b r hr hne ih hside
    have hon : OnCoarse M v r := by_contra fun hn => hne ((hside r hn).1.trans (hside r hn).2.symm)
    refine (SameSector.flip fun he => hr ?_).trans (ih fun q hq => ?_)
    · rw [isExposed_fineCubes_iff hM, coarseOctant_of_upper fun q hq => (hside q hq).1] at he
      exact he.2
    · exact ⟨(Octant.side_flip_of_ne _ (fun e => hq (by rw [e]; exact hon))).trans (hside q hq).1,
        (hside q hq).2⟩
  · intro a b r hr hne ih hside
    have hon : OnCoarse M v r := by_contra fun hn => hne ((hside r hn).1.trans (hside r hn).2.symm)
    refine (ih fun q hq => ?_).trans (SameSector.flip fun he => hr ?_).symm
    · exact ⟨(hside q hq).1,
        (Octant.side_flip_of_ne _ (fun e => hq (by rw [e]; exact hon))).trans (hside q hq).2⟩
    · rw [isExposed_fineCubes_iff hM, coarseOctant_of_upper fun q hq => (hside q hq).2] at he
      exact he.2

/-- Shrinking has the step of magnifying about every lattice point. -/
theorem step_shrinkCoord_sub {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (x : ℝ) (n : ℤ) :
    step (shrinkCoord κ x - n) = step ((x - n) / κ) := by
  by_cases h : |x - n| < 3 / 4
  · exact (shrinkCoord_spec hκ hκ₁ h).2
  have f₁ := Int.floor_le (x + 1 / 2)
  have f₂ := Int.lt_floor_add_one (x + 1 / 2)
  set m := ⌊x + 1 / 2⌋ with hm
  have hclamp : shrinkCoord κ x ∈ Set.Icc ((m : ℝ) - 1 / 2) (m + 1 / 2) := by
    rw [shrinkCoord, ← hm]
    constructor
    · linarith [le_max_left (-1 / 2 : ℝ) (min (1 / 2) ((x - m) / κ))]
    · linarith [max_le (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
        (min_le_left (1 / 2) ((x - m) / κ))]
  rcases le_abs.1 (not_lt.1 h) with h' | h'
  · have hz : (n : ℤ) < m := by
      have : ((n : ℤ) : ℝ) < m := by linarith
      exact_mod_cast this
    have hz' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hz
    rw [step_of_ge (by linarith [hclamp.1]), step_of_ge]
    rw [le_div_iff₀ hκ]
    nlinarith
  · have hz : m < (n : ℤ) := by
      have : ((m : ℤ) : ℝ) < n := by linarith
      exact_mod_cast this
    have hz' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hz
    rw [step_of_le (by linarith [hclamp.2]), step_of_le]
    rw [div_le_iff₀ hκ]
    nlinarith

/-- The weights of the fine cells of a coarse cell add up to its share. -/
theorem sum_cellWeight_shrinkCoord (a : ℤ) (x : ℝ) :
    ∑ i ∈ range M, cellWeight ((M : ℤ) * a + i) (shrinkCoord 1 x) =
      step (x - M * a) - step (x - M * a - M) := by
  have e : ∀ i : ℕ, cellWeight ((M : ℤ) * a + i) (shrinkCoord 1 x) =
      step (x - M * a - i) - step (x - M * a - (i + 1 : ℕ)) := fun i => by
    rw [cellWeight, step_shrinkCoord_sub one_pos le_rfl, div_one]
    rw [show shrinkCoord 1 x - ((M : ℤ) * a + i : ℤ) - 1 =
        shrinkCoord 1 x - (((M : ℤ) * a + i + 1 : ℤ) : ℝ) by push_cast; ring,
      step_shrinkCoord_sub one_pos le_rfl, div_one]
    push_cast
    ring_nf
  rw [sum_congr rfl fun i _ => e i, sum_range_sub' (fun i : ℕ => step (x - M * a - i))]
  simp

/-- The share of a coarse cell magnified `M` times. -/
theorem cellWeight_shrinkCoord_inv (hM : 0 < M) (a : ℤ) (x : ℝ) :
    cellWeight a (shrinkCoord (M : ℝ)⁻¹ x) = step (M * x - M * a) - step (M * x - M * a - M) := by
  have hκ : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hM)
  have hκ₁ : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM)
  rw [cellWeight, step_shrinkCoord_sub hκ hκ₁,
    show shrinkCoord (M : ℝ)⁻¹ x - (a : ℝ) - 1 = shrinkCoord (M : ℝ)⁻¹ x - ((a + 1 : ℤ) : ℝ) by
      push_cast; ring, step_shrinkCoord_sub hκ hκ₁, div_inv_eq_mul, div_inv_eq_mul]
  push_cast
  ring_nf

/-- **The share of the subdivided set** at full overlap is that of the set at overlap `1 / M`. -/
theorem sideValue_fineCubes (hM : 0 < M) (y : Space) :
    sideValue (N * M) 1 (Lattice.fineCubes M P) y = sideValue N (M : ℝ)⁻¹ P y := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  rw [sideValue, sideValue, Lattice.fineCubes, sum_biUnion fun c _ c' _ hne => ?_]
  · refine sum_congr rfl fun C _ => ?_
    rw [sum_image fun t _ t' _ e => ?_]
    · simp only [sum_product, cubeWeight, planes, prod_insert, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true, prod_singleton, shrinkPoint,
        pointCoord_ofCoord, normalCoord, latticeCoords]
      simp only [← mul_sum, ← sum_mul]
      simp only [pointCoord, sum_cellWeight_shrinkCoord, cellWeight_shrinkCoord_inv hM]
      push_cast
      ring_nf
    · obtain ⟨i, j, k⟩ := t
      obtain ⟨i', j', k'⟩ := t'
      simp only [Vertex.mk.injEq, add_right_inj, Nat.cast_inj] at e
      simp [e]
  · refine disjoint_left.2 fun d hd hd' => hne ?_
    have key : ∀ {C : Vertex},
        d ∈ (range M ×ˢ (range M ×ˢ range M)).image
          (fun t => (⟨M * C.x + t.1, M * C.y + t.2.1, M * C.z + t.2.2⟩ : Vertex)) →
        coarseCube M d = C := fun {C} h => by
      obtain ⟨⟨i, j, k⟩, ht, rfl⟩ := mem_image.1 h
      simp only [mem_product, mem_range] at ht
      have e : ∀ (a : ℤ) (b : ℕ), b < M → ((M : ℤ) * a + b) / M = a := fun a b hb => by
        rw [Int.add_comm, Int.add_mul_ediv_left _ _ hM'.ne',
          Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hb), zero_add]
      rw [coarseCube, e _ _ ht.1, e _ _ ht.2.1, e _ _ ht.2.2]
    rw [← key hd, ← key hd']

end FloerLinks.Lattice

end
