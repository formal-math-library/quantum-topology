/-
The tetrahedra of the barycentric subdivision of a tetrahedron.
-/
import Canon.Lemmas.FurtherNotions.UnorderedGluing.CompletedLifts

/-!
# Flags of faces of a tetrahedron

The tetrahedra of the barycentric subdivision belong to the permutations of the vertices: the corner
`k` of that of `π` is the barycentre of the vertices `π j` with `j ≥ k`.

## Main definitions and results

* `FurtherNotions.UnorderedGluing.centre`: the barycentre of a set of vertices.
* `FurtherNotions.UnorderedGluing.flagSet`, `FurtherNotions.UnorderedGluing.flagCell`: the tetrahedron of a
  permutation.
-/

noncomputable section

open SingularSubdivision Finset

namespace FurtherNotions.UnorderedGluing

/-- The barycentre of a set of vertices of the tetrahedron (a vertex if the set is empty). -/
def centre (s : Finset (Fin 4)) : Splx 3 :=
  if h : s.Nonempty then
    ⟨fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0,
      fun i => by dsimp only; split_ifs <;> positivity, by
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel₀]
      exact_mod_cast h.card_pos.ne'⟩
  else stdSimplex.vertex 0

/-- The coordinates of the barycentre. -/
theorem centre_apply {s : Finset (Fin 4)} (h : s.Nonempty) (i : Fin 4) :
    centre s i = if i ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  rw [centre, dif_pos h]
  rfl

/-- A coordinate of the barycentre is nonzero exactly at the vertices of the set. -/
theorem centre_ne_zero_iff {s : Finset (Fin 4)} (h : s.Nonempty) {i : Fin 4} :
    centre s i ≠ 0 ↔ i ∈ s := by
  have : (s.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast h.card_pos.ne')
  rw [centre_apply h]
  split_ifs with hi <;> simp [hi, this]

/-- Different sets have different barycentres. -/
theorem centre_injOn {s s' : Finset (Fin 4)} (h : s.Nonempty) (h' : s'.Nonempty)
    (e : centre s = centre s') : s = s' := by
  ext i
  rw [← centre_ne_zero_iff h, ← centre_ne_zero_iff h', e]

/-- Permutations carry barycentres to barycentres. -/
theorem map_centre {s : Finset (Fin 4)} (h : s.Nonempty) (σ : Equiv.Perm (Fin 4)) :
    stdSimplex.map σ (centre s) = centre (s.map σ.toEmbedding) := by
  ext i
  rw [map_perm_apply, centre_apply h, centre_apply (h.map ..), card_map]
  simp only [mem_map_equiv]

/-- The vertices `π j` with `j ≥ k`. -/
abbrev flagSet (π : Equiv.Perm (Fin 4)) (k : Fin 4) : Finset (Fin 4) :=
  (Ici k).map π.toEmbedding

/-- There are such vertices. -/
theorem flagSet_nonempty (π : Equiv.Perm (Fin 4)) (k : Fin 4) : (flagSet π k).Nonempty :=
  nonempty_Ici.map ..

/-- Different corners belong to different sets. -/
theorem flagSet_injective (π : Equiv.Perm (Fin 4)) :
    Function.Injective (flagSet π) := fun j k h => by
  have e : Ici j = Ici k := map_injective _ h
  exact le_antisymm (mem_Ici.1 (e ▸ mem_Ici.2 le_rfl)) (mem_Ici.1 (e.symm ▸ mem_Ici.2 le_rfl))

/-- The tetrahedron of the barycentric subdivision that belongs to a permutation. -/
def flagCell (π : Equiv.Perm (Fin 4)) : C(Splx 3, Splx 3) :=
  affine fun k => centre (flagSet π k)

/-- The corners of the tetrahedron. -/
theorem flagCell_vertex (π : Equiv.Perm (Fin 4)) (k : Fin 4) :
    flagCell π (stdSimplex.vertex k) = centre (flagSet π k) :=
  affine_vertex _ k

/-- A coordinate of a point of such a tetrahedron. -/
theorem flagCell_apply (π : Equiv.Perm (Fin 4)) (x : Splx 3) (j : Fin 4) :
    flagCell π x (π j) = ∑ k ∈ Iic j, x k * (4 - (k : ℕ) : ℝ)⁻¹ := by
  rw [flagCell, affine_apply, ← sum_subset (subset_univ (Iic j)) fun k _ hk => ?_]
  · refine sum_congr rfl fun k hk => ?_
    rw [centre_apply (flagSet_nonempty π k), if_pos (by simpa using hk), card_map, Fin.card_Ici,
      Nat.cast_sub k.2.le]
    norm_num
  · rw [centre_apply (flagSet_nonempty π k), if_neg (by simpa using hk), mul_zero]

/-- A composite with a permutation of the vertices. -/
theorem map_flagCell (σ π : Equiv.Perm (Fin 4)) (x : Splx 3) :
    stdSimplex.map σ (flagCell π x) = flagCell (σ * π) x := by
  ext i
  obtain ⟨j, rfl⟩ := (σ * π).surjective i
  rw [flagCell_apply, map_perm_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, flagCell_apply]

/-- The corners of the tetrahedra of `π` and of `π` after a swap of neighbours. -/
theorem flagSet_mul_swap (π : Equiv.Perm (Fin 4)) {j : Fin 3} {k : Fin 4} (hk : k ≠ j.succ) :
    flagSet (π * Equiv.swap j.castSucc j.succ) k = flagSet π k := by
  have h : (Ici k).map (Equiv.swap j.castSucc j.succ).toEmbedding = Ici k := by
    revert j k
    decide
  conv_rhs => rw [flagSet, ← h, map_map]
  rfl

/-- The tetrahedra of `π` and of `π` after a swap of neighbours have a side in common. -/
theorem flagCell_mul_swap (π : Equiv.Perm (Fin 4)) {j : Fin 3} {x : Splx 3} (hx : x j.succ = 0) :
    flagCell (π * Equiv.swap j.castSucc j.succ) x = flagCell π x := by
  ext i
  rw [flagCell, flagCell, affine_apply, affine_apply]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = j.succ
  · rw [hk, hx, zero_mul, zero_mul]
  · rw [flagSet_mul_swap π hk]

/-- The side opposite to the first corner lies in a face. -/
theorem flagCell_apply_zero (π : Equiv.Perm (Fin 4)) {x : Splx 3} (hx : x 0 = 0) :
    flagCell π x (π 0) = 0 := by
  rw [flagCell_apply, show Iic (0 : Fin 4) = {0} from rfl, sum_singleton, hx, zero_mul]

/-- The terms of the coordinates are nonnegative. -/
theorem flagCell_term_nonneg (x : Splx 3) (k : Fin 4) : 0 ≤ x k * (4 - (k : ℕ) : ℝ)⁻¹ := by
  have : ((k : ℕ) : ℝ) < 4 := by exact_mod_cast k.2
  exact mul_nonneg (x.2.1 k) (inv_nonneg.2 (by linarith))

/-- The coordinates grow along the permutation. -/
theorem flagCell_mono (π : Equiv.Perm (Fin 4)) (x : Splx 3) : Monotone (flagCell π x ∘ π) := by
  intro i j hij
  rw [Function.comp_apply, Function.comp_apply, flagCell_apply, flagCell_apply]
  exact sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.2 hij) fun k _ _ => flagCell_term_nonneg x k

/-- The coordinates after a nonzero weight are positive. -/
theorem flagCell_pos (π : Equiv.Perm (Fin 4)) {x : Splx 3} {k j : Fin 4} (hk : x k ≠ 0)
    (hkj : k ≤ j) :
    0 < flagCell π x (π j) := by
  have : ((k : ℕ) : ℝ) < 4 := by exact_mod_cast k.2
  rw [flagCell_apply]
  exact sum_pos' (fun k _ => flagCell_term_nonneg x k) ⟨k, mem_Iic.2 hkj,
    mul_pos ((x.2.1 k).lt_of_ne' hk) (inv_pos.2 (by linarith))⟩

/-- A point with two nonzero weights is no vertex. -/
theorem flagCell_ne_one (π : Equiv.Perm (Fin 4)) {x : Splx 3}
    (hx : ∃ a b, a ≠ b ∧ x a ≠ 0 ∧ x b ≠ 0) (c : Fin 4) : flagCell π x c ≠ 1 := by
  intro hc
  obtain ⟨k, hk, hk3⟩ : ∃ k, x k ≠ 0 ∧ k ≠ 3 := by
    obtain ⟨a, b, hab, ha, hb⟩ := hx
    by_cases h : a = 3
    · exact ⟨b, hb, fun e => hab (h.trans e.symm)⟩
    · exact ⟨a, ha, h⟩
  have key : ∀ j, k ≤ j → π j = c := fun j hj => by
    by_contra hne
    have h := flagCell_pos π hk hj
    rw [eq_vertex_of_eq_one hc, stdSimplex.vertex_coe, Pi.single_eq_of_ne hne] at h
    exact h.false
  exact hk3 (π.injective ((key k le_rfl).trans (key 3 (Fin.le_last k)).symm))

/-- **An interior point of one of the tetrahedra lies in no other.** -/
theorem eq_of_flagCell_eq {π π' : Equiv.Perm (Fin 4)} {x x' : Splx 3} (hx : ∀ k, 0 < x k)
    (h : flagCell π' x' = flagCell π x) : π' = π ∧ x' = x := by
  have hmono : StrictMono (flagCell π x ∘ π) := fun i j hij => by
    rw [Function.comp_apply, Function.comp_apply, flagCell_apply, flagCell_apply]
    have : ((j : ℕ) : ℝ) < 4 := by exact_mod_cast j.2
    exact sum_lt_sum_of_subset (Iic_subset_Iic.2 hij.le) (mem_Iic.2 le_rfl)
      (fun hj => hij.not_ge (mem_Iic.1 hj)) (mul_pos (hx j) (inv_pos.2 (by linarith)))
      fun k _ _ => flagCell_term_nonneg x k
  have hinj : Function.Injective (flagCell π x) := fun a b hab => by
    have := hmono.injective (a₁ := π.symm a) (a₂ := π.symm b) (by simpa using hab)
    exact π.symm.injective this
  have hmono' : StrictMono (flagCell π x ∘ π') := by
    rw [← h]
    exact (flagCell_mono π' x').strictMono_of_injective (h ▸ hinj.comp π'.injective)
  have hπ : π' = π := Equiv.ext fun j => hinj (congrFun ((hmono'.range_inj hmono).1 (by
    rw [π'.surjective.range_comp, π.surjective.range_comp])) j)
  refine ⟨hπ, ?_⟩
  subst hπ
  have hk : ∀ j, ∑ k ∈ Iic j, x' k * (4 - (k : ℕ) : ℝ)⁻¹ = ∑ k ∈ Iic j, x k * (4 - (k : ℕ) : ℝ)⁻¹ :=
    fun j => by rw [← flagCell_apply, ← flagCell_apply, h]
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  rw [show Iic (0 : Fin 4) = {0} from rfl] at h0
  rw [show Iic (1 : Fin 4) = {0, 1} from rfl] at h1
  rw [show Iic (2 : Fin 4) = {0, 1, 2} from rfl] at h2
  rw [show Iic (3 : Fin 4) = {0, 1, 2, 3} from rfl] at h3
  ext k
  fin_cases k <;> simp at h0 h1 h2 h3 ⊢ <;> linarith

end FurtherNotions.UnorderedGluing
