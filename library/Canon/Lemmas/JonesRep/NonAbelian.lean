import Canon.Lemmas.JonesRep.PermRep
import Canon.Lemmas.JonesRep.Rep
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Unitary representations with a non-abelian image

* `JonesRep.exists_isIrreducible_le`: a nonzero subrepresentation of a finite-dimensional
  representation contains an irreducible subrepresentation.
* `JonesRep.exists_isIrreducible_finrank_ne_one_of_not_commute`: a representation by unitary
  matrices in which two elements act by matrices that do not commute has an irreducible
  subrepresentation that is not a line.
* `JonesRep.exists_isIrreducible_finrank_ne_one_sectorRep_odd_two`: for `r ≥ 4` and an odd
  number `n ≥ 3` of strands, the sector of the walks from `1` to `2` of the path model has an
  irreducible subrepresentation that is not a line.
-/

namespace JonesRep

open Matrix Representation

open scoped ComplexOrder

section Minimal

variable {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}

/-- The subrepresentation of `ρ` that a subrepresentation of a subrepresentation `W` of `ρ`
spans in the space of `ρ`. -/
def Subrepresentation.lift' (W : Subrepresentation ρ) (S : Subrepresentation W.toRepresentation) :
    Subrepresentation ρ where
  toSubmodule := S.toSubmodule.map W.toSubmodule.subtype
  apply_mem_toSubmodule g v hv := by
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨W.toRepresentation g w, S.apply_mem_toSubmodule g hw, rfl⟩

/-- A nonzero subrepresentation of a finite-dimensional representation contains an irreducible
subrepresentation: one of least dimension among the nonzero subrepresentations inside it. -/
theorem exists_isIrreducible_le [FiniteDimensional ℂ V] (Z : Subrepresentation ρ)
    (hZ : Z.toSubmodule ≠ ⊥) :
    ∃ W : Subrepresentation ρ, W ≤ Z ∧ W.toRepresentation.IsIrreducible := by
  classical
  have hex : ∃ d : ℕ, ∃ W : Subrepresentation ρ, W ≤ Z ∧ W.toSubmodule ≠ ⊥ ∧
      Module.finrank ℂ W.toSubmodule = d := ⟨_, Z, le_rfl, hZ, rfl⟩
  obtain ⟨W, hWZ, hW0, hWd⟩ := Nat.find_spec hex
  have hmin : ∀ W' : Subrepresentation ρ, W' ≤ Z → W'.toSubmodule ≠ ⊥ →
      Module.finrank ℂ W.toSubmodule ≤ Module.finrank ℂ W'.toSubmodule := fun W' h1 h2 => by
    rw [hWd]
    exact Nat.find_min' hex ⟨W', h1, h2, rfl⟩
  refine ⟨W, hWZ, ?_⟩
  have hbt : (⊥ : Subrepresentation W.toRepresentation) ≠ ⊤ := fun h => by
    have h1 : (⊥ : Submodule ℂ W.toSubmodule) = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact hW0 ((Submodule.eq_bot_iff _).2 fun x hx => by
      have h2 : (⟨x, hx⟩ : W.toSubmodule) ∈ (⊥ : Submodule ℂ W.toSubmodule) := by
        rw [h1]
        exact Submodule.mem_top
      exact congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h2))
  exact
    { exists_pair_ne := ⟨⊥, ⊤, hbt⟩
      eq_bot_or_eq_top := fun S => by
        by_cases hS : S.toSubmodule = ⊥
        · exact Or.inl (Subrepresentation.toSubmodule_injective hS)
        · right
          apply Subrepresentation.toSubmodule_injective
          have hle : (Subrepresentation.lift' W S).toSubmodule ≤ W.toSubmodule := by
            rintro _ ⟨w, -, rfl⟩
            exact w.2
          have hne : (Subrepresentation.lift' W S).toSubmodule ≠ ⊥ := fun h => by
            apply hS
            rw [Submodule.eq_bot_iff]
            intro x hx
            have hx' : W.toSubmodule.subtype x ∈ (Subrepresentation.lift' W S).toSubmodule :=
              ⟨x, hx, rfl⟩
            rw [h, Submodule.mem_bot] at hx'
            exact Subtype.ext hx'
          have hfin := hmin (Subrepresentation.lift' W S) (le_trans hle hWZ) hne
          have heq : (Subrepresentation.lift' W S).toSubmodule = W.toSubmodule :=
            Submodule.eq_of_le_of_finrank_le hle hfin
          refine Submodule.eq_top_iff'.2 fun x => ?_
          have hx : (x : V) ∈ (Subrepresentation.lift' W S).toSubmodule := by
            rw [heq]
            exact x.2
          obtain ⟨y, hy, hyx⟩ := hx
          have : y = x := Subtype.ext hyx
          exact this ▸ hy }

end Minimal

section Unitary

variable {G : Type*} [Group G] {X : Type*} [Fintype X] [DecidableEq X]

/-- A representation by unitary matrices in which two elements act by matrices that do not
commute has an irreducible subrepresentation that is not a line: the vectors on which the
group acts through an abelian quotient form a proper subrepresentation, its orthogonal
complement is a nonzero subrepresentation, and an irreducible subrepresentation inside the
complement cannot be a line, since a line lies in the former. -/
theorem exists_isIrreducible_finrank_ne_one_of_not_commute
    (U : G →* Matrix.unitaryGroup X ℂ) (ρ : Representation ℂ G (X → ℂ))
    (hρ : ∀ g, ρ g = Matrix.toLin' (U g : Matrix X X ℂ)) {a b : G}
    (hab : (U a : Matrix X X ℂ) * (U b : Matrix X X ℂ) ≠
      (U b : Matrix X X ℂ) * (U a : Matrix X X ℂ)) :
    ∃ W : Subrepresentation ρ, W.toRepresentation.IsIrreducible ∧
      Module.finrank ℂ W.toSubmodule ≠ 1 := by
  classical
  have hmul : ∀ (x y : G) (v : X → ℂ), ρ x (ρ y v) = ρ (x * y) v := fun x y v => by
    rw [map_mul]
    rfl
  let D : Subrepresentation ρ :=
    { toSubmodule :=
        { carrier := {v | ∀ x y : G, ρ (x * y) v = ρ (y * x) v}
          add_mem' := fun {v w} hv hw x y => by rw [map_add, map_add, hv x y, hw x y]
          zero_mem' := fun x y => by rw [map_zero, map_zero]
          smul_mem' := fun c v hv x y => by rw [map_smul, map_smul, hv x y] }
      apply_mem_toSubmodule := fun g v hv x y => by
        rw [hmul, hmul, hv (x * y) g, hv (y * x) g, ← hmul g, ← hmul g, hv x y] }
  have hD : ∀ v : X → ℂ, v ∈ D.toSubmodule ↔ ∀ x y : G, ρ (x * y) v = ρ (y * x) v :=
    fun _ => Iff.rfl
  let Z : Subrepresentation ρ :=
    { toSubmodule :=
        { carrier := {z | ∀ v ∈ D.toSubmodule, star v ⬝ᵥ z = 0}
          add_mem' := fun {z w} hz hw v hv => by rw [dotProduct_add, hz v hv, hw v hv, add_zero]
          zero_mem' := fun v _ => dotProduct_zero _
          smul_mem' := fun c z hz v hv => by rw [dotProduct_smul, hz v hv, smul_zero] }
      apply_mem_toSubmodule := fun g z hz v hv => by
        have h1 : star v ᵥ* (U g : Matrix X X ℂ) = star (ρ g⁻¹ v) := by
          rw [hρ g⁻¹, Matrix.toLin'_apply, Matrix.star_mulVec, map_inv,
            Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_conjTranspose]
        rw [hρ g, Matrix.toLin'_apply, Matrix.dotProduct_mulVec, h1]
        exact hz _ (D.apply_mem_toSubmodule g⁻¹ hv) }
  have hZ : ∀ z : X → ℂ, z ∈ Z.toSubmodule ↔ ∀ v ∈ D.toSubmodule, star v ⬝ᵥ z = 0 :=
    fun _ => Iff.rfl
  -- the complement is not zero
  set K : Matrix X X ℂ := (U a : Matrix X X ℂ) * (U b : Matrix X X ℂ) -
    (U b : Matrix X X ℂ) * (U a : Matrix X X ℂ) with hK
  have hK0 : Kᴴ ≠ 0 := fun h => hab (sub_eq_zero.1 (Matrix.conjTranspose_eq_zero.1 h))
  obtain ⟨u, hu⟩ : ∃ u : X → ℂ, Kᴴ *ᵥ u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hK0
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun u => ?_
    rw [Matrix.toLin'_apply, hcon u, map_zero]
    rfl
  have hKD : ∀ v ∈ D.toSubmodule, K *ᵥ v = 0 := fun v hv => by
    have h1 := (hD v).1 hv a b
    rw [hρ (a * b), hρ (b * a), map_mul, map_mul, Matrix.UnitaryGroup.mul_val,
      Matrix.UnitaryGroup.mul_val, Matrix.toLin'_apply, Matrix.toLin'_apply] at h1
    rw [hK, Matrix.sub_mulVec, h1, sub_self]
  have hzZ : Kᴴ *ᵥ u ∈ Z.toSubmodule := (hZ _).2 fun v hv => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hKD v hv, star_zero, zero_dotProduct]
  have hZ0 : Z.toSubmodule ≠ ⊥ := fun h => hu (by
    have := hzZ
    rw [h, Submodule.mem_bot] at this
    exact this)
  obtain ⟨W, hWZ, hW⟩ := exists_isIrreducible_le Z hZ0
  refine ⟨W, hW, fun h1 => ?_⟩
  obtain ⟨w₀, hw₀, hgen⟩ := finrank_eq_one_iff'.1 h1
  -- a line lies in `D`
  have hscal : ∀ g : G, ∃ c : ℂ, ρ g (w₀ : X → ℂ) = c • (w₀ : X → ℂ) := fun g => by
    obtain ⟨c, hc⟩ := hgen ⟨ρ g w₀, W.apply_mem_toSubmodule g w₀.2⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  have hwD : (w₀ : X → ℂ) ∈ D.toSubmodule := (hD _).2 fun x y => by
    obtain ⟨cx, hx⟩ := hscal x
    obtain ⟨cy, hy⟩ := hscal y
    rw [← hmul, ← hmul, hy, hx, map_smul, map_smul, hx, hy, smul_smul, smul_smul, mul_comm]
  have hwZ : (w₀ : X → ℂ) ∈ Z.toSubmodule := hWZ w₀.2
  have h0 : (w₀ : X → ℂ) = 0 := dotProduct_star_self_eq_zero.1 ((hZ _).1 hwZ _ hwD)
  exact hw₀ (Subtype.ext h0)

end Unitary

/-! ### The path model on an odd number of strands -/

/-- The vertices of the walk `1, 2, 3, 2, 1, 2, 1, 2, …`. -/
def zigzagVertex (j : ℕ) : ℕ :=
  if j = 2 then 3 else if j % 2 = 1 then 2 else 1

/-- The walk `1, 2, 3, 2, 1, 2, 1, 2, …` stays below `r ≥ 4`. -/
theorem zigzagVertex_lt {r : ℕ} (hr : 4 ≤ r) (j : ℕ) : zigzagVertex j < r := by
  unfold zigzagVertex
  split_ifs <;> omega

/-- The walk `1, 2, 3, 2, 1, 2, 1, 2, …` of `2k + 3` steps from `1` to `2` on the line graph
with vertices `1, …, r - 1`, for `r ≥ 4`. -/
def zigzag {r : ℕ} (hr : 4 ≤ r) (k : ℕ) : Path r (2 * k + 3) 2 :=
  ⟨fun j => ⟨zigzagVertex j, zigzagVertex_lt hr j⟩, by
    refine ⟨rfl, ?_, fun j => ?_, fun j => ?_⟩
    · change zigzagVertex (2 * k + 3) = 2
      unfold zigzagVertex
      rw [if_neg (by omega), if_pos (by omega)]
    · change zigzagVertex j ≠ 0
      unfold zigzagVertex
      split_ifs <;> omega
    · change zigzagVertex j + 1 = zigzagVertex (j + 1) ∨
        zigzagVertex (j + 1) + 1 = zigzagVertex j
      unfold zigzagVertex
      split_ifs <;> omega⟩

/-- The vertices of the zigzag walk. -/
theorem zigzag_vertex {r : ℕ} (hr : 4 ≤ r) (k : ℕ) {j : ℕ} (hj : j < 2 * k + 3 + 1) :
    (zigzag hr k).vertex j = zigzagVertex j :=
  (zigzag hr k).vertex_eq hj

/-- For `r ≥ 4` and an odd number `2k + 3` of strands the first two generators `tl` on the walks
from `1` to `2` are different: on the zigzag walk `1, 2, 3, 2, 1, 2, …` the first has the
diagonal entry `0` and the second the entry `λ_3 / λ_2`, which is not zero. -/
theorem tl_odd_two_ne {r : ℕ} (hr : 4 ≤ r) (k : ℕ) :
    tl r (2 * k + 3) 2 ⟨0, by omega⟩ ≠ tl r (2 * k + 3) 2 ⟨1, by omega⟩ := by
  intro h
  have v0 : (zigzag hr k).vertex 0 = 1 := zigzag_vertex hr k (by omega)
  have v1 : (zigzag hr k).vertex 1 = 2 := zigzag_vertex hr k (by omega)
  have v2 : (zigzag hr k).vertex 2 = 3 := zigzag_vertex hr k (by omega)
  have v3 : (zigzag hr k).vertex 3 = 2 := zigzag_vertex hr k (by omega)
  have z : tl r (2 * k + 3) 2 ⟨0, by omega⟩ (zigzag hr k) (zigzag hr k) = 0 := by
    apply tl_eq_zero_of_vertex_ne
    change (zigzag hr k).vertex 0 ≠ (zigzag hr k).vertex (0 + 2)
    rw [v0, v2]
    omega
  have w : tl r (2 * k + 3) 2 ⟨1, by omega⟩ (zigzag hr k) (zigzag hr k) =
      weight r 3 / weight r 2 := by
    rw [tl_diag _ _ (by change (zigzag hr k).vertex 1 = (zigzag hr k).vertex (1 + 2); rw [v1, v3])]
    change weight r ((zigzag hr k).vertex (1 + 1)) / weight r ((zigzag hr k).vertex 1) = _
    rw [v1, v2]
  rw [h, w] at z
  have h3 : 0 < weight r 3 := weight_pos (by omega) (by omega)
  have h2 : 0 < weight r 2 := weight_pos (by omega) (by omega)
  exact (div_pos h3 h2).ne' z

/-- Two braid matrices of neighbouring generators of the path model whose Temperley–Lieb
matrices are different do not commute. -/
theorem braidMatrix_not_commute_of_tl_ne {r n ℓ : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (hne : tl r n ℓ i ≠ tl r n ℓ j) :
    braidMatrix r n ℓ i * braidMatrix r n ℓ j ≠ braidMatrix r n ℓ j * braidMatrix r n ℓ i := by
  intro h
  have hA := kauffmanA_ne_zero r
  have hc : (tl r n ℓ i).map Complex.ofReal * (tl r n ℓ j).map Complex.ofReal =
      (tl r n ℓ j).map Complex.ofReal * (tl r n ℓ i).map Complex.ofReal := by
    unfold braidMatrix at h
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul] at h
    have h' : (kauffmanA r * kauffmanA r) •
        ((tl r n ℓ i).map Complex.ofReal * (tl r n ℓ j).map Complex.ofReal -
          (tl r n ℓ j).map Complex.ofReal * (tl r n ℓ i).map Complex.ofReal) = 0 := by
      rw [smul_sub, sub_eq_zero, ← smul_smul, ← smul_smul]
      linear_combination (norm := module) h
    rcases smul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 (mul_ne_zero hA hA)
    · exact sub_eq_zero.mp h0
  have heq := eq_of_commute_of_temperleyLieb (tl_map_mul_self (r := r) (n := n) (ℓ := ℓ) i)
    (tl_map_mul_self (r := r) (n := n) (ℓ := ℓ) j) (tl_map_mul_mul_self hij)
    (tl_map_mul_mul_self' hij) hc
  apply hne
  ext p q
  have := congrFun (congrFun heq p) q
  rw [Matrix.map_apply, Matrix.map_apply] at this
  exact Complex.ofReal_injective this

/-- For `r ≥ 4` and an odd number `2k + 3` of strands, the sector of the walks from `1` to `2`
of the path model has an irreducible subrepresentation that is not a line: the first two
braid matrices do not commute there. -/
theorem exists_isIrreducible_finrank_ne_one_sectorRep_odd_two {r : ℕ} (hr : 4 ≤ r) (k : ℕ) :
    ∃ W : Subrepresentation (sectorRep r (2 * k + 3) 2), W.toRepresentation.IsIrreducible ∧
      Module.finrank ℂ W.toSubmodule ≠ 1 := by
  refine exists_isIrreducible_finrank_ne_one_of_not_commute (sectorHom r (2 * k + 3) 2)
    (sectorRep r (2 * k + 3) 2) (fun g => sectorRep_apply g)
    (a := Braid.BraidGroup.σ ⟨0, by omega⟩) (b := Braid.BraidGroup.σ ⟨1, by omega⟩) ?_
  rw [sectorHom_σ, sectorHom_σ]
  exact braidMatrix_not_commute_of_tl_ne rfl (tl_odd_two_ne hr k)

end JonesRep
