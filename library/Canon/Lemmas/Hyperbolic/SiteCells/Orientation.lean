/-
The orientations and the face pairing of the tetrahedra of a symmetric system of sites.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Realisation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Sign.Basic

/-!
# Orientations and face pairing of a symmetric system of sites

A tetrahedron is oriented by the determinant of its centres. The two tetrahedra at a face lie on
opposite sides of it, so their orientations differ. If the group preserves orientation, the faces
of the orbits of tetrahedra are therefore paired without fixed points.

## Main results

* `Hyperbolic.SiteCells.Sites.Tetrahedron.orientation_neighbour`
* `Hyperbolic.SiteCells.Sites.Action.pairing_ne`
-/

noncomputable section

open Filter Set
open scoped Topology Pointwise

namespace Hyperbolic.SiteCells.Sites

variable {ι : Type*} {S : Sites ι}

/-- A basis of the space of Hermitian matrices. -/
def spaceBasis : Module.Basis (Fin 4) ℝ Space := Module.finBasisOfFinrankEq ℝ Space finrank_space

namespace Tetrahedron

variable (C : S.Centres)

/-- The determinant of the centres of a tetrahedron. -/
def volume (T : S.Tetrahedron) : ℝ := spaceBasis.det fun i => C.centre (T.vertex i)

/-- The orientation of a tetrahedron. -/
def orientation (T : S.Tetrahedron) : ℤ := (SignType.sign (T.volume C) : ℤ)

/-- The determinant of the centres is not zero. -/
theorem volume_ne_zero (T : S.Tetrahedron) : T.volume C ≠ 0 :=
  isUnit_iff_ne_zero.1 ((Module.Basis.is_basis_iff_det spaceBasis).1
    ⟨T.linearIndependent C, (T.linearIndependent C).span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin, finrank_space])⟩)

/-- The orientation is not zero. -/
theorem orientation_ne_zero (T : S.Tetrahedron) : T.orientation C ≠ 0 := by
  rcases (T.volume_ne_zero C).lt_or_gt with h | h <;> simp [orientation, h]

/-- The two tetrahedra at a face lie on opposite sides of it. -/
theorem volume_mul_volume_neg {T T' : S.Tetrahedron} {i : Fin 4} (hne : T' ≠ T)
    (h : ∀ j, j ≠ i → T'.vertex j = T.vertex j) : T.volume C * T'.volume C < 0 := by
  classical
  let v := fun j => C.centre (T.vertex j)
  let b := basisOfLinearIndependentOfCardEqFinrank (T.linearIndependent C)
    (by rw [Fintype.card_fin, finrank_space])
  set β := fun j => b.repr (C.centre (T'.vertex i)) j
  have hexp : C.centre (T'.vertex i) = ∑ j, β j • v j := by
    conv_lhs => rw [← b.sum_repr (C.centre (T'.vertex i))]
    exact Finset.sum_congr rfl fun j _ => by rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have hv' : (fun j => C.centre (T'.vertex j)) = Function.update v i (C.centre (T'.vertex i)) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
    · rw [Function.update_of_ne hj, h j hj]
  have hvol : T'.volume C = β i * T.volume C := by
    rw [volume, hv', hexp, AlternatingMap.map_update_sum,
      Finset.sum_eq_single i (fun j _ hj => by
        rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hj.symm,
          smul_zero]) (by simp), AlternatingMap.map_update_smul, Function.update_eq_self]
    rfl
  have hβ : β i < 0 := by
    refine (lt_or_gt_of_ne fun h0 => T'.volume_ne_zero C (by rw [hvol, h0, zero_mul])).resolve_right
      fun hpos => ?_
    obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, (∀ j ∈ (Finset.univ : Finset (Fin 4)), 0 < 1 + ε * β j) ∧
        0 < ε := by
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j ∈ (Finset.univ : Finset (Fin 4)), 0 < 1 + ε * β j :=
        nhdsWithin_le_nhds <| (Finset.eventually_all _).2 fun j _ =>
          ((continuous_const.add (continuous_id.mul continuous_const)).tendsto
              0).eventually_const_lt
            (show (0 : ℝ) < 1 + 0 * β j by simp)
      exact (hev.and self_mem_nhdsWithin).exists
    set w' : Finset ι → ℝ := fun A => if A = T'.vertex i then ε else 1 with hw'
    set w : Finset ι → ℝ := fun A =>
      ∑ j, if T.vertex j = A then (if j = i then ε * β i else 1 + ε * β j) else 0 with hw
    have hcells : ∀ U : S.Tetrahedron, U.cells = Finset.univ.image U.vertex := fun U => rfl
    have hy' : C.IsRep T'.cells w' (∑ A ∈ T'.cells, w' A • C.centre A) :=
      ⟨T'.isChainOfCells_cells.nonempty, T'.isChainOfCells_cells.isCell,
        T'.isChainOfCells_cells.chain, fun A _ => by simp only [hw']; split <;> [exact hε0;
          exact one_pos], rfl⟩
    have hy : C.IsRep T.cells w (∑ A ∈ T'.cells, w' A • C.centre A) := by
      refine ⟨T.isChainOfCells_cells.nonempty, T.isChainOfCells_cells.isCell,
        T.isChainOfCells_cells.chain, fun A hA => ?_, ?_⟩
      · obtain ⟨j, rfl⟩ := T.mem_cells.1 hA
        simp only [hw, T.strictMono_vertex.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
          if_true]
        split
        exacts [mul_pos hε0 hpos, hε j (Finset.mem_univ j)]
      · rw [hcells, hcells, Finset.sum_image T.strictMono_vertex.injective.injOn,
          Finset.sum_image T'.strictMono_vertex.injective.injOn]
        simp only [hw, hw', T.strictMono_vertex.injective.eq_iff,
          T'.strictMono_vertex.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, if_pos rfl, hexp,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i), smul_add, Finset.smul_sum, smul_smul,
          add_assoc, ← Finset.sum_add_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
        obtain ⟨hj, -⟩ := Finset.mem_erase.1 hj
        rw [if_neg hj, if_neg hj, h j hj, smul_smul, add_smul, one_smul]
        exact add_comm _ _
    have hfut : ∑ A ∈ T'.cells, w' A • C.centre A ∈ future :=
      T'.isChainOfCells_cells.sum_mem_future hy'.pos (by rw [T'.card_cells]; norm_num)
    exact hne (eq_of_cells_eq C (hy'.unique hy hfut).1)
  rw [hvol]
  nlinarith [mul_self_pos.2 (T.volume_ne_zero C)]

/-- **Neighbours have opposite orientations.** -/
theorem orientation_neighbour {T T' : S.Tetrahedron} {i : Fin 4} (hne : T' ≠ T)
    (h : ∀ j, j ≠ i → T'.vertex j = T.vertex j) : T'.orientation C = -T.orientation C := by
  rcases mul_neg_iff.1 (volume_mul_volume_neg C hne h) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    simp [orientation, h₁, h₂]

end Tetrahedron

namespace Action

variable {G : Type*} [Group G] [MulAction G ι] [DecidableEq ι] (ρ : S.Action G) {C : S.Centres}

/-- An orientation preserving symmetry preserves the orientation of tetrahedra. -/
theorem orientation_smulFlag (hC : ρ.IsEquivariant C) {g : G}
    (hg : 0 < LinearMap.det (ρ.rep g)) (T : S.Tetrahedron) :
    Tetrahedron.orientation C (ρ.smulFlag g T) = T.orientation C := by
  have e : (fun i => C.centre ((ρ.smulFlag g T).vertex i)) =
      ρ.rep g ∘ fun i => C.centre (T.vertex i) :=
    funext fun i => by rw [Function.comp_apply, smulFlag_vertex, hC g _ (T.isCell_vertex i)]
  rw [Tetrahedron.orientation, Tetrahedron.volume, e, Module.Basis.det_comp, sign_mul,
    sign_pos hg, one_mul]
  rfl

include ρ in
/-- The orbits of tetrahedra form a finite set. -/
theorem finite_tetrahedronOrbits :
    let _ := ρ.flagAction 3
    Finite (MulAction.orbitRel.Quotient G S.Tetrahedron) := by
  intro _
  obtain ⟨𝒯, hfin, hcov⟩ := ρ.finite_orbits_tetrahedron
  have := hfin.to_subtype
  refine Finite.of_surjective (fun T : 𝒯 => Quotient.mk'' T.1) fun q => ?_
  induction q using Quotient.inductionOn' with
  | _ T =>
    obtain ⟨g, hg⟩ := hcov T
    exact ⟨⟨_, hg⟩, Quotient.sound' (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)⟩

/-- The orbits of tetrahedra. -/
abbrev TetrahedronOrbit : Type _ :=
  let _ := ρ.flagAction 3
  MulAction.orbitRel.Quotient G S.Tetrahedron

/-- The orbit of a tetrahedron. -/
def tetrahedronOrbit (T : S.Tetrahedron) : ρ.TetrahedronOrbit :=
  let _ := ρ.flagAction 3
  Quotient.mk'' T

/-- A tetrahedron chosen in each orbit. -/
def orbitRep (q : ρ.TetrahedronOrbit) : S.Tetrahedron :=
  let _ := ρ.flagAction 3
  Quotient.out q

/-- The orbit of the chosen tetrahedron. -/
theorem tetrahedronOrbit_orbitRep (q : ρ.TetrahedronOrbit) :
    ρ.tetrahedronOrbit (ρ.orbitRep q) = q :=
  let _ := ρ.flagAction 3
  Quotient.out_eq' q

/-- A tetrahedron is a translate of the one chosen in its orbit. -/
theorem exists_smulFlag_orbitRep (T : S.Tetrahedron) :
    ∃ g, ρ.smulFlag g (ρ.orbitRep (ρ.tetrahedronOrbit T)) = T :=
  let _ := ρ.flagAction 3
  MulAction.orbitRel_apply.1 (Quotient.exact' (Quotient.out_eq' _).symm)

/-- Translates have the same orbit. -/
theorem tetrahedronOrbit_smulFlag (g : G) (T : S.Tetrahedron) :
    ρ.tetrahedronOrbit (ρ.smulFlag g T) = ρ.tetrahedronOrbit T :=
  let _ := ρ.flagAction 3
  Quotient.sound' (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)

/-- Neighbours are translated with the tetrahedra. -/
theorem neighbour_smulFlag (g : G) (T : S.Tetrahedron) (i : Fin 4) :
    Tetrahedron.neighbour C (ρ.smulFlag g T) i = ρ.smulFlag g (Tetrahedron.neighbour C T i) := by
  let _ := ρ.flagAction 3
  exact (Tetrahedron.eq_neighbour C
    (fun e => Tetrahedron.neighbour_ne C T i (MulAction.injective g e))
    fun j hj => congrArg (g • ·) (Tetrahedron.neighbour_vertex C T hj)).symm

variable (C) in
/-- The pairing of the faces of the orbits of tetrahedra. -/
def pairing (x : ρ.TetrahedronOrbit × Fin 4) : ρ.TetrahedronOrbit × Fin 4 :=
  (ρ.tetrahedronOrbit (Tetrahedron.neighbour C (ρ.orbitRep x.1) x.2), x.2)

/-- The pairing of the face of an orbit through any tetrahedron of the orbit. -/
theorem pairing_tetrahedronOrbit (T : S.Tetrahedron) (i : Fin 4) :
    ρ.pairing C (ρ.tetrahedronOrbit T, i) =
      (ρ.tetrahedronOrbit (Tetrahedron.neighbour C T i), i) := by
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep T
  refine Prod.ext ?_ rfl
  conv_rhs => rw [← hg, ρ.neighbour_smulFlag, ρ.tetrahedronOrbit_smulFlag]
  rfl

/-- The pairing is mutual. -/
theorem pairing_pairing (x : ρ.TetrahedronOrbit × Fin 4) :
    ρ.pairing C (ρ.pairing C x) = x := by
  obtain ⟨q, i⟩ := x
  show ρ.pairing C (ρ.tetrahedronOrbit (Tetrahedron.neighbour C (ρ.orbitRep q) i), i) = _
  rw [pairing_tetrahedronOrbit, Tetrahedron.neighbour_neighbour,
    ρ.tetrahedronOrbit_orbitRep]

/-- The tetrahedra of paired faces have opposite orientations. -/
theorem orientation_pairing (hC : ρ.IsEquivariant C) (hor : ∀ g, 0 < LinearMap.det (ρ.rep g))
    (x : ρ.TetrahedronOrbit × Fin 4) :
    Tetrahedron.orientation C (ρ.orbitRep (ρ.pairing C x).1) =
      -Tetrahedron.orientation C (ρ.orbitRep x.1) := by
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep (Tetrahedron.neighbour C (ρ.orbitRep x.1) x.2)
  rw [← Tetrahedron.orientation_neighbour C (Tetrahedron.neighbour_ne C (ρ.orbitRep x.1) x.2)
    fun _ hj => Tetrahedron.neighbour_vertex C _ hj]
  conv_rhs => rw [← hg, ρ.orientation_smulFlag hC (hor g)]
  rfl

/-- No face is paired with itself. -/
theorem pairing_ne (hC : ρ.IsEquivariant C) (hor : ∀ g, 0 < LinearMap.det (ρ.rep g))
    (x : ρ.TetrahedronOrbit × Fin 4) : ρ.pairing C x ≠ x := fun h => by
  have := ρ.orientation_pairing hC hor x
  rw [h] at this
  exact Tetrahedron.orientation_ne_zero C (ρ.orbitRep x.1) (by linarith)

end Action

end Hyperbolic.SiteCells.Sites
