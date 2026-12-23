import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Calculus for isotopies of the four-space that fix the outside of a compact set

Two tools for inverting and composing the families of homeomorphisms of `ℝ³ × ℝ` that make up
an isotopy.

* The matrix of an alternating form on `ℝ³ × ℝ` in the coordinate basis is pushed forward along
  a linear map `L` by `push L`.  Pushing forward is compatible with composition (`push_comp`)
  and with the identity (`push_id`), and commutes with scaling (`push_smul`).
* A family of homeomorphisms of a Hausdorff space, jointly continuous in a compact parameter and
  moving no point outside an open subset of a compact set, has jointly continuous inverses
  (`continuous_symm_of_fixes`); each member and each inverse maps the compact set into itself
  (`mapsTo_of_fixes`, `symm_fixes`).
-/

open Set

namespace KhovanovRozansky.IsotopyCalculus

/-! ### Pushing a form forward along a linear map -/

/-- The four coordinates of a vector of `ℝ³ × ℝ`. -/
def coords (v : ((ℝ × ℝ) × ℝ) × ℝ) : Fin 4 → ℝ := ![v.1.1.1, v.1.1.2, v.1.2, v.2]

/-- The four coordinate vectors of `ℝ³ × ℝ`. -/
def basis : Fin 4 → ((ℝ × ℝ) × ℝ) × ℝ :=
  ![(((1, 0), 0), 0), (((0, 1), 0), 0), (((0, 0), 1), 0), (((0, 0), 0), 1)]

/-- The push-forward along the linear map `L` of the form on `ℝ³ × ℝ` with the matrix `ω` in the
coordinate basis: the matrix with the entries `∑ i j, L(eᵢ)_a * ω i j * L(eⱼ)_b`. -/
def push (L : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] (((ℝ × ℝ) × ℝ) × ℝ)) (ω : Fin 4 → Fin 4 → ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  fun a b => ∑ i, ∑ j, coords (L (basis i)) a * ω i j * coords (L (basis j)) b

theorem coords_add (v w : ((ℝ × ℝ) × ℝ) × ℝ) (a : Fin 4) :
    coords (v + w) a = coords v a + coords w a := by
  fin_cases a <;> rfl

theorem coords_smul (r : ℝ) (v : ((ℝ × ℝ) × ℝ) × ℝ) (a : Fin 4) :
    coords (r • v) a = r * coords v a := by
  fin_cases a <;> rfl

theorem eq_sum_coords_smul_basis (v : ((ℝ × ℝ) × ℝ) × ℝ) : v = ∑ i, coords v i • basis i := by
  rw [Fin.sum_univ_four]
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_ <;> simp [coords, basis]

/-- The coordinates of the image of a vector under a linear map. -/
theorem coords_map (L : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] (((ℝ × ℝ) × ℝ) × ℝ))
    (v : ((ℝ × ℝ) × ℝ) × ℝ) (a : Fin 4) :
    coords (L v) a = ∑ i, coords v i * coords (L (basis i)) a := by
  conv_lhs => rw [eq_sum_coords_smul_basis v]
  rw [map_sum, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [map_smul, coords_add, coords_smul]

/-- Pushing forward along a composition is pushing forward twice. -/
theorem push_comp (L L' : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] (((ℝ × ℝ) × ℝ) × ℝ))
    (ω : Fin 4 → Fin 4 → ℝ) : push (L.comp L') ω = push L (push L' ω) := by
  funext a b
  simp only [push, ContinuousLinearMap.comp_apply, coords_map L (L' _), Fin.sum_univ_four]
  ring

/-- Pushing forward along the identity changes nothing. -/
theorem push_id (ω : Fin 4 → Fin 4 → ℝ) :
    push (ContinuousLinearMap.id ℝ (((ℝ × ℝ) × ℝ) × ℝ)) ω = ω := by
  funext a b
  fin_cases a <;> fin_cases b <;> simp [push, Fin.sum_univ_four, coords, basis]

/-- Pushing forward commutes with scaling. -/
theorem push_smul (L : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] (((ℝ × ℝ) × ℝ) × ℝ)) (r : ℝ)
    (ω : Fin 4 → Fin 4 → ℝ) :
    push L (fun a b => r * ω a b) = fun a b => r * push L ω a b := by
  funext a b
  simp only [push, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Bijections that fix the outside of a set -/

variable {X : Type*}

/-- A bijection that moves no point outside a subset `U` of `B` maps `B` into itself. -/
theorem mapsTo_of_fixes (h : X ≃ X) {U B : Set X} (hUB : U ⊆ B) (hfix : ∀ q, q ∉ U → h q = q) :
    MapsTo h B B := by
  intro q hq
  by_cases hqU : q ∈ U
  · by_contra hn
    have h1 : h (h q) = h q := hfix _ fun h' => hn (hUB h')
    rw [h.injective h1] at hn
    exact hn hq
  · rw [hfix q hqU]
    exact hq

/-- The inverse of a bijection that moves no point outside `U` moves no point outside `U`. -/
theorem symm_fixes (h : X ≃ X) {U : Set X} (hfix : ∀ q, q ∉ U → h q = q) (q : X) (hq : q ∉ U) :
    h.symm q = q :=
  h.symm_apply_eq.2 (hfix q hq).symm

/-- A family of homeomorphisms of a Hausdorff space `X` that is jointly continuous in a compact
Hausdorff parameter, and moves no point outside an open subset `U` of a compact set `B`, has
jointly continuous inverses. -/
theorem continuous_symm_of_fixes {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [TopologicalSpace X] [T2Space X] (H : T → X ≃ₜ X)
    (hH : Continuous fun p : T × X => H p.1 p.2) {U B : Set X} (hU : IsOpen U)
    (hB : IsCompact B) (hUB : U ⊆ B) (hfix : ∀ t q, q ∉ U → H t q = q) :
    Continuous fun p : T × X => (H p.1).symm p.2 := by
  let Φ : T × X ≃ T × X :=
    { toFun := fun p => (p.1, H p.1 p.2)
      invFun := fun p => (p.1, (H p.1).symm p.2)
      left_inv := fun p => Prod.ext rfl ((H p.1).symm_apply_apply p.2)
      right_inv := fun p => Prod.ext rfl ((H p.1).apply_symm_apply p.2) }
  have hΦ : Continuous Φ := continuous_fst.prodMk hH
  have hcl : IsClosedMap Φ := by
    intro C hC
    have himage : Φ '' C = Φ '' (C ∩ univ ×ˢ B) ∪ C ∩ univ ×ˢ Uᶜ := by
      ext p
      constructor
      · rintro ⟨p, hp, rfl⟩
        by_cases hpU : p.2 ∈ U
        · exact Or.inl ⟨p, ⟨hp, mem_univ _, hUB hpU⟩, rfl⟩
        · have h1 : Φ p = p := Prod.ext rfl (hfix p.1 p.2 hpU)
          rw [h1]
          exact Or.inr ⟨hp, mem_univ _, hpU⟩
      · rintro (⟨p, hp, rfl⟩ | ⟨hp, -, hpU⟩)
        · exact ⟨p, hp.1, rfl⟩
        · exact ⟨p, hp, Prod.ext rfl (hfix p.1 p.2 hpU)⟩
    rw [himage]
    exact ((((isCompact_univ.prod hB).inter_left hC).image hΦ).isClosed).union
      (hC.inter (isClosed_univ.prod hU.isClosed_compl))
  exact continuous_snd.comp (Φ.toHomeomorphOfContinuousClosed hΦ hcl).symm.continuous

end KhovanovRozansky.IsotopyCalculus
