/-
The flags of a positive representation at the points of a model polygon.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.CoordinateMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.PolygonModel
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Endpoints
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.PositiveMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Reductive.Positive

/-!
# Positive flags on a model polygon

A positive equivariant map sends the vertices of the polygon of a model to a polygon of flags with
positive coordinates, whose pairings are the images of the pairings of the sides, and the two ends
of an axis to the attracting and repelling flags of the image of its element.

## Main statements

* `GarsideBaxter.HigherTeichmuller.IsPositiveMapOf.isPositiveTuple_sideQuad`: the quadrilaterals.
* `GarsideBaxter.HigherTeichmuller.IsPositiveMapOf.exists_axisClass`: the monodromy of an axis.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas
open GarsideBaxter.Anosov (isInPositiveOrder_comp)
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ}

/-- A representation, in the group that acts on the flags. -/
abbrev pglHom {Γ : Type*} [Group Γ] (ρ : Γ →* RealPGL m) : Γ →* PGL(m, ℝ) :=
  ρ

/-- Equivariance, for classes. -/
theorem IsPositiveMapOf.map_smul {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)}
    {ρ : Γ →* RealPGL m} {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m} (h : IsPositiveMapOf ρ₀ ρ Ψ) (γ : Γ)
    {x : ℙ ℝ (Fin 2 → ℝ)} (hx : x ∈ geodesicEndpoints ρ₀) :
    Ψ (ρ₀ γ • x) = pglHom ρ γ • Ψ x := by
  obtain ⟨N, hN⟩ := QuotientGroup.mk_surjective (ρ₀ γ)
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ γ)
  have hA' : pglHom ρ γ = ProjGenLinGroup.mk A := hA.symm
  rw [← hN, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, h.1 γ N A hN hA x hx, hA']
  rfl

/-! ### The two loops of the surface group -/

/-- The loop round the vertex `0`. -/
def startLoop (r : ℕ) : CellGroup r :=
  (List.ofFn fun i : Fin (2 * r + 3) => PresentedGroup.of i.succ).prod

/-- The loop round the vertex opposite to `0`. -/
def halfLoop (r : ℕ) : CellGroup r :=
  (List.ofFn fun i : Fin (2 * r + 3) => (PresentedGroup.of i.succ)⁻¹).prod

/-- The first letter carries one loop to the inverse of the other. -/
theorem loop_relation (r : ℕ) :
    PresentedGroup.of 0 * startLoop r * (PresentedGroup.of 0)⁻¹ = (halfLoop r)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  exact (symmetricWord_succ _).symm.trans symmetricWord_of_eq_one

variable {M : PolygonModel r} {ρ : CellGroup r →* RealPGL m}
  {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}

namespace IsPositiveMapOf

variable (h : IsPositiveMapOf M.hol ρ Ψ)
include h

/-- The flags at the vertices are positive. -/
theorem isPositiveTuple_vertices : IsPositiveTuple (Ψ ∘ M.vertex) :=
  h.2 _ _ (Nat.le_add_left _ _) M.vertex_mem (isInPositiveOrder_comp M.order_start (f := Fin.succ)
    (Fin.strictMono_succ))

/-- The images of the pairings pair the sides of the flags. -/
theorem pairing_smul (j : Fin (4 * r + 6)) :
    pglHom ρ (sidePairing j) • Ψ (M.vertex j) = Ψ (M.vertex (j + halfTurn r + 1)) ∧
      pglHom ρ (sidePairing j) • Ψ (M.vertex (j + 1)) = Ψ (M.vertex (j + halfTurn r)) := by
  rw [← h.map_smul _ (M.vertex_mem j), ← h.map_smul _ (M.vertex_mem (j + 1)), (M.pairing j).1,
    (M.pairing j).2]
  exact ⟨rfl, rfl⟩

/-- **The quadrilaterals round the sides are positive.** -/
theorem isPositiveTuple_sideQuad (j : Fin (4 * r + 6)) :
    IsPositiveTuple (sideQuad (Ψ ∘ M.vertex) (pglHom ρ (sidePairing j)) (polygonSide j)) := by
  obtain ⟨k, w, hk, hk', hw, hw', e⟩ := exists_sideQuad_polygonSide (Ψ ∘ M.vertex) j
  rw [e]
  have hmem : ∀ i, ![M.vertex j, (M.hol (sidePairing j))⁻¹ • M.vertex k, M.vertex (j + 1),
      M.vertex w] i ∈ geodesicEndpoints M.hol := by
    rw [← map_inv]
    intro i
    fin_cases i
    exacts [M.vertex_mem _, map_smul_mem_geodesicEndpoints _ (M.vertex_mem _), M.vertex_mem _,
      M.vertex_mem _]
  convert h.2 4 _ (by norm_num) hmem (M.pairing_order j k w hk hk' hw hw') using 1
  funext i
  fin_cases i
  · rfl
  · show (pglHom ρ (sidePairing j))⁻¹ • Ψ (M.vertex k) =
      Ψ ((M.hol (sidePairing j))⁻¹ • M.vertex k)
    rw [← map_inv M.hol, h.map_smul _ (M.vertex_mem _), map_inv]
  · rfl
  · rfl

/-- **The polygon is the developed polygon of its coordinates.** -/
theorem exists_smul_vertexFlag (hm : 0 < m) :
    ∃ A : PGL(m, ℝ),
      (∀ j, A • vertexFlag (polygonCoord (Ψ ∘ M.vertex) fun j => pglHom ρ (sidePairing j)) j =
        Ψ (M.vertex j)) ∧
      ∀ j, A * vertexMove (polygonCoord (Ψ ∘ M.vertex) fun j => pglHom ρ (sidePairing j)) j * A⁻¹ =
        pglHom ρ (sidePairing j) := by
  refine exists_smul_vertexFlag_eq_of_isPositiveTuple hm h.isPositiveTuple_vertices
    h.isPositiveTuple_sideQuad (fun j => ?_) (fun j => (h.pairing_smul j).1)
    fun j => (h.pairing_smul j).2
  rw [show (⟨2 * r + 3, by omega⟩ : Fin (4 * r + 6)) = halfTurn r from rfl,
    sidePairing_add_halfTurn, map_inv]

/-- **The monodromy of an axis**: in a frame of its attracting and repelling flags it is diagonal
with decreasing absolute values, in the reversed frame with increasing ones. -/
theorem exists_axisClass {C : Set SL(2, ℝ)} (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : CellGroup r) (N : SL(2, ℝ)),
      (N : PSL(2, ℝ)) = M.hol γ ∧ N⁻¹ * e ∈ C)
    (htf : ∀ γ : CellGroup r, IsOfFinOrder γ → γ = 1) {γ : CellGroup r} {a b : ℙ ℝ (Fin 2 → ℝ)}
    (ha : IsAttracting M.hol γ a) (hb : IsAttracting M.hol γ⁻¹ b) :
    ∃ (P R : PGL(m, ℝ)) (d : Fin m → ℝ),
      P • Ψ a = ((1 : GL (Fin m) ℝ) : RealFlag m) ∧
      P • Ψ b = ((revFrame : GL (Fin m) ℝ) : RealFlag m) ∧
      R • Ψ b = ((1 : GL (Fin m) ℝ) : RealFlag m) ∧
      IsTriangularClass (P * pglHom ρ γ * P⁻¹) d ∧
      IsTriangularClass (R * pglHom ρ γ * R⁻¹) (fun i => d i.rev) ∧
      StrictAnti (fun i => |d i|) := by
  obtain ⟨N, a', b', x₀, hN, ha', hb', hx₀, hNa, hNb, -, -, hord⟩ :=
    exists_axis_of_ne_one M.isDiscreteFaithful hC hcov htf ha.ne_one
  obtain rfl := ha.unique ha'
  obtain rfl := hb.unique hb'
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ γ)
  obtain ⟨g, d, hga, hgb, hd, -, hanti, -⟩ := exists_arcFrame h.1 h.2 hN hA
    ⟨γ, ha.ne_one, ha⟩ ⟨γ⁻¹, hb.ne_one, hb⟩ hx₀ hNa hNb hord
  have hD : g * A * g⁻¹ ∈ HigherTeichmuller.borelUpper m ℝ := fun i j hij => by
    rw [hd]
    exact diagonal_apply_ne _ hij.ne'
  have hconj : ∀ i j : Fin m, (((revFrame : GL (Fin m) ℝ)⁻¹ * (g * A * g⁻¹ * revFrame) :
      GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i j = diagonal d i.rev j.rev := fun i j => by
    rw [revFrame_inv, revFrame_mul_apply, mul_revFrame_apply, hd]
  have hrho : pglHom ρ γ = ProjGenLinGroup.mk A := hA.symm
  refine ⟨ProjGenLinGroup.mk g, ProjGenLinGroup.mk (revFrame⁻¹ * g), d, hga,
    hgb.trans minusFlag_eq, ?_, ⟨_, hD, ?_, fun i => by rw [hd, diagonal_apply_eq]⟩,
    ⟨revFrame⁻¹ * (g * A * g⁻¹ * revFrame), fun i j hij => ?_, ?_, fun i => ?_⟩, hanti⟩
  · show (revFrame⁻¹ * g : GL (Fin m) ℝ) • Ψ b = _
    rw [mul_smul, hgb, minusFlag_eq, inv_smul_eq_iff, MulAction.Quotient.smul_mk,
      smul_eq_mul, mul_one]
  · simp only [map_mul, map_inv, hrho]
  · rw [hconj]
    exact diagonal_apply_ne _ fun e => hij.ne (Fin.rev_injective e).symm
  · simp only [map_mul, map_inv, hrho]
    group
  · rw [hconj, diagonal_apply_eq]

end IsPositiveMapOf

end GarsideBaxter.HigherTeichmuller
