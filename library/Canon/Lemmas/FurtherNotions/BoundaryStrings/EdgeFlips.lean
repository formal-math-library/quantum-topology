/-
Reversing the labels of edges in the theories of the group of order two.
-/
import Canon.LatticeConjectures.WalkerWang.Hamiltonian
import Canon.Lemmas.FurtherNotions.BoundaryStrings.SignDefects
import Canon.Lemmas.FurtherNotions.BoundaryStrings.VertexTerms

/-!
# Reversing the labels of edges

In the toric code and in the semion model the states are functions of the labels `±1` of the edges.
The product of the operators `σ^x` of some edges reverses the labels of these edges.

## Main definitions

* `FurtherNotions.BoundaryStrings.edgeFlip`: the product of the operators `σ^x` of some edges.

## Main results

* `FurtherNotions.BoundaryStrings.vertexProj_eq_self_iff` and
  `FurtherNotions.BoundaryStrings.vertexProj_eq_zero_iff`: the values of a vertex term.
* `FurtherNotions.BoundaryStrings.vertexProj_edgeFlip`: a vertex is violated if an odd number of its
  edges are reversed.
-/

open CombinatorialMapB FusionTheory LatticeConjectures SignModel

namespace FurtherNotions.BoundaryStrings

variable {D V E F : Type} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F} (w : Bool)

/-- A configuration is given by the labels of the edges. -/
noncomputable def signConfigEquiv : (E → ℤˣ) ≃ ((x : E ⊕ V) → (signTheory w).SiteBasis Γ x) :=
  Equiv.ofBijective (signConfig w) ⟨fun l l' h => funext fun e => by
    obtain ⟨d, rfl⟩ := Γ.edge_surjective e
    exact congrFun (congrArg Subtype.val (congrFun h (Sum.inl _))) ⟨d, rfl⟩,
    fun c => (exists_eq_signConfig w c).imp fun _ => Eq.symm⟩

omit [DecidableEq D] in
/-- States are equal if their values are. -/
theorem ext_signConfig {x y : EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory w).SiteBasis Γ x)}
    (h : ∀ l, x (signConfig w l) = y (signConfig w l)) : x = y :=
  PiLp.ext fun c => by
    obtain ⟨l, rfl⟩ := exists_eq_signConfig w c
    exact h l

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

section

variable (hΓ : Γ.IsTrivalent) (b : {dir : E → D // Γ.IsBranching dir})
  {x : EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory w).SiteBasis Γ x)} (v : V)
include hΓ

/-- A vertex term keeps the configurations in which the product of the labels at the vertex is
`1`. -/
theorem vertexProj_apply_signConfig (l : E → ℤˣ) :
    (signTheory w).vertexProj Γ b v x (signConfig w l) =
      if ∏ d with Γ.vert d = v, l (Γ.edge d) = 1 then x (signConfig w l) else 0 := by
  simp [FusionTheory.vertexProj, Matrix.mulVec_diagonal, isAdmissibleAt_signConfig_iff w hΓ]

/-- **No defect**: a vertex term fixes a state if the product of the labels at the vertex is `1` in
its configurations. -/
theorem vertexProj_eq_self_iff : (signTheory w).vertexProj Γ b v x = x ↔
    ∀ l, x (signConfig w l) ≠ 0 → ∏ d with Γ.vert d = v, l (Γ.edge d) = 1 := by
  refine ⟨fun h l hl => by_contra fun h' => hl ?_, fun h => ext_signConfig w fun l => ?_⟩
  · rw [← h, vertexProj_apply_signConfig w hΓ, if_neg h']
  · rw [vertexProj_apply_signConfig w hΓ, ite_eq_left_iff]
    exact fun h' => (not_not.1 (mt (h l) h')).symm

/-- **A defect**: a vertex term kills a state if the product of the labels at the vertex is `-1` in
its configurations. -/
theorem vertexProj_eq_zero_iff : (signTheory w).vertexProj Γ b v x = 0 ↔
    ∀ l, x (signConfig w l) ≠ 0 → ∏ d with Γ.vert d = v, l (Γ.edge d) = -1 := by
  refine ⟨fun h l hl => Int.units_ne_iff_eq_neg.1 fun h' => hl ?_, fun h =>
    ext_signConfig w fun l => ?_⟩
  · have h₁ := vertexProj_apply_signConfig w hΓ b v (x := x) l
    rwa [if_pos h', h, PiLp.zero_apply, eq_comm] at h₁
  · rw [vertexProj_apply_signConfig w hΓ, PiLp.zero_apply, ite_eq_right_iff]
    exact fun h' => by_contra fun hl => by simpa [h'] using h l hl

end

variable (ε : E → ℤˣ)

/-- The product of the operators `σ^x` of the edges at which `ε` is `-1`: it reverses the labels of
these edges. -/
noncomputable def edgeFlip :
    EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory w).SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory w).SiteBasis Γ x) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ((signConfigEquiv (V := V) (Γ := Γ) w).permCongr (Equiv.mulLeft ε))).toContinuousLinearEquiv

variable {x : EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory w).SiteBasis Γ x)}

theorem edgeFlip_apply_signConfig (l : E → ℤˣ) :
    edgeFlip w ε x (signConfig w l) = x (signConfig w (ε * l)) := by
  refine congrArg x ((Equiv.symm_apply_eq _).2 ?_)
  refine Eq.trans ?_ (congrArg (signConfigEquiv w) (congrArg (ε * ·)
    ((signConfigEquiv w).symm_apply_apply (ε * l)))).symm
  refine congrArg (signConfig w) (funext fun e => ?_)
  rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, Int.units_mul_self, one_mul]

theorem edgeFlip_eq_zero_iff : edgeFlip w ε x = 0 ↔ x = 0 :=
  LinearIsometryEquiv.map_eq_zero_iff _

/-- **The vertices at which an odd number of edges are reversed have a defect**, if there was none
before, and the others have none. -/
theorem vertexProj_edgeFlip (hΓ : Γ.IsTrivalent) (b : {dir : E → D // Γ.IsBranching dir}) {v : V}
    (hx : (signTheory w).vertexProj Γ b v x = x) :
    (signTheory w).vertexProj Γ b v (edgeFlip w ε x) =
      if ∏ d with Γ.vert d = v, ε (Γ.edge d) = 1 then edgeFlip w ε x else 0 := by
  have key l (hl : edgeFlip w ε x (signConfig w l) ≠ 0) :
      ∏ d with Γ.vert d = v, l (Γ.edge d) = ∏ d with Γ.vert d = v, ε (Γ.edge d) := by
    rw [edgeFlip_apply_signConfig] at hl
    have h := (vertexProj_eq_self_iff w hΓ b v).1 hx _ hl
    simp only [Pi.mul_apply, Finset.prod_mul_distrib] at h
    exact (eq_inv_of_mul_eq_one_right h).trans (Int.units_inv_eq_self _)
  split_ifs with h
  · exact (vertexProj_eq_self_iff w hΓ b v).2 fun l hl => (key l hl).trans h
  · exact (vertexProj_eq_zero_iff w hΓ b v).2 fun l hl =>
      (key l hl).trans (Int.units_ne_iff_eq_neg.1 h)

end FurtherNotions.BoundaryStrings
