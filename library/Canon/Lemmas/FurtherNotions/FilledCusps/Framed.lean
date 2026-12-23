/-
Decorated simplices with multipliers at their vertices.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.Acyclic
import Canon.Lemmas.ExtendedBloch.Decorated.Scale
import Canon.Lemmas.Homology.CyclicStabilisers
import Canon.Lemmas.Hyperbolic.InfinityStabiliser
import Mathlib.Algebra.Group.Action.Option

/-!
# Framed simplices

An element of the group of a hyperbolic manifold that fixes the point at infinity of a vector of the
plane fixes the vector, up to sign, only if it is parabolic. A framed simplex is a decorated simplex
with a function `label i` of the group for each vertex, by whose exponentials the vectors are
multiplied when the group moves the simplex, so that the stabiliser of a vertex can be loxodromic.
It also has a point of hyperbolic space for each edge, so that the group moves framed edges freely.

## Main definitions and results

* `FurtherNotions.FilledCusps.FramedSimplex`, `FurtherNotions.FilledCusps.framedAction`.
* `FurtherNotions.FilledCusps.exists_specialBoundary_eq`: the framed simplices with multipliers form an
  exact complex.
-/

noncomputable section

open Finsupp Hyperbolic Hyperbolic.CompleteStructure DecoratedSimplex CuspChains
open scoped MatrixGroups

namespace FurtherNotions.FilledCusps

/-- A decorated simplex with the logarithms of the multipliers of its vertices under a group, which
are zero at parabolic fixed points, and with a point of hyperbolic space for each edge. -/
structure FramedSimplex (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (k : ℕ) extends
    DecoratedSimplex.Simplex k where
  /-- The logarithms of the multipliers. -/
  label : Fin k → Γ → ℂ
  /-- The identity has multiplier one. -/
  label_one : ∀ i, label i 1 = 0
  /-- There are no multipliers at parabolic fixed points. -/
  label_eq_zero : ∀ i, IsParabolicFixedPoint Γ (vertex i).point → label i = 0
  /-- The points of the edges. -/
  mark : Fin k → Fin k → Option UpperHalfSpace
  /-- A vertex has no such point. -/
  mark_self : ∀ i, mark i i = none
  /-- An edge has one. -/
  mark_ne_none : ∀ i j, i ≠ j → mark i j ≠ none

namespace FramedSimplex

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {k m : ℕ}

/-- Framed simplices with the same data are equal. -/
theorem ext' {σ τ : FramedSimplex Γ k} (h : σ.toSimplex = τ.toSimplex) (hl : σ.label = τ.label)
    (hm : σ.mark = τ.mark) : σ = τ := by
  cases σ
  cases τ
  cases h
  cases hl
  cases hm
  rfl

/-- The framed simplex spanned by some of the vertices. -/
def comap (σ : FramedSimplex Γ k) (f : Fin m ↪ Fin k) : FramedSimplex Γ m where
  toSimplex := σ.toSimplex.comap f
  label i := σ.label (f i)
  label_one i := σ.label_one (f i)
  label_eq_zero i := σ.label_eq_zero (f i)
  mark i j := σ.mark (f i) (f j)
  mark_self i := σ.mark_self (f i)
  mark_ne_none _ _ h := σ.mark_ne_none _ _ fun h' => h (f.injective h')

/-- The face omitting the `i`-th vertex. -/
def face (σ : FramedSimplex Γ (k + 1)) (i : Fin (k + 1)) : FramedSimplex Γ k :=
  σ.comap i.succAboveEmb

/-- A framed simplex is special if some vertex has a multiplier. -/
def IsSpecial (σ : FramedSimplex Γ k) : Prop :=
  ∃ i, σ.label i ≠ 0

/-- The simplex is special if one of its faces is. -/
theorem IsSpecial.of_face {σ : FramedSimplex Γ (k + 1)} {i : Fin (k + 1)}
    (h : (σ.face i).IsSpecial) : σ.IsSpecial :=
  let ⟨j, hj⟩ := h
  ⟨i.succAbove j, hj⟩

end FramedSimplex

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- Scaling keeps the point of a vector. -/
theorem point_scale (s : ℂ) (u : SignedVec) : (u.scale s).point = u.point := by
  conv_lhs => rw [← u.mk_rep, SignedVec.scale_mk, SignedVec.point_mk]
  exact pointOf_smul (Complex.exp_ne_zero s) _

/-- **The action on framed simplices.** An element moves the decorated simplex and multiplies its
vectors. -/
@[reducible]
def framedAction (hΓ : S.IsOriented) (k : ℕ) : MulAction S.Γ (FramedSimplex S.Γ k) where
  smul g σ :=
    { toSimplex := ((lift hΓ).toFun g • σ.toSimplex).scale fun i => σ.label i g
      label := fun i h => σ.label i (h * g) - σ.label i g
      label_one := fun i => by rw [one_mul, sub_self]
      label_eq_zero := fun i h => by
        rw [Simplex.scale_vertex, point_scale, Simplex.smul_vertex, ← moebiusAtInfinity_point] at h
        have h' := CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity
          (g := ((lift hΓ).toFun g)⁻¹) (by
            rw [map_inv]; exact S.Γ.inv_mem (moebius_lift_mem hΓ g)) h
        rw [moebiusAtInfinity_inv_apply] at h'
        funext x
        rw [σ.label_eq_zero i h', Pi.zero_apply, Pi.zero_apply, sub_zero, Pi.zero_apply]
      mark := fun i j => g • σ.mark i j
      mark_self := fun i => by rw [σ.mark_self]; rfl
      mark_ne_none := fun i j h h' => σ.mark_ne_none i j h (by
        rw [← inv_smul_smul g (σ.mark i j), h']; rfl) }
  one_smul σ := by
    let _ := (lift hΓ).compAction (X := Simplex k) Simplex.neg_one_smul_simplex
    refine FramedSimplex.ext' ?_ (funext fun i => funext fun h => ?_)
      (funext fun i => funext fun j => one_smul S.Γ (σ.mark i j))
    · show ((1 : S.Γ) • σ.toSimplex).scale (fun i => σ.label i 1) = _
      rw [one_smul, show (fun i => σ.label i 1) = 0 from funext σ.label_one, Simplex.scale_zero]
    · show σ.label i (h * 1) - σ.label i 1 = _
      rw [mul_one, σ.label_one, sub_zero]
  mul_smul g h σ := by
    let _ := (lift hΓ).compAction (X := Simplex k) Simplex.neg_one_smul_simplex
    refine FramedSimplex.ext' ?_ (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun j => mul_smul g h (σ.mark i j))
    · show ((g * h) • σ.toSimplex).scale (fun i => σ.label i (g * h)) =
        (g • (h • σ.toSimplex).scale fun i => σ.label i h).scale fun i =>
          σ.label i (g * h) - σ.label i h
      rw [mul_smul]
      refine Eq.trans ?_ (congrArg (Simplex.scale _) (Simplex.smul_scale _ _ _)).symm
      rw [Simplex.scale_scale]
      congr 1
      funext i
      exact (add_sub_cancel _ _).symm
    · show σ.label i (x * (g * h)) - σ.label i (g * h) = σ.label i (x * g * h) - σ.label i h -
        (σ.label i (g * h) - σ.label i h)
      rw [sub_sub_sub_cancel_right, mul_assoc]

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The alternating sum of the faces of a framed simplex. -/
def framedBoundary (k : ℕ) (σ : FramedSimplex Γ (k + 1)) : FramedSimplex Γ k →₀ ℤ :=
  ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • single (σ.face i) 1

/-- The boundary squares to zero. -/
theorem framedBoundary_framedBoundary (σ : FramedSimplex Γ (k + 2)) :
    linearCombination ℤ (framedBoundary k) (framedBoundary (k + 1) σ) = 0 := by
  have h := sum_sum_succAbove fun f : Fin k → Fin (k + 2) =>
    if hf : Function.Injective f then single (σ.comap ⟨f, hf⟩) (1 : ℤ) else 0
  rw [← h, framedBoundary, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, linearCombination_single, one_smul, framedBoundary, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective), smul_smul]
  rfl

/-- Forgetting the multipliers and the points of the edges commutes with the boundary. -/
theorem boundary_mapDomain_toSimplex (c : FramedSimplex Γ (k + 1) →₀ ℤ) :
    boundary k (c.mapDomain FramedSimplex.toSimplex) =
      (linearCombination ℤ (framedBoundary k) c).mapDomain FramedSimplex.toSimplex := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [mapDomain_add, map_add, ha, hb]
  | single σ m =>
    rw [mapDomain_single, boundary_single, linearCombination_single, mapDomain_smul, framedBoundary,
      mapDomain_finsetSum]
    refine congrArg (m • ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [mapDomain_smul, mapDomain_single]
    rfl

/-- The special framed simplices. -/
abbrev Special (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (k : ℕ) : Type :=
  {σ : FramedSimplex Γ k | σ.IsSpecial}

/-- The special part of a chain. -/
abbrev specialPart (k : ℕ) : (FramedSimplex Γ k →₀ ℤ) →ₗ[ℤ] Special Γ k →₀ ℤ :=
  lsubtypeDomain _

/-- The special part of a special simplex. -/
theorem specialPart_single_of_isSpecial {σ : FramedSimplex Γ k} (h : σ.IsSpecial) (m : ℤ) :
    specialPart k (single σ m) = single ⟨σ, h⟩ m := by
  classical
  ext τ
  show single σ m τ.1 = _
  simp [single_apply, Subtype.ext_iff]

/-- The special part of another simplex. -/
theorem specialPart_single_of_not_isSpecial {σ : FramedSimplex Γ k} (h : ¬ σ.IsSpecial) (m : ℤ) :
    specialPart k (single σ m) = 0 := by
  ext τ
  exact single_eq_of_ne fun e => h (e ▸ τ.2)

/-- The boundary of a special simplex up to simplices that are not special. -/
def specialBoundary (k : ℕ) (σ : Special Γ (k + 1)) : Special Γ k →₀ ℤ :=
  specialPart k (framedBoundary k σ.1)

/-- The special part commutes with the boundary. -/
theorem specialBoundary_specialPart (c : FramedSimplex Γ (k + 1) →₀ ℤ) :
    linearCombination ℤ (specialBoundary k) (specialPart (k + 1) c) =
      specialPart k (linearCombination ℤ (framedBoundary k) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ m =>
    rw [linearCombination_single, map_smul]
    by_cases h : σ.IsSpecial
    · rw [specialPart_single_of_isSpecial h, linearCombination_single]
      rfl
    · rw [specialPart_single_of_not_isSpecial h, map_zero, framedBoundary, map_sum,
        Finset.sum_eq_zero fun i _ => by
          rw [map_smul, specialPart_single_of_not_isSpecial (mt FramedSimplex.IsSpecial.of_face h),
            smul_zero], smul_zero]

/-- The special part of a chain of special simplices. -/
theorem specialPart_mapDomain_val (c : Special Γ k →₀ ℤ) :
    specialPart k (c.mapDomain Subtype.val) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [mapDomain_add, map_add, ha, hb]
  | single σ m => rw [mapDomain_single, specialPart_single_of_isSpecial σ.2]

namespace FramedSimplex

/-- The cone from a vector without multipliers, with one point on all its edges. -/
def cone (σ : FramedSimplex Γ k) (v : SignedVec) (h : σ.toSimplex.Avoids v) (y : UpperHalfSpace) :
    FramedSimplex Γ (k + 1) where
  toSimplex := σ.toSimplex.cone v h
  label := Fin.cons 0 σ.label
  label_one i := by cases i using Fin.cases <;> simp [σ.label_one]
  label_eq_zero i hi := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact σ.label_eq_zero i hi
  mark := Fin.cons (Fin.cons none fun _ => some y) fun i => Fin.cons (some y) (σ.mark i)
  mark_self i := by cases i using Fin.cases <;> simp [σ.mark_self]
  mark_ne_none i j h := by
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp at h ⊢
    exact σ.mark_ne_none _ _ h

variable {v : SignedVec} {y : UpperHalfSpace}

/-- The face of a cone opposite to the new vertex. -/
theorem cone_face_zero (σ : FramedSimplex Γ k) (h : σ.toSimplex.Avoids v) :
    (σ.cone v h y).face 0 = σ :=
  ext' (σ.toSimplex.cone_face_zero v h) rfl rfl

/-- The other faces of a cone are cones of faces. -/
theorem cone_face_succ (σ : FramedSimplex Γ (k + 1)) (h : σ.toSimplex.Avoids v) (i : Fin (k + 1)) :
    (σ.cone v h y).face i.succ = (σ.face i).cone v (h.face i) y := by
  refine ext' (σ.toSimplex.cone_face_succ v h i) (funext fun a => ?_)
    (funext fun a => funext fun b => ?_)
  · cases a using Fin.cases <;> simp [cone, face, comap]
  · cases a using Fin.cases <;> cases b using Fin.cases <;> simp [cone, face, comap]

/-- The cone of a special simplex is special, and no other. -/
theorem isSpecial_cone_iff (σ : FramedSimplex Γ k) (h : σ.toSimplex.Avoids v) :
    (σ.cone v h y).IsSpecial ↔ σ.IsSpecial := by
  simp [IsSpecial, Fin.exists_fin_succ, cone]

end FramedSimplex

open scoped Classical in
/-- The cone from `v` on framed chains, zero on simplices meeting `v`. -/
def framedCone (v : SignedVec) (y : UpperHalfSpace) (k : ℕ) :
    (FramedSimplex Γ k →₀ ℤ) →ₗ[ℤ] FramedSimplex Γ (k + 1) →₀ ℤ :=
  linearCombination ℤ fun σ =>
    if h : σ.toSimplex.Avoids v then single (σ.cone v h y) 1 else 0

/-- The cone on a simplex avoiding `v`. -/
theorem framedCone_single {v : SignedVec} {y : UpperHalfSpace} {σ : FramedSimplex Γ k}
    (h : σ.toSimplex.Avoids v) (m : ℤ) :
    framedCone v y k (single σ m) = single (σ.cone v h y) m := by
  rw [framedCone, linearCombination_single, dif_pos h, smul_single_one]

/-- The cone is a contracting homotopy on simplices avoiding `v`. -/
theorem framedBoundary_framedCone {v : SignedVec} {y : UpperHalfSpace}
    {c : FramedSimplex Γ (k + 1) →₀ ℤ} (hc : ∀ σ ∈ c.support, σ.toSimplex.Avoids v) :
    linearCombination ℤ (framedBoundary (k + 1)) (framedCone v y (k + 1) c) +
      framedCone v y k (linearCombination ℤ (framedBoundary k) c) = c := by
  conv_rhs => rw [← c.sum_single]
  nth_rewrite 1 [← c.sum_single]
  nth_rewrite 2 [← c.sum_single]
  simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have h := hc σ hσ
  rw [framedCone_single h, linearCombination_single, linearCombination_single, map_smul,
    ← smul_add, framedBoundary, Fin.sum_univ_succ, framedBoundary, map_sum, add_assoc,
    ← Finset.sum_add_distrib, Finset.sum_eq_zero fun i _ => ?_, add_zero,
    FramedSimplex.cone_face_zero]
  · simp
  · rw [FramedSimplex.cone_face_succ, map_smul, framedCone_single (σ := σ.face i) (h.face i),
      Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

/-- Cones on simplices that are not special are not special. -/
theorem specialPart_framedCone {v : SignedVec} {y : UpperHalfSpace} {c : FramedSimplex Γ k →₀ ℤ}
    (hc : specialPart k c = 0) : specialPart (k + 1) (framedCone v y k c) = 0 := by
  have h : ∀ c : FramedSimplex Γ k →₀ ℤ, specialPart (k + 1) (framedCone v y k c) =
      linearCombination ℤ (fun σ : Special Γ k =>
        specialPart (k + 1) (framedCone v y k (single σ.1 1))) (specialPart k c) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single σ m =>
      by_cases hσ : σ.IsSpecial
      · rw [specialPart_single_of_isSpecial hσ, linearCombination_single, ← map_smul, ← map_smul,
          smul_single_one]
      · rw [specialPart_single_of_not_isSpecial hσ, map_zero]
        by_cases hv : σ.toSimplex.Avoids v
        · rw [framedCone_single hv, specialPart_single_of_not_isSpecial
            (mt (σ.isSpecial_cone_iff hv).1 hσ)]
        · rw [framedCone, linearCombination_single, dif_neg hv, smul_zero, map_zero]
  rw [h, hc, map_zero]

/-- **The complex of special simplices is exact.** -/
theorem exists_specialBoundary_eq (c : Special Γ (k + 1) →₀ ℤ)
    (hc : linearCombination ℤ (specialBoundary k) c = 0) :
    ∃ u, linearCombination ℤ (specialBoundary (k + 1)) u = c := by
  classical
  set c' := c.mapDomain Subtype.val
  obtain ⟨v, hv⟩ := exists_independent
    (c'.support.biUnion fun σ => Finset.univ.image σ.toSimplex.vertex)
  have h := framedBoundary_framedCone (v := v) (y := .mk 0 1 one_pos) (c := c') fun σ hσ i =>
    hv _ (Finset.mem_biUnion.2 ⟨σ, hσ, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  refine ⟨specialPart _ (framedCone v (.mk 0 1 one_pos) _ c'), ?_⟩
  have h' := congrArg (specialPart (k + 1)) h
  rwa [map_add, specialPart_mapDomain_val, specialPart_framedCone (by
    rw [← specialBoundary_specialPart, specialPart_mapDomain_val, hc]), add_zero,
    ← specialBoundary_specialPart] at h'

end FurtherNotions.FilledCusps

end
