/-
Loops in the product of two spheres lift to loops of motions.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Isotopy
import Canon.Lemmas.Lasagna.SphereSquare.NormalForm
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Undoing the path of a point in `S² × S²`

A smooth path `c` in the sphere misses a point `-a`, as its image is one-dimensional.  The product
of the reflections in `c t`, in `c t + a`, in `c 0 + a` and in `c 0` carries `c t` back to `c 0`;
it is the identity at `t = 0`, and again whenever `c` returns to `c 0`.  So in the product of two
spheres an isotopy follows every smooth loop and ends at the identity.

## Main definitions

* `Lasagna.SphereSquare.mirror`: the reflection in a vector.

## Main results

* `Lasagna.SphereSquare.exists_isFixingIsotopy_undo`: the isotopy.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Set

noncomputable section

namespace Lasagna.SphereSquare

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The two-sphere. -/
private abbrev S2 := sphere (0 : E3) 1

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The reflection in the plane orthogonal to `m`; the identity for `m = 0`. -/
def mirror (m x : E3) : E3 := x - (2 * ⟪m, x⟫ / ⟪m, m⟫) • m

/-- A reflection is an involution. -/
theorem mirror_mirror (m x : E3) : mirror m (mirror m x) = x := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [mirror]
  have h : ⟪m, m⟫ ≠ 0 := inner_self_ne_zero.2 hm
  have e : ⟪m, mirror m x⟫ = -⟪m, x⟫ := by
    rw [mirror, inner_sub_right, real_inner_smul_right]
    field_simp
    ring
  rw [mirror, e, mirror]
  module

/-- A reflection keeps the length. -/
theorem norm_mirror (m x : E3) : ‖mirror m x‖ = ‖x‖ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [mirror]
  have h : ⟪m, m⟫ ≠ 0 := inner_self_ne_zero.2 hm
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, mirror]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x m]
  field_simp
  ring

/-- The reflection in a unit vector negates it. -/
theorem mirror_self {a : E3} (ha : ‖a‖ = 1) : mirror a a = -a := by
  rw [mirror, real_inner_self_eq_norm_sq, ha]
  module

/-- The reflection in the sum of two unit vectors carries the negative of one to the other. -/
theorem mirror_add_neg {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : a + b ≠ 0) :
    mirror (a + b) (-a) = b := by
  have e : 2 * ⟪a + b, -a⟫ / ⟪a + b, a + b⟫ = -1 := by
    rw [div_eq_iff (inner_self_ne_zero.2 h)]
    simp only [inner_add_left, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq,
      ha, hb, real_inner_comm b a]
    ring
  rw [mirror, e]
  module

/-- The product of two reflections as a map of the sphere. -/
def turn (m m' : E3) (p : S2) : S2 :=
  ⟨mirror m (mirror m' p), by
    rw [mem_sphere_zero_iff_norm, norm_mirror, norm_mirror, norm_eq_of_mem_sphere]⟩

/-- The product of the reflections in the other order undoes it. -/
theorem turn_turn (m m' : E3) (p : S2) : turn m m' (turn m' m p) = p :=
  Subtype.ext (by simp [turn, mirror_mirror])

/-- The products of two reflections are smooth in nonzero vectors and the point. -/
theorem contMDiff_turn {m m' : ℝ → E3} (hm : ContDiff ℝ ∞ m) (hm' : ContDiff ℝ ∞ m')
    (h0 : ∀ t, m t ≠ 0) (h0' : ∀ t, m' t ≠ 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × S2 => turn (m q.1) (m' q.1) q.2 := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × E3 => mirror (m' z.1) z.2 := by
    refine contDiff_snd.sub (ContDiff.smul (ContDiff.div ?_ ?_ fun z => ?_) (hm'.comp contDiff_fst))
    · exact contDiff_const.mul ((hm'.comp contDiff_fst).inner ℝ contDiff_snd)
    · exact (hm'.comp contDiff_fst).inner ℝ (hm'.comp contDiff_fst)
    · exact inner_self_ne_zero.2 (h0' z.1)
  have h2 : ContDiff ℝ ∞ fun z : ℝ × E3 => mirror (m z.1) (mirror (m' z.1) z.2) := by
    refine h1.sub (ContDiff.smul (ContDiff.div ?_ ?_ fun z => ?_) (hm.comp contDiff_fst))
    · exact contDiff_const.mul ((hm.comp contDiff_fst).inner ℝ h1)
    · exact (hm.comp contDiff_fst).inner ℝ (hm.comp contDiff_fst)
    · exact inner_self_ne_zero.2 (h0 z.1)
  exact ContMDiff.codRestrict_sphere
    (h2.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd))) _

/-- The rotations undoing a smooth path in the sphere, with their inverses. -/
theorem exists_undo_sphere {c : ℝ → S2} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c) :
    ∃ R R' : ℝ → S2 → S2,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S2 => R q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S2 => R' q.1 q.2) ∧
      (∀ t p, R' t (R t p) = p) ∧ (∀ t p, R t (R' t p) = p) ∧ (∀ t, R t (c t) = c 0) ∧
      ∀ t, c t = c 0 → ∀ p, R t p = p := by
  have hcE : ContDiff ℝ ∞ fun t => (c t : E3) :=
    contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hc)
  have hc1 : ∀ t, ‖(c t : E3)‖ = 1 := fun t => norm_eq_of_mem_sphere (c t)
  -- a point missed by the path
  obtain ⟨v, hv⟩ := (ContDiff.dense_compl_range_of_finrank_lt_finrank
    (f := fun z : ℝ × ℝ => z.1 • (c z.2 : E3))
    ((contDiff_fst.smul (hcE.comp contDiff_snd)).of_le (by simp)) (by simp)).nonempty
  have hv0 : v ≠ 0 := fun h => hv ⟨(0, 0), by simp [h]⟩
  set a : E3 := -(‖v‖⁻¹ • v) with ha'
  have ha : ‖a‖ = 1 := by simp [ha', norm_smul, norm_ne_zero_iff.2 hv0]
  have hsum : ∀ t, (c t : E3) + a ≠ 0 := fun t h => hv ⟨(‖v‖, t), by
    rw [ha', ← sub_eq_add_neg, sub_eq_zero] at h
    simp [h, smul_smul, norm_ne_zero_iff.2 hv0]⟩
  have hne : ∀ t, (c t : E3) ≠ 0 := fun t h => by simpa [h] using hc1 t
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × S2 =>
      turn (c 0 : E3) ((c 0 : E3) + a) q.2 :=
    contMDiff_turn (m := fun _ : ℝ => (c 0 : E3)) (m' := fun _ : ℝ => (c 0 : E3) + a)
      contDiff_const contDiff_const (fun _ => hne 0) (fun _ => hsum 0)
  have hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × S2 =>
      turn ((c 0 : E3) + a) (c 0 : E3) q.2 :=
    contMDiff_turn (m := fun _ : ℝ => (c 0 : E3) + a) (m' := fun _ : ℝ => (c 0 : E3))
      contDiff_const contDiff_const (fun _ => hsum 0) (fun _ => hne 0)
  have hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × S2 =>
      turn ((c q.1 : E3) + a) (c q.1 : E3) q.2 :=
    contMDiff_turn (m := fun t => (c t : E3) + a) (m' := fun t => (c t : E3))
      (hcE.add contDiff_const) hcE hsum hne
  have hB' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × S2 =>
      turn (c q.1 : E3) ((c q.1 : E3) + a) q.2 :=
    contMDiff_turn (m := fun t => (c t : E3)) (m' := fun t => (c t : E3) + a)
      hcE (hcE.add contDiff_const) hne hsum
  have comp2 : ∀ {A B : ℝ → S2 → S2},
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S2 => A q.1 q.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S2 => B q.1 q.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × S2 => A q.1 (B q.1 q.2) := fun hA hB =>
    hA.comp (contMDiff_fst.prodMk hB)
  refine ⟨fun t p => turn (c 0 : E3) ((c 0 : E3) + a) (turn ((c t : E3) + a) (c t : E3) p),
    fun t p => turn (c t : E3) ((c t : E3) + a) (turn ((c 0 : E3) + a) (c 0 : E3) p),
    ?_, ?_, fun t p => ?_, fun t p => ?_, fun t => Subtype.ext ?_, fun t ht p => ?_⟩
  · exact comp2 (A := fun _ p => turn (c 0 : E3) ((c 0 : E3) + a) p)
      (B := fun t p => turn ((c t : E3) + a) (c t : E3) p) hA hB
  · exact comp2 (A := fun t p => turn (c t : E3) ((c t : E3) + a) p)
      (B := fun _ p => turn ((c 0 : E3) + a) (c 0 : E3) p) hB' hA'
  · simp only [turn_turn]
  · simp only [turn_turn]
  rotate_left
  · simp only [ht, turn_turn]
  have h2 : mirror ((c 0 : E3) + a) a = -(c 0 : E3) := by
    have h := congrArg (mirror ((c 0 : E3) + a)) (mirror_add_neg (hc1 0) ha (hsum 0))
    rwa [mirror_mirror, eq_comm] at h
  have h3 : mirror (c 0 : E3) (-(c 0 : E3)) = c 0 := by
    rw [← mirror_self (hc1 0), mirror_mirror]
  simp only [turn, mirror_self (hc1 t), mirror_add_neg (hc1 t) ha (hsum t), h2, h3]

/-- **An isotopy following a loop.**  For a smooth path in `S² × S²` an isotopy carries its points
back to the first one and is the identity at the times at which it returns there. -/
theorem exists_isFixingIsotopy_undo {c : ℝ → S2 × S2}
    (hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 2)) ∞ c) :
    ∃ R : ℝ → (S2 × S2) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ (S2 × S2),
      IsFixingIsotopy R ∧ (∀ t, R t (c t) = c 0) ∧ ∀ t, c t = c 0 → ∀ p, R t p = p := by
  obtain ⟨R, R', h1, h2, h3, h4, h5, h6⟩ := exists_undo_sphere (contMDiff_fst.comp hc)
  obtain ⟨S, S', g1, g2, g3, g4, g5, g6⟩ := exists_undo_sphere (contMDiff_snd.comp hc)
  have hmk : ∀ {A B : ℝ → S2 → S2},
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S2 => A q.1 q.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S2 => B q.1 q.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 2))) ((𝓡 2).prod (𝓡 2)) ∞
        fun q : ℝ × (S2 × S2) => (A q.1 q.2.1, B q.1 q.2.2) := fun hA hB =>
    (hA.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (hB.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))
  let Φ : ℝ → (S2 × S2) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ (S2 × S2) := fun t =>
    { toFun := fun p => (R t p.1, S t p.2)
      invFun := fun p => (R' t p.1, S' t p.2)
      left_inv := fun p => by simp [h3, g3]
      right_inv := fun p => by simp [h4, g4]
      contMDiff_toFun := (hmk h1 g1).comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
      contMDiff_invFun := (hmk h2 g2).comp ((contMDiff_const (c := t)).prodMk contMDiff_id) }
  refine ⟨Φ, ⟨hmk h1 g1, fun p => ?_, fun t x hx => ?_⟩, fun t => Prod.ext (h5 t) (g5 t),
    fun t ht p => Prod.ext (h6 t (congrArg Prod.fst ht) _) (g6 t (congrArg Prod.snd ht) _)⟩
  · exact Prod.ext (h6 0 rfl _) (g6 0 rfl _)
  · exact ((ModelWithCorners.Boundaryless.boundary_eq_empty
      (I := (𝓡 2).prod (𝓡 2)) (M := S2 × S2)).subset hx).elim

end Lasagna.SphereSquare

end
