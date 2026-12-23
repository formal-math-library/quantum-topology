/-
Polar maps on spheres.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.LaurentMap
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoin
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion

/-!
# Polar maps on spheres

Near a stable map to the sphere that a torus fixes, a vertex over `0` of genus zero with one or two
covers and no marked point has no stable curve.  At a vertex with one cover the maps nearby are
polynomials.  At one with two covers they are sums of two polynomials on the curve `z w = b`, which
for `b = 0` consists of two spheres with a node.

## Main definitions

* `GromovWitten.IsPointMap`: a polar map is a polynomial.
* `GromovWitten.IsNodeMap`: a polar map is a sum of polynomials on the curve `z w = b`.

## Main results

* `GromovWitten.exists_isPointMap`, `GromovWitten.exists_isNodeMap`: they exist.
-/

open Function Set OnePoint Manifold Filter Topology StableMappingClass.Moduli
open StableMappingClass.Recon Canon.Models.RiemannSphereOnePoint Polynomial
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten

/-- The polar map `P` with the root vector `t` is the **polynomial** `Q` on the sphere, embedded by
`j`. -/
structure IsPointMap {μ : Fin 1 → ℕ} (Q : ℂ[X]) (P : PolarMap μ) (t : Fin 1 → ℂ)
    (j : OnePoint ℂ → P.curve.carrier) : Prop where
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j
  bijective : Bijective j
  nodes : P.curve.nodes = 0
  toFun_apply : ∀ z : ℂ, P.toFun (j z) = (Q.eval z : ℂ)
  mark : P.curve.mark 0 = j ∞
  vector : t 0 = curveDeriv (fun w : ℂ => j (sphereInv w)) 0 1

/-- The polar map `P` with the root vectors `t` is the function `p z + q w + c` **on the curve
`z w = b`**, where `z` and `w` are the coordinates of two spheres.  For `b ≠ 0` the maps `j 0` and
`j 1` of the spheres to the domain of `P` are bijective.  For `b = 0` its components are the two
spheres, and their points `0` are the branches of a node. -/
structure IsNodeMap {μ : Fin 2 → ℕ} (p q : ℂ[X]) (b c : ℂ) (P : PolarMap μ) (t : Fin 2 → ℂ)
    (j : Fin 2 → OnePoint ℂ → P.curve.carrier) : Prop where
  mdifferentiable : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j k)
  injective : ∀ k, Injective (j k)
  exists_apply_eq : ∀ y, ∃ k x, j k x = y
  apply_eq_iff : ∀ x y, j 0 x = j 1 y ↔ b ≠ 0 ∧ x = OnePoint.map (b * ·) (sphereInv y)
  mem_nodePairs : ∀ e, e ∈ P.curve.nodePairs ↔ b = 0 ∧ e = s(j 0 (0 : ℂ), j 1 (0 : ℂ))
  toFun_left : ∀ z : ℂ, (b ≠ 0 → z ≠ 0) → P.toFun (j 0 z) = (p.eval z + q.eval (b / z) + c : ℂ)
  toFun_right : ∀ w : ℂ, (b ≠ 0 → w ≠ 0) → P.toFun (j 1 w) = (p.eval (b / w) + q.eval w + c : ℂ)
  mark : ∀ k, P.curve.mark k = j k ∞
  vector : ∀ k, t k = curveDeriv (fun w : ℂ => j k (sphereInv w)) 0 1


/-- Every polynomial that is not constant is a polar map. -/
theorem exists_isPointMap {μ : Fin 1 → ℕ} {Q : ℂ[X]} (hQ : Q.natDegree = μ 0) (hμ : 0 < μ 0) :
    ∃ (P : PolarMap μ) (t : Fin 1 → ℂ) (j : _), IsPointMap Q P t j := by
  have hd : 0 < Q.natDegree := hQ ▸ hμ
  let P : PolarMap μ :=
    { curve := { carrier := OnePoint ℂ
                 nodes := 0
                 node := Fin.elim0
                 mark := fun _ => ∞
                 injective_branch := fun k => k.1.elim0
                 injective_mark := injective_of_subsingleton _
                 mark_ne_branch := fun _ k => k.1.elim0 }
      toFun := OnePoint.map fun z => Q.eval z
      mdifferentiable := mdifferentiable_map_eval hd
      toFun_node := fun k => k.elim0
      toFun_eq_infty_iff := fun x => by
        induction x using OnePoint.rec <;> simp
      order_mark := fun i => by
        rw [Subsingleton.elim i 0, ← hQ]
        exact order_map_eval hd }
  exact ⟨P, fun _ => _, id, mdifferentiable_id, bijective_id, rfl, fun z => rfl, rfl, rfl⟩

variable {μ : Fin 2 → ℕ} {p q : ℂ[X]} {b : ℂ}

/-- The coordinate `b / w`. -/
theorem mdifferentiable_div (hb : b ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x => OnePoint.map (b * ·) (sphereInv x) := by
  have h := mdifferentiable_map_eval (Q := C b * X) (by rw [natDegree_C_mul_X _ hb]; exact one_pos)
  simp only [eval_mul, eval_C, eval_X] at h
  exact h.comp mdifferentiable_sphereInv

/-- **Every vector gives a polar map** on the curve `z w = b`. -/
theorem exists_isNodeMap (hp : p.natDegree = μ 0) (hq : q.natDegree = μ 1) (hμ : ∀ k, 0 < μ k)
    (hp0 : p.eval 0 = 0) (hq0 : q.eval 0 = 0) (b c : ℂ) :
    ∃ (P : PolarMap μ) (t : Fin 2 → ℂ) (j : _), IsNodeMap p q b c P t j := by
  rcases eq_or_ne b 0 with rfl | hb
  · let f : Fin 2 → ℂ[X] := ![p + C c, q + C c]
    have hf : ∀ k, (f k).natDegree = μ k := by
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · exact natDegree_add_C.trans hp
      · exact natDegree_add_C.trans hq
    let P : PolarMap μ :=
      { curve := { carrier := Σ _ : Fin 2, OnePoint ℂ
                   nodes := 1
                   node := fun _ => (⟨0, (0 : ℂ)⟩, ⟨1, (0 : ℂ)⟩)
                   mark := fun k => ⟨k, ∞⟩
                   injective_branch := by
                     rintro ⟨k, b⟩ ⟨l, c⟩ h
                     rw [Subsingleton.elim k l]
                     cases b <;> cases c <;> simp_all
                   injective_mark := fun k l h => congrArg Sigma.fst h
                   mark_ne_branch := fun i k h => by
                     rcases k with ⟨k, b⟩
                     cases b <;> simp at h }
        toFun := fun x => OnePoint.map (fun z => (f x.1).eval z) x.2
        mdifferentiable := mdifferentiable_of_comp_sigmaMk fun k =>
          mdifferentiable_map_eval (hf k ▸ hμ k)
        toFun_node := fun k => by simp [f, hp0, hq0]
        toFun_eq_infty_iff := fun x => by
          obtain ⟨k, x⟩ := x
          induction x using OnePoint.rec <;> simp
        order_mark := fun k => by
          rw [← hf k, ← order_map_eval (hf k ▸ hμ k)]
          exact (order_comp_isLocalDiffeomorphAt (isLocalDiffeomorphAt_of_injOn isOpen_univ
            (mdifferentiable_sigmaMk (X := fun _ : Fin 2 => OnePoint ℂ) k).mdifferentiableOn
            sigma_mk_injective.injOn (mem_univ (∞ : OnePoint ℂ))) _).symm }
    refine ⟨P, fun _ => _, fun k x => ⟨k, x⟩, mdifferentiable_sigmaMk,
      fun k => sigma_mk_injective (β := fun _ : Fin 2 => OnePoint ℂ),
      fun y => ⟨y.1, y.2, rfl⟩, fun x y => ?_, fun e => ?_, fun z _ => ?_, fun z _ => ?_,
      fun k => rfl, fun k => rfl⟩
    · refine iff_of_false (fun h => ?_) fun h => h.1 rfl
      exact zero_ne_one (congrArg Sigma.fst h : (0 : Fin 2) = 1)
    · simp [NodalCurve.nodePairs, P]
    · simp [P, f, hq0]
    · simp [P, f, hp0]
  · let r : ℂ[X] := q.comp (C b * X) + C c
    have hr : r.natDegree = μ 1 := by
      rw [natDegree_add_C, natDegree_comp, natDegree_C_mul_X _ hb, mul_one, hq]
    let P : PolarMap μ :=
      { curve := { carrier := OnePoint ℂ
                   nodes := 0
                   node := Fin.elim0
                   mark := ![∞, (0 : ℂ)]
                   injective_branch := fun k => k.1.elim0
                   injective_mark := by
                     intro k l h
                     fin_cases k <;> fin_cases l <;> simp_all
                   mark_ne_branch := fun _ k => k.1.elim0 }
        toFun := laurentMap p r
        mdifferentiable := mdifferentiable_laurentMap (hp ▸ hμ 0) (hr ▸ hμ 1)
        toFun_node := fun k => k.elim0
        toFun_eq_infty_iff := fun x => laurentMap_eq_infty_iff.trans <| by
          simp [or_comm]
        order_mark := Fin.forall_fin_two.2 ⟨hp ▸ order_laurentMap_infty (hp ▸ hμ 0),
          hr ▸ order_laurentMap_zero (hr ▸ hμ 1)⟩ }
    refine ⟨P, fun _ => _, ![id, fun y => OnePoint.map (b * ·) (sphereInv y)],
      Fin.forall_fin_two.2 ⟨mdifferentiable_id, mdifferentiable_div hb⟩,
      Fin.forall_fin_two.2 ⟨injective_id, (Option.map_injective (mul_right_injective₀ hb)).comp
        sphereInvHomeomorph.injective⟩, fun y => ⟨0, y, rfl⟩, fun x y => ?_, fun e => ?_,
      fun z hz => ?_, fun w hw => ?_, Fin.forall_fin_two.2 ⟨rfl, ?_⟩, fun k => rfl⟩
    · simp [hb]
    · simp [NodalCurve.nodePairs, P, hb]
    · refine (laurentMap_coe (hz hb)).trans ?_
      simp [r, div_eq_mul_inv, add_assoc]
    · have h1 : b * w⁻¹ ≠ 0 := mul_ne_zero hb (inv_ne_zero (hw hb))
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [sphereInv_coe_of_ne (hw hb), OnePoint.map_some]
      refine (laurentMap_coe h1).trans ?_
      simp [r, div_eq_mul_inv, add_assoc, mul_comm w, hb]
    · simp [P]

end GromovWitten
