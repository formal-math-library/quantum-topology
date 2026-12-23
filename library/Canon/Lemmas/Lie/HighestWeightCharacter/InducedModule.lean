/-
The module induced from a one-dimensional representation of a subalgebra with a complementary
subalgebra.
-/
import Canon.Lemmas.Lie.EnvelopingCyclic
import Mathlib.LinearAlgebra.Projection

/-!
# Modules induced along a complementary pair of subalgebras

Let a Lie algebra `L` be the sum of a subalgebra `n` and a complementary subspace `b` closed
under the bracket, and let `χ` be a linear form that kills the brackets of `b`.  Then `U(n)`
carries a representation of `L` in which `n` acts by multiplication on the left and `b` acts on
`1` by `χ`.  No basis of `U(n)` is needed: for `u` in `U(n)` the map `z ↦ z · u` is the image of
`z ↦ z · 1` under the representation of `n` on the linear maps `L → U(n)`, extended to `U(n)`.

## Main result

* `UniversalEnvelopingAlgebra.exists_lieHom_induced`: this representation.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- If `L` is the direct sum of a subalgebra `n` and a subspace `b` closed under the bracket and
`χ` kills the brackets of `b`, then `L` acts on `U(n)` so that `1` spans a copy of the
representation `χ` of `b`. -/
theorem exists_lieHom_induced (n : LieSubalgebra R L) (b : Submodule R L)
    (hc : IsCompl n.toSubmodule b) (hb : ∀ x ∈ b, ∀ y ∈ b, ⁅x, y⁆ ∈ b) (χ : L →ₗ[R] R)
    (hχ : ∀ x ∈ b, ∀ y ∈ b, χ ⁅x, y⁆ = 0) :
    ∃ ρ : L →ₗ⁅R⁆ Module.End R (UniversalEnvelopingAlgebra R n),
      ∀ x ∈ b, ρ x 1 = χ x • (1 : UniversalEnvelopingAlgebra R n) := by
  let M := UniversalEnvelopingAlgebra R n
  let pr : L →ₗ[R] n.toSubmodule := n.toSubmodule.projectionOnto b hc
  let φ₀ : L →ₗ[R] M :=
    (ι R).toLinearMap ∘ₗ (pr : L →ₗ[R] n) +
      (χ - χ ∘ₗ n.toSubmodule.subtype ∘ₗ pr).smulRight (1 : M)
  let T₀ : n →ₗ[R] Module.End R (L →ₗ[R] M) :=
    { toFun := fun y =>
        { toFun := fun φ => LinearMap.mulLeft R (ι R y) ∘ₗ φ - φ ∘ₗ LieAlgebra.ad R L (y : L)
          map_add' := fun φ ψ => by ext z; simp [mul_add]; abel
          map_smul' := fun c φ => by ext z; simp [smul_sub] }
      map_add' := fun y y' => by ext φ z; simp [add_mul]; abel
      map_smul' := fun c y => by ext φ z; simp [smul_sub] }
  let T : n →ₗ⁅R⁆ Module.End R (L →ₗ[R] M) :=
    { T₀ with
      map_lie' := fun {x y} => by
        ext φ z
        simp [T₀, LieRing.of_associative_ring_bracket, Module.End.mul_apply, sub_mul, mul_sub,
          mul_assoc]
        abel }
  let Φ : M →ₗ[R] L →ₗ[R] M := (LinearMap.applyₗ φ₀) ∘ₗ (lift R T).toLinearMap
  let act : L →ₗ[R] Module.End R M := Φ.flip
  have hone : ∀ z, act z 1 = φ₀ z := fun z => by simp [act, Φ]
  have hstep : ∀ (y : n) (z : L) (u : M),
      act z (ι R y * u) = ι R y * act z u + act ⁅z, (y : L)⁆ u := fun y z u => by
    have hT : Φ (ι R y * u) = T y (Φ u) := by
      have hι : lift R T (ι R y) = T y := lift_ι_apply R T y
      simp only [Φ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
        map_mul, hι, Module.End.mul_apply]
    change Φ (ι R y * u) z = ι R y * Φ u z + Φ u ⁅z, (y : L)⁆
    rw [hT]
    simp [T, T₀, sub_eq_add_neg, ← map_neg]
  have hn : ∀ (u : M) (y : n), act (y : L) u = ι R y * u := by
    intro u
    induction u using induction_left with
    | one =>
      intro y
      have hpr : pr (y : L) = y := Submodule.projectionOnto_apply_left hc y
      simp [hone, φ₀, hpr]
    | add a c ha hc' => intro y; rw [map_add, ha, hc', mul_add]
    | smul r a ha => intro y; rw [map_smul, ha, mul_smul_comm]
    | ι_mul w a ha =>
      intro y
      have h := congrArg (· * a) (LieHom.map_lie (ι R) y w)
      simp only [LieRing.of_associative_ring_bracket, sub_mul] at h
      rw [hstep, ha, ← LieSubalgebra.coe_bracket, ha, h, mul_assoc, mul_assoc]
      abel
  have key : ∀ (u : M) (z w : L), act z (act w u) - act w (act z u) = act ⁅z, w⁆ u := by
    intro u
    induction u using induction_left with
    | one =>
      have hnl : ∀ (y : n) (w : L),
          act (y : L) (act w 1) - act w (act (y : L) 1) = act ⁅(y : L), w⁆ 1 := fun y w => by
        rw [hn, hn, hstep, ← lie_skew w (y : L), map_neg, LinearMap.neg_apply]
        abel
      intro z w
      obtain ⟨zn, hzn, zb, hzb, rfl⟩ := Submodule.mem_sup.1
        (hc.sup_eq_top ▸ Submodule.mem_top : z ∈ n.toSubmodule ⊔ b)
      obtain ⟨wn, hwn, wb, hwb, rfl⟩ := Submodule.mem_sup.1
        (hc.sup_eq_top ▸ Submodule.mem_top : w ∈ n.toSubmodule ⊔ b)
      have h1 := hnl ⟨zn, hzn⟩ (wn + wb)
      have h2 := hnl ⟨wn, hwn⟩ zb
      have hb1 : ∀ x ∈ b, act x 1 = χ x • (1 : M) := fun x hx => by
        have hpr : pr x = 0 := Submodule.projectionOnto_apply_of_mem_right hc hx
        simp [hone, φ₀, hpr]
      have h3 : act zb (act wb 1) - act wb (act zb 1) = act ⁅zb, wb⁆ 1 := by
        rw [hb1 _ hzb, hb1 _ hwb, map_smul, map_smul, hb1 _ hzb, hb1 _ hwb,
          hb1 _ (hb _ hzb _ hwb), hχ _ hzb _ hwb, zero_smul, smul_comm, sub_self]
      simp only [map_add, LinearMap.add_apply, lie_add, add_lie] at h1 h2 ⊢
      rw [← lie_skew zb wn, map_neg, LinearMap.neg_apply, ← h2, ← h3]
      linear_combination (norm := abel) h1
    | add a c ha hc' => intro z w; simp only [map_add, ← ha z w, ← hc' z w]; abel
    | smul r a ha => intro z w; simp only [map_smul, ← ha z w, smul_sub]
    | ι_mul y a ha =>
      intro z w
      simp only [hstep, map_add]
      rw [show ⁅⁅z, w⁆, (y : L)⁆ = ⁅z, ⁅w, (y : L)⁆⁆ - ⁅w, ⁅z, (y : L)⁆⁆ from lie_lie _ _ _,
        map_sub, LinearMap.sub_apply, ← ha z ⁅w, (y : L)⁆, ← ha w ⁅z, (y : L)⁆,
        ← ha z w, mul_sub]
      abel
  refine ⟨{ act with map_lie' := fun {z w} => LinearMap.ext fun u => ?_ }, fun x hx => ?_⟩
  · change act ⁅z, w⁆ u = (act z * act w - act w * act z) u
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, key]
  · have hpr : pr x = 0 := Submodule.projectionOnto_apply_of_mem_right hc hx
    change act x 1 = _
    simp [hone, φ₀, hpr]

end UniversalEnvelopingAlgebra

end
