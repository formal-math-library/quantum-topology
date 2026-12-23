import Canon.Algebra.PDG.Restrict
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Published3.PDG.Bimodule
import Canon.Published3.PDG.Ground

/-!
# Examples of p-DG bimodules

A p-DG algebra is a bimodule along each unital morphism into it, and a p-DG module is a bimodule
over its algebra and the ground ring.
-/

noncomputable section

open MulOpposite

namespace Published3.PDG.Bimodule

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ}

/-- The algebra `A` as a p-DG `(A, B)`-bimodule along a unital morphism `φ : B → A`. -/
def along (φ : PDG.AlgHom B A) (h : φ.toNonUnitalAlgHom 1 = 1) : Bimodule A B :=
  letI : Module B.carrierᵐᵒᵖ (PDG.Mod.regular A).carrier :=
    Module.compHom A.carrier (RingHom.op (φ.toUnital h).toRingHom)
  { toMod := PDG.Mod.regular A
    isScalarTowerRight := ⟨fun c b (x : A.carrier) => by
      show x * φ.toNonUnitalAlgHom (c • unop b) = c • (x * φ.toNonUnitalAlgHom (unop b))
      rw [map_smul, mul_smul_comm]⟩
    smulCommClass := ⟨fun a b (x : A.carrier) =>
      (mul_assoc a x (φ.toNonUnitalAlgHom (unop b))).symm⟩
    op_smul_mem := fun _ j _ b hx hb =>
      A.isPDGAlgebra.graded.mul_mem hx (φ.map_mem j b hb)
    leibniz_op := fun (x : A.carrier) b => by
      show A.d (x * φ.toNonUnitalAlgHom b) =
        A.d x * φ.toNonUnitalAlgHom b + x * φ.toNonUnitalAlgHom (B.d b)
      rw [φ.map_d]
      exact A.isPDGAlgebra.leibniz x _ }

/-- A p-DG module over `A` as a p-DG bimodule over `A` and the ground ring. -/
def ofMod [Fact p.Prime] (M : PDG.Mod A) : Bimodule A (ground k p δ) :=
  letI : Module (ground k p δ).carrierᵐᵒᵖ M.carrier :=
    Module.compHom M.carrier (RingEquiv.toOpposite k).symm.toRingHom
  { toMod := M
    isScalarTowerRight := ⟨fun c b (x : M.carrier) => mul_smul c (show k from unop b) x⟩
    smulCommClass := ⟨fun a b (x : M.carrier) => smul_comm a (show k from unop b) x⟩
    op_smul_mem := fun i j x (b : k) hx hb => by
      rcases eq_or_ne j 0 with rfl | hj
      · rw [add_zero]
        exact Submodule.smul_mem _ b hx
      · have hb' : b = 0 := by
          change b ∈ (if j = 0 then (⊤ : Submodule k k) else ⊥) at hb
          rwa [if_neg hj, Submodule.mem_bot] at hb
        subst hb'
        exact (zero_smul k x).symm ▸ zero_mem _
    leibniz_op := fun x (b : k) => by
      show M.d (b • x) = b • M.d x + (0 : k) • x
      rw [map_smul, zero_smul, add_zero] }

end Published3.PDG.Bimodule
