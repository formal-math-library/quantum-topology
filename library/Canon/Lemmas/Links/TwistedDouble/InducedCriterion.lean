/-
Modules over the twisted quantum double whose degrees form one conjugacy class.
-/
import Canon.Lemmas.Links.TwistedDouble.InducedIso

/-!
# Modules whose degrees are conjugate are induced

If the homogeneous components of a module `X` over `D^ω G` vanish in all degrees that are not
conjugate to `g`, then `X` is induced from the projective representation of the centralizer of `g`
on its component of degree `g` (`Published.TwistedDouble.isIso_toInduced`). Hence such a module is
known as soon as this projective representation is (`Published.TwistedDouble.isoInduced`).
-/

universe u

open CategoryTheory FurtherTheory.TwistedDouble groupCohomology RepresentationTheory
  TwistedQuantumDouble

noncomputable section

namespace Published.TwistedDouble

variable {k G : Type u} [Field k] [Group G] [Fintype G] [DecidableEq G] {ω : G × G × G → kˣ}
  {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)}

/-- If all nonzero components of `X` have degrees conjugate to `g`, then the canonical morphism to
the module induced from the component of degree `g` is an isomorphism. -/
theorem isIso_toInduced (X : RepObj ω hω) (g : G) (h : ∀ a, component X a ≠ ⊥ → IsConj g a) :
    IsIso (toInduced X g) := by
  refine isIso_of_bijective _ ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    have hv : (toInduced X g).1 v = 0 := hv
    have hx (x : G) : X.op g x v = 0 :=
      congrArg (fun F : inducedSpace ω g (stabilizerRep X g) => (F.1 x).1) hv
    rw [Submodule.mem_bot, ← X.sum_proj v]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : component X a = ⊥
    · have : X.proj a v ∈ component X a := ⟨v, rfl⟩
      rwa [ha, Submodule.mem_bot] at this
    · obtain ⟨x, rfl⟩ := isConj_iff.1 (h a ha)
      have h1 := X.op_op (x * g * x⁻¹) x g x⁻¹ v
      rw [hx, map_zero, if_pos rfl, mul_inv_cancel] at h1
      exact (smul_eq_zero.1 h1.symm).resolve_left (Units.ne_zero _)
  · intro F
    suffices hF : F ∈ LinearMap.range (toInduced X g).1 from hF
    rw [← RepObj.sum_proj _ F]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : ∃ x, a = x⁻¹ * g * x
    · obtain ⟨x, rfl⟩ := ha
      refine ⟨(((theta ω g x x⁻¹)⁻¹ : kˣ) : k) • X.op (x⁻¹ * g * x) x⁻¹ (F.1 x).1, ?_⟩
      refine ext_of_proj (x := x) ?_ (by rw [RepObj.proj_proj, if_pos rfl]) (Subtype.ext ?_)
      · refine RepObj.proj_map _ ?_
        rw [map_smul, RepObj.proj_op]
      · rw [proj_inducedModule_apply, if_pos (by group)]
        change X.op g x ((((theta ω g x x⁻¹)⁻¹ : kˣ) : k) • X.op (x⁻¹ * g * x) x⁻¹ (F.1 x).1) = _
        rw [map_smul, RepObj.op_op, if_pos (by group), smul_smul, Units.inv_mul, one_smul,
          mul_inv_cancel]
        exact mem_component.1 (F.1 x).2
    · rw [show (inducedModule g (stabilizerRep X g) hω).proj a F = 0 from
        Subtype.ext (funext fun x => by
          rw [proj_inducedModule_apply, if_neg fun e => ha ⟨x, by rw [e]; group⟩]
          rfl)]
      exact Submodule.zero_mem _

variable {g : G}
  {V : TwistedFDRep.Obj.{u, u, u} k (Subgroup.centralizer {g}) (stabilizerCocycle ω g)}

/-- A module over `D^ω G` whose nonzero components have degrees conjugate to `g`, and whose
component of degree `g` is the projective representation `V` of the centralizer of `g`, is induced
from `V`. -/
def isoInduced (X : RepObj ω hω) (h : ∀ a, component X a ≠ ⊥ → IsConj g a)
    (e : stabilizerRep X g ≅ V) : X ≅ inducedModule g V hω :=
  have := isIso_toInduced X g h
  asIso (toInduced X g) ≪≫ inducedIso hω e

/-- The value at `x` of the image of a vector under `isoInduced`: its component of degree `x⁻¹ g x`,
moved to the degree `g` by `x` and then to `V`. -/
theorem isoInduced_apply (X : RepObj ω hω) (h : ∀ a, component X a ≠ ⊥ → IsConj g a)
    (e : stabilizerRep X g ≅ V) (v : X) (x : G) :
    ((isoInduced X h e).hom.1 v : inducedModule g V hω).1 x =
      TwistedFDRep.toLinearMap e.hom (⟨X.op g x v, ⟨_, X.proj_op _ _ _⟩⟩ : component X g) :=
  rfl

end Published.TwistedDouble
