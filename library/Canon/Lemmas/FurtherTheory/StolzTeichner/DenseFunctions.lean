import Canon.Lemmas.FurtherTheory.StolzTeichner.FamilyMaps
import Canon.Lemmas.FurtherTheory.StolzTeichner.GlobalFunctions
import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalSections
import Canon.Lemmas.FurtherTheory.StolzTeichner.UnitFamily

/-!
# Families with dense values in the functions

A set of functions with the constant one in its closure has an invertible element near every point.
Hence an injective map from a family to the functions is an isomorphism if its values are dense.

## Main results

* `FurtherTheory.CSManifold.continuous_algebraMapInv_eval`: the value at a point is continuous.
* `FurtherTheory.ModuleSheaf.exists_inverse_of_mem_closure`: the isomorphism.
-/

open TopologicalSpace Set
open scoped Topology

noncomputable section

universe u

namespace FurtherTheory

namespace CSManifold

variable {S : CSManifold.{u}} {U : Opens S.space}

/-- The value of functions at a point is continuous. -/
theorem continuous_algebraMapInv_eval (t : S.Trivialization S.evenDim S.oddDim) {x : S.space}
    (hx : x ∈ t.domain) (hxU : x ∈ U) : Continuous[S.functionsTopology U, _]
      fun a : S.functions U => ExteriorAlgebra.algebraMapInv (t.eval hx hxU a) := by
  let := S.functionsTopology U
  have e : ∀ a : S.functions U, ExteriorAlgebra.algebraMapInv (t.eval hx hxU a) =
      ∑ s, jet U (t, s, []) a (t.point hx hxU) *
        ExteriorAlgebra.algebraMapInv (grassmannBasis S.oddDim s) := fun a => by
    conv_lhs => rw [← (grassmannBasis _).sum_repr (t.eval hx hxU a), map_sum]
    exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  simp_rw [e]
  exact continuous_finsetSum _ fun s _ =>
    ((continuous_eval_const (t.point hx hxU)).comp (continuous_jet (t, s, []))).mul_const _

/-- If the constant one is a limit of functions in a set, then near every point some function in the
set is invertible. -/
theorem exists_isUnit_of_mem_closure {R : Set (S.functions U)}
    (h : 1 ∈ @closure _ (S.functionsTopology U) R) {x : S.space} (hx : x ∈ U) :
    ∃ a ∈ R, ∃ (V : Opens S.space) (hV : V ≤ U), x ∈ V ∧ IsUnit (S.restrict hV a) := by
  obtain ⟨t, ht⟩ := S.locallyTrivial x
  let := S.functionsTopology U
  obtain ⟨a, ha, haR⟩ := mem_closure_iff.1 h _
    (isOpen_ne.preimage (continuous_algebraMapInv_eval t ht hx)) (by simp : _ ≠ (0 : ℂ))
  exact ⟨a, haR, ((hasValue_iff t ht hx).2 rfl).exists_isUnit ha⟩

end CSManifold

namespace ModuleSheaf

open CSManifold

variable {S : CSManifold.{u}} {V : ModuleSheaf S}

/-- A bilinear map that sends functions to functions multiplies them by functions. -/
theorem Bilinear.app_eq_mul (b : Bilinear V (functionsSheaf S) (functionsSheaf S))
    {U : Opens S.space} (v : V.sections U) :
    b.app U v = (mulBilinear S).app U (b.app U v (1 : S.functions U)) := by
  refine LinearMap.ext fun (c : S.functions U) => ?_
  obtain ⟨c₀, c₁, h₀, h₁, rfl⟩ := exists_even_add_odd _ c
  let r : S.functions U := b.app U v (1 : S.functions U)
  have e₀ : b.app U v c₀ = r * c₀ := (congrArg (b.app U v) (mul_one c₀).symm).trans <|
    (b.app_smul_right_even U c₀ v (1 : S.functions U) h₀).trans ((S.functions U).even_comm c₀ r h₀)
  have e₁ : b.app U v c₁ = r * c₁ := (congrArg (b.app U v) (mul_one c₁).symm).trans <|
    (b.app_smul_right_odd U c₁ v (1 : S.functions U) h₁).trans <| by
      have h : (S.functions U).parity r = b.app U (V.parity U v) (1 : S.functions U) :=
        (b.app_parity U v (1 : S.functions U)).trans
          (congrArg (b.app U (V.parity U v)) (map_one (S.functions U).parity))
      refine (congrArg (c₁ * ·) h.symm).trans ?_
      exact ((S.functions U).odd_comm c₁ _ h₁).trans (by rw [(S.functions U).parity_parity])
  exact (map_add (b.app U v) c₀ c₁).trans ((congrArg₂ (· + ·) e₀ e₁).trans (mul_add r c₀ c₁).symm)

/-- An injective map from a family to the functions is an isomorphism if the constant one is a limit
of its values. -/
theorem exists_inverse_of_mem_closure (L : Hom (.id S) V (functionsSheaf S))
    (hL : ∀ U, Function.Injective (L.app U))
    (h : (1 : S.functions ⊤) ∈ @closure _ (S.functionsTopology ⊤) (range (L.app ⊤))) :
    ∃ K : Hom (.id S) (functionsSheaf S) V, K.comp L = .id V ∧ L.comp K = .id _ := by
  have hv : ∃! v : V.sections ⊤, L.app ⊤ v = (1 : S.functions ⊤) := by
    refine V.existsUnique_of_near (P := fun W _ v => L.app W v = (1 : S.functions W))
      (fun h _ v hv => ?_) (fun v hv => ?_) fun x hx => ?_
    · exact (L.natural h v).trans ((congrArg (S.restrict h) hv).trans
        (map_one (S.restrict h).toAlgHom))
    · refine eq_of_locally_eq fun x hx => ?_
      obtain ⟨W, hW, hxW, e⟩ := hv x hx
      exact ⟨W, hW, hxW,
        (L.natural hW v).symm.trans (e.trans (map_one (S.restrict hW).toAlgHom).symm)⟩
    · obtain ⟨_, ⟨y, rfl⟩, W, hW, hxW, hu⟩ := exists_isUnit_of_mem_closure h hx
      obtain ⟨u, hu⟩ := hu
      refine ⟨W, hW, hxW, ⟨(↑u⁻¹ : S.functions W) • V.restrict hW y, ?_⟩,
        fun W' _ v w hv hw => hL W' (hv.trans hw.symm)⟩
      refine (L.app_smul W _ _).trans ((congrArg ((↑u⁻¹ : S.functions W) * ·)
        ((L.natural hW y).trans hu.symm)).trans u.inv_mul)
  obtain ⟨v, hv, -⟩ := hv
  have hp : V.parity ⊤ v = v := hL ⊤ <| (L.app_parity ⊤ v).trans <|
    (congrArg (S.functions ⊤).parity hv).trans ((map_one (S.functions ⊤).parity).trans hv.symm)
  have e : ∀ U (a : S.functions U), L.app U ((smulHom V v hp).app U a) = a := fun U a =>
    (L.app_smul U a _).trans ((congrArg (a * ·) ((L.natural le_top v).trans
      ((congrArg (S.restrict le_top) hv).trans (map_one (S.restrict le_top).toAlgHom)))).trans
        (mul_one a))
  exact ⟨smulHom V v hp, Hom.ext_app fun U x => hL U (e U _), Hom.ext_app e⟩

end ModuleSheaf

end FurtherTheory

end
