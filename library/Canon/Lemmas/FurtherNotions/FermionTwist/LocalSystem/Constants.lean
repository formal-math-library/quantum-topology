import Canon.Lemmas.Supergeometry.FunctionsSheaf.Universal
import Canon.Lemmas.Supergeometry.LocalSections
import Canon.Lemmas.Supergeometry.OpenSub
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Locally constant functions on supermanifolds

## Main definitions

* `FurtherNotions.locallyConstant U`: the locally constant functions on an open set, as functions on the
  supermanifold.
-/

open TopologicalSpace Set Filter
open scoped Topology

noncomputable section

universe u

namespace FurtherNotions

open Supermanifold ModuleSheaf

variable {T S : Supermanifold.{u}} {U W : Opens S.space}

/-- A locally constant function is constant near every point. -/
theorem exists_constant_near (g : LocallyConstant U ℝ) {s : S.space} (hs : s ∈ U) :
    ∃ (W : Opens S.space) (hW : W ≤ U), s ∈ W ∧ ∀ t : W, g ⟨t, hW t.2⟩ = g ⟨s, hs⟩ := by
  refine ⟨⟨Subtype.val '' {t : U | g t = g ⟨s, hs⟩},
    U.2.isOpenMap_subtype_val _ (g.isLocallyConstant.isOpen_fiber _)⟩, ?_, ⟨⟨s, hs⟩, rfl, rfl⟩, ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    exact t.2
  · rintro ⟨_, t, ht, rfl⟩
    exact ht

/-- A locally constant function is a function on the supermanifold. -/
theorem existsUnique_locallyConstant (g : LocallyConstant U ℝ) :
    ∃! a : (functionsSheaf S).sections U, ∀ (W : Opens S.space) (h : W ≤ U) (c : ℝ),
      (∀ t : W, g ⟨t, h t.2⟩ = c) →
        (functionsSheaf S).restrict h a = algebraMap ℝ (S.functions W) c := by
  have hr {W W' : Opens S.space} (h : W' ≤ W) (c : ℝ) : (functionsSheaf S).restrict h
      (algebraMap ℝ (S.functions W) c) = algebraMap ℝ (S.functions W') c :=
    (S.restrict h).toAlgHom.commutes c
  refine (functionsSheaf S).existsUnique_of_near (P := fun W hW a => ∀ (W' : Opens S.space)
    (h : W' ≤ W) (c : ℝ), (∀ t : W', g ⟨t, hW (h t.2)⟩ = c) →
      (functionsSheaf S).restrict h a = algebraMap ℝ (S.functions W') c)
    (fun h hW a ha W' h' c hc => ?_) (fun a ha W hW c hc => (functionsSheaf S).ext_near
      fun s hs => ?_) fun s hs => ?_
  · rw [(functionsSheaf S).restrict_restrict]
    exact ha W' _ c hc
  · obtain ⟨W', h', hs', ha'⟩ := ha s (hW hs)
    refine ⟨W ⊓ W', inf_le_left, ⟨hs, hs'⟩, ?_⟩
    have h₁ := ha' (W ⊓ W') inf_le_right c fun t => hc ⟨t, t.2.1⟩
    rw [(functionsSheaf S).restrict_restrict] at h₁ ⊢
    exact h₁.trans (hr _ c).symm
  · obtain ⟨W, hW, hs', hg⟩ := exists_constant_near g hs
    refine ⟨W, hW, hs', ⟨algebraMap ℝ (S.functions W) (g ⟨s, hs⟩),
      fun W' h c hc => (functionsSheaf S).ext_near fun t ht => ⟨W', le_rfl, ht, ?_⟩⟩,
      fun W' h a b ha hb => ?_⟩
    · rw [← hc ⟨t, ht⟩, hg ⟨t, h ht⟩, hr]
    · have h₁ := ha W' le_rfl _ fun t => hg ⟨t, h t.2⟩
      have h₂ := hb W' le_rfl _ fun t => hg ⟨t, h t.2⟩
      rw [(functionsSheaf S).restrict_refl] at h₁ h₂
      exact h₁.trans h₂.symm

theorem eq_of_constant_near {g : LocallyConstant U ℝ} {a b : (functionsSheaf S).sections U}
    (ha : ∀ (W : Opens S.space) (h : W ≤ U) (c : ℝ), (∀ t : W, g ⟨t, h t.2⟩ = c) →
      (functionsSheaf S).restrict h a = algebraMap ℝ (S.functions W) c)
    (hb : ∀ s ∈ U, ∃ (W : Opens S.space) (h : W ≤ U), s ∈ W ∧ ∃ c : ℝ, (∀ t : W, g ⟨t, h t.2⟩ = c) ∧
      (functionsSheaf S).restrict h b = algebraMap ℝ (S.functions W) c) : b = a :=
  (functionsSheaf S).ext_near fun s hs => by
    obtain ⟨W, h, hs, c, hc, e⟩ := hb s hs
    exact ⟨W, h, hs, e.trans (ha W h c hc).symm⟩

variable (U) in
/-- The locally constant functions on an open set, as functions on the supermanifold. -/
def locallyConstant : LocallyConstant U ℝ →ₗ[ℝ] (functionsSheaf S).sections U where
  toFun g := (existsUnique_locallyConstant g).choose
  map_add' g g' := (eq_of_constant_near (existsUnique_locallyConstant _).choose_spec.1
    fun s hs => by
      obtain ⟨W, h, hs', hg⟩ := exists_constant_near g hs
      obtain ⟨W', h', hs'', hg'⟩ := exists_constant_near g' hs
      refine ⟨W ⊓ W', inf_le_left.trans h, ⟨hs', hs''⟩, _, fun t => congrArg₂ (· + ·)
        (hg ⟨t, t.2.1⟩) (hg' ⟨t, t.2.2⟩), (map_add _ _ _).trans (Eq.trans ?_ (map_add _ _ _).symm)⟩
      exact congrArg₂ (· + ·) ((existsUnique_locallyConstant g).choose_spec.1 _ _ _
        fun t => hg ⟨t, t.2.1⟩) ((existsUnique_locallyConstant g').choose_spec.1 _ _ _
          fun t => hg' ⟨t, t.2.2⟩)).symm
  map_smul' c g := (eq_of_constant_near (existsUnique_locallyConstant _).choose_spec.1
    fun s hs => by
      obtain ⟨W, h, hs', hg⟩ := exists_constant_near g hs
      refine ⟨W, h, hs', _, fun t => congrArg (c • ·) (hg t), ?_⟩
      rw [map_smul, (existsUnique_locallyConstant g).choose_spec.1 _ _ _ hg]
      exact ((Algebra.linearMap ℝ (S.functions W)).map_smul c _).symm).symm

theorem restrict_locallyConstant_eq (h : W ≤ U) {g : LocallyConstant U ℝ} {c : ℝ}
    (hc : ∀ t : W, g ⟨t, h t.2⟩ = c) :
    (functionsSheaf S).restrict h (locallyConstant U g) = algebraMap ℝ (S.functions W) c :=
  (existsUnique_locallyConstant g).choose_spec.1 W h c hc

theorem locallyConstant_eq {g : LocallyConstant U ℝ} {c : ℝ} (hc : ∀ t, g t = c) :
    locallyConstant U g = algebraMap ℝ (S.functions U) c :=
  ((functionsSheaf S).restrict_refl U _).symm.trans (restrict_locallyConstant_eq le_rfl hc)

theorem restrict_locallyConstant (h : W ≤ U) (g : LocallyConstant U ℝ) :
    (functionsSheaf S).restrict h (locallyConstant U g) =
      locallyConstant W (g.comap ⟨_, continuous_inclusion h⟩) :=
  eq_of_constant_near (existsUnique_locallyConstant _).choose_spec.1 fun s hs => by
    obtain ⟨V, hV, hs', hg⟩ := exists_constant_near g (h hs)
    refine ⟨W ⊓ V, inf_le_left, ⟨hs, hs'⟩, _, fun t => hg ⟨t, t.2.2⟩, ?_⟩
    rw [(functionsSheaf S).restrict_restrict]
    exact restrict_locallyConstant_eq _ fun t => hg ⟨t, t.2.2⟩

theorem parity_locallyConstant (g : LocallyConstant U ℝ) :
    (functionsSheaf S).parity U (locallyConstant U g) = locallyConstant U g :=
  eq_of_constant_near (existsUnique_locallyConstant _).choose_spec.1 fun s hs => by
    obtain ⟨V, hV, hs', hg⟩ := exists_constant_near g hs
    refine ⟨V, hV, hs', _, hg, ?_⟩
    rw [(functionsSheaf S).restrict_parity, restrict_locallyConstant_eq hV hg]
    exact (S.functions V).parity.commutes _

end FurtherNotions

end
