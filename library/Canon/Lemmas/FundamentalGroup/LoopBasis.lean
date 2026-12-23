/-
Bases of abelianised fundamental groups made of classes of free loops: change of base point and
passage to an open and closed subspace.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Bases of the abelianised fundamental group by classes of free loops

The first homology of a space with several path components is the sum of the abelianised
fundamental groups of the components.  A family of free loops `a i` gives a basis of it when, at
every base point `x₀`, the loops that can be joined to `x₀` have classes forming a basis of the
abelianised fundamental group at `x₀`.  This file relates that condition to a basis at one base
point of a path-connected space, and computes the fundamental group at a point of a subspace that
is open and closed.

## Main results

* `FundamentalGroup.exists_basis_joined_of_basis`, `FundamentalGroup.exists_basis_of_basis_joined`:
  in a path-connected space, a basis at one base point indexed by all the loops is the same as a
  basis at every base point indexed by the loops joined to it.
* `FundamentalGroup.joined_mem_of_isClopen`: a path does not leave an open and closed set.
* `FundamentalGroup.map_bijective_of_isClopen_range`: an embedding with open and closed range
  induces a bijection of fundamental groups.
* `FundamentalGroup.exists_basis_of_bijective`: a continuous map that is bijective on fundamental
  groups carries a basis made of classes of free loops to such a basis.
-/

open Set

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In a path-connected space, a basis of the abelianised fundamental group at one base point
made of the classes of the free loops `a i` gives, at every base point `x₀`, a basis made of the
classes of the loops joined to `x₀`, which are all of them. -/
theorem exists_basis_joined_of_basis [PathConnectedSpace X] {x₁ : X} {r : ℕ}
    (a : Fin r → C(Circle, X))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup X x₁))))
    (hb : ∀ i, ∃ g : FundamentalGroup X x₁, RepresentsLoop g (a i) ∧
      b i = Additive.ofMul (Abelianization.of g)) (x₀ : X) :
    ∃ b' : Module.Basis {i // Joined x₀ (a i 1)} ℤ
        (Additive (Abelianization (FundamentalGroup X x₀))),
      ∀ i, ∃ g : FundamentalGroup X x₀, RepresentsLoop g (a i.1) ∧
        b' i = Additive.ofMul (Abelianization.of g) := by
  let p : Path x₁ x₀ := PathConnectedSpace.somePath x₁ x₀
  let A : Additive (Abelianization (FundamentalGroup X x₁)) ≃+
      Additive (Abelianization (FundamentalGroup X x₀)) :=
    MulEquiv.toAdditive (fundamentalGroupMulEquivOfPath p).abelianizationCongr
  let e : {i // Joined x₀ (a i 1)} ≃ Fin r :=
    Equiv.subtypeUnivEquiv fun i => PathConnectedSpace.joined x₀ (a i 1)
  refine ⟨(b.map A.toIntLinearEquiv).reindex e.symm, fun i => ?_⟩
  obtain ⟨g, hg, hbg⟩ := hb i.1
  refine ⟨fundamentalGroupMulEquivOfPath p g, (representsLoop_mulEquivOfPath_iff p).2 hg, ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Equiv.symm_symm]
  show A (b i.1) = _
  rw [hbg]
  simp [A]

/-- In a path-connected space, a basis of the abelianised fundamental group at a base point `x₀`
made of the classes of the free loops `a i` joined to `x₀` is a basis made of the classes of all
the loops. -/
theorem exists_basis_of_basis_joined [PathConnectedSpace X] {x₀ : X} {r : ℕ}
    (a : Fin r → C(Circle, X))
    (b : Module.Basis {i // Joined x₀ (a i 1)} ℤ
      (Additive (Abelianization (FundamentalGroup X x₀))))
    (hb : ∀ i, ∃ g : FundamentalGroup X x₀, RepresentsLoop g (a i.1) ∧
      b i = Additive.ofMul (Abelianization.of g)) :
    ∃ b' : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup X x₀))),
      ∀ i, ∃ g : FundamentalGroup X x₀, RepresentsLoop g (a i) ∧
        b' i = Additive.ofMul (Abelianization.of g) := by
  let e : {i // Joined x₀ (a i 1)} ≃ Fin r :=
    Equiv.subtypeUnivEquiv fun i => PathConnectedSpace.joined x₀ (a i 1)
  refine ⟨b.reindex e, fun i => ?_⟩
  obtain ⟨g, hg, hbg⟩ := hb (e.symm i)
  exact ⟨g, hg, by rw [Module.Basis.reindex_apply, hbg]⟩

/-- A path that starts in an open and closed set ends in it. -/
theorem joined_mem_of_isClopen {A : Set X} (hA : IsClopen A) {x y : X} (h : Joined x y)
    (hx : x ∈ A) : y ∈ A := by
  obtain ⟨γ⟩ := h
  have hsub : range γ ⊆ A :=
    (isPreconnected_range γ.continuous).subset_isClopen hA ⟨x, ⟨0, γ.source⟩, hx⟩
  exact hsub ⟨1, γ.target⟩

/-- The retraction of a space onto an open and closed subspace that sends the complement to a
chosen point. -/
noncomputable def clopenRetraction {A : Set X} (hA : IsClopen A) (x₀ : A) : C(X, A) where
  toFun x := open Classical in if h : x ∈ A then ⟨x, h⟩ else x₀
  continuous_toFun := by
    classical
    refine Topology.IsEmbedding.subtypeVal.continuous_iff.2 ?_
    have h : (Subtype.val ∘ fun x : X => if h : x ∈ A then (⟨x, h⟩ : A) else x₀) =
        A.piecewise id fun _ => (x₀ : X) := by
      funext x
      by_cases hx : x ∈ A <;> simp [hx]
    rw [h]
    exact Continuous.piecewise (by simp [hA.frontier_eq]) continuous_id continuous_const

/-- The retraction onto an open and closed subspace fixes its points. -/
theorem clopenRetraction_apply_coe {A : Set X} (hA : IsClopen A) (x₀ x : A) :
    clopenRetraction hA x₀ x = x := by
  simp [clopenRetraction]

/-- The inclusion of an open and closed subspace induces a bijection of fundamental groups. -/
theorem map_subtypeVal_bijective_of_isClopen {A : Set X} (hA : IsClopen A) (x₀ : A) :
    Function.Bijective (map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) x₀) := by
  refine ⟨map_injective_of_comp_eq_id _ (clopenRetraction hA x₀) ?_ x₀, fun p => ?_⟩
  · ext x
    simp [clopenRetraction_apply_coe]
  · induction p using Quotient.inductionOn with
    | _ γ =>
      have hsub : range γ ⊆ A :=
        (isPreconnected_range γ.continuous).subset_isClopen hA ⟨x₀, ⟨0, γ.source⟩, x₀.2⟩
      let γ' : Path x₀ x₀ :=
        { toFun := fun t => ⟨γ t, hsub ⟨t, rfl⟩⟩
          continuous_toFun := γ.continuous.subtype_mk _
          source' := Subtype.ext γ.source
          target' := Subtype.ext γ.target }
      exact ⟨Quotient.mk _ γ', rfl⟩

/-- An embedding whose range is open and closed induces a bijection of fundamental groups. -/
theorem map_bijective_of_isClopen_range (j : C(Y, X)) (hj : Topology.IsEmbedding j)
    (hr : IsClopen (range j)) (y₀ : Y) : Function.Bijective (map j y₀) := by
  let e : Y ≃ₜ range j := hj.toHomeomorph
  let ec : C(Y, range j) := (e : C(Y, range j))
  have h1 : Function.Bijective (map ec y₀) := map_homeomorph_bijective e y₀
  have h2 := map_subtypeVal_bijective_of_isClopen hr (ec y₀)
  have h3 : ∀ p, map j y₀ p =
      map (⟨Subtype.val, continuous_subtype_val⟩ : C(range j, X)) (ec y₀) (map ec y₀ p) := by
    intro p
    induction p using Quotient.inductionOn with
    | _ l => rfl
  constructor
  · intro p q hpq
    rw [h3, h3] at hpq
    exact h1.1 (h2.1 hpq)
  · intro p
    obtain ⟨q, hq⟩ := h2.2 p
    obtain ⟨q', rfl⟩ := h1.2 q
    exact ⟨q', (h3 q').trans hq⟩

/-- A continuous map that induces a bijection of fundamental groups carries a basis of the
abelianised fundamental group whose elements are the classes of given free loops to a basis
whose elements are the classes of the image loops. -/
theorem exists_basis_of_bijective (f : C(Y, X)) {y₀ : Y} (hf : Function.Bijective (map f y₀))
    {ι : Type*} (b : Module.Basis ι ℤ (Additive (Abelianization (FundamentalGroup Y y₀))))
    (a : ι → C(Circle, Y))
    (hb : ∀ i, ∃ g : FundamentalGroup Y y₀, RepresentsLoop g (a i) ∧
      b i = Additive.ofMul (Abelianization.of g)) :
    ∃ b' : Module.Basis ι ℤ (Additive (Abelianization (FundamentalGroup X (f y₀)))),
      ∀ i, ∃ g : FundamentalGroup X (f y₀),
        RepresentsLoop g (f.comp (a i)) ∧ b' i = Additive.ofMul (Abelianization.of g) := by
  let M : FundamentalGroup Y y₀ ≃* FundamentalGroup X (f y₀) := MulEquiv.ofBijective (map f y₀) hf
  let A : Additive (Abelianization (FundamentalGroup Y y₀)) ≃+
      Additive (Abelianization (FundamentalGroup X (f y₀))) :=
    MulEquiv.toAdditive M.abelianizationCongr
  refine ⟨b.map A.toIntLinearEquiv, fun i => ?_⟩
  obtain ⟨g, hg, hbg⟩ := hb i
  refine ⟨map f y₀ g, hg.map f, ?_⟩
  rw [Module.Basis.map_apply, hbg]
  show A (Additive.ofMul (Abelianization.of g)) = _
  simp [A, M]

/-- If a continuous map induces a bijection of fundamental groups at `y₀` and the fundamental
group of its source is trivial there, the abelianised fundamental group of the target at the
image point is trivial. -/
theorem subsingleton_abelianization_of_bijective (f : C(Y, X)) {y₀ : Y}
    (hf : Function.Bijective (map f y₀)) [Subsingleton (FundamentalGroup Y y₀)] :
    Subsingleton (Additive (Abelianization (FundamentalGroup X (f y₀)))) := by
  have h1 : Subsingleton (FundamentalGroup X (f y₀)) :=
    ⟨fun p q => by
      obtain ⟨p', rfl⟩ := hf.2 p
      obtain ⟨q', rfl⟩ := hf.2 q
      rw [Subsingleton.elim p' q']⟩
  have h2 : Subsingleton (Abelianization (FundamentalGroup X (f y₀))) :=
    ⟨fun p q => by
      obtain ⟨p', rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨q', rfl⟩ := QuotientGroup.mk_surjective q
      rw [Subsingleton.elim p' q']⟩
  exact ⟨fun p q => h2.elim p q⟩

end FundamentalGroup
