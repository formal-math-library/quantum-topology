/-
Existence of contractions.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Pairs
import Canon.Lemmas.InvariantTheory.Comodule.Residual

/-!
# Existence of contractions

The pair invariants modulo the radical of the moment ideal carry the bracket, the actions of the
remaining factors and their comoment maps.  They are reduced, and of finite type when the
algebra is one.

## Main results

* `GarsideBaxter.MooreTachikawa.exists_isContraction`: the contraction exists.
* `GarsideBaxter.MooreTachikawa.IsContraction.isReduced`: it is reduced.
* `GarsideBaxter.MooreTachikawa.IsContraction.finiteType`: it is of finite type.
-/

noncomputable section

open TensorProduct RightComodule

namespace GarsideBaxter.MooreTachikawa

section Subquotient

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
  {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]

/-- A Hamiltonian action induces one on a stable subquotient with the induced bracket. -/
theorem exists_subquotientAction (a : HamiltonianAction P G) (S : Subalgebra ℂ A)
    (hS : ∀ g, ∀ x ∈ S, a.act g x ∈ S) (hbr : ∀ x y : S, P.bracket (x : A) y ∈ S) 
    (hn : ∀ ξ, a.comoment ξ ∈ S) (K : Ideal S)
    (hK : ∀ g, ∀ x : S, x ∈ K → ⟨a.act g x, hS g x x.2⟩ ∈ K) (Q : PoissonAlgebra ℂ (S ⧸ K))
    (hQ : ∀ x y : S, ∀ r : S, (r : A) = P.bracket x y →
      Q.bracket (Ideal.Quotient.mk K x) (Ideal.Quotient.mk K y) = Ideal.Quotient.mk K r) :
    ∃ c : HamiltonianAction Q G,
      (∀ g x, c.act g (Ideal.Quotient.mk K x) = Ideal.Quotient.mk K ⟨a.act g x, hS g x x.2⟩) ∧
      ∀ ξ, c.comoment ξ = Ideal.Quotient.mk K ⟨a.comoment ξ, hn ξ⟩ := by
  have hst : a.coaction.IsStable (Subalgebra.toSubmodule S) :=
    isStable_of_forall_point fun g x hx ↦ a.act_eq_reynolds g x ▸ hS g x hx
  let R := a.isAlgebraCoaction.restrict S hst
  have hR := a.isAlgebraCoaction.isAlgebraCoaction_restrict S hst
  have hRp : ∀ (φ : G.functions →ₗ[ℂ] ℂ) (x : S),
      ((R.reynolds φ x : S) : A) = a.coaction.reynolds φ x := fun φ x ↦
    (a.isAlgebraCoaction.isEquivariant_val S hst).reynolds_apply φ x
  have hRact : ∀ (g : G.Point) (x : S),
      R.reynolds g.toLinearMap x = ⟨a.act g x, hS g x x.2⟩ := fun g x ↦
    Subtype.ext ((hRp _ x).trans (a.act_eq_reynolds g x).symm)
  have hKs : R.IsStable (K.restrictScalars ℂ) :=
    isStable_of_forall_point fun g x hx ↦ by rw [hRact]; exact hK g x hx
  let T := hR.quotient K hKs
  have hT : ∀ (φ : G.functions →ₗ[ℂ] ℂ) (x : S),
      T.reynolds φ (Ideal.Quotient.mk K x) = Ideal.Quotient.mk K (R.reynolds φ x) := fun φ x ↦
    ((hR.isEquivariant_mk K hKs).reynolds_apply φ x).symm
  let n : G.LieAlg →ₗ[ℂ] S ⧸ K := (Ideal.Quotient.mkₐ ℂ K).toLinearMap ∘ₗ
    a.comoment.codRestrict (Subalgebra.toSubmodule S) hn
  refine ⟨⟨T, (hR.isAlgebraCoaction_quotient K hKs).coact_one,
    (hR.isAlgebraCoaction_quotient K hKs).coact_mul, fun g u v ↦ ?_, n, fun ξ η ↦ ?_,
    fun g ξ ↦ ?_, fun ξ u ↦ ?_⟩, fun g x ↦ ?_, fun ξ ↦ rfl⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
    change T.reynolds g.toLinearMap _ =
      Q.bracket (T.reynolds g.toLinearMap _) (T.reynolds g.toLinearMap _)
    rw [hQ x y ⟨_, hbr x y⟩ rfl, hT, hT, hT, hRact, hRact, hRact]
    exact (hQ _ _ _ (a.act_bracket_apply g x y)).symm
  · exact (hQ ⟨_, hn ξ⟩ ⟨_, hn η⟩ ⟨_, hn ⁅ξ, η⁆⟩ (a.comoment_lie ξ η)).symm
  · refine (hT _ _).trans ((congrArg _ (hRact g ⟨_, hn ξ⟩)).trans ?_)
    exact congrArg _ (Subtype.ext (a.act_comoment_adjoint g ξ))
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact (hQ ⟨_, hn ξ⟩ x _ ((hRp _ x).trans
      (a.bracket_comoment_eq_infinitesimal ξ x).symm)).trans (hT _ x).symm
  · exact (HamiltonianAction.act_eq_reynolds _ g _).trans
      ((hT _ x).trans (congrArg _ (hRact g x)))

end Subquotient

variable {G : ComplexAlgebraicGroup} {α β κ : Type} {X : HamiltonianAlgebra fun _ : α ↦ G}
  {i j : κ → α} {e : β → α} {Z : HamiltonianAlgebra fun _ : β ↦ G}

/-- The remaining factors are none of those of the pairs. -/
theorem leg_ne (he : Function.Injective (Sum.elim e (Sum.elim i j))) (b : β) (k : κ) :
    e b ≠ i k ∧ e b ≠ j k :=
  ⟨he.ne (Sum.inl_ne_inr (a := b) (b := Sum.inl k)),
    he.ne (Sum.inl_ne_inr (a := b) (b := Sum.inr k))⟩

/-- The pairs are disjoint. -/
theorem injective_pairs (he : Function.Injective (Sum.elim e (Sum.elim i j))) :
    Function.Injective (Sum.elim i j) :=
  he.comp Sum.inr_injective

/-- A contraction of a finitely generated algebra is finitely generated. -/
theorem IsContraction.finiteType [Finite κ] [Algebra.Smooth ℂ G.functions]
    [Algebra.FiniteType ℂ X.carrier] {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    (hij : Function.Injective (Sum.elim i j)) (hZ : IsContraction X i j e Z) :
    Algebra.FiniteType ℂ Z.carrier :=
  haveI := (Subalgebra.fg_iff_finiteType _).mp (fg_pairInvariants (X := X) hμ hij)
  let ⟨π, hπ⟩ := hZ
  Algebra.FiniteType.of_surjective π hπ.isInvariantQuotient.1

/-- A contraction is reduced. -/
theorem IsContraction.isReduced (hZ : IsContraction X i j e Z) : IsReduced Z.carrier := by
  obtain ⟨π, hπ⟩ := hZ
  refine ⟨fun z ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hπ.isInvariantQuotient.1 z
  rw [← map_pow, hπ.isInvariantQuotient.2] at hn
  exact (hπ.isInvariantQuotient.2 x).mpr ((pairIdeal X i j).radical_isRadical ⟨n, hn⟩)

/-- A contraction exists. -/
theorem exists_isContraction [Algebra.Smooth ℂ G.functions]
    (he : Function.Injective (Sum.elim e (Sum.elim i j))) :
    ∃ Z, IsContraction X i j e Z := by
  have hij := injective_pairs he
  let S := pairInvariants X i j
  let K : Ideal S := (pairIdeal X i j).radical.comap S.val
  let π : S →ₐ[ℂ] S ⧸ K := Ideal.Quotient.mkₐ ℂ K
  have hπ : ∀ x : S, π x = 0 ↔ (x : X.carrier) ∈ (pairIdeal X i j).radical := fun x ↦
    Ideal.Quotient.eq_zero_iff_mem
  have hbr : ∀ x y : S, X.poisson.bracket (x : X.carrier) y ∈ S := fun x y ↦
    bracket_mem_pairInvariants x.2 y.2
  obtain ⟨Q, hQ⟩ := X.poisson.exists_mapOfSurjective S (fun a ha b hb ↦ hbr ⟨a, ha⟩ ⟨b, hb⟩) π
    Ideal.Quotient.mk_surjective fun a b hb ↦
      (hπ _).mpr (bracket_mem_radical hij a.2 ((hπ b).mp hb))
  have hQ' : ∀ x y r : S, (r : X.carrier) = X.poisson.bracket x y →
      Q.bracket (Ideal.Quotient.mk K x) (Ideal.Quotient.mk K y) = Ideal.Quotient.mk K r :=
    fun x y r hr ↦ (hQ x y).trans (congrArg π (Subtype.ext hr.symm))
  have hc := fun b ↦ exists_subquotientAction (X.action (e b)) S
    (fun g x hx ↦ act_mem_pairInvariants (leg_ne he b) g hx) hbr
    (comoment_mem_pairInvariants (leg_ne he b)) K
    (fun g x hx ↦ act_mem_radical (leg_ne he b) g hx) Q hQ'
  choose c hc hn using hc
  have heb : Function.Injective e := he.comp Sum.inl_injective
  refine ⟨{
    carrier := S ⧸ K
    poisson := Q
    action := c
    act_comm := fun b b' hb g h u ↦ ?_
    act_comoment := fun b b' hb g ξ ↦ ?_ }, π, ⟨Ideal.Quotient.mk_surjective, hπ⟩,
      fun x y ↦ ⟨⟨_, hbr x y⟩, rfl, (hQ x y).symm⟩,
      fun b g x ↦ ⟨_, rfl, (hc b g x).symm⟩, fun b ξ ↦ ⟨_, rfl, (hn b ξ).symm⟩⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [hc, hc, hc, hc]
    exact congrArg _ (Subtype.ext (X.act_comm _ _ (heb.ne hb) g h x))
  · rw [hn, hc]
    exact congrArg _ (Subtype.ext (X.act_comoment _ _ (heb.ne hb) g ξ))

end GarsideBaxter.MooreTachikawa
