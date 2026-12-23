/-
The parametrization of the simple modules over the twisted quantum double of a finite group.
-/
import Canon.Published.TwistedDouble.SimpleLabel

/-!
# The parametrization of the simple modules over the twisted quantum double

Every simple module over `D^ω G` is induced from an irreducible projective representation of the
centralizer of a representative of a conjugacy class, and both are unique
(`Published.TwistedDouble.SimpleLabel.simpleClass_bijective`).
-/

universe u

open CategoryTheory groupCohomology RepresentationTheory TwistedQuantumDouble

namespace Published.TwistedDouble

variable {k G : Type u} [Field k] [Group G] [Fintype G] [DecidableEq G] {ω : G × G × G → kˣ}
  {r : {r : ConjClasses G → G // ∀ c, ConjClasses.mk (r c) = c}}

/-- The simple module with the label of a simple projective representation `V` is induced from `V`. -/
theorem SimpleLabel.simpleClass_mk (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c))
    (c : ConjClasses G) (V : TwistedFDRep.Obj.{u, u, u} k (Subgroup.centralizer {r.1 c})
      (stabilizerCocycle ω (r.1 c))) [Simple V] [Simple (inducedModule (r.1 c) V hω)] :
    SimpleLabel.simpleClass (r := r) hω ⟨c, TensorCat.SimpleClass.mk V⟩ =
      TensorCat.SimpleClass.mk (inducedModule (r.1 c) V hω) :=
  rfl

/-- Every simple module over `D^ω G` has exactly one label, up to isomorphism. -/
theorem SimpleLabel.simpleClass_bijective
    (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) :
    Function.Bijective (SimpleLabel.simpleClass (r := r) hω) := by
  constructor
  · rintro ⟨c, a⟩ ⟨c', a'⟩ h
    obtain ⟨⟨V, hV⟩, rfl⟩ := a.exists_rep
    obtain ⟨⟨V', hV'⟩, rfl⟩ := a'.exists_rep
    obtain ⟨f⟩ : Nonempty (inducedModule (r.1 c) V hω ≅ inducedModule (r.1 c') V' hω) :=
      Quotient.exact (s := TensorCat.simpleSetoid (RepObj ω hω)) h
    have := ((simple_projective_iff (X := V)).1 hV).1
    have hc : c' = c := by
      rw [← r.2 c, ← r.2 c', ConjClasses.mk_eq_mk_iff_isConj]
      exact isConj_of_iso f
    subst hc
    exact congrArg (Sigma.mk c') (Quotient.sound (nonempty_inducedModule_iso_iff.1 ⟨f⟩))
  · intro b
    obtain ⟨⟨X, hX⟩, rfl⟩ := b.exists_rep
    have := ((simple_module_iff (X := X)).1 hX).1
    obtain ⟨h, hh⟩ := exists_component_ne_bot X
    obtain ⟨x, hx⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (r.2 (ConjClasses.mk h)).symm)
    have hg := hx ▸ component_conj_ne_bot x hh
    obtain ⟨f⟩ := nonempty_iso_inducedModule X hg
    exact ⟨⟨ConjClasses.mk h, @TensorCat.SimpleClass.mk _ _ _ _ (simple_stabilizerRep X hg)⟩,
      Quotient.sound (s := TensorCat.simpleSetoid (RepObj ω hω)) ⟨f.symm⟩⟩

variable (r) in
/-- The bijection between the labels and the isomorphism classes of simple modules over `D^ω G`. -/
noncomputable def simpleLabelEquiv (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) :
    SimpleLabel ω r ≃ TensorCat.SimpleClass (RepObj ω hω) :=
  Equiv.ofBijective (SimpleLabel.simpleClass hω) (SimpleLabel.simpleClass_bijective hω)

end Published.TwistedDouble
