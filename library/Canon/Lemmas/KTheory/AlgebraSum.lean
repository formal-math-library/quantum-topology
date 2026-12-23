import Canon.Lemmas.KTheory.DifferenceClass

/-!
# Sums of bundles of modules over a bundle of algebras

Any two graded bundles of modules over a bundle of graded algebras have a direct sum, with all
structure componentwise, and it is unique up to isomorphism.

## Main definitions

* `KTheory.GradedTwistedBundle.moduleSum Q R`: the direct sum.

## Main results

* `KTheory.GradedTwistedBundle.exists_isDirectSum_iff`: existence and uniqueness of direct sums.
-/

noncomputable section

open Bundle Topology

namespace KTheory.GradedTwistedBundle

variable {τ : EquivariantTwist} {A : AlgebraTwist τ}

/-- The direct sum of two bundles of graded modules, with all structure componentwise. -/
def moduleSum (Q R : GradedTwistedBundle τ A) : GradedTwistedBundle τ A where
  toTwistedBundle := Q.toTwistedBundle.sum R.toTwistedBundle
  grading := Q.grading.sum R.grading
  moduleStructure :=
    { smul := fun x => AlgHom.ofLinearMap
        { toFun := fun a => (Q.moduleStructure.smul x a).prodMap (R.moduleStructure.smul x a)
          map_add' := fun a b => LinearMap.ext fun v => Prod.ext
            (LinearMap.congr_fun (map_add (Q.moduleStructure.smul x) a b) v.1)
            (LinearMap.congr_fun (map_add (R.moduleStructure.smul x) a b) v.2)
          map_smul' := fun c a => LinearMap.ext fun v => Prod.ext
            (LinearMap.congr_fun (map_smul (Q.moduleStructure.smul x) c a) v.1)
            (LinearMap.congr_fun (map_smul (R.moduleStructure.smul x) c a) v.2) }
        (LinearMap.ext fun v => Prod.ext
          (LinearMap.congr_fun (map_one (Q.moduleStructure.smul x)) v.1)
          (LinearMap.congr_fun (map_one (R.moduleStructure.smul x)) v.2))
        fun a b => LinearMap.ext fun v => Prod.ext
          (LinearMap.congr_fun (map_mul (Q.moduleStructure.smul x) a b) v.1)
          (LinearMap.congr_fun (map_mul (R.moduleStructure.smul x) a b) v.2)
      toFun_smul := fun x i a ha v => Prod.ext (Q.moduleStructure.toFun_smul x i a ha v.1)
        (R.moduleStructure.toFun_smul x i a ha v.2)
      continuous_smul := fun c a => by
        have d := RealBundle.sum_isInducing Q.bundle R.bundle
        refine d.continuous_iff.2 (Continuous.prodMk ?_ ?_)
        · exact (Q.moduleStructure.continuous_smul c a).comp
            ((continuous_fst.comp (d.continuous.comp continuous_subtype_val)).subtype_mk
              fun p => p.2)
        · exact (R.moduleStructure.continuous_smul c a).comp
            ((continuous_snd.comp (d.continuous.comp continuous_subtype_val)).subtype_mk
              fun p => p.2) }
  op_smul e _ _ h a v := Prod.ext (Q.op_smul e h a v.1) (R.op_smul e h a v.2)

/-- **Direct sums exist and are unique**: for any two bundles of graded modules over a bundle of
graded algebras there is a bundle `S` of graded modules whose isomorphic copies are exactly the
direct sums of the two. -/
theorem exists_isDirectSum_iff (Q R : GradedTwistedBundle τ A) :
    ∃ S : GradedTwistedBundle τ A, S.IsDirectSum Q R ∧ ∀ P : GradedTwistedBundle τ A,
      P.IsDirectSum Q R ↔ ∃ f, TwistedBundle.IsIsoMap P.toTwistedBundle S.toTwistedBundle f ∧
        (∀ x v, f x (P.grading.toFun x v) = S.grading.toFun x (f x v)) ∧
        ∀ x a v, f x (P.moduleStructure.smul x a v) = S.moduleStructure.smul x a (f x v) :=
  ⟨Q.moduleSum R, ⟨fun _ => LinearEquiv.refl ℂ _,
      ⟨continuous_id, continuous_id, fun _ _ _ _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ => ⟨fun ⟨f, hf, h₁, h₂⟩ => ⟨f, hf.isIsoMap, h₁, h₂⟩,
      fun ⟨f, hf, h₁, h₂⟩ => ⟨f, ⟨hf.continuous, hf.continuous_symm, hf.map_op⟩, h₁, h₂⟩⟩⟩

end KTheory.GradedTwistedBundle

end
