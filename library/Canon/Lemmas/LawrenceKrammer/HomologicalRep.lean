import Canon.Lemmas.Braid.Homological.FractionRep
import Canon.Lemmas.ConfigurationSpace.DiscBraidIso
import Canon.Lemmas.LawrenceKrammer.HomologicalEquiv
import Canon.Lemmas.LawrenceKrammer.Rep

/-!
# The matrix form and the homological representation

The homomorphism `LawrenceKrammer.rep` is defined by matrices. Bigelow's representation is the
action of braids on the second homology of a covering space of the space of unordered pairs of
points of the punctured disc. Over every field that contains the Laurent polynomials in `q` and `t`
the two agree, for all braids at once: `LawrenceKrammer.exists_basis_toMatrix_eq_rep`.
-/

open TensorProduct

namespace LawrenceKrammer

/-- **The matrices `rep q t n b` are those of the braids on the homology.** Let `F` be a field that
contains the Laurent polynomials in `q` and `t`. Artin's braid group is the group of mapping classes
of the disc with `n` punctures, its generators being the half twists; and the second homology of
Bigelow's covering space, with coefficients extended to `F`, has a basis indexed by the pairs
`(j, k)`, `j < k < n`, in which every braid `b` has the matrix `rep q t n b`. -/
theorem exists_basis_toMatrix_eq_rep {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    (hinj : Function.Injective (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F))
    (q t : Fˣ)
    (hq : (q : F) = algebraMap _ F
      (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
    (ht : (t : F) = algebraMap _ F
      (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))) (n : ℕ) :
    ∃ f : Braid.BraidGroup n ≃* Braid.DiscBraidGroup (Braid.standardPunctures n),
      (∀ i, f (Braid.BraidGroup.σ i) = QuotientGroup.mk (Braid.halfTwist n i)) ∧
      ∃ v : Module.Basis {p : Fin n × Fin n // p.1 < p.2} F
          (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
            Braid.coverHomology (Braid.standardPunctures n) 2),
        ∀ b : Braid.BraidGroup n,
          LinearMap.toMatrix v v ((Braid.coverHomologyRep (Braid.standardPunctures n) 2
            (f b)).val.baseChange F) = (rep q t n b).val := by
  obtain ⟨f, hf, hσ⟩ := Braid.exists_braidGroup_hom_bijective n
  obtain ⟨v, hv⟩ := KrammerVector.exists_basis_coverHomology (n := n) hinj
  refine ⟨MulEquiv.ofBijective f hf, hσ, v, fun b => ?_⟩
  let ρ : Braid.BraidGroup n →* GL {p : Fin n × Fin n // p.1 < p.2} F :=
    (Units.map (LinearMap.toMatrixAlgEquiv v).toMulEquiv.toMonoidHom).comp
      ((Braid.coverHomologyRepBaseChange (Braid.standardPunctures n) 2 F).comp f)
  have hρ : ρ = rep q t n := by
    refine PresentedGroup.ext fun i => Units.ext ?_
    refine Eq.trans ?_ (rep_σ_val q t n i).symm
    rw [hq, ht, ← hv i, ← hσ i]
    rfl
  exact congrArg Units.val (DFunLike.congr_fun hρ b)

end LawrenceKrammer
