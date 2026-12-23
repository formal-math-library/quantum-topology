/-
The induced area form of the symmetric product of a Riemann surface.
-/
import Canon.Lemmas.Links2.SymmetricProductDerivative
import Canon.Published2.InducedArea.Density

/-!
# The induced area form of the symmetric product

The form that the product of the Kähler forms of the factors induces on the symmetric product of a
Riemann surface, off the diagonal, in terms of any ordering of the points.  The almost complex
structures that tame it are those of the library.

## Main results

* `Published2.InducedArea.form_mfderiv_mk`: the quotient map pulls the form back to the form of the
  product.
* `Published2.InducedArea.isNearlySymmetricPathFor_iff`: the nearly symmetric paths are those which
  tame the form off the given open set.
* `Published2.InducedArea.form_smul_I_pos`: the complex structure tames the form.
-/

open scoped Manifold ContDiff

namespace Published2.InducedArea

open Published2.SymmetricProductDerivative

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)

/-- The value of the induced form in terms of any ordering of the points. -/
theorem form_eq {x : SymmetricProductSpace S d} {p : Fin d → S} (hp : Function.Injective p)
    (hx : SymmetricProductSpace.mk p = x) (v w : Fin d → ℂ) :
    form g x v w = ∑ k, g.inner (p k) (Complex.I * (quotientDeriv p).inverse v k)
      ((quotientDeriv p).inverse w k) := by
  have h : ∃ q : Fin d → S, Function.Injective q ∧ SymmetricProductSpace.mk q = x := ⟨p, hp, hx⟩
  refine (dif_pos h).trans ?_
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hx.trans h.choose_spec.2.symm)
  have key : ∀ v : Fin d → ℂ,
      (quotientDeriv h.choose).inverse v = (quotientDeriv p).inverse v ∘ σ := by
    intro v
    rw [(isInvertible_quotientDeriv h.choose_spec.1).inverse_apply_eq, hσ, quotientDeriv_comp_perm,
      (isInvertible_quotientDeriv hp).self_apply_inverse]
  let η : S → ℂ → ℂ → ℝ := fun q a b => g.inner q (Complex.I * a) b
  calc ∑ k, η (h.choose k) ((quotientDeriv h.choose).inverse v k)
        ((quotientDeriv h.choose).inverse w k)
      = ∑ k, η (p (σ k)) ((quotientDeriv p).inverse v (σ k)) ((quotientDeriv p).inverse w (σ k)) :=
        Finset.sum_congr rfl fun k _ => by rw [key, key, congrFun hσ k]; rfl
    _ = ∑ k, η (p k) ((quotientDeriv p).inverse v k) ((quotientDeriv p).inverse w k) :=
        Equiv.sum_comp σ fun k =>
          η (p k) ((quotientDeriv p).inverse v k) ((quotientDeriv p).inverse w k)

/-- The form is induced by the product form: the quotient map pulls it back to the sum of the Kähler
forms of the factors, at every tuple of distinct points. -/
theorem form_mfderiv_mk {p : Fin d → S} (hp : Function.Injective p) (v w : Fin d → ℂ) :
    form g (SymmetricProductSpace.mk p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p v)
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p w) =
      ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  refine (form_eq g hp rfl (quotientDeriv p v) (quotientDeriv p w)).trans ?_
  rw [(isInvertible_quotientDeriv hp).inverse_apply_self,
    (isInvertible_quotientDeriv hp).inverse_apply_self]

/-- On the diagonal the form is taken to be zero. -/
theorem form_mk_of_not_injective {p : Fin d → S} (hp : ¬ Function.Injective p) (v w : Fin d → ℂ) :
    form g (SymmetricProductSpace.mk p) v w = 0 := by
  refine dif_neg ?_
  rintro ⟨q, hq, h⟩
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
  exact hp (hq.comp σ.injective)

/-- A path of almost complex structures is nearly symmetric, in the sense of the library, exactly if
it is the complex structure of the symmetric product on the open set `V` around the diagonal and
tames the form off `V`. -/
theorem isNearlySymmetricPathFor_iff {V : Set (SymmetricProductSpace S d)}
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    HeegaardFloer.IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J ↔
      HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v) ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∉ V, ∀ v : Fin d → ℂ, v ≠ 0 → 0 < form g x v (J s x v) := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun s _ => ?_
  constructor
  · intro h x hx v hv
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    have hp : Function.Injective p := by
      by_contra hp
      exact hx (hV ⟨p, hp, rfl⟩)
    have hi := isInvertible_quotientDeriv hp
    refine (h p hx ((quotientDeriv p).inverse v) ((quotientDeriv p).inverse (J s _ v)) ?_
      ?_).trans_eq (form_eq g hp rfl v (J s _ v)).symm
    · intro h0
      exact hv (by rw [← hi.self_apply_inverse v, h0, map_zero])
    · exact (hi.self_apply_inverse _).trans (congrArg _ (hi.self_apply_inverse v).symm)
  · intro h p hx v w hv hw
    have hp : Function.Injective p := by
      by_contra hp
      exact hx (hV ⟨p, hp, rfl⟩)
    have hi := isInvertible_quotientDeriv hp
    refine (h _ hx (quotientDeriv p v) ?_).trans_eq
      ((congrArg (form g _ (quotientDeriv p v)) hw.symm).trans (form_mfderiv_mk g hp v w))
    intro h0
    exact hv (hi.bijective.1 (h0.trans (map_zero _).symm))

/-- The complex structure of the symmetric product tames the induced form off the diagonal. -/
theorem form_smul_I_pos {x : SymmetricProductSpace S d}
    (hx : ∀ p : Fin d → S, SymmetricProductSpace.mk p = x → Function.Injective p) {v : Fin d → ℂ}
    (hv : v ≠ 0) : 0 < form g x v (Complex.I • v) :=
  ((isNearlySymmetricPathFor_iff g (S := S) (d := d) subset_rfl _).1
    (HeegaardFloer.ComplexStructurePath.isNearlySymmetricPathFor_smul_I subset_rfl g)).2.2 0
      (Set.left_mem_Icc.2 zero_le_one) x (by rintro ⟨p, hp, hpx⟩; exact hp (hx p hpx)) v hv

/-- The induced form changes its sign with the second vector. -/
theorem form_neg (x : SymmetricProductSpace S d) (v w : Fin d → ℂ) :
    form g x v (-w) = -form g x v w := by
  by_cases h : ∃ p : Fin d → S, Function.Injective p ∧ SymmetricProductSpace.mk p = x
  · obtain ⟨p, hp, rfl⟩ := h
    refine (form_eq g hp rfl v (-w)).trans
      (.trans ?_ (congrArg Neg.neg (form_eq g hp rfl v w)).symm)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_neg]
    exact map_neg (g.inner (p k) (Complex.I * (quotientDeriv p).inverse v k)) _
  · have h0 : form g x v w = 0 := dif_neg h
    exact (dif_neg h).trans (neg_zero.symm.trans (congrArg Neg.neg h0.symm))

end Published2.InducedArea
