import Canon.Lemmas.LanglandsStatement.Whittaker.ExponentialSheafPerfect
import Canon.Lemmas.LanglandsStatement.Whittaker.ProjectionIterated

/-!
# De Rham cohomology twisted by a function, under pullback along `𝔸^(n+m) → 𝔸^n`

The pullback of the exponential of a polynomial function along a polynomial map is the exponential
of the composite. As that module is perfect, maps out of it into any complex are unchanged by the
derived pullback along a projection, in characteristic zero: twisted de Rham cohomology does not
see the extra coordinates.

## Main results

* `AffineDModule.nonempty_pullback_exponentialPullback_iso`: the pullback to a composite.
* `AffineDModule.nonempty_exponentialPullback_homEquiv`: the invariance for `m` coordinates.
-/

noncomputable section

open CategoryTheory TensorProduct

universe w u

namespace AffineDModule

open MvPolynomial (pderiv aeval)

section Composite

variable {k : Type u} [CommRing k] {σ τ : Type} [Fintype τ] (G : τ → MvPolynomial σ k)
  (F : Fin 1 → MvPolynomial τ k)

open ExponentialPullback (generate)

/-- The pullback of the exponential of a function along a polynomial map is the exponential of the
composite function. -/
theorem nonempty_pullback_exponentialPullback_iso :
    Nonempty (pullback G (pullback F (exponential k)) ≅
      pullback (fun j ↦ aeval G (F j)) (exponential k)) := by
  let F' : Fin 1 → MvPolynomial σ k := fun j ↦ aeval G (F j)
  let g := AddEquiv.ofBijective _ (ExponentialPullback.bijective_generate (k := k) F)
  have hg : ∀ (r : MvPolynomial τ k) (m : pullback F (exponential k)),
      g.symm (WeylAlgebra.ofPolynomial r • m) = r * g.symm m := fun r m ↦ by
    obtain ⟨q, rfl⟩ := g.surjective m
    refine g.injective ?_
    rw [g.apply_symm_apply, g.symm_apply_apply]
    exact ExponentialPullback.ofPolynomial_smul_generate F r q
  let f : pullback G (pullback F (exponential k)) →+ pullback F' (exponential k) :=
    letI := (aeval (R := k) G).toRingHom.toAlgebra
    TensorProduct.liftAddHom
      { toFun := fun p ↦ AddMonoidHom.mk'
          (fun m ↦ generate F' (p * aeval G (g.symm (show pullback F (exponential k) from m))))
          fun a b ↦ ((congrArg (generate F') ((congrArg (p * ·) ((congrArg (aeval G)
            (map_add g.symm (show pullback F (exponential k) from a)
              (show pullback F (exponential k) from b))).trans (map_add _ _ _))).trans
            (mul_add p _ _))).trans (map_add _ _ _) :)
        map_zero' := AddMonoidHom.ext fun m ↦
          ((congrArg (generate F') (zero_mul _)).trans (map_zero _) :)
        map_add' := fun p p' ↦ AddMonoidHom.ext fun m ↦
          ((congrArg (generate F') (add_mul p p' _)).trans (map_add _ _ _) :) }
      fun r p m ↦ by
        refine congrArg (generate F') ?_
        show aeval G r * p * _ = p * aeval G (g.symm (WeylAlgebra.ofPolynomial r •
          (show pullback F (exponential k) from m)))
        rw [hg, map_mul]
        ring
  let sec : MvPolynomial σ k → pullback G (pullback F (exponential k)) := fun p ↦
    pullbackTmul G (pullback F (exponential k)) p (generate F 1)
  have hsec : ∀ p, f (sec p) = generate F' p := fun p ↦ by
    show generate F' (p * aeval G (g.symm (generate F 1))) = _
    rw [show g.symm (generate F 1) = 1 from g.symm_apply_apply 1, map_one, mul_one]
  have surj : ∀ x, ∃ p, x = sec p := fun x ↦ by
    induction (show pullbackFunctions G (pullback F (exponential k)) from x)
      using pullback_induction with
    | zero => exact ⟨0, (zero_pullbackTmul _ _ _).symm⟩
    | tmul p m =>
      obtain ⟨q, hq⟩ := g.surjective (show pullback F (exponential k) from m)
      refine ⟨aeval G q * p, ?_⟩
      have e : (show functions (pullback F (exponential k)) from m) =
          q • (show functions (pullback F (exponential k)) from generate F 1) :=
        hq.symm.trans ((ExponentialPullback.ofPolynomial_smul_generate F q 1).trans
          (congrArg (generate F) (mul_one q))).symm
      exact (congrArg (pullbackTmul G _ p) e).trans (pullbackTmul_smul _ _ _ _ _)
    | add x y hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, (congrArg₂ (· + ·) hp hq).trans (add_pullbackTmul _ _ p q _).symm⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨p, rfl⟩ := surj x
      obtain ⟨q, rfl⟩ := surj y
      rw [hsec, hsec] at h
      exact congrArg sec ((ExponentialPullback.bijective_generate F').1 h)
    · intro y
      obtain ⟨p, rfl⟩ := (ExponentialPullback.bijective_generate F').2 y
      exact ⟨sec p, hsec p⟩
  let e : pullback G (pullback F (exponential k)) ≃ₗ[WeylAlgebra k σ]
      pullback F' (exponential k) :=
    { AddEquiv.ofBijective f hbij with
      map_smul' := fun a x ↦ by
        refine ExponentialPullback.map_smul_of_generators f (fun p m ↦ ?_) (fun i m ↦ ?_) a x
        · obtain ⟨r, rfl⟩ := surj m
          rw [show WeylAlgebra.ofPolynomial p • sec r = sec (p * r) from
            (Connection.ofPolynomial_smul_section _ p _).trans (smul_pullbackTmul _ _ p r _),
            hsec, hsec, ExponentialPullback.ofPolynomial_smul_generate]
        · obtain ⟨r, rfl⟩ := surj m
          have hdel : ∀ j, pullbackTmul G (pullback F (exponential k)) (r * pderiv i (G j))
              (del (pullback F (exponential k)) j (generate F 1)) =
              sec (aeval G (pderiv j (F 0)) * (r * pderiv i (G j))) := fun j ↦ by
            have e1 : (del (pullback F (exponential k)) j (generate F 1)) =
                (pderiv j (F 0)) •
                  (show functions (pullback F (exponential k)) from generate F 1) := by
              refine (ExponentialPullback.D_smul_generate F j 1).trans ?_
              refine Eq.trans ?_
                (ExponentialPullback.ofPolynomial_smul_generate F (pderiv j (F 0)) 1).symm
              rw [Derivation.map_one_eq_zero, zero_add]
            exact (congrArg (pullbackTmul G _ _) e1).trans (pullbackTmul_smul _ _ _ _ _)
          have hD : (WeylAlgebra.D i : WeylAlgebra k σ) • sec r =
              sec (pderiv i r + pderiv i (F' 0) * r) := by
            refine (Connection.D_smul_section _ i _).trans ?_
            refine (pullbackDel_tmul G _ i r _).trans ?_
            rw [Finset.sum_congr rfl fun j _ ↦ hdel j]
            refine (congrArg (pullbackTmul G _ (pderiv i r) _ + ·)
              (sum_pullbackTmul _ _ _ _ _).symm).trans ?_
            refine ((add_pullbackTmul G _ _ _ _).symm).trans (congrArg sec (congrArg _ ?_))
            rw [show F' 0 = aeval G (F 0) from rfl, pderiv_aeval, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hD, hsec, hsec, ExponentialPullback.D_smul_generate] }
  exact ⟨e.toModuleIso⟩

end Composite

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

/-- The derived pullback along the projection is bijective on maps from the exponential of a
function into every complex. -/
theorem homBijective_exponentialPullback
    [HasDerivedCategory.{w} (ModuleCat.{u} (WeylAlgebra k (Fin n)))]
    [HasDerivedCategory.{w} (ModuleCat.{u} (WeylAlgebra k (Fin (n + 1))))]
    (F : Fin 1 → MvPolynomial (Fin n) k) :
    (projectionPullback k n).mapDerivedCategory.homBijective
      ((DerivedCategory.singleFunctor _ 0).obj (pullback F (exponential k))) :=
  exponentialPullback_mem F _ homBijective_weylModule

variable [∀ j, HasDerivedCategory.{w} (ModuleCat.{u} (WeylAlgebra k (Fin j)))]

/-- Twisted de Rham cohomology does not change under pullback along `𝔸^(n+m) → 𝔸^n`: maps from
the exponential of a function `c` into any complex are the maps from that of `c`, read on
`𝔸^(n+m)`, into its pullback. -/
theorem nonempty_exponentialPullback_homEquiv (F : Fin 1 → MvPolynomial (Fin n) k) (m : ℕ)
    (Y : DerivedCategory (ModuleCat.{u} (WeylAlgebra k (Fin n)))) :
    Nonempty (((DerivedCategory.singleFunctor _ 0).obj (pullback F (exponential k)) ⟶ Y) ≃
      ((DerivedCategory.singleFunctor _ 0).obj
          (pullback (fun j ↦ MvPolynomial.rename (Fin.addNat · m) (F j)) (exponential k)) ⟶
        (derivedProjectionPullback n m).obj Y)) := by
  induction m with
  | zero =>
    have h : (fun j ↦ MvPolynomial.rename (Fin.addNat · 0) (F j)) = F :=
      funext fun j ↦ MvPolynomial.rename_id_apply _
    rw [h]
    exact ⟨Equiv.refl _⟩
  | succ m ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨i⟩ := nonempty_pullback_exponentialPullback_iso (projection (k := k) (n := n + m))
      (fun j ↦ MvPolynomial.rename (Fin.addNat · m) (F j))
    have h : (fun j ↦ aeval (projection (k := k) (n := n + m))
          (MvPolynomial.rename (Fin.addNat · m) (F j))) =
        fun j ↦ MvPolynomial.rename (Fin.addNat · (m + 1)) (F j) := funext fun j ↦ by
      refine (MvPolynomial.aeval_rename _ _ _).trans (DFunLike.congr_fun ?_ (F j))
      exact MvPolynomial.algHom_ext fun x ↦ by
        simp [projection, Fin.addNat, Fin.succ, Nat.add_assoc]
    rw [h] at i
    exact ⟨(e.trans (Equiv.ofBijective _ (homBijective_exponentialPullback _ _))).trans
      (((projectionPullback k (n + m)).mapDerivedCategorySingleFunctor 0).app _ ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso i).homFromEquiv⟩

end AffineDModule

end
