import Canon.Hecke.GenericOcneanuTrace
import Canon.Hecke.MarkovTrace
import Canon.Lemmas.Links2.Proofs.HeckeAlgebra.Basic
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.HeckeAlgebra.MarkovTrace

/-!
# Ocneanu and Markov traces on the two towers of Hecke algebras

The Ocneanu traces of `Canon.HeckeAlgebra` are functionals on the inductive limit of the tower.
Those of `HeckeAlgebraB` are families of functionals on the algebras of the tower.  The two notions
agree: restriction to the algebras of the tower is a bijection between them.  So the functional that
`Canon.HeckeAlgebra.ocneanuTrace` constructs is the one that `HeckeAlgebraB.ocneanuTrace` and, over
`ℤ[q, q⁻¹, z]`, `HeckeAlgebraB.genericOcneanuTrace` take from a theorem of existence.  The Markov
traces of the two towers agree over every field in which `1 + q` is not zero.

## Main statements

* `Published2.Links.HeckeAlgebra.isOcneanuTrace_iff`,
  `Published2.Links.HeckeAlgebra.isOcneanuTrace_iff_existsUnique`: the Ocneanu traces agree.
* `Published2.Links.HeckeAlgebra.ocneanuTrace_algEquiv`,
  `Published2.Links.HeckeAlgebra.genericOcneanuTrace_limitEquiv`: the functionals agree.
* `Published2.Links.HeckeAlgebra.isMarkovTrace_iff`: the Markov traces agree.
-/

namespace Published2.Links.HeckeAlgebra

variable {R : Type*} [CommRing R] {a b τ : R}

/-- A linear functional on the limit of the tower of the algebras `Canon.HeckeAlgebra a b n` is an
Ocneanu trace exactly if its restrictions to the algebras `HeckeAlgebraB R a b n` are an Ocneanu
trace with the same parameter. -/
theorem isOcneanuTrace_iff (tr : Canon.HeckeAlgebra.Limit a b →ₗ[R] R) :
    Canon.HeckeAlgebra.IsOcneanuTrace τ tr ↔
      HeckeAlgebraB.IsOcneanuTrace a b τ fun n =>
        tr ∘ₗ (limitEquiv a b).symm.toLinearMap ∘ₗ (HeckeAlgebraB.toLimit a b n).toLinearMap := by
  constructor
  · intro h
    refine HeckeAlgebraB.isOcneanuTrace_of_limit_trace
      (Tr := tr ∘ₗ (limitEquiv a b).symm.toLinearMap) ?_ (fun x y => ?_) fun n x => ?_
    · simp [h.map_one]
    · simp [h.map_mul_comm ((limitEquiv a b).symm x)]
    · simpa using h.map_mul_T n ((algEquiv a b (n + 1)).symm x)
  · intro h
    refine ⟨⟨?_, fun x y => ?_⟩, fun n x => ?_⟩
    · simpa using h.map_one 0
    · obtain ⟨m, u, v, rfl, rfl⟩ := Canon.HeckeAlgebra.exists_toLimit₂ x y
      simpa using h.map_mul_comm m (algEquiv a b m u) (algEquiv a b m v)
    · simpa [HeckeAlgebraB.toLimit_incl] using h.markov_right n (algEquiv a b (n + 1) x)

/-- A family of linear functionals on the algebras `HeckeAlgebraB R a b n` is an Ocneanu trace
exactly if it consists of the restrictions of an Ocneanu trace on the limit of the tower of the
algebras `Canon.HeckeAlgebra a b n`, which is then unique. -/
theorem isOcneanuTrace_iff_existsUnique (F : ∀ n : ℕ, HeckeAlgebraB R a b n →ₗ[R] R) :
    HeckeAlgebraB.IsOcneanuTrace a b τ F ↔
      ∃! tr : Canon.HeckeAlgebra.Limit a b →ₗ[R] R, Canon.HeckeAlgebra.IsOcneanuTrace τ tr ∧
        ∀ n x, F n (algEquiv a b n x) = tr (Canon.HeckeAlgebra.toLimit a b n x) := by
  constructor
  · intro h
    have hF : F = fun n => (HeckeAlgebraB.Limit.liftLinear a b F h.map_incl ∘ₗ
        (limitEquiv a b).toLinearMap) ∘ₗ (limitEquiv a b).symm.toLinearMap ∘ₗ
          (HeckeAlgebraB.toLimit a b n).toLinearMap := by
      funext n
      ext x
      simp [HeckeAlgebraB.Limit.liftLinear_toLimit]
    refine ⟨HeckeAlgebraB.Limit.liftLinear a b F h.map_incl ∘ₗ (limitEquiv a b).toLinearMap,
      ⟨(isOcneanuTrace_iff _).2 (hF ▸ h), fun n x => ?_⟩, fun tr htr => ?_⟩
    · simp [HeckeAlgebraB.Limit.liftLinear_toLimit]
    · exact htr.1.eq_ocneanuTrace.trans ((isOcneanuTrace_iff _).2 (hF ▸ h)).eq_ocneanuTrace.symm
  · rintro ⟨tr, ⟨h, hF⟩, -⟩
    have hF' : F = fun n => tr ∘ₗ (limitEquiv a b).symm.toLinearMap ∘ₗ
        (HeckeAlgebraB.toLimit a b n).toLinearMap := by
      funext n
      ext x
      obtain ⟨y, rfl⟩ := (algEquiv a b n).surjective x
      simp [hF]
    exact hF' ▸ (isOcneanuTrace_iff tr).1 h

/-- The official Ocneanu trace on `n` strands is the restriction of the functional
`Canon.HeckeAlgebra.ocneanuTrace` on the limit of the tower. -/
theorem ocneanuTrace_algEquiv (n : ℕ) (x : Canon.HeckeAlgebra a b n) :
    HeckeAlgebraB.ocneanuTrace a b τ n (algEquiv a b n x) =
      Canon.HeckeAlgebra.ocneanuTrace a b τ (Canon.HeckeAlgebra.toLimit a b n x) := by
  have h := (isOcneanuTrace_iff _).1
    (Canon.HeckeAlgebra.isOcneanuTrace_ocneanuTrace (a := a) (b := b) (τ := τ))
  have e := congrFun (HeckeAlgebraB.IsOcneanuTrace.eq
    (Classical.choose_spec (HeckeAlgebraB.exists_isOcneanuTrace a b τ)) h) n
  exact (DFunLike.congr_fun e (algEquiv a b n x)).trans (by simp)

/-- Over `ℤ[q, q⁻¹, z]` and for the quadratic relation `g ^ 2 = (q - 1) g + q` the functional
`Canon.HeckeAlgebra.ocneanuTrace` with the parameter `z` is the official Ocneanu trace
`HeckeAlgebraB.genericOcneanuTrace` on the limit of the tower. -/
theorem genericOcneanuTrace_limitEquiv
    (x : Canon.HeckeAlgebra.Limit (HeckeAlgebraB.genericQ - 1) HeckeAlgebraB.genericQ) :
    HeckeAlgebraB.genericOcneanuTrace (limitEquiv _ _ x) =
      Canon.HeckeAlgebra.ocneanuTrace (HeckeAlgebraB.genericQ - 1) HeckeAlgebraB.genericQ
        Polynomial.X x := by
  obtain ⟨n, y, -, rfl, -⟩ := Canon.HeckeAlgebra.exists_toLimit₂ x x
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec HeckeAlgebraB.exists_genericOcneanuTrace
  rw [← ocneanuTrace_algEquiv, limitEquiv_toLimit]
  exact HeckeAlgebraB.limit_trace_apply_toLimit h1 h2 h3 n _

variable {k : Type*} [Field k] {q : k}

/-- Over a field the isomorphism sends the idempotent generators of `Canon.HeckeAlgebra` to those of
`HeckeAlgebraB`. -/
theorem algEquiv_idempotent (hq : IsUnit (1 + q)) {n : ℕ} (i : Fin (n - 1)) :
    algEquiv (q - 1) q n (Canon.HeckeAlgebra.idempotent hq i) = HeckeAlgebraB.idem q i := by
  rw [Canon.HeckeAlgebra.idempotent, HeckeAlgebraB.idem, map_smul, map_sub, map_smul, map_one,
    algEquiv_T, Units.val_inv_eq_inv_val, IsUnit.unit_spec]

/-- Over a field in which `1 + q` is not zero, a linear functional on the limit of the tower of the
algebras `Canon.HeckeAlgebra (q - 1) q n` is a Markov trace for some parameter `η` exactly if it is
a Markov trace on the limit of the tower of the algebras `HeckeAlgebraB k (q - 1) q n`. -/
theorem isMarkovTrace_iff (hq : IsUnit (1 + q))
    (tr : Canon.HeckeAlgebra.Limit (q - 1) q →ₗ[k] k) :
    (∃ η, Canon.HeckeAlgebra.IsMarkovTrace hq η tr) ↔
      HeckeAlgebraB.IsMarkovTrace q (tr ∘ₗ (limitEquiv (q - 1) q).symm.toLinearMap) := by
  constructor
  · rintro ⟨η, h⟩
    refine ⟨by simp [h.map_one], fun x y => ?_, η, fun n x => ?_⟩
    · simp [h.map_mul_comm ((limitEquiv (q - 1) q).symm x)]
    · rw [← algEquiv_idempotent hq]
      simpa using h.map_mul_idempotent n ((algEquiv (q - 1) q (n + 1)).symm x)
  · rintro ⟨h1, h2, η, h3⟩
    refine ⟨η, ⟨by simpa using h1, fun x y => ?_⟩, fun n x => ?_⟩
    · simpa using h2 (limitEquiv (q - 1) q x) (limitEquiv (q - 1) q y)
    · have := h3 n (algEquiv (q - 1) q (n + 1) x)
      rw [← algEquiv_idempotent hq] at this
      simpa using this

end Published2.Links.HeckeAlgebra
