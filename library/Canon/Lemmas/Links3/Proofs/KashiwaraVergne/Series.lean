import Canon.Lemmas.KashiwaraVergne.FreeLie
import Canon.Other.Proofs.FiniteType.KashiwaraVergne.FreeLie

/-!
# Formal series in noncommuting variables and Lie series

The proofs about the Kashiwara–Vergne problem use an algebra `Canon.FreeSeries K X` of formal series
in noncommuting variables and a space `Canon.FreeSeries.lieSeries K X` of Lie series in it. Over a
field these are the official algebra `KV.Ass K X` and the official Lie algebra `KV.lie K X`.

## Main definitions

* `Published3.Links.KashiwaraVergne.seriesEquiv`: the isomorphism of the two algebras of series.

## Main results

* `Published3.Links.KashiwaraVergne.coeff_seriesEquiv`: it keeps the coefficients.
* `Published3.Links.KashiwaraVergne.seriesEquiv_mem_lie_iff`: the Lie series correspond.
-/

namespace Published3.Links.KashiwaraVergne

variable {K : Type*} [Field K] {X : Type*}

/-- The two algebras of formal series in noncommuting variables are the same algebra of power
series over the free algebra. -/
theorem gradedCompletion_eq_ass :
    Canon.gradedCompletion (Canon.freeGrading K X) = KV.Ass K X :=
  rfl

/-- The isomorphism of the two algebras of formal series in noncommuting variables: it keeps every
series. -/
noncomputable def seriesEquiv : Canon.FreeSeries K X ≃ₐ[K] KV.Ass K X :=
  Subalgebra.equivOfEq _ _ gradedCompletion_eq_ass

/-- The isomorphism keeps the homogeneous terms of a series. -/
theorem component_seriesEquiv (d : ℕ) (a : Canon.FreeSeries K X) :
    GradedCompletion.component (FreeAlgebra.gradedPart K X) d (seriesEquiv a) =
      Canon.GradedCompletion.component d a :=
  rfl

/-- The isomorphism keeps the coefficient of every word. -/
theorem coeff_seriesEquiv (w : List X) (a : Canon.FreeSeries K X) :
    KV.Ass.coeff w (seriesEquiv a) = Canon.FreeSeries.coeff w a := by
  rw [KV.Ass.coeff_eq_repr_component, component_seriesEquiv]
  rfl

/-- The isomorphism sends a variable to the same variable. -/
theorem seriesEquiv_var (x : X) :
    seriesEquiv (Canon.FreeSeries.var x) = KV.Ass.gen (K := K) x :=
  Subtype.ext (PowerSeries.ext fun d =>
    (Canon.FreeSeries.component_var x d).trans (PowerSeries.coeff_monomial d 1 _).symm)

/-- **Lie series.** A series is a Lie series for the proofs exactly when it is one officially. -/
theorem seriesEquiv_mem_lie_iff {a : Canon.FreeSeries K X} :
    seriesEquiv a ∈ KV.lie K X ↔ a ∈ Canon.FreeSeries.lieSeries K X := by
  rw [KV.mem_lie_iff, Canon.FreeSeries.mem_lieSeries]
  rfl

end Published3.Links.KashiwaraVergne
