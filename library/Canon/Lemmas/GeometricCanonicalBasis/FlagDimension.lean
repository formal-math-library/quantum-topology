import Canon.Lemmas.GeometricCanonicalBasis.Dimension.Smooth
import Canon.Lemmas.GeometricCanonicalBasis.FlagSchemeBasic
import Canon.Lemmas.GeometricCanonicalBasis.FlagSmooth
import Canon.FurtherNotions.GeometricCanonicalBasis.SequenceMaps

/-!
# The dimension of the scheme of representations with a stable flag

A nonempty scheme that is smooth of relative dimension `n` over a field has dimension `n`. So the
dimension of the scheme of representations with a stable flag is the number of coordinates of its
charts.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A nonempty scheme that is smooth of relative dimension `n` over a field has dimension `n`. -/
theorem topologicalKrullDim_of_smoothOfRelativeDimension {X : Scheme.{u}} [Nonempty X] {k : Type u}
    [Field k] (f : X ⟶ Spec (.of k)) (n : ℕ) [SmoothOfRelativeDimension n f] :
    topologicalKrullDim X = n := by
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  refine le_antisymm (not_lt.1 fun h => ?_) ?_
  · rw [← (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq,
      ← ENat.WithBot.add_one_le_iff] at h
    obtain ⟨x, -, hx⟩ := (natCast_le_topologicalKrullDim_iff f isClosed_univ (n + 1)).1
      (by exact_mod_cast h)
    exact (Nat.lt_of_succ_le hx).not_ge (pointDim_le_and_of_field f n x).1
  · obtain ⟨x⟩ := ‹Nonempty X›
    have hx := irreducibleComponent_mem_irreducibleComponents x
    let y := genericPoints.ofComponent ⟨_, hx⟩
    refine le_of_eq_of_le ?_ (natCast_pointDim_le f y.1)
    rw [(pointDim_le_and_of_field f n y.1).2 fun z hz => ?_]
    refine (hz.antisymm (specializes_iff_mem_closure.2 ?_)).eq
    exact y.2.2 isIrreducible_singleton.closure (isClosed_closure.closure_subset_iff.2
      (Set.singleton_subset_iff.2 hz.mem_closure)) (subset_closure rfl)

variable {I Ω : Type u} [Finite I] [Finite Ω] (out inn : Ω → I) (k : Type u) [Field k] {m : ℕ}
  {d : I → ℕ} {ν : Fin m → I → ℕ}

/-- The dimension of the scheme of representations with a stable flag. -/
theorem topologicalKrullDim_flagScheme (h : ∀ i, ∑ r, ν r i = d i) :
    topologicalKrullDim (flagScheme out inn k d ν) = Nat.card (ChartIndex out inn ν) := by
  have := (nonempty_flagScheme_iff out inn k d ν).2 h
  have := smoothOfRelativeDimension_flagScheme out inn k d ν
  exact topologicalKrullDim_of_smoothOfRelativeDimension
    (flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k))) _

/-- The dimension of the scheme of the flags that refine a flag with two steps. -/
theorem card_chartIndex_append {m' : ℕ} {ν' : Fin m' → I → ℕ} {t w : I → ℕ} (hν : ∑ r, ν r = t)
    (hν' : ∑ r, ν' r = w) : Nat.card (ChartIndex out inn (Fin.append ν ν')) =
      Nat.card (ChartIndex out inn ν) + Nat.card (ChartIndex out inn ν') +
        inductionShift out inn t w := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite Ω
  subst hν hν'
  have h₁ (a : Fin m) (b : Fin m') : Fin.castAdd m' a < Fin.natAdd m b := by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h₂ (a b : Fin m) : Fin.castAdd m' a < Fin.castAdd m' b ↔ a < b := Iff.rfl
  have h₃ (a b : Fin m') : Fin.natAdd m a < Fin.natAdd m b ↔ a < b := by
    simp only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left]
  simp only [card_chartIndex, inductionShift_eq, finsum_eq_sum_of_fintype, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, ← not_lt, h₁, h₂, h₃, (h₁ _ _).not_gt, if_true, if_false,
    not_true_eq_false, not_false_eq_true, Finset.sum_const_zero, add_zero, zero_add,
    Finset.sum_add_distrib, Finset.sum_apply, Finset.sum_mul_sum]
  have e (h : Ω) : ∑ r, ∑ s, ν' r (inn h) * ν s (out h) = ∑ r, ∑ s, ν r (out h) * ν' s (inn h) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      mul_comm _ _)
  simp only [e]
  ring

end ComparisonTheorems.GeometricCanonicalBasis
