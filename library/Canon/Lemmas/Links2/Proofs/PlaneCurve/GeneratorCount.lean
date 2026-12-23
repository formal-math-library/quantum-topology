/-
The number of generators of an ideal of finite colength in the local ring of a plane curve germ.
-/
import Canon.Lemmas.PlaneCurve.LowColength
import Canon.PlaneCurve.HilbertSeries
import Canon.Published2.PunctualHilbert
import Mathlib.Algebra.Module.SpanRankOperations

/-!
# The number of generators of an ideal of a plane curve germ

The proofs count the generators of an ideal `I` of finite colength by the dimension of `I/𝔪I`.  By
Nakayama's lemma this is the least number of generators of `I`, by which the official strata of the
punctual Hilbert scheme are defined, so that the two kinds of strata are equal.

## Main results

* `Published2.Links.PlaneCurve.spanRank_eq_generatorCount`
* `Published2.Links.PlaneCurve.generatorStratum_eq`
-/

open Module _root_.PlaneCurve

namespace Published2.Links.PlaneCurve

/-- The ring structure of the local ring of a germ, named for a shorter instance search. -/
noncomputable local instance (f : convergentSeries) : CommRing (LocalRing f) :=
  Ideal.Quotient.commRing _

variable {f : convergentSeries} {l : ℕ} {I : Ideal (LocalRing f)}

/-- The ideals of finite colength are finitely generated. -/
theorem fg_of_rank_eq (hI : Module.rank ℂ (LocalRing f ⧸ I) = l) : I.FG := by
  have hle : maximalIdeal f ^ l ≤ I := maximalIdeal_pow_le_of_rank_eq hI
  have := finite_truncation f l
  have h0 : Module.Free ℂ (LocalRing f ⧸ maximalIdeal f ^ l) := Module.Free.of_divisionRing ℂ _
  have h1 : Module.Finite ℂ (LocalRing f ⧸ maximalIdeal f ^ l) := by
    rw [← Module.rank_lt_aleph0_iff, ← rank_quotient_truncate le_rfl]
    exact Module.rank_lt_aleph0 ℂ _
  have h2 : IsNoetherian (LocalRing f) (LocalRing f ⧸ maximalIdeal f ^ l) :=
    isNoetherian_of_tower ℂ inferInstance
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (Submodule.mkQ (maximalIdeal f ^ l))
    (IsNoetherian.noetherian _) ?_
  rw [Submodule.ker_mkQ, inf_eq_right.2 hle]
  exact Ideal.FG.pow (Ideal.FG.map (Submodule.fg_span (Set.toFinite {X 0, X 1})) _)

/-- The local ring of a germ through the origin is a local ring with `(x, y)` as maximal ideal. -/
theorem exists_isLocalRing_localRing (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    ∃ _ : IsLocalRing (LocalRing f), maximalIdeal f = IsLocalRing.maximalIdeal (LocalRing f) := by
  have hr := rank_quotient_maximalIdeal_eq_one hf
  have h0 : Nontrivial (LocalRing f ⧸ maximalIdeal f) := by
    rw [← rank_pos_iff_nontrivial (R := ℂ), hr, Nat.cast_one]
    exact one_pos
  have h1 : Nontrivial (LocalRing f) := (Ideal.Quotient.mk (maximalIdeal f)).domain_nontrivial
  have h2 : Nontrivial convergentSeries := (Ideal.Quotient.mk (Ideal.span {f})).domain_nontrivial
  have h3 : IsLocalRing convergentSeries := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun g => ?_
    by_cases h : MvPowerSeries.constantCoeff g.1 = 0
    · exact Or.inr (isUnit_of_constantCoeff_ne_zero (by simp [h]))
    · exact Or.inl (isUnit_of_constantCoeff_ne_zero h)
  have h4 : IsLocalRing (LocalRing f) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {f})) Ideal.Quotient.mk_surjective
  refine ⟨h4, (eq_maximalIdeal_of_rank_quotient hf (le_antisymm ?_ ?_)).symm⟩
  · rw [← hr]
    exact rank_quotient_le_of_le (IsLocalRing.le_maximalIdeal (Ideal.Quotient.nontrivial_iff.1 h0))
  · rw [Nat.cast_one, Cardinal.one_le_iff_pos, rank_pos_iff_nontrivial]
    exact Ideal.Quotient.nontrivial_iff.2 (IsLocalRing.maximalIdeal.isMaximal _).ne_top

/-- The least number of generators of an ideal `I` of finite colength is the dimension of
`I/𝔪I`. -/
theorem spanRank_eq_generatorCount (hI : Module.rank ℂ (LocalRing f ⧸ I) = l) :
    I.spanRank = generatorCount f I := by
  have hfg := fg_of_rank_eq hI
  rw [Submodule.FG.spanRank_eq_spanFinrank hfg, Nat.cast_inj]
  by_cases hf : MvPowerSeries.constantCoeff f.1 = 0
  · obtain ⟨hloc, hmax⟩ := exists_isLocalRing_localRing hf
    have h1 : finrank ℂ (LocalRing f ⧸ IsLocalRing.maximalIdeal (LocalRing f)) = 1 := by
      rw [← hmax, finrank_eq_of_rank_eq (rank_quotient_maximalIdeal_eq_one hf)]
    let _ : Field (LocalRing f ⧸ IsLocalRing.maximalIdeal (LocalRing f)) :=
      Ideal.Quotient.field _
    have h2 : Module.Free (LocalRing f ⧸ IsLocalRing.maximalIdeal (LocalRing f))
        (I ⧸ (IsLocalRing.maximalIdeal (LocalRing f) • ⊤ : Submodule (LocalRing f) I)) :=
      Module.Free.of_divisionRing _ _
    have h3 : Module.Free ℂ (LocalRing f ⧸ IsLocalRing.maximalIdeal (LocalRing f)) :=
      Module.Free.of_divisionRing ℂ _
    rw [IsLocalRing.spanFinrank_eq_finrank_quotient I hfg, generatorCount, hmax,
      ← finrank_mul_finrank ℂ (LocalRing f ⧸ IsLocalRing.maximalIdeal (LocalRing f)), h1, one_mul]
  · have : Subsingleton (LocalRing f) := Ideal.Quotient.subsingleton_iff.2
      (Ideal.span_singleton_eq_top.2 (isUnit_of_constantCoeff_ne_zero hf))
    rw [Submodule.spanFinrank_subsingleton, generatorCount]
    exact finrank_zero_of_subsingleton.symm

/-- The official strata of ideals with `k` generators are those of the proofs. -/
theorem generatorStratum_eq (f : convergentSeries) (l k : ℕ) :
    PunctualHilbert.generatorStratum f l k = _root_.PlaneCurve.generatorStratum f l k := by
  refine Set.ext fun W => ⟨?_, ?_⟩
  · rintro ⟨I, hI, hW, hk⟩
    exact ⟨(I, I), ⟨le_rfl, Ideal.mul_le_right, hI, hI⟩, hW,
      Nat.cast_injective ((spanRank_eq_generatorCount hI).symm.trans hk)⟩
  · rintro ⟨p, hp, hW, hk⟩
    exact ⟨p.1, hp.2.2.1, hW, by rw [spanRank_eq_generatorCount hp.2.2.1, hk]⟩

end Published2.Links.PlaneCurve
