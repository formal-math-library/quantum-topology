import Canon.Lemmas.HuberRing.LaurentSeriesField
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Two complete nonarchimedean fields of characteristic `p`

* `LaurentFp p`: the field `𝔽_p((X))` with the norm of its `X`-adic valuation. It is complete and
  not perfect: `X` has no `p`-th root.
* `PerfectoidFp p`: the completion of an algebraic closure of `𝔽_p((X))` for the norm extending
  the `X`-adic one. It is complete and perfect.

Both are types of their own, so that the norms are instances on them only; the norms on
`𝔽_p((X))` and on its algebraic closure are local to this file.
-/

noncomputable section

namespace PerfectoidFieldFp

open scoped PowerSeries LaurentSeries

variable (p : ℕ) [hp : Fact p.Prime]

local instance isRankOneDiscrete :
    (Valued.v : Valuation (ZMod p)⸨X⸩ (WithZero (Multiplicative ℤ))).IsRankOneDiscrete :=
  LaurentSeriesField.isRankOneDiscrete (ZMod p)

local instance rankOne :
    (Valued.v : Valuation (ZMod p)⸨X⸩ (WithZero (Multiplicative ℤ))).RankOne :=
  Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two

local instance normedLaurent : NontriviallyNormedField (ZMod p)⸨X⸩ :=
  Valued.toNontriviallyNormedField _ _

local instance ultrametricLaurent : IsUltrametricDist (ZMod p)⸨X⸩ :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (Valued.isNonarchimedean_norm (ZMod p)⸨X⸩ (WithZero (Multiplicative ℤ)))

local instance normedAlgClosure : NontriviallyNormedField (AlgebraicClosure (ZMod p)⸨X⸩) :=
  spectralNorm.nontriviallyNormedField (ZMod p)⸨X⸩ (AlgebraicClosure (ZMod p)⸨X⸩)

local instance normedAlgebraAlgClosure :
    NormedAlgebra (ZMod p)⸨X⸩ (AlgebraicClosure (ZMod p)⸨X⸩) :=
  spectralNorm.normedAlgebra _ _

local instance ultrametricAlgClosure : IsUltrametricDist (AlgebraicClosure (ZMod p)⸨X⸩) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := (ZMod p)⸨X⸩) (L := AlgebraicClosure (ZMod p)⸨X⸩))

local instance charPAlgClosure : CharP (AlgebraicClosure (ZMod p)⸨X⸩) p :=
  charP_of_injective_algebraMap
    (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)⸨X⸩)).injective p

/-- The field `𝔽_p((X))` of Laurent series, with the norm of its `X`-adic valuation. -/
def LaurentFp : Type := (ZMod p)⸨X⸩

instance : NontriviallyNormedField (LaurentFp p) := normedLaurent p

instance : IsUltrametricDist (LaurentFp p) := ultrametricLaurent p

instance : CompleteSpace (LaurentFp p) := inferInstanceAs (CompleteSpace (ZMod p)⸨X⸩)

/-- The variable `X` of `𝔽_p((X))` has no `p`-th root: the Frobenius of `𝔽_p((X))` is not
surjective. -/
theorem LaurentFp.not_surjective_pow : ¬ Function.Surjective fun x : LaurentFp p => x ^ p := by
  have key : ¬ Function.Surjective fun x : (ZMod p)⸨X⸩ => x ^ p := fun h => by
    obtain ⟨y, hy⟩ := h ((PowerSeries.X : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)
    have h1 := LaurentSeriesField.le_valuation_X_sub_pow (K := ZMod p) hp.out.two_le y
    have h2 : ((PowerSeries.X : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) - y ^ p = 0 := sub_eq_zero.2 hy.symm
    have h3 : (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) ≤ 0 :=
      le_of_le_of_eq h1 ((congrArg _ h2).trans (map_zero _))
    exact WithZero.exp_ne_zero (le_antisymm h3 zero_le)
  exact key

/-- The completion of an algebraic closure of `𝔽_p((X))`, for the norm extending the `X`-adic
one. -/
def PerfectoidFp : Type := UniformSpace.Completion (AlgebraicClosure (ZMod p)⸨X⸩)

instance : NontriviallyNormedField (PerfectoidFp p) where
  __ := (inferInstance : NormedField (UniformSpace.Completion (AlgebraicClosure (ZMod p)⸨X⸩)))
  non_trivial := by
    obtain ⟨x, hx⟩ :=
      NontriviallyNormedField.non_trivial (α := AlgebraicClosure (ZMod p)⸨X⸩)
    exact ⟨(x : UniformSpace.Completion (AlgebraicClosure (ZMod p)⸨X⸩)), by
      rwa [UniformSpace.Completion.norm_coe]⟩

instance : IsUltrametricDist (PerfectoidFp p) :=
  (IsUltrametricDist.of_normedAlgebra (AlgebraicClosure (ZMod p)⸨X⸩) :
    IsUltrametricDist (UniformSpace.Completion (AlgebraicClosure (ZMod p)⸨X⸩)))

instance : CompleteSpace (PerfectoidFp p) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (AlgebraicClosure (ZMod p)⸨X⸩)))

instance : CharP (PerfectoidFp p) p :=
  charP_of_injective_ringHom (UniformSpace.Completion.coeRingHom
    (α := AlgebraicClosure (ZMod p)⸨X⸩)).injective p

instance : Algebra (ZMod p) (PerfectoidFp p) := ZMod.algebra _ p

/-- Every element of the completion has a `p`-th root: `p`-th roots exist on the dense algebraic
closure, and a sequence whose `p`-th powers converge is a Cauchy sequence. -/
theorem PerfectoidFp.exists_pow_eq (x : PerfectoidFp p) : ∃ y : PerfectoidFp p, y ^ p = x := by
  have hx : x ∈ closure (Set.range fun y : PerfectoidFp p => y ^ p) := by
    refine closure_mono ?_ (UniformSpace.Completion.denseRange_coe x)
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z hp.out.pos
    exact ⟨(w : UniformSpace.Completion (AlgebraicClosure (ZMod p)⸨X⸩)), by
      rw [← hw]; exact (map_pow UniformSpace.Completion.coeRingHom w p).symm⟩
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  choose y hy using hu
  have hy' : ∀ n, y n ^ p = u n := hy
  have key : ∀ a b : PerfectoidFp p, ‖a - b‖ ^ p = ‖a ^ p - b ^ p‖ := fun a b => by
    rw [← norm_pow, sub_pow_char]
  have hc : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε ^ p) (pow_pos hε p)
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN m hm n hn
    rw [dist_eq_norm, ← hy' m, ← hy' n, ← key] at this
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ p hε.le this
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, tendsto_nhds_unique (hz.pow p) ?_⟩
  have : (fun n => y n ^ p) = u := funext hy'
  rw [this]; exact hlim

instance : PerfectRing (PerfectoidFp p) p :=
  PerfectRing.ofSurjective _ p fun x =>
    let ⟨y, hy⟩ := PerfectoidFp.exists_pow_eq p x
    ⟨y, by rw [frobenius_def, hy]⟩

end PerfectoidFieldFp
