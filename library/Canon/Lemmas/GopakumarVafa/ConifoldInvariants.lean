/-
The Gromov–Witten invariants of the resolved conifold.
-/
import Canon.Lemmas.GopakumarVafa.ConifoldGeometry
import Canon.Lemmas.GopakumarVafa.ConifoldPartition
import Canon.Lemmas.TopologicalVertex.Gluing.Assembly

/-!
# The invariants of the resolved conifold from the glued vertices

The resolved conifold has one compact invariant curve, so its effective classes are the multiples
`d [ℙ¹]` and a labelling of degree `n` is one partition of `n` at the curve.  Two vertices with one
non-empty leg sum to the exponential of `∑ -ς(d) ^ (-2) Q ^ d / d`, and the logarithm of a series
being unique, the invariants are the multiple-cover numbers.

## Main definitions

* `GopakumarVafa.conifoldSources`: the curve, seen from the triangle at the origin.
* `GopakumarVafa.conifoldLabelling`: the labelling with one partition on the curve.

## Main results

* `GopakumarVafa.gluingCoeff_conifoldClass`: the glued vertices of degree `n`.
* `GopakumarVafa.graphNumber_conifoldClass`: the sums over graphs are `conifoldNumber g d`.
* `GopakumarVafa.gwInvariant_conifoldClass`: the invariants are `conifoldNumber g d`.
-/

noncomputable section

namespace GopakumarVafa

open GromovWitten ToricTriangulation TopologicalVertex SymmetricFunction Homfly.TorusKnot Finset

/-- The zero section seen from the triangle at the origin. -/
def conifoldSources : resolvedConifold.SourceChoice where
  sides := {conifoldCurve}
  mem_iff_swap_notMem e := by
    rcases interiorSide_eq_or e with rfl | rfl
    · simp [conifoldCurve_swap_ne]
    · exact iff_of_false conifoldCurve_swap_ne (not_not_intro rfl)

/-- The labelling with the partition `ν` at the source of the curve. -/
def conifoldLabelling (ν : YoungDiagram) :
    Fin resolvedConifold.numTriangles × Fin 3 → YoungDiagram :=
  fun a => if a = conifoldCurve.source then ν
    else if a = conifoldCurve.target then ν.transpose else ⊥

/-- The source and the target of the zero section differ. -/
theorem conifoldCurve_target_ne : conifoldCurve.target ≠ conifoldCurve.source := fun h =>
  absurd (congrArg (fun a => a.1.val) h) Nat.one_ne_zero

/-- The value at the source. -/
@[simp]
theorem conifoldLabelling_source (ν : YoungDiagram) :
    conifoldLabelling ν conifoldCurve.source = ν :=
  if_pos rfl

/-- The value at the target. -/
@[simp]
theorem conifoldLabelling_target (ν : YoungDiagram) :
    conifoldLabelling ν conifoldCurve.target = ν.transpose := by
  rw [conifoldLabelling, if_neg conifoldCurve_target_ne, if_pos rfl]

/-- The class of a labelling is the size of the partition at the source. -/
theorem labellingClass_conifold
    (L : Fin resolvedConifold.numTriangles × Fin 3 → YoungDiagram) :
    labellingClass conifoldSources L = conifoldClass (L conifoldCurve.source).card := by
  rw [labellingClass, conifoldSources, finsum_mem_singleton, conifoldClass]

/-- The labellings of degree `n` are the partitions of `n`. -/
theorem setOf_labelling_conifold (n : ℕ) :
    {L | resolvedConifold.IsGluingLabelling L ∧
      labellingClass conifoldSources L = conifoldClass n} =
      conifoldLabelling '' ({ν : YoungDiagram | ν.card = n}) := by
  ext L
  constructor
  · rintro ⟨hL, hc⟩
    refine ⟨L conifoldCurve.source, conifoldClass_injective ((labellingClass_conifold L).symm.trans
      hc), funext fun a => ?_⟩
    rw [conifoldLabelling]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
      exact (hL.2 _ _ conifoldCurve.2).symm
    · refine (hL.1 a fun b hb => ?_).symm
      rcases interiorSide_eq_or ⟨(a, b), hb⟩ with h | h
      · exact h1 (congrArg InteriorSide.source h)
      · exact h2 (congrArg InteriorSide.source h)
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨⟨fun a ha => ?_, fun a b hab => ?_⟩, ?_⟩
    · rw [conifoldLabelling,
        if_neg fun h => ha conifoldCurve.target (by rw [h]; exact conifoldCurve.2),
        if_neg fun h => ha conifoldCurve.source (by rw [h]; exact conifoldCurve.swap.2)]
    · rcases interiorSide_eq_or ⟨(a, b), hab⟩ with h | h
      · obtain ⟨rfl, rfl⟩ : a = conifoldCurve.source ∧ b = conifoldCurve.target :=
          ⟨congrArg InteriorSide.source h, congrArg InteriorSide.target h⟩
        simp
      · obtain ⟨rfl, rfl⟩ : a = conifoldCurve.target ∧ b = conifoldCurve.source :=
          ⟨congrArg InteriorSide.source h, congrArg InteriorSide.target h⟩
        simp
    · rw [labellingClass_conifold, conifoldLabelling_source]
      exact congrArg _ hν

/-- **The glued vertices of degree `n`** are those of two legs, with the sign `(-1) ^ n`. -/
theorem gluingCoeff_conifoldClass (n : ℕ) :
    invertVariable (resolvedConifold.gluingCoeff conifoldSources (conifoldClass n)) =
      ∑ ν ∈ (YoungDiagram.finite_setOf_card n).toFinset,
        (-1) ^ n * (vertex ⊥ ⊥ ν * vertex ⊥ ⊥ ν.transpose) := by
  rw [gluingCoeff, setOf_labelling_conifold,
    finsum_mem_image (fun ν _ ν' _ h => by simpa using congrFun h conifoldCurve.source),
    finsum_mem_eq_finite_toFinset_sum _ (YoungDiagram.finite_setOf_card n), map_sum]
  refine sum_congr rfl fun ν hν => ?_
  have hcard : ν.card = n := by simpa using hν
  have hside : sideFactor (conifoldLabelling ν) conifoldCurve = (-1) ^ n := by
    have hf : conifoldCurve.framing = 0 := by decide
    simp [sideFactor, hf, hcard]
  have hfac : ∀ μ : YoungDiagram, invertVariable (crystalVertex ⊥ μ ⊥) = vertex ⊥ ⊥ μ := fun μ => by
    rw [crystalVertex, invertVariable_invertVariable, ← Continuation.vertex_rotate]
  have h0 : triangleFactor (conifoldLabelling ν) conifoldCurve.source.1 = crystalVertex ⊥ ν ⊥ := rfl
  have h1 : triangleFactor (conifoldLabelling ν) conifoldCurve.target.1 =
      crystalVertex ⊥ ν.transpose ⊥ := rfl
  rw [show conifoldSources.sides = {conifoldCurve} from rfl, finprod_mem_singleton, hside,
    show (univ : Finset (Fin resolvedConifold.numTriangles)) =
      {conifoldCurve.source.1, conifoldCurve.target.1} from rfl, prod_pair (by decide), h0, h1,
    map_mul, map_mul, map_pow, map_neg, map_one, hfac, hfac]

/-- Different from zero are the classes of positive degree. -/
theorem conifoldClass_ne_zero {k : ℕ} (hk : k ≠ 0) : conifoldClass k ≠ 0 := fun h =>
  hk (conifoldClass_injective (h.trans (zero_nsmul _).symm))

/-- **The sums over the graphs of the resolved conifold** are the multiple-cover numbers. -/
theorem graphNumber_conifoldClass (g : ℕ) {d : ℕ} (hd : 0 < d) :
    resolvedConifold.graphNumber g (conifoldClass d) =
      algebraMap ℚ EquivariantField (conifoldNumber g d) := by
  classical
  have hexp := fun S β => decompositionSum_eq_couplingExpansion (X := resolvedConifold) S β
  have hex : ∀ (g k : ℕ), ∃ r : ℚ, (if k = 0 then 0 else
      resolvedConifold.graphNumber g (conifoldClass k)) = algebraMap ℚ EquivariantField r :=
    fun g k => by
      split_ifs with h
      · exact ⟨0, (map_zero _).symm⟩
      · exact graphNumber_mem_range hexp g (conifoldClass_ne_zero h)
  choose q hq using hex
  rw [← if_neg (show ¬d = 0 by omega) (t := (0 : EquivariantField))
      (e := resolvedConifold.graphNumber g (conifoldClass d)), hq,
    eq_conifoldNumber_of_exp (F := EquivariantField) (N := q) (fun n => ?_) hd]
  have hser : ∀ k, signedSeries EquivariantField (fun g => q g k) =
      resolvedConifold.connectedSeries (conifoldClass k) := fun k => by
    ext m
    rw [coeff_signedSeries]
    by_cases hm : ∃ g : ℕ, m = 2 * (g : ℤ) - 2
    · obtain ⟨g, rfl⟩ := hm
      rcases eq_or_ne k 0 with rfl | hk
      · have hz := hq g 0
        rw [if_pos rfl, eq_comm, map_eq_zero] at hz
        simp [coeff_genusSeries, hz, connectedSeries, conifoldClass, HahnSeries.coeff_single_mul,
          PowerSeries.coeff_coe]
      · rw [coeff_genusSeries, coeff_connectedSeries _ (conifoldClass_ne_zero hk),
          ← if_neg hk (t := (0 : EquivariantField))
            (e := resolvedConifold.graphNumber g (conifoldClass k)),
          hq, map_mul, map_pow, map_neg, map_one]
    · simp only [not_exists] at hm
      rw [coeff_genusSeries_of_ne _ hm, map_zero, connectedSeries, HahnSeries.coeff_single_mul,
        one_mul, PowerSeries.coeff_coe]
      split_ifs with hneg
      · rfl
      · rw [PowerSeries.coeff_mk, if_neg]
        rintro ⟨⟨r, hr⟩, -⟩
        exact hm r (by omega)
  have hsupp : ∀ β, resolvedConifold.connectedSeries β ≠ 0 →
      β ∈ resolvedConifold.invariantCurveMonoid := fun β h => by
    by_contra hβ
    refine h ?_
    simp only [connectedSeries, resolvedConifold.graphNumber_eq_zero _ hβ, mul_zero, ite_self]
    rw [show (PowerSeries.mk fun _ => (0 : EquivariantField)) = 0 from rfl, map_zero, mul_zero]
  have hpart := finsum_mem_lists_eq_completeOfPowerSum (C := curveClass conifoldCurve)
    (f := resolvedConifold.connectedSeries) conifoldClass_injective
    (fun b hb => exists_eq_conifoldClass (hsupp b hb)) n
  calc completeOfPowerSum
        (fun k => (k : LaurentSeries EquivariantField) *
          signedSeries EquivariantField (fun g => q g k)) n
      = completeOfPowerSum (fun k => (k : LaurentSeries EquivariantField) *
          resolvedConifold.connectedSeries (conifoldClass k)) n :=
        completeOfPowerSum_congr (fun k _ => by rw [hser]) n
    _ = decompositionSum (X := resolvedConifold) (conifoldClass n) := by
        rw [decompositionSum]
        refine hpart.symm.trans ?_
        rw [finsum_mem_eq_sum_of_subset _ (t := resolvedConifold.decompositions (conifoldClass n))]
        · refine sum_congr rfl fun l _ => congrArg₂ _ ?_ rfl
          rw [← map_natCast (algebraMap ℚ EquivariantField), ← map_inv₀]
          exact RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ (LaurentSeries EquivariantField))
            (HahnSeries.C.comp (algebraMap ℚ EquivariantField))) _
        · rintro l ⟨⟨h0, hs⟩, hne⟩
          rw [Finset.mem_coe, mem_decompositions]
          refine ⟨fun c hc => hsupp c fun hz => hne ?_, h0, hs⟩
          dsimp only
          rw [List.prod_eq_zero (List.mem_map.2 ⟨c, hc, hz⟩), mul_zero]
        · intro l hl
          exact (mem_decompositions _).1 hl |>.2
    _ = completeOfPowerSum (fun k => -(varsigma (k : EquivariantField))⁻¹ ^ 2) n := by
        rw [decompositionSum_eq_couplingExpansion conifoldSources, gluingCoeff_conifoldClass,
          sum_neg_one_pow_mul_vertex_mul_vertex_transpose, ringHom_completeOfPowerSum]
        refine completeOfPowerSum_congr (fun k hk => ?_) n
        have hc : (⊥ : YoungDiagram).colLen 0 = 0 := by
          by_contra hne
          exact YoungDiagram.notMem_bot _
            (YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne))
        rw [map_neg, map_pow, ← couplingExpansion_shiftedPowerSum_bot hk, shiftedPowerSum, hc,
          Finset.sum_range_zero, add_zero]

/-- **The Gromov–Witten invariants of the resolved conifold** are the multiple-cover numbers if the
Hodge integrals are the numbers of the recursions up to their genus. -/
theorem gwInvariant_conifoldClass {g : ℕ} (H : HasHodgeNumbers g) {d : ℕ} (hd : 0 < d) :
    resolvedConifold.gwInvariant g (conifoldClass d) =
      algebraMap ℚ EquivariantField (conifoldNumber g d) := by
  rw [gwInvariant_eq_graphNumber H (conifoldClass_ne_zero hd.ne'), graphNumber_conifoldClass g hd]

end GopakumarVafa
