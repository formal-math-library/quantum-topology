/-
The relation of the equivariant Chern classes on the vectors of one weight.
-/
import Canon.Lemmas.GromovWitten.ChernClass.InfinityClass
import Canon.Lemmas.GromovWitten.VirtualClass.BundleTopology
import Canon.Lemmas.GromovWitten.VirtualClass.HomotopyBundle
import Canon.Lemmas.GromovWitten.VirtualClass.ParameterValue

/-!
# The equivariant Chern classes on the vectors of one weight

Let the multiplicative group act on a complex vector bundle `p : W → M` over an orbifold, and let
`F` be a space with a map to the fixed points of `M`.  The equivariant Chern classes of the bundle
have values in the polynomials over the cohomology of `F`.  Let `P` be a space over `F` with a map
to the vectors over these points, such that `t ^ m` acts on them as the number `t ^ k`.  Then the
values satisfy on `P` the relation of Chern classes, with the variable moved by the weight `k / m`.

## Main definitions

* `GromovWitten.VirtualClass.twistMap`: the vectors of one weight in the homotopy quotient.

## Main results

* `GromovWitten.VirtualClass.borelPullback_chern`: the relation.
-/

open Set Topology AlgebraicTopology StableMappingClass StableMappingClass.Recon Polynomial

noncomputable section

namespace GromovWitten.VirtualClass

attribute [local instance] nonzeroSeqAction scalarAction

variable {W M F P : Type} [TopologicalSpace W] [TopologicalSpace M] [TopologicalSpace F]
  [TopologicalSpace P] [MulAction (Unit → ℂˣ) W] [MulAction (Unit → ℂˣ) M]
  [ContinuousSMul (Unit → ℂˣ) M] [MulAction ℂ W] [SMulCommClass (Unit → ℂˣ) ℂ W]
  [MulAction (Unit → ℂˣ) P] [ContinuousSMul (Unit → ℂˣ) P]

/-- A vector of the homotopy quotient vanishes only when it does so. -/
theorem zero_smul_eq_of_toHomotopyQuotient {x : W} {e : Unit → NonzeroSeq}
    (h : (0 : ℂ) • toHomotopyQuotient (x, e) = toHomotopyQuotient (x, e)) : (0 : ℂ) • x = x := by
  obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 h
  have h1 : t.1 () • e () = e () := congrFun (congrArg Prod.snd ht) ()
  have h2 : t = 1 := Subtype.ext (funext fun _ => Units.ext (smul_left_injective ℂ (e ()).2
    ((congrArg Subtype.val h1).trans (one_smul ℂ _).symm)))
  rw [h2, one_smul] at ht
  exact (congrArg Prod.fst ht).symm

/-- A vector and a number, with a sequence. -/
def coneSeq : C(CompletionCone W × (Unit → NonzeroSeq),
    CompletionCone (HomotopyQuotient Unit W)) where
  toFun a := ⟨(toHomotopyQuotient (a.1.1.1, a.2), a.1.1.2),
    a.1.2.imp_left (mt zero_smul_eq_of_toHomotopyQuotient)⟩
  continuous_toFun := by
    have h : Continuous fun a : CompletionCone W × (Unit → NonzeroSeq) => a.1.1 :=
      continuous_subtype_val.comp continuous_fst
    exact ((toHomotopyQuotient.continuous.comp (h.fst.prodMk continuous_snd)).prodMk
      h.snd).subtype_mk _

variable (P) in
/-- A point with two sequences, in the homotopy quotient of the homotopy quotient. -/
def toTwice : C((P × (Unit → NonzeroSeq)) × (Unit → NonzeroSeq),
    HomotopyQuotient Unit (Still (HomotopyQuotient Unit P))) :=
  (toHomotopyQuotient (P := Still (HomotopyQuotient Unit P))).comp
    ⟨fun a => (toHomotopyQuotient a.1, a.2), by fun_prop⟩

omit [ContinuousSMul (Unit → ℂˣ) P] in
variable (P) in
/-- The map to the homotopy quotient is a quotient map. -/
theorem isQuotientMap_toTwice [ContinuousSMul (Unit → ℂˣ) P] : IsQuotientMap (toTwice P) :=
  ((isOpenQuotientMap_toOrbitSpace (Q := Still (HomotopyQuotient Unit P) × (Unit → NonzeroSeq))
    (⊤ : Subgroup (Unit → ℂˣ))).comp ((isOpenQuotientMap_toOrbitSpace
      (⊤ : Subgroup (Unit → ℂˣ))).prodMap IsOpenQuotientMap.id)).isQuotientMap

/-- The vector of a point with the product of two sequences. -/
def twistSeq (φ : C(P, CompletionCone W)) (ν ν' : C(NonzeroSeq, NonzeroSeq)) :
    C((P × (Unit → NonzeroSeq)) × (Unit → NonzeroSeq),
      HomotopyQuotient Unit (CompletionCone (HomotopyQuotient Unit W))) :=
  toHomotopyQuotient.comp ⟨fun a => (coneSeq (φ a.1.1, fun _ => ν (a.2 ())),
    fun _ => seqMul (a.1.2 (), ν' (a.2 ()))), by fun_prop⟩

variable {φ : C(P, CompletionCone W)} {m k : ℤ} {ν ν' : C(NonzeroSeq, NonzeroSeq)}

/-- A power of the group on a sequence is a scalar on a vector of one weight. -/
theorem coneSeq_pow {q : CompletionCone W} {s : ℂˣ}
    (hs : (fun _ => s ^ m : Unit → ℂˣ) • q.1.1 = ((s ^ k : ℂˣ) : ℂ) • q.1.1)
    (hn : ((s ^ k : ℂˣ) : ℂ) * q.1.2 = q.1.2) (e : Unit → NonzeroSeq) :
    coneSeq (q, (fun _ => s ^ m : Unit → ℂˣ) • e) =
      (fun _ => s ^ (-k) : Unit → ℂˣ) • coneSeq (q, e) := by
  refine Subtype.ext (Prod.ext (toOrbitSpace_eq_iff.2 ⟨⟨fun _ => s ^ m, Subgroup.mem_top _⟩,
    Prod.ext ?_ rfl⟩) ?_)
  · refine (smul_comm (fun _ => s ^ m : Unit → ℂˣ) ((s ^ (-k) : ℂˣ) : ℂ) q.1.1).trans ?_
    rw [hs, ← mul_smul, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one, one_smul]
  · change q.1.2 = ((s ^ (-k) : ℂˣ) : ℂ) * q.1.2
    conv_rhs => rw [← hn, ← mul_assoc, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one,
      one_mul]

variable (hφ : ∀ (t : Unit → ℂˣ) x, φ (t • x) = t • φ x)
  (ht : ∀ (t : ℂˣ) x, (fun _ => t ^ m : Unit → ℂˣ) • (φ x).1.1 = ((t ^ k : ℂˣ) : ℂ) • (φ x).1.1)
  (hn : ∀ (t : ℂˣ) x, ((t ^ k : ℂˣ) : ℂ) * (φ x).1.2 = (φ x).1.2)
  (hν : ∀ (t : ℂˣ) v, ν (t • v) = t ^ m • ν v) (hν' : ∀ (t : ℂˣ) v, ν' (t • v) = t ^ (-k) • ν' v)

include hφ ht hn hν hν'

omit [ContinuousSMul (Unit → ℂˣ) P] in
/-- The vector does not depend on the sequences. -/
theorem factorsThrough_twistSeq :
    Function.FactorsThrough (twistSeq φ ν ν') (toTwice P) := by
  rintro ⟨a, e⟩ ⟨b, e'⟩ h
  obtain ⟨s, hs⟩ := toOrbitSpace_eq_iff.1 h
  obtain ⟨t, ht'⟩ := toOrbitSpace_eq_iff.1 (congrArg Prod.fst hs).symm
  obtain rfl : s • e' = e := congrArg Prod.snd hs
  obtain rfl : t • b = a := ht'
  refine toOrbitSpace_eq_iff.2 ⟨⟨fun _ => t.1 () * s.1 () ^ (-k), Subgroup.mem_top _⟩,
    Prod.ext ?_ (funext fun _ => ?_)⟩
  · refine (mul_smul t.1 (fun _ => s.1 () ^ (-k) : Unit → ℂˣ) _).trans ?_
    refine (congrArg (t.1 • ·) (coneSeq_pow (ht (s.1 ()) b.1) (hn (s.1 ()) b.1) _)).symm.trans ?_
    refine Eq.trans ?_ (congrArg₂ (fun q e => coneSeq (q, e)) (hφ t.1 b.1)
      (funext fun _ => hν (s.1 ()) (e' ()))).symm
    rfl
  · exact (seqMul_smul _ _ _ _).symm.trans
      (congrArg (fun v => seqMul (t.1 () • b.2 (), v)) (hν' (s.1 ()) (e' ())).symm)

/-- The map of the homotopy quotient for the trivial action that the vectors of one weight give. -/
def twistMap : C(HomotopyQuotient Unit (Still (HomotopyQuotient Unit P)),
    HomotopyQuotient Unit (CompletionCone (HomotopyQuotient Unit W))) :=
  (isQuotientMap_toTwice P).lift (twistSeq φ ν ν') (factorsThrough_twistSeq hφ ht hn hν hν')

/-- The value of the map. -/
theorem twistMap_toTwice (a) :
    twistMap hφ ht hn hν hν' (toTwice P a) = twistSeq φ ν ν' a :=
  DFunLike.congr_fun ((isQuotientMap_toTwice P).lift_comp (twistSeq φ ν ν')
    (factorsThrough_twistSeq hφ ht hn hν hν')) a

/-- The class of the coordinate. -/
theorem pullback_twistMap [ContinuousSMul ℂ (HomotopyQuotient Unit W)]
    (h : singularCohomologyB.map ℂ ℂ 2 (seqLineMap hν') seqClass = ((-k : ℤ) : ℂ) • seqClass) :
    ComplexCohomology.pullback (twistMap hφ ht hn hν hν')
        (borelParameter (CompletionCone (HomotopyQuotient Unit W))) =
      ComplexCohomology.pullback toBase (borelParameter P) -
        (k : ℂ) • parameter (HomotopyQuotient Unit P) := by
  let σ : C(HomotopyQuotient Unit P, SeqLine) :=
    homotopyQuotientMap (P := P) (P' := Still Unit) id (ContinuousMap.const _ ()) fun _ _ => rfl
  have hσ : ComplexCohomology.pullback σ (borelParameter (Still Unit)) = borelParameter P :=
    pullback_borelParameter _ _
  let r : C(HomotopyQuotient Unit (CompletionCone (HomotopyQuotient Unit W)), SeqLine) :=
    homotopyQuotientMap (P' := Still Unit) id (ContinuousMap.const _ ()) fun _ _ => rfl
  have hr : ComplexCohomology.pullback r (borelParameter (Still Unit)) = borelParameter _ :=
    pullback_borelParameter _ _
  have h1 : r.comp (twistMap hφ ht hn hν hν') = seqLineMul.comp (powerMap σ hν') :=
    ContinuousMap.ext fun u => by
      obtain ⟨a, rfl⟩ := (isQuotientMap_toTwice P).surjective u
      exact congrArg r (twistMap_toTwice hφ ht hn hν hν' a)
  have h2 : ComplexCohomology.pullback seqLineMul (borelParameter (Still Unit)) =
      ComplexCohomology.pullback toBase (borelParameter (Still Unit)) + parameter SeqLine := by
    rw [borelParameter, parameter, ComplexCohomology.of, ComplexCohomology.of,
      DirectSum.lof_eq_of, DirectSum.lof_eq_of]
    refine (singularCohomologyRingMap_of _ _ _ _).trans ((congrArg _ map_seqLineMul).trans
      ((map_add _ _ _).trans (congrArg (· + _) (singularCohomologyRingMap_of _ _ _ _).symm)))
  rw [← hr, pullback_pullback, h1, ← pullback_pullback, h2, map_add, pullback_powerMap_parameter h,
    pullback_pullback, toBase_comp_powerMap, ← pullback_pullback, hσ, Int.cast_neg, neg_smul,
    ← sub_eq_add_neg]

omit hν hν' in
/-- **The relation of the Chern classes on the vectors of one weight.** -/
theorem borelPullback_chern [T2Space M] {p : C(W, M)}
    {hp : ∀ (t : Unit → ℂˣ) x, p (t • x) = t • p x} {g : C(P, F)}
    (hg : ∀ (t : Unit → ℂˣ) x, g (t • x) = g x) {f : C(F, M)}
    (hf : ∀ (t : Unit → ℂˣ) y, t • f y = f y) (hpf : ∀ x, p (φ x).1.1 = f (g x)) {r : ℕ}
    {c : ℕ → ComplexCohomology (HomotopyQuotient Unit M)}
    (hc : IsChernClasses (quotientProj p hp) r c) (a : ℂ) :
    borelPullback g hg (∑ j ∈ Finset.range (r + 1), C (atNumber F (m * a)
      (ComplexCohomology.pullback (borelInclusion f hf) (c j))) * (X - C ((k * a) • 1)) ^
        (r + 1 - j)) = 0 := by
  obtain ⟨ν, hν, h⟩ := exists_seqPow m
  obtain ⟨ν', hν', h'⟩ := exists_seqPow (-k)
  obtain ⟨hb, -, -, -, π, ζ, hπ, hζ, h0⟩ := hc
  have := hb.t2Space
  have := hb.continuousSMul
  let g' : C(HomotopyQuotient Unit P, F) := toBase.comp (homotopyQuotientMap id (toStill g) hg)
  have h1 : π.comp ((CompletionCone.borelToCompletion _).comp (twistMap hφ ht hn hν hν')) =
      (borelInclusion f hf).comp (powerMap g' hν) := ContinuousMap.ext fun u => by
    obtain ⟨⟨⟨x, e⟩, e'⟩, rfl⟩ := (isQuotientMap_toTwice P).surjective u
    refine (congrArg (π.comp (CompletionCone.borelToCompletion _))
      (twistMap_toTwice hφ ht hn hν hν' _)).trans ?_
    refine (hπ _ _ _).trans ?_
    exact congrArg (fun y => toHomotopyQuotient (ι := Unit) (P := M) (y, fun _ => ν (e' ())))
      (hpf x)
  have h2 := congrArg (fun z => atNumber (HomotopyQuotient Unit P) a
    (ComplexCohomology.pullback (twistMap hφ ht hn hν hν')
      (ComplexCohomology.pullback (CompletionCone.borelToCompletion _) z))) h0
  simp only [map_zero, map_sum, map_mul, map_pow, pullback_of_isInfinityClass hζ] at h2
  rw [map_sum, ← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_sub, borelPullback_X, borelPullback_C, borelPullback_C]
  refine congrArg₂ (· * ·) ?_ (congrArg (· ^ (r + 1 - j)) ?_)
  · refine (atNumber_pullback_powerMap (g := g') h a _).symm.trans (congrArg _ ?_)
    rw [pullback_pullback, pullback_pullback, pullback_pullback, h1]
  · refine Eq.trans ?_ (congrArg (atNumber (HomotopyQuotient Unit P) a)
      (pullback_twistMap hφ ht hn hν hν' h')).symm
    rw [map_sub, atNumber_smul, atNumber_parameter, ← ofPolynomial_C, atNumber_ofPolynomial_C,
      smul_smul, map_smul, map_one]
    rfl

end GromovWitten.VirtualClass
