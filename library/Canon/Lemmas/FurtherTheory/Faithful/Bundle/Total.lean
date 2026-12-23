/-
The circle bundle of the lines over the representations, on the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Line
import Canon.Lemmas.UnitaryApprox.Base
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# The circle bundle over the moduli space

The unit vectors of the lines of a `RelatorLine` form a compact space on which `SU(n)` acts.  Its
quotient is a compact Hausdorff space with a free action of the circle, whose orbits are the
fibres of the projection to the moduli space.

## Main definitions and results

* `FurtherTheory.Faithful.RelatorLine.UnitVector`: the unit vectors of the lines.
* `FurtherTheory.Faithful.RelatorLine.Total`: their classes under `SU(n)`.
* `FurtherTheory.Faithful.RelatorLine.toModuli`: the projection to the moduli space.
* `FurtherTheory.Faithful.RelatorLine.toModuli_eq_iff`: its fibres are the orbits of the circle.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-! ### The space of representations -/

instance : CompactSpace (specialUnitaryGroup (Fin n) ℂ) :=
  isCompact_iff_compactSpace.1 UnitaryApprox.isCompact_specialUnitaryGroup

instance : IsTopologicalGroup (specialUnitaryGroup (Fin n) ℂ) where
  continuous_inv := Continuous.subtype_mk continuous_subtype_val.matrix_conjTranspose _

/-- The value of a representation at a word depends continuously on its values at the
generators. -/
theorem continuous_lift_apply {α G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (w : FreeGroup α) : Continuous fun f : α → G => FreeGroup.lift f w := by
  induction w using FreeGroup.induction_on with
  | C1 => simpa only [map_one] using continuous_const
  | of x => simpa only [FreeGroup.lift_apply_of] using continuous_apply x
  | inv_of x h => simp only [map_inv]; exact h.inv
  | mul x y hx hy => simp only [map_mul]; exact hx.mul hy

instance : CompactSpace (centralHolonomyVariety g _ (specialUnitaryCentre n d)) :=
  isCompact_iff_compactSpace.1 <| IsClosed.isCompact <|
    (show IsClosed {ρ : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ |
        ∀ r ∈ surfaceExtensionRels g, FreeGroup.lift ρ r = 1} by
      simp only [Set.ofPred_forall]
      exact isClosed_biInter fun r _ =>
        isClosed_eq (continuous_lift_apply r) continuous_const).inter
    (isClosed_eq (continuous_apply none) continuous_const)

theorem continuous_entries : Continuous (entries : centralHolonomyVariety g _
    (specialUnitaryCentre n d) → Fin g × Fin 2 → Fin n → Fin n → ℂ) :=
  continuous_pi fun x => continuous_pi fun i => continuous_pi fun j =>
    (continuous_subtype_val.comp ((continuous_apply (some x)).comp
      continuous_subtype_val)).matrix_elem i j

/-- The entries of a unit vector are at most one. -/
theorem norm_apply_le_one {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : star v ⬝ᵥ v = 1) (i : ι) :
    ‖v i‖ ≤ 1 := by
  have h : ∑ j, ‖v j‖ ^ 2 = 1 := by
    have := congrArg Complex.re hv
    simpa [dotProduct, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow] using this
  refine (sq_le_one_iff₀ (norm_nonneg _)).1 (h ▸ ?_)
  exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

namespace RelatorLine

variable (L : RelatorLine g n d)

instance : Fintype L.ι := L.fintype

instance : DecidableEq L.ι := L.decidableEq

theorem continuous_proj : Continuous fun ρ : centralHolonomyVariety g _
    (specialUnitaryCentre n d) => L.proj (entries ρ) :=
  continuous_matrix fun i j => continuous_iff_continuousAt.2 fun ρ =>
    (L.contDiffAt_proj ρ i j).continuousAt.comp continuous_entries.continuousAt

theorem continuous_act : Continuous fun k : specialUnitaryGroup (Fin n) ℂ => L.act k.1 :=
  continuous_matrix fun i j => (L.contDiff_act i j).continuous.comp continuous_subtype_val

theorem star_act_mul (k : specialUnitaryGroup (Fin n) ℂ) : star (L.act k.1) * L.act k.1 = 1 :=
  mul_eq_one_comm.1 (L.act_mul_star k)

/-- The unit vectors of the lines over the representations. -/
abbrev UnitVector : Type :=
  {p : centralHolonomyVariety g _ (specialUnitaryCentre n d) × (L.ι → ℂ) //
    star p.2 ⬝ᵥ p.2 = 1 ∧ L.proj (entries p.1) *ᵥ p.2 = p.2}

instance : CompactSpace L.UnitVector := by
  refine isCompact_iff_compactSpace.1 ((isCompact_univ.prod (isCompact_univ_pi fun _ : L.ι =>
    isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset ((isClosed_eq ?_ continuous_const).inter
      (isClosed_eq ?_ continuous_snd)) fun p hp => ⟨Set.mem_univ _, fun i _ =>
        mem_closedBall_zero_iff.2 (norm_apply_le_one hp.1 i)⟩)
  · exact continuous_snd.star.dotProduct continuous_snd
  · exact (L.continuous_proj.comp continuous_fst).matrix_mulVec continuous_snd

instance : MulAction (specialUnitaryGroup (Fin n) ℂ) L.UnitVector where
  smul k p := ⟨(ConjAct.toConjAct k • p.1.1, L.act k.1 *ᵥ p.1.2), by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, L.star_act_mul,
      vecMul_one, p.2.1], by
    have h := L.act_proj (ConjAct.toConjAct k) p.1.1
    rw [ConjAct.ofConjAct_toConjAct] at h
    rw [mulVec_mulVec, ← h, ← mulVec_mulVec, p.2.2]⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul _ p.1.1) (by
    change L.act 1 *ᵥ p.1.2 = p.1.2
    rw [L.act_one, one_mulVec]))
  mul_smul k k' p := Subtype.ext (Prod.ext (mul_smul _ _ p.1.1) (by
    change L.act (k.1 * k'.1) *ᵥ p.1.2 = L.act k.1 *ᵥ L.act k'.1 *ᵥ p.1.2
    rw [L.act_mul, mulVec_mulVec]))

variable {L} in
theorem smul_fst (k : specialUnitaryGroup (Fin n) ℂ) (p : L.UnitVector) :
    (k • p).1.1 = ConjAct.toConjAct k • p.1.1 :=
  rfl

variable {L} in
theorem smul_snd (k : specialUnitaryGroup (Fin n) ℂ) (p : L.UnitVector) :
    (k • p).1.2 = L.act k.1 *ᵥ p.1.2 :=
  rfl

instance : ContinuousSMul (specialUnitaryGroup (Fin n) ℂ) L.UnitVector where
  continuous_smul := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun x =>
      ?_) _) ?_) _
    · have h : Continuous fun q : specialUnitaryGroup (Fin n) ℂ × L.UnitVector => q.2.1.1.1 x :=
        (continuous_apply x).comp (continuous_subtype_val.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_snd)))
      exact (continuous_fst.mul h).mul continuous_fst.inv
    · exact (L.continuous_act.comp continuous_fst).matrix_mulVec
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))

instance : ProperSMul (specialUnitaryGroup (Fin n) ℂ) L.UnitVector where
  isProperMap_smul_pair := (continuous_smul.prodMk continuous_snd).isProperMap

/-- The circle bundle over the moduli space: the classes of the unit vectors under `SU(n)`. -/
def Total : Type :=
  MulAction.orbitRel.Quotient (specialUnitaryGroup (Fin n) ℂ) L.UnitVector

instance : TopologicalSpace L.Total :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient _ _))

instance : T2Space L.Total :=
  t2Space_quotient_mulAction_of_properSMul

instance : CompactSpace L.Total :=
  Quotient.compactSpace

variable {L}

/-- The class of a unit vector. -/
def UnitVector.toTotal (p : L.UnitVector) : L.Total :=
  Quotient.mk'' p

theorem UnitVector.toTotal_eq_iff {p q : L.UnitVector} :
    p.toTotal = q.toTotal ↔ ∃ k : specialUnitaryGroup (Fin n) ℂ, k • q = p :=
  Quotient.eq''

theorem UnitVector.isOpenQuotientMap_toTotal :
    IsOpenQuotientMap (UnitVector.toTotal : L.UnitVector → L.Total) :=
  MulAction.isOpenQuotientMap_quotientMk

/-! ### The action of the circle -/

instance : MulAction Circle L.UnitVector where
  smul c p := ⟨(p.1.1, (c : ℂ) • p.1.2), by
    rw [star_smul, smul_dotProduct, dotProduct_smul, p.2.1, smul_smul, smul_eq_mul, mul_one,
      Complex.star_def, Complex.conj_mul', Circle.norm_coe, Complex.ofReal_one, one_pow], by
    rw [mulVec_smul, p.2.2]⟩
  one_smul p := Subtype.ext (Prod.ext rfl (one_smul ℂ p.1.2))
  mul_smul c c' p := Subtype.ext (Prod.ext rfl (mul_smul (c : ℂ) c' p.1.2))

theorem circle_smul_fst (c : Circle) (p : L.UnitVector) : (c • p).1.1 = p.1.1 :=
  rfl

theorem circle_smul_snd (c : Circle) (p : L.UnitVector) : (c • p).1.2 = (c : ℂ) • p.1.2 :=
  rfl

instance : ContinuousSMul Circle L.UnitVector where
  continuous_smul := Continuous.subtype_mk
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_fst.smul (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))) _

instance : SMulCommClass Circle (specialUnitaryGroup (Fin n) ℂ) L.UnitVector where
  smul_comm c k p := Subtype.ext (Prod.ext rfl (mulVec_smul (L.act k.1) (c : ℂ) p.1.2).symm)

instance : MulAction Circle L.Total where
  smul c := Quotient.map' (c • ·) <| by
    rintro _ p ⟨k, rfl⟩
    exact ⟨k, (smul_comm c k p).symm⟩
  one_smul q := Quotient.inductionOn' q fun p => congrArg Quotient.mk'' (one_smul _ p)
  mul_smul c c' q := Quotient.inductionOn' q fun p => congrArg Quotient.mk'' (mul_smul c c' p)

theorem smul_toTotal (c : Circle) (p : L.UnitVector) : c • p.toTotal = (c • p).toTotal :=
  rfl

instance : ContinuousSMul Circle L.Total where
  continuous_smul := by
    refine ((IsOpenQuotientMap.id (X := Circle)).prodMap
      (UnitVector.isOpenQuotientMap_toTotal (L := L))).continuous_comp_iff.1 ?_
    exact UnitVector.isOpenQuotientMap_toTotal.continuous.comp continuous_smul

/-- The stabiliser of a representation acts trivially on its line. -/
theorem smul_eq_of_fst_eq {k : specialUnitaryGroup (Fin n) ℂ} {p : L.UnitVector}
    (h : (k • p).1.1 = p.1.1) : k • p = p := by
  refine Subtype.ext (Prod.ext h ?_)
  rw [smul_snd]
  conv_lhs => rw [← p.2.2]
  rw [mulVec_mulVec]
  exact (congrArg (· *ᵥ p.1.2) (L.act_of_smul_eq (ConjAct.toConjAct k) p.1.1 h)).trans p.2.2

/-- The action of the circle is free. -/
theorem eq_one_of_smul_eq (c : Circle) (q : L.Total) (h : c • q = q) : c = 1 := by
  obtain ⟨p, rfl⟩ := UnitVector.isOpenQuotientMap_toTotal.surjective q
  rw [smul_toTotal, UnitVector.toTotal_eq_iff] at h
  obtain ⟨k, hk⟩ := h
  have h1 : k • p = p := smul_eq_of_fst_eq (congrArg (fun q => q.1.1) hk)
  rw [h1] at hk
  have h2 : (c : ℂ) • p.1.2 = p.1.2 := (congrArg (fun q => q.1.2) hk).symm
  have h3 : (c : ℂ) * (star p.1.2 ⬝ᵥ p.1.2) = star p.1.2 ⬝ᵥ p.1.2 := by
    rw [← smul_eq_mul, ← dotProduct_smul, h2]
  rw [p.2.1, mul_one] at h3
  exact Circle.ext h3

/-! ### The projection to the moduli space -/

/-- The projection of the circle bundle to the moduli space. -/
def toModuli : L.Total → SpecialUnitaryModuli g n d :=
  Quotient.map' (fun p => p.1.1) <| by
    rintro _ p ⟨k, rfl⟩
    exact ⟨ConjAct.toConjAct k, rfl⟩

theorem toModuli_toTotal (p : L.UnitVector) : toModuli p.toTotal = Quotient.mk'' p.1.1 :=
  rfl

variable (L) in
/-- Every representation has unit vectors in its line. -/
theorem exists_unitVector (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    ∃ p : L.UnitVector, p.1.1 = ρ := by
  obtain ⟨v, hv, h⟩ := L.exists_unit ρ
  exact ⟨⟨(ρ, v), hv, by rw [h, vecMulVec_mulVec, hv, MulOpposite.op_one, one_smul]⟩, rfl⟩

/-- The projection to a line through one of its unit vectors. -/
theorem UnitVector.proj_eq (p : L.UnitVector) :
    L.proj (entries p.1.1) = vecMulVec p.1.2 (star p.1.2) := by
  obtain ⟨u, hu, h⟩ := L.exists_unit p.1.1
  have hp := p.2.2
  rw [h, vecMulVec_mulVec, op_smul_eq_smul] at hp
  have h1 := p.2.1
  rw [← hp, star_smul, smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul,
    mul_one] at h1
  rw [h, ← hp, star_smul, vecMulVec_smul, smul_vecMulVec, smul_smul, h1, one_smul]

variable (L) in
theorem star_proj (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    star (L.proj (entries ρ)) = L.proj (entries ρ) := by
  obtain ⟨v, -, h⟩ := L.exists_unit ρ
  rw [h, star_eq_conjTranspose, conjTranspose_vecMulVec, star_star]

variable (L) in
theorem proj_mul_proj (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    L.proj (entries ρ) * L.proj (entries ρ) = L.proj (entries ρ) := by
  obtain ⟨v, hv, h⟩ := L.exists_unit ρ
  rw [h, vecMulVec_mul_vecMulVec, hv, one_smul]

/-- Two unit vectors in one line differ by a rotation. -/
theorem exists_circle_smul_eq {p q : L.UnitVector} (h : p.1.1 = q.1.1) :
    ∃ c : Circle, c • p = q := by
  have hq := q.2.2
  rw [← h, p.proj_eq, vecMulVec_mulVec, op_smul_eq_smul] at hq
  have h1 := q.2.1
  rw [← hq, star_smul, smul_dotProduct, dotProduct_smul, p.2.1, smul_eq_mul, smul_eq_mul, mul_one,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_eq_one,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h1
  exact ⟨⟨_, mem_sphere_zero_iff_norm.2 h1⟩, Subtype.ext (Prod.ext h hq)⟩

/-- The fibres of the projection are the orbits of the circle. -/
theorem toModuli_eq_iff (p q : L.Total) : toModuli p = toModuli q ↔ ∃ c : Circle, c • p = q := by
  obtain ⟨p, rfl⟩ := UnitVector.isOpenQuotientMap_toTotal.surjective p
  obtain ⟨q, rfl⟩ := UnitVector.isOpenQuotientMap_toTotal.surjective q
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => hc ▸ rfl⟩
  obtain ⟨k, hk⟩ := Quotient.eq''.1 h
  obtain ⟨c, hc⟩ := exists_circle_smul_eq (p := p) (q := ConjAct.ofConjAct k • q) hk.symm
  exact ⟨c, (congrArg UnitVector.toTotal hc).trans (UnitVector.toTotal_eq_iff.2 ⟨_, rfl⟩)⟩

variable (L) in
theorem continuous_toModuli : Continuous (toModuli : L.Total → SpecialUnitaryModuli g n d) :=
  (continuous_fst.comp continuous_subtype_val).quotient_map' _

variable (L) in
/-- The moduli space has the quotient topology of the circle bundle. -/
theorem isQuotientMap_toModuli :
    Topology.IsQuotientMap (toModuli : L.Total → SpecialUnitaryModuli g n d) := by
  have h : Topology.IsQuotientMap fun p : L.UnitVector => p.1.1 :=
    (continuous_fst.comp continuous_subtype_val).isClosedMap.isQuotientMap
      (continuous_fst.comp continuous_subtype_val) L.exists_unitVector
  exact Topology.IsQuotientMap.of_comp UnitVector.isOpenQuotientMap_toTotal.continuous
    L.continuous_toModuli (isQuotientMap_quotient_mk'.comp h)

end RelatorLine

end FurtherTheory.Faithful
