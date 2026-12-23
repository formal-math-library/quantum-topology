/-
The class of a fixed divisor in the charts at the vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PowerSumThom
import Canon.Lemmas.GromovWitten.VirtualClass.VertexFamily

/-!
# The class of a fixed divisor near a fixed map

The vertices of a fixed map lie over `0` or over `∞`.  The stable maps near it are given by vectors
of the charts at the vertices for which the residues are zero.  Their branch divisors lie near a
fixed divisor.  Along these vectors the Thom class of the fixed divisor is the pull-back of the Thom
class of a vector space by the power sums of the branch points.

## Main definitions

* `GromovWitten.VertexChart.SideZeros`: the vectors at all vertices for which the residues are zero.
* `GromovWitten.VertexChart.sideForm`: their branch divisors.

## Main results

* `GromovWitten.VertexChart.map_thomClass_sideForm`: the class of the fixed divisor.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace GromovWitten.VertexChart

attribute [local instance] nonzeroSeqAction

variable {a b m : ℕ} {g n r : Fin a ⊕ Fin b → ℕ}

/-- The number of branch points of the vertices over `0`. -/
def leftNumber {q : ℕ} (hq : ∑ v, r v = q + 1) : Fin (q + 1 + 1) :=
  ⟨∑ i, r (.inl i), by
    rw [← hq, Fintype.sum_sum_type]
    omega⟩

variable (X : ∀ v, VertexChart (g v) (n v) m (r v)) (hg : ∀ v, 2 < 2 * g v + n v) (hm : 0 < m)

/-- **The zeros of the residues** at the vertices over `0` and over `∞`. -/
def SideZeros : Type :=
  {y : ∀ v, ((X v).bundle.small (X v).weight_pos (hg v)).Total //
    ∀ v, (X v).smallResidue (hg v) hm (y v) ∈ range (CurveBundle.small _ _ _).zero}

instance : TopologicalSpace (SideZeros X hg hm) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- A scalar acts on the vectors at the vertices over `0`, and its inverse on those at the vertices
over `∞`. -/
instance : MulAction (Unit → ℂˣ) (SideZeros X hg hm) where
  smul t y := ⟨fun v => Orbibundle.scale _ (if v.isRight then (t () : ℂ)⁻¹ else t ()) (y.1 v),
    fun v => by
      rw [((X v).isBranchDivisor (hg v) hm).apply_scale, Orbibundle.scale_eq_self _ (y.2 v)]
      exact y.2 v⟩
  one_smul y := Subtype.ext (funext fun v => by
    change Orbibundle.scale _ (if v.isRight then ((1 : ℂˣ) : ℂ)⁻¹ else ((1 : ℂˣ) : ℂ)) (y.1 v) = _
    rw [Units.val_one, inv_one, ite_self, Orbibundle.one_scale])
  mul_smul s t y := Subtype.ext (funext fun v => by
    change Orbibundle.scale _ (if v.isRight then ((s () * t () : ℂˣ) : ℂ)⁻¹ else
      ((s () * t () : ℂˣ) : ℂ)) (y.1 v) = Orbibundle.scale _ _ (Orbibundle.scale _ _ (y.1 v))
    rw [← Orbibundle.mul_scale, Units.val_mul, mul_inv]
    split_ifs <;> rfl)

variable {X hg hm}

section Branch

variable {N : ℕ} (ι : Fin N → Fin a ⊕ Fin b)

/-- The branch points at some of the vertices. -/
def sideBranch (y : SideZeros X hg hm) : Multiset ℂ :=
  ∑ i, (X (ι i)).smallBranch (hg _) (y.1 (ι i))

/-- The residues at these vertices are zero. -/
theorem mem_zeros_pi (y : SideZeros X hg hm) :
    (fun i => (X (ι i)).smallResidue (hg _) hm (y.1 (ι i))) ∈
      range (Orbibundle.pi fun i => ((hodgeBundle (g (ι i)) (n (ι i))).dual.power m).small
        (fun _ => Nat.mul_pos hm one_pos) (hg _)).zero :=
  Orbibundle.IsBranchDivisor.mem_range_zero_pi.2 fun i => y.2 (ι i)

/-- The number of branch points. -/
theorem card_sideBranch (y : SideZeros X hg hm) :
    Multiset.card (sideBranch ι y) = ∑ i, r (ι i) :=
  (Orbibundle.IsBranchDivisor.pi fun i => (X (ι i)).isBranchDivisor (hg _) hm).card _
    (mem_zeros_pi ι y)

/-- The power sums of the branch points are continuous. -/
theorem continuous_powerSum_sideBranch (l : ℕ) :
    Continuous fun y : SideZeros X hg hm => powerSum l (sideBranch ι y) :=
  ((Orbibundle.IsBranchDivisor.pi fun i => (X (ι i)).isBranchDivisor (hg _) hm).continuousOn
    l).comp_continuous (continuous_pi fun i => (continuous_apply (ι i)).comp continuous_subtype_val)
      (mem_zeros_pi ι)

/-- Only the zero vectors have all branch points at `0`. -/
theorem mem_range_zero_of_sideBranch {y : SideZeros X hg hm}
    (h : ∀ l, 0 < l → l ≤ ∑ i, r (ι i) → powerSum l (sideBranch ι y) = 0) (i : Fin N) :
    y.1 (ι i) ∈ range ((X (ι i)).bundle.small (X (ι i)).weight_pos (hg _)).zero := by
  refine Orbibundle.IsBranchDivisor.mem_range_zero_pi.1
    ((Orbibundle.IsBranchDivisor.pi fun i => (X (ι i)).isBranchDivisor (hg _) hm).mem_range _
      (mem_zeros_pi ι y) (eq_of_powerSum_eq ?_ fun l h0 hl => ?_)) i
  · exact (card_sideBranch ι y).trans (Multiset.card_replicate _ _).symm
  · rw [powerSum_replicate, zero_pow (Nat.pos_iff_ne_zero.1 h0), mul_zero]
    exact h l h0 (hl.trans_eq (card_sideBranch ι y))

/-- The scalars multiply the branch points over `0` by their `m`-th powers. -/
theorem sideBranch_inl_smul (t : Unit → ℂˣ) (y : SideZeros X hg hm) :
    sideBranch .inl (t • y) = (sideBranch .inl y).map ((t () : ℂ) ^ m * ·) :=
  (Orbibundle.IsBranchDivisor.pi fun i => (X (.inl i)).isBranchDivisor (hg _) hm).branch_scale _
    (mem_zeros_pi .inl y) _

/-- They divide the inverses of those over `∞`. -/
theorem sideBranch_inr_smul (t : Unit → ℂˣ) (y : SideZeros X hg hm) :
    sideBranch .inr (t • y) = (sideBranch .inr y).map ((t () : ℂ)⁻¹ ^ m * ·) :=
  (Orbibundle.IsBranchDivisor.pi fun i => (X (.inr i)).isBranchDivisor (hg _) hm).branch_scale _
    (mem_zeros_pi .inr y) _

end Branch

variable (X hg hm) {q : ℕ} (hq : ∑ v, r v = q + 1)

/-- The power sums of the branch points over `0` and of the inverses of those over `∞`. -/
def sidePowerSum :
    C(SideZeros X hg hm, WeightVector fun i => m * FormSpace.chartWeight (leftNumber hq) i) :=
  FormSpace.powerSumMap _ m (continuous_powerSum_sideBranch .inl)
    (continuous_powerSum_sideBranch .inr)

/-- **The branch divisor** on the sphere: the branch points of the vertices over `0` and the
inverses of those of the vertices over `∞`. -/
def sideForm : C(SideZeros X hg hm, FormSpace (q + 1)) :=
  ⟨fun y => FormSpace.ofPoints ⟨(sideBranch .inl y).map (↑) +
    (sideBranch .inr y).map fun b : ℂ => sphereInv b, by
      rw [Multiset.card_add, Multiset.card_map, Multiset.card_map, card_sideBranch, card_sideBranch,
        ← hq, Fintype.sum_sum_type]⟩,
    ((FormSpace.ofPowerSums _).continuous.comp (sidePowerSum X hg hm hq).continuous).congr fun y =>
      FormSpace.ofPowerSums_powerSumVector (leftNumber hq) (card_sideBranch .inl y) rfl⟩

/-- The power sums of the branch divisor. -/
theorem ofPowerSums_sidePowerSum (y : SideZeros X hg hm) :
    FormSpace.ofPowerSums (leftNumber hq) (sidePowerSum X hg hm hq y : Fin (q + 1) → ℂ) =
      sideForm X hg hm hq y :=
  FormSpace.ofPowerSums_powerSumVector _ (card_sideBranch .inl y) rfl

/-- The power sums move with the weights. -/
theorem sidePowerSum_smul (t : Unit → ℂˣ) (y : SideZeros X hg hm) :
    sidePowerSum X hg hm hq (t • y) = t • sidePowerSum X hg hm hq y :=
  FormSpace.powerSumMap_smul _ m _ _ sideBranch_inl_smul sideBranch_inr_smul t y

/-- The branch divisors move with the powers. -/
theorem sideForm_smul (t : Unit → ℂˣ) (y : SideZeros X hg hm) :
    sideForm X hg hm hq (t • y) = t ^ m • sideForm X hg hm hq y := by
  rw [← ofPowerSums_sidePowerSum, ← ofPowerSums_sidePowerSum, sidePowerSum_smul]
  exact FormSpace.ofPowerSums_smul_pow _ m t _

/-- Only the zero vectors have all power sums zero. -/
theorem mem_range_zero_of_sidePowerSum {y : SideZeros X hg hm}
    (h : sidePowerSum X hg hm hq y = (0 : Fin (q + 1) → ℂ)) (v : Fin a ⊕ Fin b) :
    y.1 v ∈ range ((X v).bundle.small (X v).weight_pos (hg v)).zero := by
  have hr : ∑ i, r (.inl i) + ∑ i, r (.inr i) = q + 1 := (Fintype.sum_sum_type r).symm.trans hq
  have hj : (leftNumber hq : ℕ) = ∑ i, r (.inl i) := rfl
  have h1 (e : ℕ) (he : e ≤ q + 1) (hej : e ≠ leftNumber hq) :=
    (FormSpace.coordAt_powerSumVector (leftNumber hq) (sideBranch .inl y) (sideBranch .inr y) he
      hej).symm.trans ((congrArg (FormSpace.coordAt _ e) h).trans (map_zero _))
  rcases v with i | i
  · refine mem_range_zero_of_sideBranch .inl (fun l h0 hl => ?_) i
    have h2 := h1 (leftNumber hq - l) (by omega) (by omega)
    rwa [if_pos (by omega), Nat.sub_sub_self (by omega)] at h2
  · refine mem_range_zero_of_sideBranch .inr (fun l h0 hl => ?_) i
    have h2 := h1 (leftNumber hq + l) (by omega) (by omega)
    rwa [if_neg (by omega), Nat.add_sub_cancel_left] at h2

/-- The part of the homotopy quotient where not all vectors are zero. -/
def offZeroVectors : Set (HomotopyQuotient Unit (SideZeros X hg hm)) :=
  toHomotopyQuotient '' {p | ∃ v, p.1.1 v ∉ range ((X v).bundle.small (X v).weight_pos (hg v)).zero}

/-- There the power sums are not zero. -/
theorem mapsTo_sidePowerSum : MapsTo
    (homotopyQuotientMap id (sidePowerSum X hg hm hq) (sidePowerSum_smul X hg hm hq))
    (offZeroVectors X hg hm) (WeightVector.offOrigin _) := by
  rintro _ ⟨p, ⟨v, hv⟩, rfl⟩
  exact ⟨(sidePowerSum X hg hm hq p.1, p.2),
    fun h => hv (mem_range_zero_of_sidePowerSum X hg hm hq h v), rfl⟩

/-- There the branch divisor is not the fixed one. -/
theorem mapsTo_sideForm : MapsTo
    (powerQuotientMap m (sideForm X hg hm hq) (sideForm_smul X hg hm hq))
    (offZeroVectors X hg hm) (FormSpace.offPoint (leftNumber hq)) := by
  rintro _ ⟨p, ⟨v, hv⟩, rfl⟩
  exact ⟨(sideForm X hg hm hq p.1, fun i => seqPow m (p.2 i)), fun h => hv
    (mem_range_zero_of_sidePowerSum X hg hm hq ((FormSpace.ofPowerSums_eq_point_iff _).1
      ((ofPowerSums_sidePowerSum X hg hm hq p.1).trans h)) v), rfl⟩

/-- **The class of a fixed branch divisor near a fixed map.**  On the vectors for which the residues
are zero the Thom class of the fixed divisor pulls back along the branch divisors to that of the
power sums of the branch points. -/
theorem map_thomClass_sideForm :
    relativeCohomology.map ℂ ℂ _ _ (mapsTo_sideForm X hg hm hq) (FormSpace.thomClass _) =
      relativeCohomology.map ℂ ℂ _ _ (mapsTo_sidePowerSum X hg hm hq)
        ((WeightVector.atlas _).thomClass ℂ) :=
  FormSpace.map_thomClass_of_powerSum _ m _ _ sideBranch_inl_smul sideBranch_inr_smul
    (card_sideBranch .inl) (fun _ => rfl) (fun _ => rfl) _ _ _

end GromovWitten.VertexChart
