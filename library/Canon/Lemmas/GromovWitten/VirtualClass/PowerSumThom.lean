/-
The Thom class of a fixed divisor in terms of power sums.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.PowerQuotient
import Canon.Lemmas.GromovWitten.VirtualClass.PointThom
import Canon.Lemmas.GromovWitten.VirtualClass.PowerSumForm
import Canon.Lemmas.OpenCochains.Thom.Derivative

/-!
# The Thom class and power sums

A family of effective divisors near `j [0] + (r - j) [∞]` is given by power sums.  Along it the Thom
class of this divisor is the pull-back of the Thom class of a vector space by the power sums.

## Main results

* `GromovWitten.FormSpace.map_thomClass_of_ofPowerSums`: the space of all power sums.
* `GromovWitten.FormSpace.map_thomClass_of_powerSum`: a family of divisors.
-/

open Set Topology AlgebraicTopology OpenCochains StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace GromovWitten.FormSpace

variable {m : ℕ} (j : Fin (m + 1 + 1))

attribute [local instance] nonzeroSeqAction

/-- The divisors when the torus acts on the power sums by the `k`-th powers. -/
theorem ofPowerSums_smul_pow (k : ℕ) (t : Unit → ℂˣ)
    (v : WeightVector fun i => k * chartWeight j i) :
    ofPowerSums j (t • v : WeightVector fun i => k * chartWeight j i) =
      t ^ k • ofPowerSums j (v : Fin (m + 1) → ℂ) := by
  refine Eq.trans (congrArg (ofPowerSums j) (funext fun i => ?_)) (ofPowerSums_smul j _ _)
  exact congrArg (· • v i) ((zpow_mul (t ()) k (chartWeight j i)).trans
    (congrArg (· ^ chartWeight j i) (zpow_natCast (t ()) k)))

/-- **The Thom class in terms of power sums**, for the torus that acts on them by the `k`-th
powers. -/
theorem map_thomClass_of_ofPowerSums {k : ℕ} {w : Fin (m + 1) → ℤ}
    {f : C(WeightVector w, FormSpace (m + 1))} (hf : ∀ v : Fin (m + 1) → ℂ, f v = ofPowerSums j v)
    (hfs : ∀ (t : Unit → ℂˣ) v, f (t • v) = t ^ k • f v)
    (hS : MapsTo (powerQuotientMap k f hfs) (WeightVector.offOrigin w) (offPoint j)) :
    relativeCohomology.map ℂ ℂ _ (powerQuotientMap k f hfs) hS (thomClass j) =
      (WeightVector.atlas w).thomClass ℂ := by
  refine (WeightVector.atlas w).eq_thomClass fun l x => ?_
  let s : C(Fin (m + 1) → ℂ, FormPair (m + 1)) :=
    ⟨fun v => (productForm j v, fun _ => seqPow k (hyperplaneSeq x.1)),
      (continuous_productForm j).prodMk continuous_const⟩
  let π : C(Fin (m + 1) → ℂ, Fin (m + 1) → ℂ) :=
    ⟨fun v i => (productForm j v).1 (j.succAbove i), continuous_pi fun i =>
      (continuous_apply _).comp (continuous_subtype_val.comp (continuous_productForm j))⟩
  have hπ : MapsTo π ({0}ᶜ : Set (Fin (m + 1) → ℂ)) ({0}ᶜ : Set (Fin (m + 1) → ℂ)) :=
    fun v hv h => hv (eq_zero_of_productForm j (congrFun h))
  refine (relativeCohomology.map_map ℂ ℂ _ _ _ _ _ _ fun v hv => hS
    (OrbiChart.mapsTo_fibre _ x hv)).trans ((map_thomClass j (s := s) (π := π) (fun _ _ => rfl)
      (fun v => congrArg (fun y => toHomotopyQuotient (ι := Unit) (y, _)) (hf v)) _ hπ).trans ?_)
  choose c hc hd using exists_hasFDerivAt_productForm j
  exact map_eq_of_hasFDerivAt ℂ (hasFDerivAt_pi.2 hd) (fun v w h => funext fun i =>
    mul_left_cancel₀ (hc i) (congrFun h i)) (funext (productForm_zero j)) hπ _

section Family

variable {X : Type} [TopologicalSpace X] {B B' : X → Multiset ℂ} (k : ℕ)
  (hB : ∀ l, Continuous fun x => powerSum l (B x))
  (hB' : ∀ l, Continuous fun x => powerSum l (B' x))

/-- The power sums of a family of points of the plane and of the inverses of such points. -/
def powerSumMap : C(X, WeightVector fun i => k * chartWeight j i) :=
  ⟨fun x => powerSumVector j (B x) (B' x), continuous_pi fun i => by
    simp only [powerSumVector]
    split_ifs
    exacts [hB _, hB' _]⟩

variable [MulAction (Unit → ℂˣ) X]
  (hs : ∀ (t : Unit → ℂˣ) x, B (t • x) = (B x).map ((t () : ℂ) ^ k * ·))
  (hs' : ∀ (t : Unit → ℂˣ) x, B' (t • x) = (B' x).map ((t () : ℂ)⁻¹ ^ k * ·))

include hs hs' in
/-- The power sums move with the weights. -/
theorem powerSumMap_smul (t : Unit → ℂˣ) (x : X) :
    powerSumMap j k hB hB' (t • x) = t • powerSumMap j k hB hB' x := by
  have h : ∀ (l : ℕ) (B : Multiset ℂ) (c : ℂ),
      powerSum l (B.map (c * ·)) = c ^ l * powerSum l B := fun l B c => by
    rw [powerSum_apply, powerSum_apply, Multiset.map_map, ← Multiset.sum_map_mul_left]
    exact congrArg _ (Multiset.map_congr rfl fun b _ => mul_pow c b l)
  refine funext fun i => ?_
  rw [WeightVector.smul_apply]
  change powerSumVector j (B (t • x)) (B' (t • x)) i = _ • powerSumVector j (B x) (B' x) i
  rw [powerSumVector, powerSumVector, hs, hs', Units.smul_def, Units.val_zpow_eq_zpow_val,
    chartWeight]
  split_ifs with hi
  · rw [h, ← pow_mul, ← Nat.cast_sub hi.le, ← Nat.cast_mul, zpow_natCast, smul_eq_mul]
  · rw [h, ← pow_mul, ← neg_sub (j.succAbove i : ℤ), ← Nat.cast_sub (not_lt.1 hi), mul_neg,
      ← Nat.cast_mul, zpow_neg, zpow_natCast, inv_pow, smul_eq_mul]

/-- **The Thom class of a fixed divisor along a family of divisors** is the pull-back of the Thom
class of the vectors by the power sums. -/
theorem map_thomClass_of_powerSum (hcard : ∀ x, Multiset.card (B x) = j)
    {D : X → Sym (OnePoint ℂ) (m + 1)}
    (hD : ∀ x, (D x).1 = (B x).map (↑) + (B' x).map fun b : ℂ => sphereInv b)
    {f : C(X, FormSpace (m + 1))} (hf : ∀ x, f x = ofPoints (D x))
    (hfs : ∀ (t : Unit → ℂˣ) x, f (t • x) = t ^ k • f x)
    {S : Set (HomotopyQuotient Unit X)} (hS : MapsTo (powerQuotientMap k f hfs) S (offPoint j))
    (hS' : MapsTo (homotopyQuotientMap id _ (powerSumMap_smul j k hB hB' hs hs')) S
      (WeightVector.offOrigin _)) :
    relativeCohomology.map ℂ ℂ _ (powerQuotientMap k f hfs) hS (thomClass j) =
      relativeCohomology.map ℂ ℂ _ (homotopyQuotientMap id _ (powerSumMap_smul j k hB hB' hs hs'))
        hS' ((WeightVector.atlas _).thomClass ℂ) := by
  let w : Fin (m + 1) → ℤ := fun i => k * chartWeight j i
  let q : C(WeightVector w, FormSpace (m + 1)) :=
    ⟨fun v => ofPowerSums j v, (ofPowerSums j).continuous⟩
  have hq : ∀ (t : Unit → ℂˣ) v, q (t • v) = t ^ k • q v := ofPowerSums_smul_pow j k
  have hq' : MapsTo (powerQuotientMap k q hq) (WeightVector.offOrigin w) (offPoint j) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(ofPowerSums j p.1, fun i => seqPow k (p.2 i)), (ofPowerSums_eq_point_iff j).not.2 hp,
      rfl⟩
  have h2 : powerQuotientMap k f hfs = (powerQuotientMap k q hq).comp
      (homotopyQuotientMap id _ (powerSumMap_smul j k hB hB' hs hs')) := by
    ext z
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
    exact congrArg (fun y => toHomotopyQuotient (ι := Unit) (y, fun i => seqPow k (x.2 i)))
      ((hf x.1).trans (ofPowerSums_powerSumVector j (hcard x.1) (hD x.1)).symm)
  have h3 := map_thomClass_of_ofPowerSums j (f := q) (fun _ => rfl) hq hq'
  refine Eq.trans ?_ (congrArg (relativeCohomology.map ℂ ℂ _ _ hS') h3)
  refine Eq.trans ?_ (relativeCohomology.map_map ℂ ℂ _ _ _ hq' hS' _ fun x hx => hq' (hS' hx)).symm
  exact LinearMap.congr_fun (relativeCohomology.map_congr ℂ ℂ _ _ _ h2) _

end Family

end GromovWitten.FormSpace
