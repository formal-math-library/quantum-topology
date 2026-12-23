import Canon.Lemmas.Soergel.DotSliding
import Canon.Lemmas.Soergel.NullHom
import Canon.Lemmas.Soergel.PolynomialExtension

/-!
# Power series of bimodule maps between complexes with dot-sliding homotopies

Let `M` and `N` be complexes of graded bimodules with operators `ξ i` and `η i` that satisfy
`Soergel.IsTwistedAction` for one permutation. A power series `∑ y^α F α` with coefficients in the
linear maps from `M` to `N` can be composed with `d + ∑ y i ξ i` and with `d + ∑ y i η i`. If all
chain maps from `M` to `N` of negative homological degree are null-homotopic, a power series that
commutes with these differentials is a boundary as soon as its constant term is one.

## Main definitions

* `FurtherTheory.seriesLeft`, `FurtherTheory.seriesRight`: the two compositions.

## Main results

* `FurtherTheory.exists_seriesBoundary`: the obstruction argument.
* `FurtherTheory.exists_seriesMap`: every chain map is the constant term of a map of power series.
-/

open Soergel BimoduleComplex

noncomputable section

namespace FurtherTheory

section Operators

variable {k : Type} [CommRing k] {ι V W : Type} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Multiplication of a power series `∑ y^α F α` by the variable `y i`. -/
def mulVar (i : ι) : Module.End k ((ι →₀ ℕ) → V →ₗ[k] W) where
  toFun F α := if α i = 0 then 0 else F (α - Finsupp.single i 1)
  map_add' F G := funext fun α => by by_cases h : α i = 0 <;> simp [h]
  map_smul' c F := funext fun α => by by_cases h : α i = 0 <;> simp [h]

/-- The derivative of a power series `∑ y^α F α` by the variable `y i`. -/
def derivVar (i : ι) : Module.End k ((ι →₀ ℕ) → V →ₗ[k] W) where
  toFun F α := (α i + 1) • F (α + Finsupp.single i 1)
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c F := funext fun α => smul_comm (α i + 1) c (F (α + Finsupp.single i 1))

/-- Composition of a power series with an operator on the target. -/
def compTarget : Module.End k W →+* Module.End k ((ι →₀ ℕ) → V →ₗ[k] W) where
  toFun f :=
    { toFun := fun F α => f ∘ₗ F α
      map_add' := fun _ _ => funext fun _ => LinearMap.comp_add _ _ _
      map_smul' := fun _ _ => funext fun _ => LinearMap.comp_smul _ _ _ }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Composition of a power series with an operator on the source. -/
def compSource : Module.End k V →+ Module.End k ((ι →₀ ℕ) → V →ₗ[k] W) where
  toFun f :=
    { toFun := fun F α => F α ∘ₗ f
      map_add' := fun _ _ => funext fun _ => LinearMap.add_comp _ _ _
      map_smul' := fun _ _ => funext fun _ => LinearMap.smul_comp _ _ _ }
  map_zero' := LinearMap.ext fun _ => funext fun _ => LinearMap.comp_zero _
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => LinearMap.comp_add _ _ _

theorem mulVar_apply (i : ι) (F : (ι →₀ ℕ) → V →ₗ[k] W) (α : ι →₀ ℕ) :
    mulVar i F α = if α i = 0 then 0 else F (α - Finsupp.single i 1) :=
  rfl

theorem derivVar_apply (i : ι) (F : (ι →₀ ℕ) → V →ₗ[k] W) (α : ι →₀ ℕ) :
    derivVar i F α = (α i + 1) • F (α + Finsupp.single i 1) :=
  rfl

theorem compTarget_apply (f : Module.End k W) (F : (ι →₀ ℕ) → V →ₗ[k] W) (α : ι →₀ ℕ) :
    compTarget f F α = f ∘ₗ F α :=
  rfl

theorem compSource_apply (f : Module.End k V) (F : (ι →₀ ℕ) → V →ₗ[k] W) (α : ι →₀ ℕ) :
    compSource f F α = F α ∘ₗ f :=
  rfl

theorem compSource_mul (f g : Module.End k V) :
    (compSource (f * g) : Module.End k ((ι →₀ ℕ) → V →ₗ[k] W)) = compSource g * compSource f :=
  rfl

theorem commute_mulVar (i j : ι) :
    Commute (mulVar i : Module.End k ((ι →₀ ℕ) → V →ₗ[k] W)) (mulVar j) := by
  refine LinearMap.ext fun F => funext fun α => ?_
  simp only [Module.End.mul_apply, mulVar_apply]
  rcases eq_or_ne i j with rfl | h
  · rfl
  · have h1 : (α - Finsupp.single i 1 : ι →₀ ℕ) j = α j := by simp [Finsupp.single_eq_of_ne h.symm]
    have h2 : (α - Finsupp.single j 1 : ι →₀ ℕ) i = α i := by simp [Finsupp.single_eq_of_ne h]
    simp only [h1, h2]
    rw [tsub_right_comm]
    split_ifs <;> rfl

/-- The commutator of a derivative with the multiplication by a variable. -/
theorem derivVar_mul_mulVar [DecidableEq ι] (i j : ι) :
    (derivVar i * mulVar j : Module.End k ((ι →₀ ℕ) → V →ₗ[k] W)) =
      mulVar j * derivVar i + if i = j then 1 else 0 := by
  refine LinearMap.ext fun F => funext fun α => ?_
  rw [LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply, Module.End.mul_apply,
    derivVar_apply, mulVar_apply, mulVar_apply, derivVar_apply]
  rcases eq_or_ne i j with rfl | h
  · rw [if_pos rfl, Module.End.one_apply, add_tsub_cancel_right]
    rcases Nat.eq_zero_or_pos (α i) with h0 | h0
    · simp [h0]
    · have h1 : α - Finsupp.single i 1 + Finsupp.single i 1 = α :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h0)
      rw [h1]
      simp [h0.ne', Nat.sub_add_cancel h0, add_smul]
  · have h1 : (α + Finsupp.single i 1 : ι →₀ ℕ) j = α j := by simp [Finsupp.single_eq_of_ne h.symm]
    have h2 : (α - Finsupp.single j 1 : ι →₀ ℕ) i = α i := by simp [Finsupp.single_eq_of_ne h]
    rw [if_neg h, LinearMap.zero_apply, Pi.zero_apply, add_zero, h1, h2]
    split_ifs with h0
    · exact smul_zero _
    · rw [tsub_add_eq_add_tsub (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h0))]

theorem commute_mulVar_compTarget (i : ι) (f : Module.End k W) :
    Commute (mulVar i : Module.End k ((ι →₀ ℕ) → V →ₗ[k] W)) (compTarget f) := by
  refine LinearMap.ext fun F => funext fun α => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, mulVar_apply, compTarget_apply, compTarget_apply,
    mulVar_apply]
  split_ifs
  exacts [(LinearMap.comp_zero f).symm, rfl]

theorem commute_mulVar_compSource (i : ι) (f : Module.End k V) :
    Commute (mulVar i : Module.End k ((ι →₀ ℕ) → V →ₗ[k] W)) (compSource f) := by
  refine LinearMap.ext fun F => funext fun α => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, mulVar_apply, compSource_apply, compSource_apply,
    mulVar_apply]
  split_ifs
  exacts [(LinearMap.zero_comp f).symm, rfl]

theorem commute_derivVar_compTarget (i : ι) (f : Module.End k W) :
    Commute (derivVar i : Module.End k ((ι →₀ ℕ) → V →ₗ[k] W)) (compTarget f) :=
  LinearMap.ext fun F => funext fun α => LinearMap.ext fun v =>
    (map_nsmul f (α i + 1) (F (α + Finsupp.single i 1) v)).symm

theorem commute_derivVar_compSource (i : ι) (f : Module.End k V) :
    Commute (derivVar i : Module.End k ((ι →₀ ℕ) → V →ₗ[k] W)) (compSource f) :=
  rfl

theorem commute_compTarget_compSource (f : Module.End k W) (g : Module.End k V) :
    Commute (compTarget f : Module.End k ((ι →₀ ℕ) → V →ₗ[k] W)) (compSource g) :=
  rfl

variable [Fintype ι]

/-- The composition of power series with `d + ∑ y i η i` on the target. -/
def seriesLeft (d : Module.End k W) (η : ι → Module.End k W) :
    Module.End k ((ι →₀ ℕ) → V →ₗ[k] W) :=
  compTarget d + ∑ i, mulVar i * compTarget (η i)

/-- The composition of power series with `d + ∑ y i ξ i` on the source. -/
def seriesRight (d : Module.End k V) (ξ : ι → Module.End k V) :
    Module.End k ((ι →₀ ℕ) → V →ₗ[k] W) :=
  compSource d + ∑ i, mulVar i * compSource (ξ i)

theorem seriesLeft_apply (d : Module.End k W) (η : ι → Module.End k W)
    (F : (ι →₀ ℕ) → V →ₗ[k] W) (α : ι →₀ ℕ) :
    seriesLeft d η F α =
      d ∘ₗ F α + ∑ i ∈ α.support, η i ∘ₗ F (α - Finsupp.single i 1) := by
  classical
  rw [seriesLeft, LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply,
    compTarget_apply, ← Finset.univ_inter α.support, ← Finset.sum_ite_mem]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Module.End.mul_apply, mulVar_apply, compTarget_apply]
  by_cases h : α i = 0 <;> simp [h]

theorem seriesRight_apply (d : Module.End k V) (ξ : ι → Module.End k V)
    (F : (ι →₀ ℕ) → V →ₗ[k] W) (α : ι →₀ ℕ) :
    seriesRight d ξ F α =
      F α ∘ₗ d + ∑ i ∈ α.support, F (α - Finsupp.single i 1) ∘ₗ ξ i := by
  classical
  rw [seriesRight, LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply,
    compSource_apply, ← Finset.univ_inter α.support, ← Finset.sum_ite_mem]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Module.End.mul_apply, mulVar_apply, compSource_apply]
  by_cases h : α i = 0 <;> simp [h]

theorem commute_seriesLeft_seriesRight (d : Module.End k W) (η : ι → Module.End k W)
    (d' : Module.End k V) (ξ : ι → Module.End k V) :
    Commute (seriesLeft d η : Module.End k ((ι →₀ ℕ) → V →ₗ[k] W)) (seriesRight d' ξ) :=
  ((commute_compTarget_compSource _ _).add_right (Commute.sum_right _ _ _ fun _ _ =>
    (commute_mulVar_compTarget _ _).symm.mul_right (commute_compTarget_compSource _ _))).add_left
    (Commute.sum_left _ _ _ fun _ _ =>
      ((commute_mulVar_compSource _ _).mul_left (commute_compTarget_compSource _ _)).add_right
        (Commute.sum_right _ _ _ fun _ _ =>
          ((commute_mulVar _ _).mul_right (commute_mulVar_compSource _ _)).mul_left
            ((commute_mulVar_compTarget _ _).symm.mul_right (commute_compTarget_compSource _ _))))

/-- The square of the composition with `d + ∑ y i η i` on the target. -/
theorem seriesLeft_mul_self {d : Module.End k W} {η r : ι → Module.End k W} (hdd : d * d = 0)
    (hsq : ∀ i, η i * η i = 0) (hanti : ∀ i j, η i * η j = -(η j * η i))
    (hdη : ∀ i, d * η i + η i * d = r i) :
    (seriesLeft d η * seriesLeft d η : Module.End k ((ι →₀ ℕ) → V →ₗ[k] W)) =
      ∑ i, mulVar i * compTarget (r i) :=
  add_sum_mul_self mulVar (fun i => compTarget (η i)) (fun i => compTarget (r i)) (compTarget d)
    (by rw [← map_mul, hdd, map_zero]) (fun i => by rw [← map_mul, hsq, map_zero])
    (fun i j => by rw [← map_mul, ← map_mul, hanti i j, map_neg])
    (fun i => by rw [← map_mul, ← map_mul, ← map_add, hdη]) commute_mulVar
    (fun i => commute_mulVar_compTarget _ _) (fun i j => commute_mulVar_compTarget _ _)

/-- The square of the composition with `d + ∑ y i ξ i` on the source. -/
theorem seriesRight_mul_self {d : Module.End k V} {ξ r : ι → Module.End k V} (hdd : d * d = 0)
    (hsq : ∀ i, ξ i * ξ i = 0) (hanti : ∀ i j, ξ i * ξ j = -(ξ j * ξ i))
    (hdξ : ∀ i, d * ξ i + ξ i * d = r i) :
    (seriesRight d ξ * seriesRight d ξ : Module.End k ((ι →₀ ℕ) → V →ₗ[k] W)) =
      ∑ i, mulVar i * compSource (r i) :=
  add_sum_mul_self mulVar (fun i => compSource (ξ i)) (fun i => compSource (r i)) (compSource d)
    (by rw [← compSource_mul, hdd, map_zero]) (fun i => by rw [← compSource_mul, hsq, map_zero])
    (fun i j => by rw [← compSource_mul, ← compSource_mul, hanti j i, map_neg])
    (fun i => by rw [← compSource_mul, ← compSource_mul, ← map_add, add_comm, hdξ]) commute_mulVar
    (fun i => commute_mulVar_compSource _ _) (fun i j => commute_mulVar_compSource _ _)

/-- The commutator of power series with `∑ i, g i ∂/∂y i + u`, where the coefficients `g i` act on
the target. -/
def seriesClass (g : ι → Module.End k W) (u : Module.End k W) (v : Module.End k V) :
    Module.End k ((ι →₀ ℕ) → V →ₗ[k] W) :=
  (∑ i, derivVar i * compTarget (g i)) + (compTarget u - compSource v)

theorem commute_seriesClass_seriesLeft {g η : ι → Module.End k W} {d u : Module.End k W}
    (v : Module.End k V) (hgd : ∀ i, Commute (g i) d) (hgη : ∀ i j, Commute (g i) (η j))
    (huη : ∀ j, Commute u (η j)) (hdu : d * u - u * d = ∑ i, g i * η i) :
    Commute (seriesClass g u v) (seriesLeft d η) := by
  classical
  refine commute_sum_add_sum derivVar mulVar (fun i => compTarget (g i))
    (fun j => compTarget (η j)) (compTarget d) (compTarget u - compSource v)
    (fun i j => if i = j then 1 else 0) derivVar_mul_mulVar
    (fun i => commute_derivVar_compTarget _ _) (fun i j => commute_derivVar_compTarget _ _)
    (fun j => (commute_mulVar_compTarget _ _).sub_right (commute_mulVar_compSource _ _))
    (fun i j => commute_mulVar_compTarget _ _) (fun i => (hgd i).map _)
    (fun i j => (hgη i j).map _)
    (fun j => ((huη j).map _).sub_left (commute_compTarget_compSource _ _).symm) ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [mul_sub, sub_mul, (commute_compTarget_compSource d v).eq, sub_sub_sub_cancel_right,
    ← map_mul, ← map_mul, ← map_sub, hdu, map_sum]
  rfl

theorem commute_seriesClass_seriesRight {g ξ : ι → Module.End k V} {d v : Module.End k V}
    (u : Module.End k W) (hgd : ∀ i, Commute (g i) d) (hgξ : ∀ i j, Commute (g i) (ξ j))
    (hvξ : ∀ j, Commute v (ξ j)) (hdv : d * v - v * d = ∑ i, g i * ξ i) :
    Commute ((∑ i, derivVar i * compSource (g i)) + (compTarget u - compSource v))
      (seriesRight d ξ) := by
  classical
  have hc : ∀ {a b : Module.End k V}, Commute a b →
      Commute (compSource a : Module.End k ((ι →₀ ℕ) → V →ₗ[k] W)) (compSource b) := fun h => by
    rw [commute_iff_eq, ← compSource_mul, ← compSource_mul, h.eq]
  refine commute_sum_add_sum derivVar mulVar (fun i => compSource (g i))
    (fun j => compSource (ξ j)) (compSource d) (compTarget u - compSource v)
    (fun i j => if i = j then 1 else 0) derivVar_mul_mulVar
    (fun i => commute_derivVar_compSource _ _) (fun i j => commute_derivVar_compSource _ _)
    (fun j => (commute_mulVar_compTarget _ _).sub_right (commute_mulVar_compSource _ _))
    (fun i j => commute_mulVar_compSource _ _) (fun i => hc (hgd i)) (fun i j => hc (hgξ i j))
    (fun j => (commute_compTarget_compSource _ _).sub_left (hc (hvξ j))) ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [mul_sub, sub_mul, ← (commute_compTarget_compSource u d).eq, sub_sub_sub_cancel_left,
    ← compSource_mul, ← compSource_mul, ← map_sub, hdv, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [(hgξ i i).eq, compSource_mul]

end Operators

section Complexes

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n} {p q : ℤ}
  {ξ : Fin n → Module.End k M.carrier} {η : Fin n → Module.End k N.carrier}
  {F G : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier}

/-- The coefficients of the power series `F` are bimodule maps and `F` has bidegree `(p, q)`, where
the variables `y i` have bidegree `(-2, 2)`. -/
def IsBimodSeries (p q : ℤ) (F : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier) : Prop :=
  ∀ α, IsBimodHom M N (p + 2 * α.degree) (q - 2 * α.degree) (F α)

theorem isBimodHom_sum {ι : Type} (s : Finset ι) {f : ι → M.carrier →ₗ[k] N.carrier}
    (h : ∀ i ∈ s, IsBimodHom M N p q (f i)) : IsBimodHom M N p q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsBimodHom.zero M N p q
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem degree_tsub_single {α : Fin n →₀ ℕ} {i : Fin n} (hi : i ∈ α.support) :
    (α - Finsupp.single i 1).degree + 1 = α.degree := by
  have h : α - Finsupp.single i 1 + Finsupp.single i 1 = α :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)))
  have h' := congrArg Finsupp.degree h
  rwa [map_add, Finsupp.degree_single] at h'

theorem IsBimodSeries.seriesLeft (hη : ∀ i, IsBimodHom N N 2 (-1) (η i))
    (hF : IsBimodSeries p q F) : IsBimodSeries p (q + 1) (seriesLeft N.d η F) := fun α => by
  rw [seriesLeft_apply]
  refine (((IsBimodHom.d N).comp (hF α)).congr_deg (by ring) (by ring)).add
    (isBimodHom_sum _ fun i hi => ((hη i).comp (hF _)).congr_deg ?_ ?_) <;>
  · rw [← degree_tsub_single hi]
    push_cast
    ring

theorem IsBimodSeries.seriesRight (hξ : ∀ i, IsBimodHom M M 2 (-1) (ξ i))
    (hF : IsBimodSeries p q F) : IsBimodSeries p (q + 1) (seriesRight M.d ξ F) := fun α => by
  rw [seriesRight_apply]
  refine (((hF α).comp (IsBimodHom.d M)).congr_deg (by ring) (by ring)).add
    (isBimodHom_sum _ fun i hi => ((hF _).comp (hξ i)).congr_deg ?_ ?_) <;>
  · rw [← degree_tsub_single hi]
    push_cast
    ring

/-- The two compositions only use the coefficients up to the given degree. -/
theorem seriesLeft_congr {α : Fin n →₀ ℕ} (h : ∀ β, β.degree ≤ α.degree → F β = G β) :
    seriesLeft N.d η F α = seriesLeft N.d η G α := by
  rw [seriesLeft_apply, seriesLeft_apply, h α le_rfl]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => ?_)
  rw [h _ (by rw [← degree_tsub_single hi]; exact Nat.le_succ _)]

theorem seriesRight_congr {α : Fin n →₀ ℕ} (h : ∀ β, β.degree ≤ α.degree → F β = G β) :
    seriesRight M.d ξ F α = seriesRight M.d ξ G α := by
  rw [seriesRight_apply, seriesRight_apply, h α le_rfl]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => ?_)
  rw [h _ (by rw [← degree_tsub_single hi]; exact Nat.le_succ _)]

/-- At a coefficient below which all others vanish the two compositions are those with `d`. -/
theorem seriesLeft_lowest {α : Fin n →₀ ℕ} (h : ∀ β, β.degree < α.degree → F β = 0) :
    seriesLeft N.d η F α = N.d ∘ₗ F α := by
  rw [seriesLeft_apply, Finset.sum_eq_zero fun i hi => ?_, add_zero]
  rw [h _ (by rw [← degree_tsub_single hi]; exact Nat.lt_succ_self _), LinearMap.comp_zero]

theorem seriesRight_lowest {α : Fin n →₀ ℕ} (h : ∀ β, β.degree < α.degree → F β = 0) :
    seriesRight M.d ξ F α = F α ∘ₗ M.d := by
  rw [seriesRight_apply, Finset.sum_eq_zero fun i hi => ?_, add_zero]
  rw [h _ (by rw [← degree_tsub_single hi]; exact Nat.lt_succ_self _), LinearMap.zero_comp]

variable {σ : Equiv.Perm (Fin n)} {u : ℕ → Module.End k M.carrier} {v : ℕ → Module.End k N.carrier}
  {B B' : ℕ∞} (hS : IsTwistedAction σ M.xl M.xr M.d ξ u (fun _ => ⊤) B)
  (hT : IsTwistedAction σ N.xl N.xr N.d η v (fun _ => ⊤) B')

include hS hT in
/-- The two compositions have the same square on power series of bimodule maps. -/
theorem seriesLeft_seriesLeft (hF : IsBimodSeries p q F) :
    seriesLeft N.d η (seriesLeft N.d η F) = seriesRight M.d ξ (seriesRight M.d ξ F) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply,
    seriesLeft_mul_self hT.d_d hT.ξ_sq hT.ξ_ξ hT.d_ξ,
    seriesRight_mul_self hS.d_d hS.ξ_sq hS.ξ_ξ hS.d_ξ, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (mulVar i) (funext fun α => ?_)
  refine LinearMap.ext fun m => ?_
  change N.xl i (F α m) - N.xr (σ i) (F α m) = F α (M.xl i m - M.xr (σ i) m)
  rw [map_sub, (hF α).xl, (hF α).xr]

include hS hT in
/-- A power series `Φ` of bimodule maps that commutes with the differentials up to its sign is a
boundary if its constant term is one and all chain maps of negative degree are null-homotopic. -/
theorem exists_seriesBoundary (hξ : ∀ i, IsBimodHom M M 2 (-1) (ξ i))
    (hη : ∀ i, IsBimodHom N N 2 (-1) (η i)) (hMN : ∀ a b : ℤ, b < 0 → NullHom M N a b)
    (hq : q ≤ 1) {Φ : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier} (hΦ : IsBimodSeries p q Φ)
    (hd : seriesLeft N.d η Φ = ((q.negOnePow : ℤ) : k) • seriesRight M.d ξ Φ)
    {h : M.carrier →ₗ[k] N.carrier} (hh : IsBimodHom M N p (q - 1) h)
    (h0 : Φ 0 = N.d ∘ₗ h + ((q.negOnePow : ℤ) : k) • h ∘ₗ M.d) :
    ∃ H, IsBimodSeries p (q - 1) H ∧ H 0 = h ∧
      Φ = seriesLeft N.d η H + ((q.negOnePow : ℤ) : k) • seriesRight M.d ξ H := by
  set ε : k := ((q.negOnePow : ℤ) : k) with hε
  let b : Module.End k ((Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier) :=
    seriesLeft N.d η + ε • seriesRight M.d ξ
  have hb : ∀ {F G : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier} {α : Fin n →₀ ℕ},
      (∀ β, β.degree ≤ α.degree → F β = G β) → b F α = b G α := fun h =>
    congrArg₂ (· + ε • ·) (seriesLeft_congr h) (seriesRight_congr h)
  have hstep : ∀ (m : ℕ) (H : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier),
      (IsBimodSeries p (q - 1) H ∧ H 0 = h ∧ ∀ α, α.degree ≤ m → Φ α = b H α) →
      ∃ H', (IsBimodSeries p (q - 1) H' ∧ H' 0 = h ∧ ∀ α, α.degree ≤ m + 1 → Φ α = b H' α) ∧
        ∀ α, α.degree ≤ m → H' α = H α := by
    rintro m H ⟨hH, hH0, hHm⟩
    have hε2 : ε * ε = 1 := negOnePow_mul_self q
    have hbH : IsBimodSeries p q (b H) := fun α =>
      ((hH.seriesLeft hη α).congr_deg rfl (by ring)).add
        (((hH.seriesRight hξ α).congr_deg rfl (by ring)).smul ε)
    have hdb : seriesLeft N.d η (Φ - b H) = ε • seriesRight M.d ξ (Φ - b H) := by
      have hc := LinearMap.congr_fun
        (commute_seriesLeft_seriesRight (k := k) N.d η M.d ξ).eq H
      simp only [Module.End.mul_apply] at hc
      simp only [b, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_add, map_smul, hd,
        seriesLeft_seriesLeft hS hT hH, hc, smul_sub, smul_add, smul_smul, hε2, one_smul]
      abel
    have hK : ∀ α : Fin n →₀ ℕ, ∃ K, IsBimodHom M N (p + 2 * α.degree) (q - 1 - 2 * α.degree) K ∧
        (α.degree = m + 1 → (Φ - b H) α = N.d ∘ₗ K + ε • K ∘ₗ M.d) := by
      intro α
      by_cases hα : α.degree = m + 1
      · have hlow : ∀ β : Fin n →₀ ℕ, β.degree < α.degree → (Φ - b H) β = 0 := fun β hβ =>
          sub_eq_zero.mpr (hHm β (by omega))
        have hε' : (((q - 2 * α.degree).negOnePow : ℤ) : k) = ε := by
          rw [Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one]
        have hc : IsChainMap M N (p + 2 * α.degree) (q - 2 * α.degree) ((Φ - b H) α) :=
          { toIsBimodHom := (hΦ α).sub (hbH α)
            d_apply := fun m => by
              have := LinearMap.congr_fun (congrFun hdb α) m
              rw [Pi.smul_apply, seriesLeft_lowest hlow, seriesRight_lowest hlow] at this
              rw [hε']
              exact this }
        obtain ⟨K, hK, hK'⟩ := hMN _ _ (by rw [hα]; push_cast; omega) _ hc
        exact ⟨K, hK.congr_deg rfl (by ring), fun _ => LinearMap.ext fun m => by
          rw [hK' m, hε']
          rfl⟩
      · exact ⟨0, IsBimodHom.zero _ _ _ _, fun h => absurd h hα⟩
    choose K hK hK' using hK
    let L : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier := fun α => if α.degree = m + 1 then K α else 0
    have hL : ∀ α : Fin n →₀ ℕ, α.degree ≤ m → L α = 0 := fun α hα => if_neg (by omega)
    refine ⟨H + L, ⟨fun α => (hH α).add ?_, ?_, fun α hα => ?_⟩, fun α hα => ?_⟩
    · by_cases hα : α.degree = m + 1
      · rw [show L α = K α from if_pos hα]
        exact hK α
      · rw [show L α = 0 from if_neg hα]
        exact IsBimodHom.zero _ _ _ _
    · rw [Pi.add_apply, hL 0 (by simp), add_zero, hH0]
    · rw [map_add, Pi.add_apply]
      rcases hα.lt_or_eq with hα | hα
      · rw [hb (F := L) (G := 0) fun β hβ => hL β (by omega), map_zero, Pi.zero_apply, add_zero,
          hHm α (by omega)]
      · have hlow : ∀ β : Fin n →₀ ℕ, β.degree < α.degree → L β = 0 := fun β hβ =>
          hL β (by omega)
        have hbL : b L α = N.d ∘ₗ K α + ε • K α ∘ₗ M.d := by
          refine (congrArg₂ (· + ε • ·) (seriesLeft_lowest hlow) (seriesRight_lowest hlow)).trans ?_
          rw [show L α = K α from if_pos hα]
        rw [hbL, ← hK' α hα, Pi.sub_apply, add_sub_cancel]
    · rw [Pi.add_apply, hL α hα, add_zero]
  choose! next hnext hsame using hstep
  let H₀ : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier := fun α => if α = 0 then h else 0
  let seq : ℕ → (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier := fun m => Nat.rec H₀ next m
  have hseq : ∀ m, IsBimodSeries p (q - 1) (seq m) ∧ seq m 0 = h ∧
      ∀ α, α.degree ≤ m → Φ α = b (seq m) α := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun α => ?_, if_pos rfl, fun α hα => ?_⟩
      · by_cases hα : α = 0
        · subst hα
          rw [show seq 0 0 = h from if_pos rfl]
          exact hh.congr_deg (by simp) (by simp)
        · rw [show seq 0 α = 0 from if_neg hα]
          exact IsBimodHom.zero _ _ _ _
      · obtain rfl := (Finsupp.degree_eq_zero_iff α).mp (Nat.le_zero.mp hα)
        have hlow : ∀ β : Fin n →₀ ℕ, β.degree < (0 : Fin n →₀ ℕ).degree → seq 0 β = 0 :=
          fun β hβ => absurd hβ (by simp)
        rw [h0]
        refine (congrArg₂ (· + ε • ·) ((seriesLeft_lowest hlow).trans ?_)
          ((seriesRight_lowest hlow).trans ?_)).symm <;>
        rw [show seq 0 0 = h from if_pos rfl]
    | succ m ih => exact hnext m (seq m) ih
  have hlim : ∀ (α : Fin n →₀ ℕ) (m : ℕ), α.degree ≤ m → seq m α = seq α.degree α := by
    intro α m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hsame m (seq m) (hseq m) α hm).trans ih
  refine ⟨fun α => seq α.degree α, fun α => (hseq α.degree).1 α, ?_, funext fun α => ?_⟩
  · exact (hseq (Finsupp.degree (0 : Fin n →₀ ℕ))).2.1
  · rw [(hseq α.degree).2.2 α le_rfl]
    exact hb fun β hβ => hlim β _ hβ

include hS hT in
/-- Every chain map is the constant term of a power series of bimodule maps that commutes with the
differentials. -/
theorem exists_seriesMap (hξ : ∀ i, IsBimodHom M M 2 (-1) (ξ i))
    (hη : ∀ i, IsBimodHom N N 2 (-1) (η i)) (hMN : ∀ a b : ℤ, b < 0 → NullHom M N a b)
    {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N 0 0 f)
    (hfd : ∀ m, f (M.d m) = N.d (f m)) :
    ∃ F, IsBimodSeries 0 0 F ∧ F 0 = f ∧ seriesLeft N.d η F = seriesRight M.d ξ F := by
  let F₀ : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier := fun α => if α = 0 then f else 0
  have hF₀ : IsBimodSeries 0 0 F₀ := fun α => by
    by_cases hα : α = 0
    · subst hα
      exact (show F₀ 0 = f from if_pos rfl) ▸ hf.congr_deg (by simp) (by simp)
    · exact (show F₀ α = 0 from if_neg hα) ▸ IsBimodHom.zero _ _ _ _
  have hlow : ∀ β : Fin n →₀ ℕ, β.degree < (0 : Fin n →₀ ℕ).degree → F₀ β = 0 :=
    fun β hβ => absurd hβ (by simp)
  have hc := LinearMap.congr_fun (commute_seriesLeft_seriesRight (k := k) N.d η M.d ξ).eq F₀
  simp only [Module.End.mul_apply] at hc
  obtain ⟨H, hH, hH0, hHd⟩ := exists_seriesBoundary hS hT hξ hη hMN (p := 0) (q := 1) le_rfl
    (Φ := seriesLeft N.d η F₀ - seriesRight M.d ξ F₀)
    (fun α => (hF₀.seriesLeft hη α).sub (hF₀.seriesRight hξ α))
    (by
      rw [map_sub, map_sub, seriesLeft_seriesLeft hS hT hF₀, hc]
      simp)
    (h := 0) (IsBimodHom.zero _ _ _ _)
    (by
      rw [Pi.sub_apply, seriesLeft_lowest hlow, seriesRight_lowest hlow,
        show F₀ 0 = f from if_pos rfl, LinearMap.comp_zero, LinearMap.zero_comp, smul_zero,
        add_zero, sub_eq_zero]
      exact LinearMap.ext fun m => (hfd m).symm)
  refine ⟨F₀ - H, fun α => (hF₀ α).sub (hH α), ?_, ?_⟩
  · rw [Pi.sub_apply, hH0, sub_zero]
    exact if_pos rfl
  · rw [map_sub, map_sub, sub_eq_sub_iff_sub_eq_sub, hHd]
    simp [sub_eq_add_neg]

/-- Bimodule maps commute with the complete homogeneous polynomials in the variables. -/
theorem hTwo_comp {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N p q f) (i j : Fin n) :
    ∀ l : ℕ, hTwo l (N.xl i) (N.xr j) ∘ₗ f = f ∘ₗ hTwo l (M.xl i) (M.xr j)
  | 0 => by rw [hTwo_zero, hTwo_zero, LinearMap.zero_comp, LinearMap.comp_zero]
  | l + 1 => by
    have hpow : ∀ m x, (N.xr j ^ m) (f x) = f ((M.xr j ^ m) x) := by
      intro m
      induction m with
      | zero => exact fun x => rfl
      | succ m ih =>
        intro x
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hf.xr]
    refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun (hTwo_comp hf i j l) x
    simp only [LinearMap.comp_apply] at h
    simp only [hTwo_succ, LinearMap.comp_apply, LinearMap.add_apply, Module.End.mul_apply, map_add,
      hpow, h, hf.xl]

include hS hT in
/-- A power series of bimodule maps that commutes with the differentials commutes with the
operators `∑ i, hTwo l (x i) (x' (σ i)) ∂/∂y i + u l` up to a homotopy. -/
theorem exists_seriesClass_homotopy (hξ : ∀ i, IsBimodHom M M 2 (-1) (ξ i))
    (hη : ∀ i, IsBimodHom N N 2 (-1) (η i)) (hMN : ∀ a b : ℤ, b < 0 → NullHom M N a b) {l : ℕ}
    (hu : IsBimodHom M M (2 * l) (-2) (u l)) (hv : IsBimodHom N N (2 * l) (-2) (v l))
    (hl : (l : ℕ∞) ≤ B) (hl' : (l : ℕ∞) ≤ B') (hF : IsBimodSeries 0 0 F)
    (hd : seriesLeft N.d η F = seriesRight M.d ξ F) :
    ∃ H, IsBimodSeries (2 * l) (-3) H ∧
      seriesClass (fun i => hTwo l (N.xl i) (N.xr (σ i))) (v l) (u l) F =
        seriesLeft N.d η H + seriesRight M.d ξ H := by
  set g : Fin n → Module.End k N.carrier := fun i => hTwo l (N.xl i) (N.xr (σ i)) with hg
  set g' : Fin n → Module.End k M.carrier := fun i => hTwo l (M.xl i) (M.xr (σ i)) with hg'
  set Φ := seriesClass g (v l) (u l) F with hΦ
  let C : Module.End k ((Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier) :=
    (∑ i, derivVar i * compSource (g' i)) + (compTarget (v l) - compSource (u l))
  have hC : ∀ {q : ℤ} {G : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier}, IsBimodSeries 0 q G →
      seriesClass g (v l) (u l) G = C G := by
    intro q G hG
    rw [seriesClass, LinearMap.add_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.sum_apply]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => congrArg (derivVar i) ?_)
    exact funext fun α => hTwo_comp (hG α) i (σ i) l
  have hcT : ∀ {a : Module.End k N.carrier} (i : Fin n), Commute a (N.xl i) →
      Commute a (N.xr (σ i)) → Commute (g i) a := fun i h1 h2 => (commute_hTwo h1 h2 l).symm
  have hcS : ∀ {a : Module.End k M.carrier} (i : Fin n), Commute a (M.xl i) →
      Commute a (M.xr (σ i)) → Commute (g' i) a := fun i h1 h2 => (commute_hTwo h1 h2 l).symm
  have hL := LinearMap.congr_fun (commute_seriesClass_seriesLeft (g := g) (η := η) (d := N.d)
    (u := v l) (u l) (fun i => hcT i (hT.x_d i).symm (hT.y_d (σ i)).symm)
    (fun i j => hcT i (hT.x_ξ i j).symm (hT.y_ξ (σ i) j).symm) (hT.u_ξ l) (hT.d_u l hl')).eq F
  have hR := LinearMap.congr_fun (commute_seriesClass_seriesRight (g := g') (ξ := ξ) (d := M.d)
    (v := u l) (v l) (fun i => hcS i (hS.x_d i).symm (hS.y_d (σ i)).symm)
    (fun i j => hcS i (hS.x_ξ i j).symm (hS.y_ξ (σ i) j).symm) (hS.u_ξ l) (hS.d_u l hl)).eq F
  rw [Module.End.mul_apply, Module.End.mul_apply] at hL hR
  have hΦd : seriesLeft N.d η Φ = seriesRight M.d ξ Φ := by
    rw [hΦ, ← hL, hd, hC (hF.seriesRight hξ), hR, ← hC hF]
  have hgb : ∀ i, IsBimodHom N N (2 * l - 2) 0 (g i) := fun i =>
    { xl := fun j => LinearMap.congr_fun (hcT i (N.xl_comm j i) (N.xl_xr_comm j (σ i))).eq
      xr := fun j => LinearMap.congr_fun (hcT i (N.xl_xr_comm i j).symm (N.xr_comm j (σ i))).eq
      mem := hasBidegree_hTwo (hasBidegree_xl i) (hasBidegree_xr (σ i)) l }
  have hΦb : IsBimodSeries (2 * l) (-2) Φ := fun α => by
    rw [hΦ, seriesClass, LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply]
    refine (isBimodHom_sum _ fun i _ => ?_).add
      (((hv.comp (hF α)).congr_deg (by ring) (by ring)).sub
        (((hF α).comp hu).congr_deg (by ring) (by ring)))
    rw [Module.End.mul_apply, derivVar_apply, compTarget_apply, ← Nat.cast_smul_eq_nsmul k]
    refine (((hgb i).comp (hF _)).congr_deg ?_ ?_).smul _ <;>
    · rw [map_add, Finsupp.degree_single]
      push_cast
      ring
  have hlow : ∀ β : Fin n →₀ ℕ, β.degree < (0 : Fin n →₀ ℕ).degree → Φ β = 0 :=
    fun β hβ => absurd hβ (by simp)
  obtain ⟨h, hh, hh0⟩ := hMN (2 * l) (-2) (by norm_num) (Φ 0)
    { toIsBimodHom := (hΦb 0).congr_deg (by simp) (by simp)
      d_apply := fun m => by
        have := LinearMap.congr_fun (congrFun hΦd 0) m
        rw [seriesLeft_lowest hlow, seriesRight_lowest hlow] at this
        simpa using this }
  obtain ⟨H, hH, -, hHd⟩ := exists_seriesBoundary hS hT hξ hη hMN (by norm_num) hΦb
    (by rw [hΦd]; simp) hh (LinearMap.ext hh0)
  exact ⟨H, hH, by rw [hHd]; simp⟩

end Complexes

end FurtherTheory
