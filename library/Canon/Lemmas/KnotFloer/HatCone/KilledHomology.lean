/-
The homology of the part of a complex killed by a surjective variable.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Basic
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Coset.Card

/-!
# The hat group of a plus module

Let `U` commute with the differential and be onto.  The homology of the kernel of `U` is then an
extension of the classes killed by the variable by the quotient modulo its multiples.  So its
number of elements depends only on the homology as a module over `F₂[U]`: this is how the hat
group is read from the plus group.

## Main definitions

* `KnotFloer.HatCone.killedPart`: the differential on the kernel of `U`.
* `KnotFloer.HatCone.killedCard`: the number of elements killed by the variable times that of the
  quotient modulo its multiples.

## Main results

* `KnotFloer.HatCone.natCard_killedPart`: it counts the homology of the kernel of `U`.
* `KnotFloer.HatCone.killedCard_congr`, `killedCard_directSum`: isomorphisms and finite sums.
-/

noncomputable section

open scoped Polynomial DirectSum
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
open FloerAnalysis.PolynomialHomology (cycleClass_add sub_mem_range X_smul_cycleClass)

namespace KnotFloer.HatCone

variable {R : Type*} [CommRing R]

/-- The number of elements of a module over `R[X]` killed by the variable times that of its
quotient modulo the multiples of the variable. -/
def killedCard (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V] [Module R[X] V] : ℕ :=
  Nat.card (LinearMap.ker (LinearMap.lsmul R[X] V X)) *
    Nat.card (V ⧸ LinearMap.range (LinearMap.lsmul R[X] V X))

/-- Isomorphic modules have the same count. -/
theorem killedCard_congr {V W : Type*} [AddCommGroup V] [Module R[X] V] [AddCommGroup W]
    [Module R[X] W] (e : V ≃ₗ[R[X]] W) : killedCard R V = killedCard R W := by
  have hker : (LinearMap.ker (LinearMap.lsmul R[X] V X)).map e.toLinearMap =
      LinearMap.ker (LinearMap.lsmul R[X] W X) := by
    ext w
    simp [Submodule.mem_map_equiv, ← map_smul]
  have hrange : (LinearMap.range (LinearMap.lsmul R[X] V X)).map e.toLinearMap =
      LinearMap.range (LinearMap.lsmul R[X] W X) := by
    ext w
    simp only [Submodule.mem_map_equiv, LinearMap.mem_range, LinearMap.lsmul_apply]
    exact ⟨fun ⟨v, hv⟩ => ⟨e v, by rw [← map_smul, hv, e.apply_symm_apply]⟩,
      fun ⟨y, hy⟩ => ⟨e.symm y, by rw [← map_smul, hy]⟩⟩
  rw [killedCard, killedCard, ← hker]
  exact congrArg₂ (· * ·) (Nat.card_congr (e.submoduleMap _).toEquiv)
    (Nat.card_congr (Submodule.Quotient.equiv _ _ e hrange).toEquiv)

/-- The count of a finite sum is the product. -/
theorem killedCard_directSum {ι : Type*} [Fintype ι] (V : ι → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, Module R[X] (V i)] : killedCard R (⨁ i, V i) = ∏ i, killedCard R (V i) := by
  classical
  have hker : LinearMap.ker (LinearMap.lsmul R[X] (∀ i, V i) X) =
      Submodule.pi Set.univ fun i => LinearMap.ker (LinearMap.lsmul R[X] (V i) X) := by
    ext v
    simp [funext_iff]
  have hrange : LinearMap.range (LinearMap.lsmul R[X] (∀ i, V i) X) =
      Submodule.pi Set.univ fun i => LinearMap.range (LinearMap.lsmul R[X] (V i) X) := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun ⟨w, hw⟩ i => ⟨w i, congrFun hw i⟩, fun h => ?_⟩
    choose w hw using h
    exact ⟨w, funext hw⟩
  let e : Submodule.pi Set.univ (fun i => LinearMap.ker (LinearMap.lsmul R[X] (V i) X)) ≃
      ∀ i, LinearMap.ker (LinearMap.lsmul R[X] (V i) X) :=
    { toFun := fun v i => ⟨v.1 i, v.2 i trivial⟩
      invFun := fun w => ⟨fun i => (w i).1, fun i _ => (w i).2⟩ }
  rw [killedCard_congr (DirectSum.linearEquivFunOnFintype R[X] ι V), killedCard, hker, hrange,
    Nat.card_congr e,
    Nat.card_congr (Submodule.quotientPi fun i =>
      LinearMap.range (LinearMap.lsmul R[X] (V i) X)).toEquiv, Nat.card_pi, Nat.card_pi,
    ← Finset.prod_mul_distrib]
  rfl

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {U δ : Module.End (ZMod 2) M}

/-- The differential on the part killed by `U`. -/
def killedPart (h : Commute U δ) : Module.End (ZMod 2) (LinearMap.ker U) :=
  δ.restrict (p := LinearMap.ker U) (q := LinearMap.ker U) fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← Module.End.mul_apply, h.eq, Module.End.mul_apply, hv, map_zero]

/-- The differential on the part killed by `U` is that of the complex. -/
theorem killedPart_coe (h : Commute U δ) (v : LinearMap.ker U) : (killedPart h v : M) = δ v :=
  rfl

/-- **The hat group is counted by the plus module.**  If `U` is onto and `δ` squares to zero, the
homology of the kernel of `U` has as many elements as the classes killed by the variable times
the classes modulo its multiples. -/
theorem natCard_killedPart (h : Commute U δ) (hsq : ∀ v, δ (δ v) = 0)
    (hU : Function.Surjective U) :
    Nat.card (differentialHomology (killedPart h)) =
      killedCard (ZMod 2) (polynomialHomology U δ) := by
  classical
  have hcomm : ∀ v, U (δ v) = δ (U v) := fun v => by
    rw [← Module.End.mul_apply, h.eq, Module.End.mul_apply]
  -- the inclusion
  choose rep hrep using homologyMk_surjective (killedPart h)
  have hrepd : ∀ a, δ (rep a).1.1 = 0 := fun a => congrArg Subtype.val (rep a).2
  let incl : differentialHomology (killedPart h) → polynomialHomology U δ :=
    fun a => cycleClass h (rep a).1.1 (hrepd a)
  have hincl : ∀ (x : LinearMap.ker U) (hx : killedPart h x = 0),
      incl (homologyMk _ ⟨x, hx⟩) = cycleClass h x.1 (congrArg Subtype.val hx) := fun x hx => by
    obtain ⟨u, hu⟩ := homologyMk_eq_iff.1 (hrep (homologyMk (killedPart h) ⟨x, hx⟩))
    exact cycleClass_eq h ⟨u.1, congrArg Subtype.val hu⟩
  let i : differentialHomology (killedPart h) →+ polynomialHomology U δ :=
    AddMonoidHom.mk' incl fun a b => by
      conv_lhs => rw [← hrep a, ← hrep b, ← map_add]
      exact (hincl _ (rep a + rep b).2).trans (cycleClass_add h _ _ (hrepd a) (hrepd b))
  -- the connecting map
  choose cyc hcyc hclass using exists_cycleClass_eq h
  choose lift hlift using hU
  have hdker : ∀ w, δ (U w) = 0 → δ w ∈ LinearMap.ker U := fun w hw => by
    rw [LinearMap.mem_ker, hcomm, hw]
  have hdd : ∀ w (hw : δ (U w) = 0), killedPart h ⟨δ w, hdker w hw⟩ = 0 :=
    fun w _ => Subtype.ext (hsq w)
  let conn : ∀ w, δ (U w) = 0 → differentialHomology (killedPart h) := fun w hw =>
    homologyMk _ ⟨⟨δ w, hdker w hw⟩, hdd w hw⟩
  have hconn : ∀ w w' hw hw', U w - U w' ∈ LinearMap.range δ → conn w hw = conn w' hw' := by
    rintro w w' hw hw' ⟨e, he⟩
    refine homologyMk_eq_iff.2 ⟨⟨w - w' - δ (lift e), ?_⟩, Subtype.ext ?_⟩
    · rw [LinearMap.mem_ker, map_sub, map_sub, hcomm, hlift, he, sub_self]
    · simp [killedPart_coe, hsq]
  have hcycU : ∀ a, δ (U (lift (cyc a))) = 0 := fun a => by rw [hlift, hcyc]
  let k : polynomialHomology U δ →+ differentialHomology (killedPart h) :=
    AddMonoidHom.mk' (fun a => conn (lift (cyc a)) (hcycU a)) fun a b => by
      have hab : δ (U (lift (cyc a) + lift (cyc b))) = 0 := by
        rw [map_add, map_add, hcycU, hcycU, add_zero]
      refine (hconn _ (lift (cyc a) + lift (cyc b)) (hcycU (a + b)) hab ?_).trans ?_
      · rw [map_add, hlift, hlift, hlift]
        exact sub_mem_range h ((hclass (a + b)).trans (((congrArg₂ (· + ·) (hclass a)
          (hclass b)).symm).trans (cycleClass_add h _ _ (hcyc a) (hcyc b)).symm))
      · rw [← map_add]
        exact congrArg _ (Subtype.ext (Subtype.ext (map_add δ _ _)))
  have hk : ∀ w hw, k (cycleClass h (U w) hw) = conn w hw := fun w hw =>
    hconn (lift (cyc (cycleClass h (U w) hw))) w (hcycU _) hw
      (by rw [hlift]; exact sub_mem_range h (hclass _))
  -- exactness
  have hi_range : i.range = (LinearMap.ker (LinearMap.lsmul (ZMod 2)[X] _
      (X : (ZMod 2)[X]))).toAddSubgroup := by
    ext a
    simp only [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup, LinearMap.mem_ker,
      LinearMap.lsmul_apply]
    refine ⟨?_, fun ha => ?_⟩
    · rintro ⟨b, rfl⟩
      show (X : (ZMod 2)[X]) • cycleClass h _ (hrepd b) = 0
      rw [X_smul_cycleClass h, cycleClass_eq_zero h]
      exact ⟨0, by rw [map_zero, LinearMap.mem_ker.1 (rep b).1.2]⟩
    · rw [← hclass a, X_smul_cycleClass h, cycleClass_eq_zero h] at ha
      obtain ⟨e, he⟩ := ha
      set x := cyc a - δ (lift e)
      have hxU : U x = 0 := by rw [map_sub, hcomm, hlift, he, sub_self]
      have hxd : killedPart h ⟨x, hxU⟩ = 0 := Subtype.ext (by
        rw [killedPart_coe]
        simp [x, hcyc, hsq])
      refine ⟨homologyMk _ ⟨⟨x, hxU⟩, hxd⟩, (hincl _ hxd).trans ?_⟩
      rw [← hclass a]
      exact cycleClass_eq h ⟨-lift e, by simp [x]⟩
  have hk_ker : k.ker = (LinearMap.range (LinearMap.lsmul (ZMod 2)[X] _
      (X : (ZMod 2)[X]))).toAddSubgroup := by
    ext a
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
      LinearMap.lsmul_apply]
    refine ⟨fun ha => ?_, ?_⟩
    · obtain ⟨u, hu⟩ := homologyMk_eq_zero_iff.1 ha
      have hu' : δ u.1 = δ (lift (cyc a)) := congrArg Subtype.val hu
      refine ⟨cycleClass h (lift (cyc a) - u.1) (by rw [map_sub, hu', sub_self]),
        (X_smul_cycleClass h _ _).trans ((cycleClass_eq h ?_).trans (hclass a))⟩
      rw [map_sub, hlift, LinearMap.mem_ker.1 u.2, sub_zero, sub_self]
      exact zero_mem _
    · rintro ⟨b, rfl⟩
      obtain ⟨y, hy, rfl⟩ := exists_cycleClass_eq h b
      rw [X_smul_cycleClass h, hk, homologyMk_eq_zero_iff]
      exact ⟨0, Subtype.ext (by simp [hy])⟩
  have hexact : i.ker = k.range := by
    ext b
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    refine ⟨fun hb => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := (cycleClass_eq_zero h (hv := hrepd b)).1 hb
      have hUw : δ (U w) = 0 := by rw [← hcomm, hw, LinearMap.mem_ker.1 (rep b).1.2]
      refine ⟨cycleClass h (U w) hUw, (hk w hUw).trans ?_⟩
      conv_rhs => rw [← hrep b]
      exact congrArg _ (Subtype.ext (Subtype.ext hw))
    · rintro ⟨a, rfl⟩
      refine (hincl _ (hdd _ (hcycU a))).trans ((cycleClass_eq_zero h).2 ?_)
      exact LinearMap.mem_range_self δ _
  rw [← i.ker.card_mul_index, AddSubgroup.index_ker, hexact, ← AddSubgroup.index_ker, hk_ker,
    hi_range, killedCard, mul_comm]
  rfl

end KnotFloer.HatCone

end
