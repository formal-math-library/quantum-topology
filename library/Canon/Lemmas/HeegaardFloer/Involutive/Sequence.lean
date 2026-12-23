/-
The homology sequence of the involutive mapping cone.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.Cone
import Mathlib.Algebra.Module.ZMod

/-!
# The homology sequence of the involutive mapping cone

The cone of `Q (1 + ι)` on `C ⊕ Q C` contains `Q C` as a subcomplex with quotient `C`, and the
connecting map of this extension is induced by `1 + ι`.

## Main results

* `HeegaardFloer.InvolutiveCone.exists_sequence`: the exact sequence
  `H → H → HFI → H → H` with `Q` the composite of its two middle maps.
* `HeegaardFloer.InvolutiveCone.map_map_eq_self`: a homotopy involution squares to the identity
  on homology.
-/

open scoped Polynomial
open Polynomial

namespace HeegaardFloer.InvolutiveCone

open Involutive PolynomialHomology FloerAnalysis.PolynomialHomology

variable {B : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)}

/-- The coordinate on `C` of `x + Q y`. -/
theorem lcomapDomain_pair (x y : B →₀ ZMod 2) :
    Finsupp.lcomapDomain (R := ZMod 2) Sum.inl Sum.inl_injective
      (inclFirst B x + inclSecond B y) = x := by
  ext b
  simp [Finsupp.lcomapDomain, inclFirst, inclSecond, Finsupp.mapDomain_apply,
    Finsupp.mapDomain_of_notMem_range, Sum.inl_injective]

/-- `U` in coordinates. -/
theorem coneU_pair (U : Module.End (ZMod 2) (B →₀ ZMod 2)) (x y : B →₀ ZMod 2) :
    coneU U (inclFirst B x + inclSecond B y) = inclFirst B (U x) + inclSecond B (U y) := by
  rw [map_add, Cone.coneU_inclFirst, coneU_inclSecond]

/-- Two elements with sum zero are equal. -/
theorem eq_of_add_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {u v : M}
    (h : u + v = 0) : u = v :=
  sub_eq_zero.1 ((ZModModule.sub_eq_add u v).trans h)

/-- A homotopy involution induces an involution of the homology. -/
theorem map_map_eq_self (hδ : Commute U δ) {H : Module.End (ZMod 2) (B →₀ ZMod 2)}
    (hH : ι * ι + 1 = δ * H + H * δ)
    {T : polynomialHomology U δ →ₗ[(ZMod 2)[X]] polynomialHomology U δ}
    (hT : ∀ v hv, ∃ hv', T (cycleClass hδ v hv) = cycleClass hδ (ι v) hv')
    (a : polynomialHomology U δ) : T (T a) = a := by
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hδ a
  obtain ⟨hv', h₁⟩ := hT v hv
  obtain ⟨hv'', h₂⟩ := hT _ hv'
  rw [h₁, h₂]
  refine cycleClass_eq hδ ⟨H v, ?_⟩
  have := LinearMap.congr_fun hH v
  simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply, hv, map_zero,
    add_zero] at this
  rw [ZModModule.sub_eq_add, this]

/-- **The homology sequence of the involutive cone.**  The maps `T` induced by `ι`, `i` by the
inclusion of `Q C` and `p` by the projection to `C` make `H → H → HFI → H → H` exact, the outer
maps being `1 + T`, and multiplication by `Q` is `i ∘ p`. -/
theorem exists_sequence (hδ : Commute U δ) (hι : Commute U ι) (hc : Commute ι δ) :
    ∃ (T : polynomialHomology U δ →ₗ[(ZMod 2)[X]] polynomialHomology U δ)
      (i : polynomialHomology U δ →ₗ[(ZMod 2)[X]] homology U δ ι)
      (p : homology U δ ι →ₗ[(ZMod 2)[X]] polynomialHomology U δ),
      Function.Exact (LinearMap.id + T :) i ∧ Function.Exact i p ∧
      Function.Exact p (LinearMap.id + T :) ∧ qMap U δ ι = i ∘ₗ p ∧
      (∀ v hv, ∃ hv', T (cycleClass hδ v hv) = cycleClass hδ (ι v) hv') ∧
      (∀ v hv, ∃ hv', i (cycleClass hδ v hv) =
        cycleClass (Cone.commute hδ hι) (inclSecond B v) hv') ∧
      (∀ x y hz, ∃ hx, p (cycleClass (Cone.commute hδ hι) (inclFirst B x + inclSecond B y) hz) =
        cycleClass hδ x hx) := by
  have hC := Cone.commute hδ hι
  have eι : ∀ v, ι (δ v) = δ (ι v) := fun v => LinearMap.congr_fun hc.eq v
  obtain ⟨T, hT⟩ := exists_map hδ hδ ι (fun v hv => by rw [← eι, hv, map_zero])
    (fun v => ⟨ι v, (eι v).symm⟩)
    (fun v _ => ⟨0, by
      rw [map_zero, ← Module.End.mul_apply, ← hι.eq, Module.End.mul_apply, sub_self]⟩)
  obtain ⟨i, hi⟩ := exists_map hδ hC (inclSecond B)
    (fun v hv => by rw [differential_inclSecond, hv, map_zero])
    (fun v => ⟨inclSecond B v, differential_inclSecond δ ι v⟩)
    (fun v _ => by rw [coneU_inclSecond, sub_self]; exact zero_mem _)
  obtain ⟨p, hp⟩ := exists_map hC hδ (Finsupp.lcomapDomain Sum.inl Sum.inl_injective)
    (fun z hz => by
      obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
      rw [(lcomapDomain_pair x y)]
      exact (Cone.differential_eq_zero_iff.1 hz).1)
    (fun z => by
      obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
      exact ⟨x, by rw [Cone.differential_apply, (lcomapDomain_pair _ _)]⟩)
    (fun z _ => by
      obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
      rw [coneU_pair, (lcomapDomain_pair _ _), (lcomapDomain_pair _ _), sub_self]
      exact zero_mem _)
  have hp' : ∀ x y hz, ∃ hx, p (cycleClass hC (inclFirst B x + inclSecond B y) hz) =
      cycleClass hδ x hx := fun x y hz =>
    ⟨(Cone.differential_eq_zero_iff.1 hz).1,
      (hp _ hz).trans (cycleClass_eq hδ ⟨0, by rw [(lcomapDomain_pair x y)]; simp⟩)⟩
  have hk : ∀ v (hv : δ v = 0), (LinearMap.id (R := (ZMod 2)[X]) (M := polynomialHomology U δ) + T) (cycleClass hδ v hv) =
      cycleClass hδ (v + ι v) (by rw [map_add, hv, ← eι, hv, map_zero, add_zero]) := fun v hv => by
    rw [LinearMap.add_apply, LinearMap.id_apply, hT]
    exact (cycleClass_add hδ _ _ _ _).symm
  refine ⟨T, i, p, fun a => ⟨fun ha => ?_, ?_⟩, fun b => ⟨fun hb => ?_, ?_⟩,
    fun a => ⟨fun ha => ?_, ?_⟩, ?_, fun v hv => ⟨_, hT v hv⟩, fun v hv => ⟨_, hi v hv⟩, hp'⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hδ a
    rw [hi] at ha
    obtain ⟨e, he⟩ := (cycleClass_eq_zero hC).1 ha
    obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add e
    rw [Cone.differential_apply, ← zero_add (inclSecond B v), ← map_zero (inclFirst B),
      Cone.add_inj] at he
    refine ⟨cycleClass hδ x he.1, (hk _ _).trans (cycleClass_eq hδ ⟨y, ?_⟩)⟩
    rw [← he.2, ZModModule.sub_eq_add, add_left_comm, ← ZModModule.sub_eq_add (x + ι x) (x + ι x),
      sub_self, add_zero]
  · rintro ⟨a, rfl⟩
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hδ a
    rw [hk, hi]
    exact (cycleClass_eq_zero hC).2 ⟨inclFirst B v, by rw [Cone.differential_inclFirst, hv]; simp⟩
  · obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq hC b
    obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
    obtain ⟨hx, e⟩ := hp' x y hz
    rw [e] at hb
    obtain ⟨u, hu⟩ := (cycleClass_eq_zero hδ).1 hb
    have hy := (eq_of_add_eq_zero (Cone.differential_eq_zero_iff.1 hz).2)
    refine ⟨cycleClass hδ (y + (u + ι u)) ?_, (hi _ _).trans (cycleClass_eq hC ⟨inclFirst B u, ?_⟩)⟩
    · rw [map_add, map_add, hy, ← eι, hu, ZModModule.add_self]
    · rw [Cone.differential_inclFirst, hu, eq_sub_iff_add_eq, map_add (inclSecond B) y, add_add_add_comm,
        ZModModule.add_self, zero_add, add_comm]
  · rintro ⟨a, rfl⟩
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hδ a
    rw [hi, hp]
    refine (cycleClass_eq_zero hδ).2 ⟨0, ?_⟩
    rw [map_zero, show inclSecond B v = inclFirst B 0 + inclSecond B v by simp,
      (lcomapDomain_pair _ _)]
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hδ a
    rw [hk] at ha
    obtain ⟨y, hy⟩ := (cycleClass_eq_zero hδ).1 ha
    obtain ⟨hx, e⟩ := hp' v y (Cone.differential_eq_zero_iff.2 ⟨hv, by rw [hy, ZModModule.add_self]⟩)
    exact ⟨_, e⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq hC b
    obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
    obtain ⟨hx, e⟩ := hp' x y hz
    rw [e, hk]
    exact (cycleClass_eq_zero hδ).2 ⟨y, (eq_of_add_eq_zero (Cone.differential_eq_zero_iff.1 hz).2)⟩
  · refine LinearMap.ext fun b => ?_
    obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq hC b
    have hz' : differential δ ι (coneQ B z) = 0 := by
      rw [← Module.End.mul_apply, ← coneQ_mul_differential, Module.End.mul_apply, hz, map_zero]
    obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
    obtain ⟨hx, e⟩ := hp' x y hz
    rw [LinearMap.comp_apply, e, hi]
    refine (show _ = cycleClass hC _ hz' from rfl).trans (cycleClass_eq hC ⟨0, ?_⟩)
    rw [map_zero, map_add, coneQ_apply_inclFirst, coneQ_apply_inclSecond, add_zero, sub_self]

end HeegaardFloer.InvolutiveCone
