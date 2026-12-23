/-
Which automorphisms of a bundle over an orbifold are gauge transformations near a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Symmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.DoublePoints
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerNear
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LocallyInner
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Squares

/-!
# Automorphisms which are inner at a point

At a double point of an orbifold where the fibre of a bundle of quaternion algebras is twisted, just
one of the three automorphisms of a splitting is conjugation with a smooth section.  Along connected
sets of such points this is the same one.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.innerAt F x`: the automorphisms which are gauge
  transformations near `x`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplitting.mul_mem_innerAt_iff`: the three
  automorphisms of a splitting.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplitting.exists_mul_mem_innerOver`: regions with two
  singular curves.
-/

open scoped Manifold Quaternion Topology
open Set Filter

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {U V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : M}

variable (F) in
/-- The automorphisms of the bundle which are conjugation with a section of length one near the
point `x`. -/
def innerAt (x : M) : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) where
  carrier := {U | ∃ O ∈ 𝓝 x, U ∈ F.innerOver O}
  one_mem' := ⟨univ, univ_mem, one_mem _⟩
  mul_mem' := fun ⟨O, hO, hU, hU'⟩ ⟨P, hP, hV, hV'⟩ => ⟨O ∩ P, inter_mem hO hP, mul_mem
    ⟨hU, hU'.imp fun _ hv y hy => hv y hy.1⟩ ⟨hV, hV'.imp fun _ hv y hy => hv y hy.2⟩⟩
  inv_mem' := fun ⟨O, hO, hU⟩ => ⟨O, hO, inv_mem hU⟩

theorem innerOver_le_innerAt {R : Set M} (hR : R ∈ 𝓝 x) : F.innerOver R ≤ F.innerAt x :=
  fun _ hU => ⟨R, hR, hU⟩

variable (F x) in
theorem innerAutomorphisms_le_innerAt : F.innerAutomorphisms ≤ F.innerAt x :=
  (F.innerAutomorphisms_le_innerOver univ).trans (innerOver_le_innerAt univ_mem)

theorem isOpen_setOf_mem_innerAt : IsOpen {x | U ∈ F.innerAt x} :=
  isOpen_iff_mem_nhds.2 fun _ ⟨O, hO, hU⟩ =>
    (eventually_eventually_nhds.2 hO).mono fun _ hy => ⟨O, hy, hU⟩

/-- The commutators of automorphisms are gauge transformations. -/
theorem mul_mul_inv_mul_inv_mem (hU : U ∈ F.automorphisms) (hV : V ∈ F.automorphisms) :
    U * V * U⁻¹ * V⁻¹ ∈ F.innerAutomorphisms := by
  have h1 {W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hW : W ∈ F.automorphisms) : W * W ∈ F.innerAutomorphisms :=
    mul_self_mem_innerAutomorphisms hW
  convert mul_mem (mul_mem (h1 (mul_mem hU hV))
    (h1 (mul_mem (mul_mem (inv_mem hV) (inv_mem hU)) hV))) (h1 (inv_mem hV)) using 1
  group

variable {a b g : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hM : IsLocallyDouble I M)
include hM

/-- **At a twisted double point** one of the three automorphisms of a splitting is inner. -/
theorem IsSplitting.mul_mem_innerAt_iff (h : F.IsSplitting a b)
    (hx : F.toMetricBundle.IsTwistedAt x) :
    a * b ∈ F.innerAt x ↔ a ∉ F.innerAt x ∧ b ∉ F.innerAt x := by
  refine ⟨fun h1 => ?_, fun h1 => exists_mul_mem_innerOver hM h.mem_left h.mem_right h1.1 h1.2⟩
  rw [← not_or]
  rintro (ha | hb)
  · exact h.not_exists_mem_innerOver hx ha ((mul_mem_cancel_left ha).1 h1)
  · exact h.not_exists_mem_innerOver hx ((mul_mem_cancel_right hb).1 h1) hb

/-- Over a connected set where `b` is nowhere inner one of `g` and `g * b` is inner. -/
private theorem forall_mem_innerAt_or {C : Set M} (hC : IsPreconnected C)
    (hg : g ∈ F.automorphisms) (hb : b ∈ F.automorphisms) (hbC : ∀ x ∈ C, b ∉ F.innerAt x) :
    (∀ x ∈ C, g ∈ F.innerAt x) ∨ ∀ x ∈ C, g * b ∈ F.innerAt x := by
  refine isPreconnected_iff_subset_of_disjoint.1 hC _ _ (isOpen_setOf_mem_innerAt (U := g))
    (isOpen_setOf_mem_innerAt (U := g * b)) (fun x hx => ?_) (disjoint_iff_inter_eq_empty.1
      (disjoint_left.2 fun x hx hx' => hbC x hx ((mul_mem_cancel_left hx'.1).1 hx'.2)))
  by_cases h : g ∈ F.innerAt x
  exacts [.inl h, .inr (exists_mul_mem_innerOver hM hg hb h (hbC x hx))]

/-- **A region with two singular curves**: one of the automorphisms of a splitting is inner along
each of them.  So each automorphism is inner over the region after multiplication with one of the
splitting. -/
theorem IsSplitting.exists_mul_mem_innerOver (h : F.IsSplitting a b) {R : Set M} (hR : IsOpen R)
    [SimplyConnectedSpace R] (hRs : ∀ x ∈ R ∩ singularSet I M, F.toMetricBundle.IsTwistedAt x)
    (haR : IsPreconnected {x ∈ R | a ∉ F.innerAt x})
    (hbR : IsPreconnected {x ∈ R | b ∉ F.innerAt x})
    (habR : ∀ x ∈ R, a ∈ F.innerAt x ∨ b ∈ F.innerAt x) (hg : g ∈ F.automorphisms) :
    ∃ k ∈ ({1, a, b, a * b} : Set (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])), g * k ∈ F.innerOver R := by
  have key {k} (hk : k ∈ F.automorphisms) (h1 : ∀ x ∈ {x ∈ R | a ∉ F.innerAt x}, k ∈ F.innerAt x)
      (h2 : ∀ x ∈ {x ∈ R | b ∉ F.innerAt x}, k ∈ F.innerAt x) : k ∈ F.innerOver R := by
    refine mem_innerOver_of_forall hR hk fun x hx => ?_
    by_cases ha : a ∈ F.innerAt x
    · by_cases hb : b ∈ F.innerAt x
      · exact exists_mem_innerOver hk fun hxs => h.not_exists_mem_innerOver (hRs x ⟨hx, hxs⟩) ha hb
      · exact h2 x ⟨hx, hb⟩
    · exact h1 x ⟨hx, ha⟩
  have ha (x) (hx : x ∈ {x ∈ R | b ∉ F.innerAt x}) := (habR x hx.1).resolve_right hx.2
  have hb (x) (hx : x ∈ {x ∈ R | a ∉ F.innerAt x}) := (habR x hx.1).resolve_left hx.2
  obtain h1 | h1 := forall_mem_innerAt_or hM haR hg h.mem_left fun x hx => hx.2 <;>
    obtain h2 | h2 := forall_mem_innerAt_or hM hbR hg h.mem_right fun x hx => hx.2
  · exact ⟨1, by simp, by simpa using key hg h1 h2⟩
  · exact ⟨b, by simp, key (mul_mem hg h.mem_right) (fun x hx => mul_mem (h1 x hx) (hb x hx)) h2⟩
  · exact ⟨a, by simp, key (mul_mem hg h.mem_left) h1 fun x hx => mul_mem (h2 x hx) (ha x hx)⟩
  · refine ⟨a * b, by simp, key (mul_mem hg (mul_mem h.mem_left h.mem_right)) (fun x hx => ?_)
      fun x hx => ?_⟩
    · rw [← mul_assoc]
      exact mul_mem (h1 x hx) (hb x hx)
    · have h3 := mul_mem (mul_mem (F.innerAutomorphisms_le_innerAt x
        (mul_mul_inv_mul_inv_mem hg h.mem_left)) (ha x hx)) (h2 x hx)
      simpa [mul_assoc] using h3

end FurtherProofs.Orbifold.QuaternionBundle
