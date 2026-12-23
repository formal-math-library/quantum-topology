/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.HighestRows
import Canon.Lemmas.FurtherTheorems.SLnInjective.StackExponents
import Canon.Lemmas.FurtherNotions.SLnTriangleMap
import Canon.Lemmas.QuantumTrace.SLn.EndWordExponent
import Canon.Lemmas.QuantumTrace.SLn.SmallVertex

/-!
# Products of the arcs at the corners of a triangle

The arcs at a corner of the triangle with all states at their two ends form a row, and their values
are the entries of the quantum transport matrices.  Products of arcs with the highest states are
classes of webs with the highest states, and different products have different leading exponents.

## Main definitions

* `FurtherTheorems.SLnInjective.arcValue`: the values of the arcs.
* `FurtherTheorems.SLnInjective.leadExponents`: the leading exponents of webs with the highest states.

## Main results

* `FurtherTheorems.SLnInjective.exists_isRow_arc`: the rows of the arcs.
* `FurtherTheorems.SLnInjective.exists_linearIndependent_values`: webs with independent values.
* `FurtherTheorems.SLnInjective.exists_arcProducts`: for `SL₂`, there is such a web for all numbers of
  arcs at the corners.
-/

open scoped Manifold ContDiff
open Set Skein Surface SLnTriangle

universe u

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The two ends of a simple arc. -/
theorem exists_hasEnds_of_isSimpleArc {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ}
    {W : FramedWeb (𝓡∂ 2) S n} {A B : Set S} {s t : Fin n} (hW : W.IsSimpleArc A B s t)
    (hA : A ⊆ (𝓡∂ 2).boundary S) (hB : B ⊆ (𝓡∂ 2).boundary S) :
    ∃ (p : Fin 2 → S × ℝ) (h : HasEnds W p ![true, false]), (p 0).1 ∈ A ∧ (p 1).1 ∈ B ∧
      ∀ s, (h.restate s).IsSimpleArc A B (s 0) (s 1) := by
  obtain ⟨γ, hp, hf, hv, hs, h0, h1, hinj, hup⟩ := hW
  have h : HasEnds W ![(γ 0).proj, (γ 1).proj] ![true, false] := by
    refine ⟨0, 1, _, _, _, ![(0, false), (0, true)], hp, hf, hv, hs, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · refine (eq_univ_of_forall ?_).trans (eq_univ_of_forall ?_).symm
      · rintro ⟨j, b⟩
        obtain rfl := Subsingleton.elim j 0
        cases b
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
      · rintro ⟨j, b⟩
        cases b
        exacts [hA h0, hB h1]
    · exact Fin.forall_fin_two.2 ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  refine ⟨_, h, h0, h1, fun s' => ⟨γ, hp, hf, hv, funext fun k => Set.ext fun q => ?_, h0, h1, hinj,
    hup⟩⟩
  constructor
  · rintro ⟨i, rfl, rfl⟩
    fin_cases i
    exacts [⟨hA h0, (0, false), rfl, rfl⟩, ⟨hB h1, (0, true), rfl, rfl⟩]
  · rintro ⟨-, ⟨j, b⟩, rfl, rfl⟩
    cases b
    exacts [⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩]

variable {D : Type u} [TopologicalSpace D] {n : ℕ} {τ : IdealTriangulation D Unit (Fin 3)}
  {R : Type*} [CommRing R] {w : Rˣ}

/-- The wall through a point of a side of the triangle is that side. -/
theorem wall_eq_edgeSet [ChartedSpace (EuclideanHalfSpace 2) D] {k : Fin 3} {x : D}
    (hx : x ∈ τ.edgeSet (τ.side () k)) :
    connectedComponentIn ((𝓡∂ 2).boundary D) x = τ.edgeSet (τ.side () k) :=
  IdealTriangulation.connectedComponentIn_boundary_eq (τ.isBoundaryEdge_unit _) hx

/-- Different sides of the triangle are different walls. -/
theorem edgeSet_ne {k l : Fin 3} (h : k ≠ l) :
    τ.edgeSet (τ.side () k) ≠ τ.edgeSet (τ.side () l) := fun he => by
  obtain ⟨x, hx⟩ := τ.edgeSet_nonempty (τ.side () k)
  exact disjoint_left.1 (τ.edgeSet_disjoint (τ.side_unit_injective.ne h)) hx (he ▸ hx)

/-- The value of an arc at the corner `a` between the sides `a` and `a + 2`, which starts on the
side `a` for `b = true` and ends there for `b = false`, with the state `s` on the side `a` and `t`
on the other. -/
def arcValue (w : Rˣ) (τ : IdealTriangulation D Unit (Fin 3)) (b : Bool) (a : Fin 3) (s t : Fin n) :
    FockGoncharovTorus R w τ n :=
  bif b then slnCornerValue w τ () a s t else slnReverseCornerValue w τ () a s t

/-- The values for a lower state on the side `a` vanish. -/
theorem arcValue_eq_zero {b : Bool} {a : Fin 3} {s t : Fin n} (h : s < t) :
    arcValue (R := R) w τ b a s t = 0 := by
  cases b
  exacts [if_neg h.not_ge, if_neg h.not_ge]

/-- The leading exponents of the values of the highest arcs. -/
theorem hasLead_arcValue (b : Bool) (a : Fin 3) {s : Fin n} (hs : (s : ℕ) + 1 = n) :
    HasLead (triangleExponent τ () (bif b then leftExponent a else rightExponent a))
      (arcValue (R := R) w τ b a s s) := by
  cases b
  · exact (congrArg (HasLead _) (slnReverseCornerValue_top hs)).mpr (hasLead_e _)
  · exact (congrArg (HasLead _) (slnCornerValue_top hs)).mpr (hasLead_e _)

/-- The exponent on the surface is additive in the exponent on the triangle. -/
theorem triangleExponent_add (k l : SmallVertex n → ℤ) :
    triangleExponent τ () (k + l) = triangleExponent τ () k + triangleExponent τ () l := by
  classical
  funext v
  simp only [triangleExponent, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp

variable [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D}

section Values

variable {φ₀ : StatedSLnSkein n o' R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}

/-- **The arcs at a corner of the triangle form a row.** -/
theorem exists_isRow_arc (hn : 2 ≤ n) (hφ : IsSLnTriangleMap w τ () φ₀) (b : Bool) (a : Fin 3)
    (r : Fin 2 → ℝ) : ∃ G : (Fin 2 → Fin n) → StatedSLnSkein n o' R (w ^ n),
      IsRow o' (w ^ n) ![b, !b] ![τ.edgeSet (τ.side () a), τ.edgeSet (τ.side () (a + 2))] r G ∧
        ∀ s, φ₀ (G s) = arcValue w τ b a (s 0) (s 1) := by
  obtain ⟨hτ, hinj, hval⟩ := FurtherNotions.SLnTriangleMap.iff_hasArcValues.1 hφ
  have ha : a ≠ a + 2 := by decide +revert
  have hsub : ∀ k, τ.edgeSet (τ.side () k) ⊆ (𝓡∂ 2).boundary D := fun k x hx => by
    have h := wall_eq_edgeSet hx
    exact connectedComponentIn_subset _ _ (h ▸ hx)
  have key : ∀ {k l : Fin 3}, k ≠ l → ∀ r : Fin 2 → ℝ,
      ∃ G : (Fin 2 → Fin n) → StatedSLnSkein n o' R (w ^ n), IsRow o' (w ^ n) ![true, false]
        ![τ.edgeSet (τ.side () k), τ.edgeSet (τ.side () l)] r G ∧ ∀ s, ∃ W : FramedWeb (𝓡∂ 2) D n,
          W.IsSimpleArc (τ.edgeSet (τ.side () k)) (τ.edgeSet (τ.side () l)) (s 0) (s 1) ∧
            G s = StatedSLnSkein.mk o' R (w ^ n) W := fun {k l} hkl r => by
    obtain ⟨W, hW⟩ := FurtherTheory.TriangleFrame.exists_arc (I := 𝓡∂ 2) hτ hinj () hkl
      (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩
    obtain ⟨p, h, h0, h1, hs⟩ := exists_hasEnds_of_isSimpleArc hW (hsub k) (hsub l)
    refine ⟨fun s => StatedSLnSkein.mk o' R (w ^ n) (h.restate s),
      ⟨W, p, h, ⟨?_, ?_⟩, fun _ => rfl⟩, fun s => ⟨_, hs s, rfl⟩⟩
    · exact Fin.forall_fin_two.2 ⟨wall_eq_edgeSet h0, wall_eq_edgeSet h1⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · simp
      · exact absurd hij (edgeSet_ne hkl)
      · exact absurd hij (edgeSet_ne hkl.symm)
      · simp
  cases b
  · obtain ⟨G, hG, hs⟩ := key ha.symm (r ∘ Equiv.swap 0 1)
    have h := hG.reindex (Equiv.swap 0 1)
    refine ⟨fun s => G (s ∘ (Equiv.swap 0 1).symm), ?_, fun s => ?_⟩
    · convert h using 1
      · exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      · exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      · exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    · obtain ⟨W, hW, h'⟩ := hs (s ∘ (Equiv.swap 0 1).symm)
      exact (congrArg φ₀ h').trans ((hval a _ _ W).2 hW)
  · obtain ⟨G, hG, hs⟩ := key ha r
    refine ⟨G, hG, fun s => ?_⟩
    obtain ⟨W, hW, h'⟩ := hs s
    exact (congrArg φ₀ h').trans ((hval a _ _ W).1 hW)

/-- The pairs of a number `k` and an exponent for which there is a web with the highest states and
`k` ends whose value has this leading exponent. -/
def leadExponents (hn : 2 ≤ n)
    (φ₀ : StatedSLnSkein n o' R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n) :
    AddSubmonoid (ℕ × (SmallVertex n → ℤ)) where
  carrier := {p | ∃ z ∈ highestClasses o' R (w ^ n) p.1,
    HasLead (triangleExponent τ () p.2) (φ₀ z)}
  zero_mem' := ⟨1, one_mem_highestClasses, by
    have h : triangleExponent τ () (0 : SmallVertex n → ℤ) = 0 := by
      simpa using triangleExponent_add (τ := τ) (0 : SmallVertex n → ℤ) 0
    rw [map_one, Prod.snd_zero, h, ← QuantumTorus.e_zero]
    exact hasLead_e 0⟩
  add_mem' := by
    have := τ.t2Space
    rintro p q ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    refine ⟨x * y, mul_mem_highestClasses hn hx hy, ?_⟩
    rw [map_mul, Prod.snd_add, triangleExponent_add]
    exact hx'.mul hy'

/-- The arcs at the corners with the highest states. -/
theorem arc_mem_leadExponents (hn : 2 ≤ n) (hφ : IsSLnTriangleMap w τ () φ₀) (b : Bool)
    (a : Fin 3) :
    (2, bif b then leftExponent a else rightExponent a) ∈ leadExponents hn φ₀ := by
  obtain ⟨G, hG, hG'⟩ := exists_isRow_arc hn hφ b a 0
  have hs : ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n := Nat.sub_add_cancel (by omega)
  refine ⟨G fun _ => ⟨n - 1, by omega⟩, hG.mem_highestClasses fun _ => hs, ?_⟩
  rw [hG']
  exact hasLead_arcValue b a hs

/-- **Webs with independent values**, for different exponents. -/
theorem exists_linearIndependent_values {P : Type*} (hn : 2 ≤ n) {N : P → ℕ}
    {k : P → SmallVertex n → ℤ} (hk : Function.Injective k)
    (h : ∀ p, (N p, k p) ∈ leadExponents hn φ₀) :
    ∃ s : P → StatedSLnSkein n o' R (w ^ n), (∀ p, s p ∈ highestClasses o' R (w ^ n) (N p)) ∧
      LinearIndependent R fun p => φ₀ (s p) := by
  choose s hs hlead using h
  refine ⟨s, hs, linearIndependent_of_hasLead (fun p q hpq => hk (funext fun b => ?_)) hlead⟩
  have hinj := τ.smallVertex_injective (n := n) (f := ()) τ.side_unit_injective
  rw [← triangleExponent_smallVertex hinj (k p), ← triangleExponent_smallVertex hinj (k q), hpq]

end Values

/-- **Products of arcs for `SL₂`.**  Let the points on each side of the triangle have one direction.
For all numbers `m a` of arcs at the corners there is a web with the highest states and as many ends
as these arcs, and these webs have independent values. -/
theorem exists_arcProducts {φ₀ : StatedSLnSkein 2 o' R (w ^ 2) →ₐ[R] FockGoncharovTorus R w τ 2}
    (hφ : IsSLnTriangleMap w τ () φ₀) (δ : Fin 3 → Bool) :
    ∃ s : (Σ c : {c : Fin 3 → List Bool | ∀ k, ∃ i, c k = List.replicate i (δ k)},
        {m : Fin 3 → ℕ // ∀ k, (c.1 k).length = m k + m (k + 1)}) →
          StatedSLnSkein 2 o' R (w ^ 2),
      (∀ p, s p ∈ highestClasses o' R (w ^ 2) (∑ k, (p.1.1 k).length)) ∧
        LinearIndependent R fun p => φ₀ (s p) := by
  refine exists_linearIndependent_values le_rfl (k := fun p => ∑ a, p.2.1 a • leftExponent a)
    (fun p q h => ?_) fun p => ?_
  · have hm : p.2.1 = q.2.1 := by
      have h1 := congrFun h ⟨![1, 1, 0], by decide⟩
      have h2 := congrFun h ⟨![1, 0, 1], by decide⟩
      have h3 := congrFun h ⟨![0, 1, 1], by decide⟩
      simp [leftExponent, Fin.sum_univ_three] at h1 h2 h3
      funext a
      fin_cases a <;> simp <;> omega
    obtain ⟨⟨c, hc⟩, m, hm'⟩ := p
    obtain ⟨⟨c', hc'⟩, m', hm''⟩ := q
    obtain rfl : m = m' := hm
    obtain rfl : c = c' := funext fun k => by
      obtain ⟨i, hi⟩ := hc k
      obtain ⟨j, hj⟩ := hc' k
      have h1 := (hm' k).trans (hm'' k).symm
      dsimp only at h1
      rw [hi, hj, List.length_replicate, List.length_replicate] at h1
      rw [hi, hj, h1]
    rfl
  · have h := sum_mem fun a (_ : a ∈ Finset.univ) =>
      nsmul_mem (arc_mem_leadExponents le_rfl hφ true a) (p.2.1 a)
    convert h using 1
    refine Prod.ext ?_ (by simp [Prod.snd_sum])
    have h0 := p.2.2 0
    have h1 := p.2.2 1
    have h2 := p.2.2 2
    simp [Fin.sum_univ_three] at h0 h1 h2 ⊢
    omega

end FurtherTheorems.SLnInjective
