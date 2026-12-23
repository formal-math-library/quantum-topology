/-
The Seifert invariants of the weighted circle actions on the 3-sphere.
-/
import Canon.Lemmas.FurtherTheory.SeifertInvariants.Sections
import Canon.Lemmas.FurtherTheory.SeifertInvariants.WeightedTubes
import Canon.Lemmas.Knot.MirrorReflection
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Manifold3.SeifertFibred.Sphere
import Canon.Lemmas.Manifold3.SeifertFibred.Transport

/-!
# The invariants of a weighted action

The 3-sphere is fibred by the orbits of `θ • (u, v) = (θ ^ a u, θ ^ b v)`, with `a` and `b` coprime
and not zero.  The circles `u = 0` and `v = 0` have the multiplicities `|b|` and `|a|`, the other
fibres are regular.  For positive weights a section off the two circles is the curve of degrees
`(y, -x)` in the tube around `u = 0`, where `x a + y b = 1`; a reflection changes the sign of a
weight.

## Main results

* `Manifold3.WeightedAction.hasInvariants`: the invariants of this section.
* `Manifold3.WeightedAction.hasInvariants_iff`: all invariants, for the standard orientation.
-/

open Set Filter Topology
open scoped Manifold

noncomputable section

namespace Manifold3.WeightedAction

open SphereOneTwo (S3)

variable {S : SeifertFibration S3} {a b : ℕ} (hS : ∀ x y, S.fibres.r x y ↔ IsOrbit a b x y)
  (hab : a.Coprime b)

include hS hab in
/-- **The invariants of a weighted action.** For `x a + y b = 1` the fibration of the 3-sphere by
the orbits of `θ • (u, v) = (θ ^ a u, θ ^ b v)` has, for the standard orientation, the pairs
`(b, x)` at the circle `u = 0` and `(a, y)` at `v = 0`; where the multiplicity is one, the second
entry counts for the integer of the tuple. -/
theorem hasInvariants (ha : a ≠ 0) (hb : b ≠ 0) {x y : ℤ} (hxy : x * a + y * b = 1) :
    S.HasInvariants (Manifold.sphereOrientation 3)
      ⟨(if b = 1 then x else 0) + (if a = 1 then y else 0), true, 0,
        ({(b, x), (a, y)} : Multiset (ℕ × ℤ)).filter fun z => z.1 ≠ 1⟩ := by
  classical
  have hT₁ := isTube_fst hS hab hb
  have hT₂ := isTube_snd hS hab ha
  obtain ⟨j₁, hj₁, hφ₁, hr₁⟩ := hT₁.exists_chart
  obtain ⟨j₂, hj₂, hφ₂, -⟩ := hT₂.exists_chart
  have h₁ : S.IsTubeChart a b (fun c => rayPoint c.1 c.2) j₁ := ⟨hT₁, hj₁, hφ₁⟩
  have h₂ : S.IsTubeChart b a (fun c => swapCoord (rayPoint c.1 c.2)) j₂ := ⟨hT₂, hj₂, hφ₂⟩
  -- the section is the curve of degrees `(y, -x)` in the tube around `u = 0`
  have hdet : y * b - -x * a = 1 := by linear_combination hxy
  have hs := hT₁.isSectionOn_model hj₁ hφ₁ hdet
  set s := (fun c : ℂ × Circle => rayPoint c.1 c.2) ∘ tubeSectionPoint b y (-x) ∘
    (hj₁.toOpenPartialHomeomorph j₁).symm
  have hsj : ∀ v, s (j₁ v) = rayPoint (tubeSectionPoint b y (-x) v).1
      (tubeSectionPoint b y (-x) v).2 := fun v => by
    simp only [s, Function.comp_apply, hj₁.toOpenPartialHomeomorph_left_inv]
  have hout : ∀ q, q ∉ range j₁ → q = j₂ 0 := by
    intro q hq
    obtain ⟨z, rfl⟩ := S.fibreMk_surjective q
    have hz : sndCoord z = 0 := by
      by_contra h
      have : z ∈ S.fibreMk ⁻¹' range j₁ := hr₁ ▸ mem_range_rayPoint_iff.2 h
      exact hq this
    obtain ⟨c, hc⟩ := mem_range_rayPoint_iff (x := swapCoord z) |>.2 fun h => by
      have := norm_sq_add_norm_sq z
      rw [hz, show fstCoord z = 0 from h] at this
      norm_num at this
    have hc' : swapCoord (rayPoint c.1 c.2) = z := (congrArg swapCoord hc).trans (ext_coord rfl rfl)
    have hc0 : c.1 = 0 := by
      have : c.1 / ((√(1 + ‖c.1‖ ^ 2) : ℝ) : ℂ) = 0 := (congrArg sndCoord hc').trans hz
      exact (div_eq_zero_iff.1 this).resolve_right
        (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
    rw [← hc', ← hφ₂, (tubeProj_eq_zero_iff ha).2 hc0]
  have hs' : S.IsSectionOn univ {j₁ 0, j₂ 0} s := by
    have hsub : univ \ {j₁ 0, j₂ 0} ⊆ range j₁ \ {j₁ 0} := fun q hq =>
      ⟨by_contra fun h => hq.2 (Or.inr (hout q h)), fun h => hq.2 (Or.inl h)⟩
    exact ⟨toFinite _, hs.continuousOn.mono hsub, fun q hq => hs.fibreMk_eq q (hsub hq)⟩
  have hi₁ : S.HasIndex (Manifold.sphereOrientation 3) s (j₁ 0) (-x) :=
    h₁.hasIndex_of_model (isPositiveAt_rayPoint hT₁) hdet (Eventually.of_forall hsj)
  have hdet₂ : x * a - -y * b = 1 := by linear_combination hxy
  have hi₂ : S.HasIndex (Manifold.sphereOrientation 3) s (j₂ 0) (-y) := by
    refine h₂.hasIndex_of_model (isPositiveAt_swap_rayPoint hT₂) hdet₂
      (eventually_mem_nhdsWithin.mono fun v hv => ?_)
    obtain ⟨v', hv', he⟩ := swap_tubeSectionPoint (a := a) hb x y hv
    have e₁ : j₂ v = j₁ v' := by
      rw [← tubeProj_tubeSectionPoint ha hdet₂ hv, hφ₂, he, ← hφ₁,
        tubeProj_tubeSectionPoint hb hdet hv']
    rw [e₁, hsj, ← he]
  have hne : j₁ 0 ≠ j₂ 0 := fun h => by
    have hz := hφ₂ (0, 1)
    rw [(tubeProj_eq_zero_iff ha).2 rfl] at hz
    have hm : swapCoord (rayPoint 0 1) ∈ S.fibreMk ⁻¹' range j₁ := ⟨0, h.trans hz⟩
    rw [hr₁] at hm
    exact mem_range_rayPoint_iff.1 hm (zero_div _)
  have hexc : ∀ {p : ℤ} {n : ℕ} {φ : ℂ × Circle → S3} {j : ℂ → Quotient S.fibres},
      S.IsTubeChart p n φ j → (j 0 ∈ S.regularPart ↔ n = 1) := fun {p n φ j} h => by
    constructor
    · intro hreg
      obtain ⟨ψ, k, hk, hk0, -⟩ := S.exists_isRegularDisc hreg (univ_mem (f := 𝓝 _))
      exact h.multiplicity_eq ⟨hk.isTube, hk.isOpenEmbedding, fun a => by
        simp [tubeProj, hk.fibreMk_eq]⟩ hk0.symm
    · rintro rfl
      have := h.isTube.mem_regularPart (0, 1)
      rwa [← h.fibreMk_eq, (tubeProj_eq_zero_iff one_ne_zero).2 rfl] at this
  have hR₁ := hexc h₁
  have hR₂ := hexc h₂
  have hreg' : ∀ q, q ≠ j₁ 0 → q ≠ j₂ 0 → q ∈ S.regularPart := by
    intro q h1 h2
    obtain ⟨v, rfl⟩ : q ∈ range j₁ := by_contra fun h => h2 (hout q h)
    have hv : v ≠ 0 := fun h => h1 (h ▸ rfl)
    rw [← tubeProj_tubeSectionPoint hb hdet hv, hφ₁]
    exact hT₁.mem_regularPart_of_ne_zero
      (fst_ne_zero_of_tubeProj_eq hb (tubeProj_tubeSectionPoint hb hdet hv) hv)
  have : ConnectedSpace S3 := Manifold.connectedSpace_sphere 3
  set E : Finset (Quotient S.fibres) := ({j₁ 0, j₂ 0} : Finset _).filter (· ∉ S.regularPart)
  have hE : ∀ q, q ∈ S.regularPart ↔ q ∉ E := by
    intro q
    simp only [E, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_and, not_not]
    refine ⟨fun h _ => h, fun h => ?_⟩
    by_contra hq
    exact hq (h (by
      by_contra h'
      push Not at h'
      exact hq (hreg' q h'.1 h'.2)))
  have hsum : ∑ᶠ q ∈ S.regularPart, S.sectionIndex (Manifold.sphereOrientation 3) s q =
      (if b = 1 then -x else 0) + (if a = 1 then -y else 0) := by
    rw [finsum_mem_eq_sum_of_subset
      (t := ({j₁ 0, j₂ 0} : Finset _).filter (· ∈ S.regularPart)) _ ?_ ?_]
    · rw [Finset.sum_filter, Finset.sum_pair hne, hi₁.sectionIndex_eq, hi₂.sectionIndex_eq]
      simp only [hR₁, hR₂]
    · rintro q ⟨hq, hq'⟩
      have : q ∈ ({j₁ 0, j₂ 0} : Set _) := by
        by_contra h
        exact hq' (SeifertFibration.sectionIndex_eq_zero hs' h)
      simpa [hq] using this
    · intro q hq
      exact (Finset.mem_filter.1 hq).2
  have := SeifertFibration.hasInvariants_of_isSectionOn (o := Manifold.sphereOrientation 3) hE
    (m := fun q => if q = j₁ 0 then b else a) (fun q hq => ?_) hs' (ε := true)
    (isOfType_fibreSpace hS hab ha hb)
  · rw [hsum] at this
    convert this using 2
    · split_ifs <;> ring
    simp only [E, Finset.filter_val,
      Finset.insert_val_of_notMem (show j₁ 0 ∉ {j₂ 0} by simpa using hne)]
    by_cases hb1 : b = 1 <;> by_cases ha1 : a = 1 <;>
      simp [Multiset.filter_singleton, hR₁, hR₂, hb1, ha1, hi₁.sectionIndex_eq,
        hi₂.sectionIndex_eq, hne.symm]
  · rcases Finset.mem_insert.1 (Finset.mem_filter.1 hq).1 with rfl | hq
    · exact ⟨_, _, j₁, by simpa using h₁, rfl⟩
    · rw [Finset.mem_singleton.1 hq]
      exact ⟨_, _, j₂, by simpa [hne.symm] using h₂, rfl⟩

/-- Pairs of coprime multiplicities that give the same number `c + ∑ β / α` agree modulo the
multiplicities. -/
theorem map_emod_eq {a b : ℕ} (hab : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) {c c' : ℤ}
    {P P' : Multiset (ℕ × ℤ)} (hP : P.map Prod.fst = ({a, b} : Multiset ℕ).filter (· ≠ 1))
    (hP' : P'.map Prod.fst = ({a, b} : Multiset ℕ).filter (· ≠ 1))
    (h : (c : ℚ) + (P.map fun x => (x.2 / x.1 : ℚ)).sum =
      c' + (P'.map fun x => (x.2 / x.1 : ℚ)).sum) :
    P.map (fun x => (x.1, x.2 % (x.1 : ℤ))) = P'.map fun x => (x.1, x.2 % (x.1 : ℤ)) := by
  classical
  have one : ∀ {n : ℕ}, n ≠ 0 → P.map Prod.fst = {n} → P'.map Prod.fst = {n} →
      P.map (fun x => (x.1, x.2 % (x.1 : ℤ))) = P'.map fun x => (x.1, x.2 % (x.1 : ℤ)) := by
    intro n hn h1 h2
    obtain ⟨⟨m, β⟩, rfl, hm⟩ := Multiset.map_eq_singleton.1 h1
    obtain ⟨⟨m', β'⟩, rfl, hm'⟩ := Multiset.map_eq_singleton.1 h2
    obtain rfl : m = n := hm
    obtain rfl : m' = m := hm'
    have hn' : (m' : ℚ) ≠ 0 := by exact_mod_cast hn
    simp only [Multiset.map_singleton, Multiset.sum_singleton] at h ⊢
    field_simp at h
    have h' : c * (m' : ℤ) + β = m' * c' + β' := by exact_mod_cast h
    rw [show β % (m' : ℤ) = β' % m' from Int.modEq_of_dvd ⟨c - c', by linear_combination -h'⟩]
  have two : ∀ {Q : Multiset (ℕ × ℤ)}, Q.map Prod.fst = {a, b} →
      ∃ β γ : ℤ, Q = {(a, β), (b, γ)} := by
    intro Q hQ
    obtain ⟨⟨m, β⟩, hx, hm, he⟩ := (Multiset.map_eq_cons _ _ _ _).2 hQ
    obtain ⟨⟨n, γ⟩, hy, hn⟩ := Multiset.map_eq_singleton.1 he
    obtain rfl : m = a := hm
    obtain rfl : n = b := hn
    exact ⟨β, γ, by rw [← Multiset.cons_erase hx, hy]; rfl⟩
  rw [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.filter_add,
    Multiset.filter_singleton, Multiset.filter_singleton] at hP hP'
  by_cases ha1 : a = 1 <;> by_cases hb1 : b = 1
  · rw [show P = 0 by simpa [ha1, hb1] using hP, show P' = 0 by simpa [ha1, hb1] using hP']
  · exact one hb (by simpa [ha1, hb1] using hP) (by simpa [ha1, hb1] using hP')
  · exact one ha (by simpa [ha1, hb1] using hP) (by simpa [ha1, hb1] using hP')
  · obtain ⟨β, γ, rfl⟩ := two (by simpa [ha1, hb1] using hP)
    obtain ⟨β', γ', rfl⟩ := two (by simpa [ha1, hb1] using hP')
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hab' := Nat.isCoprime_iff_coprime.2 hab
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton] at h ⊢
    have h' : c * a * b + β * b + γ * a = c' * a * b + β' * b + γ' * a := by
      rw [← Int.cast_inj (α := ℚ)]
      push_cast
      field_simp at h
      linear_combination h
    rw [show β % (a : ℤ) = β' % a from Int.modEq_of_dvd (hab'.dvd_of_dvd_mul_right
        ⟨c * b + γ - c' * b - γ', by linear_combination -h'⟩),
      show γ % (b : ℤ) = γ' % b from Int.modEq_of_dvd (hab'.symm.dvd_of_dvd_mul_right
        ⟨c * a + β - c' * a - β', by linear_combination -h'⟩)]

include hS hab in
/-- **All invariants of a weighted action**: for the standard orientation, and coprime positive
weights `a` and `b`, they are the tuples over the sphere with the multiplicities `a` and `b`, as far
as these are not `1`, for which `b₀ + ∑ β / α = 1 / (a b)`. -/
theorem hasInvariants_iff_nat (ha : a ≠ 0) (hb : b ≠ 0) {I : SeifertSymbol} :
    S.HasInvariants (Manifold.sphereOrientation 3) I ↔ I.orientableBase = true ∧ I.genus = 0 ∧
      I.pairs.map Prod.fst = ({a, b} : Multiset ℕ).filter (· ≠ 1) ∧
      (I.b + (I.pairs.map fun x => (x.2 / x.1 : ℚ)).sum : ℚ) = 1 / (a * b) := by
  obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.2 hab
  have : ConnectedSpace S3 := Manifold.connectedSpace_sphere 3
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hfst : (({(b, x), (a, y)} : Multiset (ℕ × ℤ)).filter fun z => z.1 ≠ 1).map Prod.fst =
      ({a, b} : Multiset ℕ).filter (· ≠ 1) := by
    rw [Multiset.pair_comm a b]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.filter_add,
      Multiset.filter_singleton, Multiset.map_add]
    by_cases ha1 : a = 1 <;> by_cases hb1 : b = 1 <;> simp [ha1, hb1]
  have hsum : (((if b = 1 then x else 0) + (if a = 1 then y else 0) : ℤ) : ℚ) +
      ((({(b, x), (a, y)} : Multiset (ℕ × ℤ)).filter fun z => z.1 ≠ 1).map
        fun x => (x.2 / x.1 : ℚ)).sum = 1 / (a * b) := by
    have hxy' : (x : ℚ) * a + y * b = 1 := by exact_mod_cast hxy
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.filter_add,
      Multiset.filter_singleton, Multiset.map_add]
    rw [eq_div_iff (mul_ne_zero ha0 hb0)]
    by_cases ha1 : a = 1 <;> by_cases hb1 : b = 1 <;> simp [ha1, hb1] at hxy' ⊢ <;>
      field_simp <;> linear_combination hxy'
  rw [(hasInvariants hS hab ha hb hxy).iff, hsum]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  · rw [← hfst]
    simpa [Multiset.map_map] using congrArg (Multiset.map Prod.fst) h.1
  · exact map_emod_eq hab ha hb h.1 hfst (h.2.trans hsum.symm)

/-- The reflection `(u, v) ↦ (u, -v̄)` carries the orbits with the weights `a`, `b` to those with
the weights `a`, `-b`. -/
theorem isOrbit_mirrorReflection_iff {a b : ℤ} {x y : S3} :
    IsOrbit a b (Knot.mirrorReflection x) (Knot.mirrorReflection y) ↔ IsOrbit a (-b) x y := by
  have h₁ : ∀ z : S3, fstCoord (Knot.mirrorReflection z) = fstCoord z := fun z => by
    simp [fstCoord, Knot.mirrorReflection_apply]
  have h₂ : ∀ z : S3, sndCoord (Knot.mirrorReflection z) = -(starRingEnd ℂ) (sndCoord z) :=
    fun z => by
      refine Complex.ext ?_ ?_ <;> simp [sndCoord, Knot.mirrorReflection_apply]
  refine exists_congr fun θ => and_congr (by rw [h₁, h₁]) ?_
  rw [h₂, h₂, mul_neg, neg_inj, zpow_neg, Circle.coe_inv_eq_conj]
  constructor <;> intro h
  · simpa using congrArg (starRingEnd ℂ) h
  · rw [h, map_mul, Complex.conj_conj]

/-- **All invariants of a weighted action**, for weights of any sign. -/
theorem hasInvariants_iff {a b : ℤ} (hS : ∀ x y, S.fibres.r x y ↔ IsOrbit a b x y)
    (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) {I : SeifertSymbol} :
    S.HasInvariants (Manifold.sphereOrientation 3) I ↔ I.orientableBase = true ∧ I.genus = 0 ∧
      I.pairs.map Prod.fst = ({a.natAbs, b.natAbs} : Multiset ℕ).filter (· ≠ 1) ∧
      (I.b + (I.pairs.map fun x => (x.2 / x.1 : ℚ)).sum : ℚ) = 1 / (a * b) := by
  have : ConnectedSpace S3 := Manifold.connectedSpace_sphere 3
  have hneg : ∀ {a b : ℤ} {x y : S3}, IsOrbit (-a) (-b) x y ↔ IsOrbit a b x y := fun {a b x y} =>
    ⟨fun ⟨θ, h₁, h₂⟩ => ⟨θ⁻¹, by simpa using h₁, by simpa using h₂⟩,
      fun ⟨θ, h₁, h₂⟩ => ⟨θ⁻¹, by simpa using h₁, by simpa using h₂⟩⟩
  have hopp : ∀ {m n : ℕ}, m.Coprime n → m ≠ 0 → n ≠ 0 →
      (∀ x y, S.fibres.r x y ↔ IsOrbit m (-n) x y) →
      (S.HasInvariants (Manifold.sphereOrientation 3) I ↔ I.orientableBase = true ∧ I.genus = 0 ∧
        I.pairs.map Prod.fst = ({m, n} : Multiset ℕ).filter (· ≠ 1) ∧
        (I.b + (I.pairs.map fun x => (x.2 / x.1 : ℚ)).sum : ℚ) = -1 / (m * n)) := by
    intro m n hmn hm hn hS
    obtain ⟨T, hT⟩ := exists_seifertFibration_sphere (Nat.isCoprime_iff_coprime.2 hmn)
      (Int.natCast_ne_zero.2 hm) (Int.natCast_ne_zero.2 hn)
    have hT' : ∀ x y, T.fibres.r x y ↔ IsOrbit m n x y := hT
    have key : ∀ {J : SeifertSymbol}, T.HasInvariants (-Manifold.sphereOrientation 3) J ↔
        T.HasInvariants (Manifold.sphereOrientation 3)
          ⟨-J.b, J.orientableBase, J.genus, J.pairs.map fun x => (x.1, -x.2)⟩ := fun {J} => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact (Manifold.sphereOrientation 3).neg_neg ▸ h.neg
      · simpa [Multiset.map_map] using h.neg
    have hST : S.HasInvariants (Manifold.sphereOrientation 3) I ↔
        T.HasInvariants (-Manifold.sphereOrientation 3) I := by
      refine ⟨fun h => h.of_homeomorph Knot.mirrorReflection (fun x y => ?_)
        Knot.homeomorphPreserves_neg_mirrorReflection,
        fun h => h.of_homeomorph Knot.mirrorReflection (fun x y => ?_) ?_⟩
      · exact (hS x y).trans (isOrbit_mirrorReflection_iff.symm.trans (hT' _ _).symm)
      · rw [show S.fibres (Knot.mirrorReflection x) (Knot.mirrorReflection y) ↔ _ from hS _ _,
          isOrbit_mirrorReflection_iff, neg_neg]
        exact hT' x y
      · have h := homeomorphPreserves_neg_iff.2 Knot.homeomorphPreserves_neg_mirrorReflection
        rwa [Manifold.Orientation.neg_neg] at h
    rw [hST, key, hasInvariants_iff_nat hT' hmn hm hn]
    simp only [Multiset.map_map, Function.comp_def]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    push_cast
    simp only [neg_div, Multiset.sum_map_neg]
    rw [← neg_add, neg_eq_iff_eq_neg]
  obtain ⟨m, rfl | rfl⟩ := a.eq_nat_or_neg <;> obtain ⟨n, rfl | rfl⟩ := b.eq_nat_or_neg
  · simpa only [Int.natAbs_natCast, Int.cast_natCast] using
      hasInvariants_iff_nat hS (Nat.isCoprime_iff_coprime.1 hab) (by exact_mod_cast ha)
        (by exact_mod_cast hb)
  · rw [Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hopp (Nat.isCoprime_iff_coprime.1 ((IsCoprime.neg_right_iff _ _).1 hab))
      (by exact_mod_cast ha) (by simpa using hb) hS]
    push_cast
    rw [mul_neg, div_neg, neg_div]
  · rw [Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hopp (Nat.isCoprime_iff_coprime.1 ((IsCoprime.neg_left_iff _ _).1 hab))
      (by simpa using ha) (by exact_mod_cast hb) fun x y =>
        (hS x y).trans (by rw [← hneg, neg_neg])]
    push_cast
    rw [neg_mul, div_neg, neg_div]
  · rw [Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
    rw [hasInvariants_iff_nat (fun x y => (hS x y).trans hneg)
      (Nat.isCoprime_iff_coprime.1 ((IsCoprime.neg_neg_iff _ _).1 hab))
      (by simpa using ha) (by simpa using hb)]
    push_cast
    rw [neg_mul_neg]

end Manifold3.WeightedAction


