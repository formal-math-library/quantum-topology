/-
The number of orbits of critical connections over an orbifold with a splitting is odd.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ConjugateSplittings
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerAt
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.KeptConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.KeptOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Stabilizers
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.TurnedSplittings

/-!
# Odd numbers of orbits

Let a simply connected orbifold consist of a region with two singular curves and of a part with
other singular curves, and let a splitting of a bundle of quaternion algebras over it commute with
the term of a slice.  The orbits which both automorphisms keep are those of the connections of other
splittings.  Each of them is determined by the automorphisms which are inner along the curves.  The
second automorphism of a splitting may be exchanged with the product over the part.  This keeps just
one orbit, so the number of all orbits is odd.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.odd_natCard_orbit`
-/

open scoped Manifold Quaternion Topology
open Set Function
open FurtherProofs.InstantonKnot (formMap_formMap)

noncomputable section

namespace FurtherProofs.Orbifold

/-- An involution with one fixed point is on a set with an odd number of elements. -/
private theorem odd_natCard_of_involutive {X : Type*} [Finite X] {f : X → X} (hf : Involutive f)
    {x : X} (hx : ∀ y, f y = y ↔ y = x) : Odd (Nat.card X) := by
  have h1 := natCard_modEq_fixedPoints hf
  rw [show fixedPoints f = {x} from Set.ext hx, Nat.card_coe_set_eq, ncard_singleton] at h1
  exact Nat.odd_iff.2 h1

namespace SliceDatum

section Orbits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {G : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {a b g A B A' B' : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c d e : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {C C' : {B // N.term.IsCritical B}}

/-- The automorphism `A` keeps the connection `C`. -/
private def Fixes (A : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (C : {B // N.term.IsCritical B}) : Prop :=
  ∃ c, ∃ h : N.bundle.IsTurn N.bundle A c, h.carry C.1 = C.1

/-- If `g` exchanges `A` and `A'`, then it carries the connections which `A'` keeps to those which
`A` keeps. -/
private theorem carry_carry_eq (h : N.bundle.IsTurn N.bundle A c) (h' : Fixes A' C)
    (k : N.bundle.IsTurn N.bundle g d) (hg : g * A = A' * g) :
    h.carry (k.carry C.1) = k.carry C.1 := by
  obtain ⟨e, h', h0⟩ := h'
  obtain ⟨_, h1, h2⟩ := k.exists_mul h
  obtain ⟨_, h3, h4⟩ := h'.exists_mul k
  rw [← h2]
  refine Eq.trans ?_ ((h4 C.1).trans (congrArg k.carry h0))
  revert h3
  rw [← hg]
  exact fun h3 _ => h1.carry_eq h3 C.2.1

variable (hG : N.IsSymmetryGroup G)
include hG

/-- **Splittings which are exchanged** by an element of `G` keep connections in the same orbit. -/
private theorem orbit_eq (h : N.bundle.IsSplitting A B) (hA : Fixes A C) (hB : Fixes B C)
    (hA' : Fixes A' C') (hB' : Fixes B' C') (hg : g ∈ G) (hgA : g * A = A' * g)
    (hgB : g * B = B' * g) : orbit G ⟦C⟧ = orbit G ⟦C'⟧ := by
  obtain ⟨c, hA, hAC⟩ := hA
  obtain ⟨d, hB, hBC⟩ := hB
  obtain ⟨e, k⟩ := N.bundle.exists_isTurn (hG.le_automorphisms hg)
  exact .symm (Quot.sound ⟨g, hg, e, k, C', C, rfl, rfl,
    h.eq_of_carry_eq (k.isConnection_carry.2 C'.2.1) (carry_carry_eq hA hA' k hgA)
      (carry_carry_eq hB hB' k hgB) C.2.1 hAC hBC⟩)

/-- An automorphism which keeps a connection keeps all classes in its orbit. -/
private theorem isGaugeEquivalent_carry (h : N.bundle.IsTurn N.bundle A c)
    (hA : h.carry C.1 = C.1) (hC : orbit G ⟦C⟧ = orbit G ⟦C'⟧) :
    N.bundle.IsGaugeEquivalent (h.carry C'.1) C'.1 := by
  obtain ⟨p, ⟨u, hu, d, k, hp⟩, hpC⟩ := hG.orbit_eq_iff.1 hC
  obtain ⟨D, hD, h1⟩ := (hp ⟦C⟧).exists_eq rfl
  have h2 : N.bundle.IsGaugeEquivalent D.1 C'.1 := Quotient.exact (hD.trans hpC)
  obtain ⟨_, h3, h4⟩ := k.exists_mul h
  obtain ⟨_, h5, h6⟩ := h.exists_mul k
  have h7 := h3.isGaugeEquivalent_of_mul_inv_mem h5 (by
    rw [mul_inv_rev, ← mul_assoc]
    exact N.bundle.mul_mul_inv_mul_inv_mem (hG.le_automorphisms hu) ⟨_, h.isBundleMap⟩) C.2.1
  rw [h4, h6, hA, h1] at h7
  exact (h.isGaugeEquivalent_carry.2 h2.symm).trans (h7.trans h2)

/-- **Automorphisms which keep connections in the same orbit** differ by a gauge transformation if
they differ by an element of `G`. -/
private theorem mul_mem_innerAutomorphisms (hA : Fixes A C) (hA' : Fixes A' C') (hAA : A' * A ∈ G)
    (hC : orbit G ⟦C⟧ = orbit G ⟦C'⟧) : A' * A ∈ N.bundle.innerAutomorphisms := by
  obtain ⟨c, h, hA⟩ := hA
  obtain ⟨c', h', hA'⟩ := hA'
  obtain ⟨_, h1, h2⟩ := h'.exists_mul h
  refine hG.isStabilizer.mem h1 hAA C'.2 ?_
  rw [h2, hA']
  exact isGaugeEquivalent_carry hG h hA hC

/-- Products of automorphisms which commute with the term and elements of `G`. -/
private theorem keeps {h : N.bundle.IsTurn N.bundle a c} (hk : h.Keeps N.term.toFun)
    (hA : a⁻¹ * A ∈ G) (h' : N.bundle.IsTurn N.bundle A d) : h'.Keeps N.term.toFun := by
  obtain ⟨g, rfl⟩ : ∃ g, A = a * g := ⟨_, (mul_inv_cancel_left a A).symm⟩
  rw [inv_mul_cancel_left] at hA
  obtain ⟨e, k⟩ := N.bundle.exists_isTurn (hG.le_automorphisms hA)
  obtain ⟨f, h1, h2⟩ := h.exists_mul k
  intro X hX x
  rw [h'.carry_eq h1 hX, h2, (hG.isFreeSymmetry k hA).keeps _ (h.isConnection_carry.2 hX), hk _ hX,
    formMap_formMap, mul_one]
  rfl

/-- Automorphisms which differ from `a` by elements of `G` and keep connections in the same orbit
are inner at the same points. -/
private theorem mem_innerAt_iff (ha : a ∈ N.bundle.automorphisms) (hAA : A * A = 1)
    (haA : a⁻¹ * A ∈ G) (haA' : a⁻¹ * A' ∈ G) (hA : Fixes A C) (hA' : Fixes A' C')
    (hC : orbit G ⟦C⟧ = orbit G ⟦C'⟧) (x : N.Slice) :
    A ∈ N.bundle.innerAt x ↔ A' ∈ N.bundle.innerAt x := by
  have h1 := N.bundle.innerAutomorphisms_le_innerAt x (mul_mem_innerAutomorphisms hG hA hA' (by
    have h1 := hG.conj_mem ha (mul_mem haA' (inv_mem haA))
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left hAA] at h1
    simpa [mul_assoc] using h1) hC)
  exact ⟨fun hA => (mul_mem_cancel_right hA).1 h1, fun hA => (mul_mem_cancel_left hA).1 h1⟩

end Orbits

section Region

variable {N : SliceDatum (𝓡 3)} {R : Set N.Slice} {a b A B A' B' : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c d : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s s' : N.Orbit (N.bundle.innerOver R)}

/-- The automorphisms `A` and `B` are a splitting and differ from `a` and `b` by automorphisms which
are inner over `R`.  They keep a critical connection in the orbit `s`. -/
private structure IsLabel (a b A B : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (s : N.Orbit (N.bundle.innerOver R)) : Prop where
  isSplitting : N.bundle.IsSplitting A B
  mem_left : a⁻¹ * A ∈ N.bundle.innerOver R
  mem_right : b⁻¹ * B ∈ N.bundle.innerOver R
  exists_fixes : ∃ C : {B // N.term.IsCritical B}, orbit _ ⟦C⟧ = s ∧ Fixes A C ∧ Fixes B C

variable (hG : N.IsSymmetryGroup (N.bundle.innerOver R)) (hab : N.bundle.IsSplitting a b)
include hG

/-- Splittings which differ from `a` and `b` by automorphisms that are inner over `R` are labels. -/
private theorem exists_isLabel {ha : N.bundle.IsTurn N.bundle a c}
    {hb : N.bundle.IsTurn N.bundle b d} (hka : ha.Keeps N.term.toFun)
    (hkb : hb.Keeps N.term.toFun) (h : N.bundle.IsSplitting A B)
    (hA : a⁻¹ * A ∈ N.bundle.innerOver R) (hB : b⁻¹ * B ∈ N.bundle.innerOver R) :
    ∃ s : N.Orbit (N.bundle.innerOver R), IsLabel a b A B s := by
  obtain ⟨c', h1⟩ := N.bundle.exists_isTurn h.mem_left
  obtain ⟨d', h2⟩ := N.bundle.exists_isTurn h.mem_right
  obtain ⟨C, hC, hAC, hBC⟩ := h.exists_carry_eq h1 h2
  exact ⟨_, h, hA, hB, ⟨C, h.isCritical (keeps hG hka hA h1) (keeps hG hkb hB h2) hC hAC hBC⟩, rfl,
    ⟨_, h1, hAC⟩, _, h2, hBC⟩

include hab

/-- **The labels of an orbit** are inner at the same points. -/
private theorem IsLabel.mem_innerAt_iff (h : IsLabel a b A B s) (h' : IsLabel a b A' B' s)
    (x : N.Slice) : (A ∈ N.bundle.innerAt x ↔ A' ∈ N.bundle.innerAt x) ∧
      (B ∈ N.bundle.innerAt x ↔ B' ∈ N.bundle.innerAt x) := by
  obtain ⟨C, hC, hA, hB⟩ := h.exists_fixes
  obtain ⟨C', hC', hA', hB'⟩ := h'.exists_fixes
  exact ⟨SliceDatum.mem_innerAt_iff hG hab.mem_left h.1.mul_self_left h.2 h'.2 hA hA'
    (hC.trans hC'.symm) x, SliceDatum.mem_innerAt_iff hG hab.mem_right h.1.mul_self_right h.3 h'.3
      hB hB' (hC.trans hC'.symm) x⟩

variable [SimplyConnectedSpace N.Slice] (hN : IsLocallyDouble (𝓡 3) N.Slice)
  (ht : ∀ x ∈ singularSet (𝓡 3) N.Slice, N.bundle.toMetricBundle.IsTwistedAt x) (hR : IsOpen R)
  [SimplyConnectedSpace R]
  (haR : IsPreconnected {x ∈ R | a ∉ N.bundle.innerAt x})
  (hbR : IsPreconnected {x ∈ R | b ∉ N.bundle.innerAt x})
  (habR : ∀ x ∈ R, a ∈ N.bundle.innerAt x ∨ b ∈ N.bundle.innerAt x)
include hN ht hR haR hbR habR

/-- **Labels which are inner at the same points** are labels of the same orbit. -/
private theorem IsLabel.eq (h : IsLabel a b A B s) (h' : IsLabel a b A' B' s')
    (hx : ∀ x ∈ singularSet (𝓡 3) N.Slice,
      (A ∈ N.bundle.innerAt x ↔ A' ∈ N.bundle.innerAt x) ∧
        (B ∈ N.bundle.innerAt x ↔ B' ∈ N.bundle.innerAt x)) : s = s' := by
  have key {U V : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ N.bundle.automorphisms)
      (hV : V ∈ N.bundle.automorphisms) (h1 : ∀ x ∈ singularSet (𝓡 3) N.Slice,
        (U ∈ N.bundle.innerAt x ↔ V ∈ N.bundle.innerAt x)) (x) :
      U ∈ N.bundle.innerAt x ↔ V ∈ N.bundle.innerAt x :=
    (em (x ∈ singularSet (𝓡 3) N.Slice)).elim (h1 x) fun hx =>
      iff_of_true (N.bundle.exists_mem_innerOver hU hx) (N.bundle.exists_mem_innerOver hV hx)
  obtain ⟨g, hg, hgA, hgB⟩ := h.1.exists_mul_eq hN h'.1
    (key h.1.mem_left h'.1.mem_left fun x hxs => (hx x hxs).1)
    (key h.1.mem_right h'.1.mem_right fun x hxs => (hx x hxs).2)
  obtain ⟨k, hk, hgk⟩ := hab.exists_mul_mem_innerOver hN hR (fun x hx => ht x hx.2) haR hbR habR hg
  -- the product with an automorphism of the splitting exchanges the splittings as well
  obtain ⟨K, hK, hKA, hKB⟩ : ∃ K, k⁻¹ * K ∈ N.bundle.innerOver R ∧ K * A = A * K ∧
      K * B = B * K := by
    obtain rfl | rfl | rfl | rfl := hk
    · exact ⟨1, by simp, by simp, by simp⟩
    · exact ⟨A, h.2, rfl, h.1.mul_comm⟩
    · exact ⟨B, h.3, h.1.mul_comm.symm, rfl⟩
    · refine ⟨A * B, ?_, by rw [mul_assoc, ← h.1.mul_comm], by rw [← mul_assoc, ← h.1.mul_comm]⟩
      simpa [mul_assoc] using mul_mem (hG.conj_mem (inv_mem hab.mem_right) h.2) h.3
  obtain ⟨C, hC, hA, hB⟩ := h.exists_fixes
  obtain ⟨C', hC', hA', hB'⟩ := h'.exists_fixes
  rw [← hC, ← hC']
  exact orbit_eq hG h.1 hA hB hA' hB' (g := g * K) (by simpa [mul_assoc] using mul_mem hgk hK)
    (by rw [mul_assoc, hKA, ← mul_assoc, hgA, mul_assoc])
    (by rw [mul_assoc, hKB, ← mul_assoc, hgB, mul_assoc])

end Region

/-- **The second automorphism of a label** may be exchanged with the product where `χ` is one. -/
private theorem IsLabel.exists_isLabel {N : SliceDatum (𝓡 3)} {R : Set N.Slice}
    (hG : N.IsSymmetryGroup (N.bundle.innerOver R)) {a b A B : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c d : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {ha : N.bundle.IsTurn N.bundle a c}
    {hb : N.bundle.IsTurn N.bundle b d} (hka : ha.Keeps N.term.toFun)
    (hkb : hb.Keeps N.term.toFun) {χ : N.Slice → ℝ} (hχ : IsSmoothFunction (𝓡 3) χ)
    [SimplyConnectedSpace {x | 0 < χ x ∧ χ x < 1}] (hR : IsOpen R) (hχR : ∀ x ∈ R, χ x ≤ 0)
    (hχs : ∀ x ∈ singularSet (𝓡 3) N.Slice, x ∉ R → ∀ᶠ y in 𝓝 x, 1 ≤ χ y)
    {s : N.Orbit (N.bundle.innerOver R)} (h : IsLabel a b A B s) :
    ∃ B', ∃ s' : N.Orbit (N.bundle.innerOver R), IsLabel a b A B' s' ∧
      (∀ x ∈ R, B' ∈ N.bundle.innerAt x ↔ B ∈ N.bundle.innerAt x) ∧
      ∀ x ∈ singularSet (𝓡 3) N.Slice, x ∉ R →
        (B' ∈ N.bundle.innerAt x ↔ A * B ∈ N.bundle.innerAt x) := by
  have h1 {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {O : Set N.Slice} (hU : U ∈ N.bundle.automorphisms)
      (h2 : ∀ x ∈ O, U x = 1) : U ∈ N.bundle.innerOver O :=
    ⟨hU, 1, fun x hx => ⟨QuaternionBundle.isSmooth_one.isSmoothAt x, norm_one, fun q => by
      simp [h2 x hx]⟩⟩
  obtain ⟨t, ht, htR, htA, h2⟩ := h.1.exists_mul_right hχ (disjoint_left.2 fun x hx hxs => by
    by_cases hxR : x ∈ R
    · exact (hχR x hxR).not_gt hx.1
    · exact (hχs x hxs hxR).self_of_nhds.not_gt hx.2)
  have htR' : t ∈ N.bundle.innerOver R := h1 ht fun x hx => htR x (hχR x hx)
  obtain ⟨s', hs'⟩ := SliceDatum.exists_isLabel hG hka hkb h2 h.2 (by
    simpa [mul_assoc] using mul_mem (hG.conj_mem (inv_mem ⟨_, hb.isBundleMap⟩) htR') h.3)
  refine ⟨t * B, s', hs', fun x hx => mul_mem_cancel_left
    (N.bundle.innerOver_le_innerAt (hR.mem_nhds hx) htR'), fun x hxs hxR => ?_⟩
  have h3 : t * A ∈ N.bundle.innerAt x :=
    ⟨_, hχs x hxs hxR, h1 (mul_mem ht h.1.mem_left) fun y hy =>
      (congrArg (· * A y) (htA y hy)).trans (congrFun h.1.mul_self_left y)⟩
  have h4 : t * B = t * A * (A * B) := by
    rw [mul_assoc, ← mul_assoc A, h.1.mul_self_left, one_mul]
  rw [h4, mul_mem_cancel_left h3]

/-- **The number of orbits is odd.**  The automorphisms `a` and `b` are a splitting of the bundle
which commutes with the term.  In the region `R` each of them is inner off one connected set, and
outside `R` the automorphism `a` is inner. -/
theorem odd_natCard_orbit {N : SliceDatum (𝓡 3)} [SimplyConnectedSpace N.Slice]
    (hN : IsLocallyDouble (𝓡 3) N.Slice) (hr : N.term.IsRegular)
    (ht : ∀ x ∈ singularSet (𝓡 3) N.Slice, N.bundle.toMetricBundle.IsTwistedAt x)
    {R : Set N.Slice} (hR : IsOpen R) [SimplyConnectedSpace R]
    (hG : N.IsSymmetryGroup (N.bundle.innerOver R))
    (hirr : ∀ C, N.term.IsCritical C → N.bundle.IsIrreducibleOver R C)
    {a b : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hab : N.bundle.IsSplitting a b)
    {c d : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {ha : N.bundle.IsTurn N.bundle a c}
    {hb : N.bundle.IsTurn N.bundle b d} (hka : ha.Keeps N.term.toFun)
    (hkb : hb.Keeps N.term.toFun) (haR : ∀ x ∉ R, a ∈ N.bundle.innerAt x)
    (haR' : IsConnected {x ∈ R | a ∉ N.bundle.innerAt x})
    (hbR : IsConnected {x ∈ R | b ∉ N.bundle.innerAt x})
    (habR : ∀ x ∈ R, a ∈ N.bundle.innerAt x ∨ b ∈ N.bundle.innerAt x) {χ : N.Slice → ℝ}
    (hχ : IsSmoothFunction (𝓡 3) χ) [SimplyConnectedSpace {x | 0 < χ x ∧ χ x < 1}]
    (hχR : ∀ x ∈ R, χ x ≤ 0)
    (hχs : ∀ x ∈ singularSet (𝓡 3) N.Slice, x ∉ R → ∀ᶠ y in 𝓝 x, 1 ≤ χ y) :
    Odd (Nat.card (N.Orbit (N.bundle.innerOver R))) := by
  have := N.term.finite_criticalClass hr
  have : Finite (N.Orbit (N.bundle.innerOver R)) := Quot.finite _
  have hGR (x) (hx : x ∈ R) := N.bundle.innerOver_le_innerAt (hR.mem_nhds hx)
  -- the orbits which both automorphisms keep have labels
  have h1 (s : N.Orbit (N.bundle.innerOver R)) : (∃ C : {B // N.term.IsCritical B},
      orbit _ ⟦C⟧ = s ∧ (∃ u, a⁻¹ * u ∈ N.bundle.innerOver R ∧ Fixes u C) ∧
        ∃ u, b⁻¹ * u ∈ N.bundle.innerOver R ∧ Fixes u C) ↔ ∃ A B, IsLabel a b A B s := by
    refine ⟨?_, fun ⟨A, B, h, hA, hB, C, hC, hAC, hBC⟩ => ⟨C, hC, ⟨A, hA, hAC⟩, B, hB, hBC⟩⟩
    rintro ⟨C, hC, ⟨A, hA, c', hA', hAC⟩, B, hB, d', hB', hBC⟩
    obtain ⟨y, hyR, hya⟩ := haR'.nonempty
    obtain ⟨z, hzR, hzb⟩ := hbR.nonempty
    have hyB : B ∈ N.bundle.innerAt y := by
      simpa using mul_mem ((habR y hyR).resolve_left hya) (hGR y hyR hB)
    refine ⟨A, B, N.bundle.isSplitting_of_carry_eq hA' hB' C.2.1 hAC hBC hR (hirr C C.2)
      (fun h => hya ?_) (fun h => hzb ?_) fun h => hya ?_, hA, hB, C, hC, ⟨_, hA', hAC⟩, _, hB',
        hBC⟩
    · simpa using hGR y hyR (mul_mem h (inv_mem hA))
    · simpa using hGR z hzR (mul_mem h (inv_mem hB))
    · simpa using mul_mem ((mul_mem_cancel_right hyB).1 (hGR y hyR h)) (inv_mem (hGR y hyR hA))
  refine Nat.odd_iff.2 (Eq.trans ((hG.natCard_orbit_modEq ha hka hb hkb).trans
    (congrArg (· % 2) (Nat.card_congr (Equiv.subtypeEquivRight h1)))) (Nat.odd_iff.1 ?_))
  have h2 {A B A' B'} {s s' : {s : N.Orbit (N.bundle.innerOver R) // ∃ A B, IsLabel a b A B s}}
      (h : IsLabel a b A B s.1) (h' : IsLabel a b A' B' s'.1) : s = s' ↔
        ∀ x ∈ singularSet (𝓡 3) N.Slice, (A ∈ N.bundle.innerAt x ↔ A' ∈ N.bundle.innerAt x) ∧
          (B ∈ N.bundle.innerAt x ↔ B' ∈ N.bundle.innerAt x) :=
    ⟨by rintro rfl x -; exact h.mem_innerAt_iff hG hab h' x, fun hx => Subtype.ext
      (h.eq hG hab hN ht hR haR'.isPreconnected hbR.isPreconnected habR h' hx)⟩
  -- the involution
  choose A B hAB using
    fun s : {s : N.Orbit (N.bundle.innerOver R) // ∃ A B, IsLabel a b A B s} => s.2
  choose B' f hf hfR hfs using fun s => (hAB s).exists_isLabel hG hka hkb hχ hR hχR hχs
  let φ (s) : {s : N.Orbit (N.bundle.innerOver R) // ∃ A B, IsLabel a b A B s} := ⟨f s, _, _, hf s⟩
  have h3 (s) := (h2 (s := φ s) (hf s) (hAB (φ s))).1 rfl
  have h4 {A B} (h : N.bundle.IsSplitting A B) (x) (hx : x ∈ singularSet (𝓡 3) N.Slice)
      (hA : A ∈ N.bundle.innerAt x) : B ∉ N.bundle.innerAt x :=
    h.not_exists_mem_innerOver (ht x hx) hA
  have h5 (s) (x) (hx : x ∈ singularSet (𝓡 3) N.Slice) := (hAB s).1.mul_mem_innerAt_iff hN (ht x hx)
  obtain ⟨s₀, hs₀⟩ := SliceDatum.exists_isLabel hG hka hkb hab (by simp) (by simp)
  refine odd_natCard_of_involutive (f := φ) (fun s => ?_) (x := ⟨s₀, _, _, hs₀⟩) fun s => ?_
  · refine (h2 (hf (φ s)) (hAB s)).2 fun x hx => ⟨(h3 s x hx).1.symm, ?_⟩
    by_cases hxR : x ∈ R
    · rw [hfR _ x hxR, ← (h3 s x hx).2, hfR _ x hxR]
    · rw [hfs _ x hx hxR, h5 _ x hx, ← (h3 s x hx).1, ← (h3 s x hx).2, hfs _ x hx hxR, h5 _ x hx]
      by_cases hA : A s ∈ N.bundle.innerAt x
      · simp [hA, h4 (hAB s).1 x hx hA]
      · simp [hA]
  · rw [h2 (hf s) (hAB s), h2 (hAB s) hs₀]
    refine forall₂_congr fun x hx => ?_
    by_cases hxR : x ∈ R
    · have hA := mul_mem_cancel_right (hGR x hxR (hAB s).2) (y := a)
      have hB := mul_mem_cancel_right (hGR x hxR (hAB s).3) (y := b)
      rw [mul_inv_cancel_left] at hA hB
      simp only [hfR _ x hxR, hA, hB]
    · rw [hfs _ x hx hxR, h5 _ x hx]
      have ha := haR x hxR
      by_cases hA : A s ∈ N.bundle.innerAt x
      · simp [hA, ha, h4 (hAB s).1 x hx hA, h4 hab x hx ha]
      · simp [hA, ha]

end SliceDatum

end FurtherProofs.Orbifold
