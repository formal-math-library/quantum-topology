/-
Automorphisms of a bundle over an orbifold with ends permute the limits of connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitSums
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.UniformGroups

/-!
# Automorphisms permute the limits of connections

An automorphism of the bundle of a slice permutes the classes of critical connections.  The
automorphisms of a bundle over an orbifold with ends permute the limits of connections.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.permutations N G`: the permutations of the classes of
  critical connections.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsUniformGroup.orbit_eq_iff`: the orbits.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.carry_mem_withLimits_iff`: automorphisms which do
  not depend on the time.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_permutations`: **limits of connections
  which correspond**.
-/

open scoped Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap_formMap norm_formMap_one)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {U V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b c A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

omit [I.Boundaryless] in
/-- Composites of automorphisms carry connections as they do one after the other. -/
theorem IsTurn.exists_mul (h : F.IsTurn F U b) (h' : F.IsTurn F V c) :
    ∃ (d : _) (h'' : F.IsTurn F (U * V) d), ∀ A, h''.carry A = h'.carry (h.carry A) := by
  have h1 := h'.isBundleMap.trans h.isBundleMap
  simp only [OpenPartialHomeomorph.refl_trans, mul_one] at h1
  obtain ⟨C, hC⟩ := h.exists_norm_le
  obtain ⟨C', hC'⟩ := h'.exists_norm_le
  refine ⟨_, ⟨h1, C' + C, fun x => (norm_add_le _ _).trans (add_le_add (hC' x) ?_)⟩, fun A =>
    funext fun x => ?_⟩
  · rw [norm_formMap_one]
    exact hC x
  · rw [IsTurn.carry_apply, IsTurn.carry_apply, IsTurn.carry_apply, map_add, formMap_formMap,
      mul_one, add_assoc, add_comm (c x)]
    rfl

/-- The inverse automorphism carries connections back. -/
theorem IsTurn.carry_symm_carry (h : F.IsTurn F U b) : h.carry (h.symm.carry A) = A := by
  funext x
  rw [h.carry_apply, h.symm.carry_apply, map_add, map_neg, formMap_formMap, formMap_formMap]
  simp

/-- **Automorphisms which differ by a gauge transformation** carry a connection to equivalent
ones. -/
theorem IsTurn.isGaugeEquivalent_of_conj [T2Space M] (h : F.IsTurn F U b) (h' : F.IsTurn F V c)
    {v : M → ℍ[ℝ]} (hv : v ∈ F.gaugeGroup) (hUV : ∀ x q, U x q = v x * V x q * (v x)⁻¹)
    (hA : F.IsConnection A) : F.IsGaugeEquivalent (h.carry A) (h'.carry A) := by
  have h0 := ne_zero_of_mem_gaugeGroup hv
  obtain ⟨d, h1, h2⟩ := h.exists_mul h'.symm
  have h3 : h1.IsInner := ⟨v, hv, fun x q => by
    have h4 := hUV x ((U x).symm q)
    rw [LinearIsometryEquiv.apply_symm_apply] at h4
    refine Eq.trans ?_ (congrArg (fun p => (v x)⁻¹ * p * v x) h4.symm)
    show V x ((U x).symm q) = _
    simp [mul_assoc, h0 x]⟩
  exact h'.carry_symm_carry (A := h.carry A) ▸
    (h'.isGaugeEquivalent_carry.2 (h2 A ▸ h3.isGaugeEquivalent hA)).symm

/-- They do so if the quotient is a gauge transformation. -/
theorem IsTurn.isGaugeEquivalent_of_mul_inv_mem [T2Space M] (h : F.IsTurn F U b)
    (h' : F.IsTurn F V c) (hUV : U * V⁻¹ ∈ F.innerAutomorphisms) (hA : F.IsConnection A) :
    F.IsGaugeEquivalent (h.carry A) (h'.carry A) := by
  obtain ⟨v, hv, h1⟩ := hUV
  refine h.isGaugeEquivalent_of_conj h' hv (fun x q => Eq.trans ?_ (h1 x (V x q))) hA
  exact congrArg (U x) ((V x).symm_apply_apply q).symm

end QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace SliceDatum

variable {N : SliceDatum J} {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {h : N.bundle.IsTurn N.bundle u c}
  {x y : N.CriticalClass}

/-- An automorphism carries all connections of a class to connections of one class. -/
theorem Carries.exists_eq (h1 : Carries h x y) {A : {B // N.term.IsCritical B}} (hA : ⟦A⟧ = x) :
    ∃ B : {B // N.term.IsCritical B}, ⟦B⟧ = y ∧ h.carry A.1 = B.1 := by
  obtain ⟨A', B', hA', rfl, h2⟩ := h1
  obtain ⟨w, hw, h3⟩ := h.isGaugeEquivalent_carry.2 (Quotient.exact (hA'.trans hA.symm))
  exact ⟨transform hw B', mk_transform hw B', (h2 ▸ h3).symm⟩

/-- Automorphisms which commute with the term permute the classes. -/
theorem exists_perm (hk : h.Keeps N.term.toFun) :
    ∃ p : Equiv.Perm N.CriticalClass, ∀ x, Carries h x (p x) :=
  ⟨Quotient.congr (h.carry.subtypeEquiv fun _ => (isCritical_carry_iff hk).symm)
    fun _ _ => h.isGaugeEquivalent_carry.symm,
      Quotient.ind fun A => ⟨A, ⟨_, (isCritical_carry_iff hk).2 A.2⟩, rfl, rfl, rfl⟩⟩

/-- Automorphisms which carry critical connections to equivalent ones carry each class to itself. -/
theorem carries_self_of_isGaugeEquivalent
    (h1 : ∀ A, N.term.IsCritical A → N.bundle.IsGaugeEquivalent (h.carry A) A)
    (x : N.CriticalClass) : Carries h x x := by
  obtain ⟨A, rfl⟩ := x.exists_rep
  obtain ⟨w, hw, h2⟩ := (h1 A.1 A.2).symm
  exact ⟨A, transform hw A, rfl, mk_transform hw A, h2.symm⟩

/-- Gauge transformations carry each class to itself. -/
theorem carries_self (hi : h.IsInner) (x : N.CriticalClass) : Carries h x x :=
  carries_self_of_isGaugeEquivalent (fun _ hA => (hi.isGaugeEquivalent hA.1).symm) x

variable (N) in
/-- The permutations of the classes of critical connections by the automorphisms in `G`. -/
def permutations (G : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) :
    Subgroup (Equiv.Perm N.CriticalClass) where
  carrier := {p | ∃ u ∈ G, ∃ c, ∃ h : N.bundle.IsTurn N.bundle u c, ∀ x, Carries h x (p x)}
  one_mem' := by
    obtain ⟨c, h⟩ := N.bundle.exists_isTurn (one_mem _)
    exact ⟨1, one_mem G, c, h, carries_self (QuaternionBundle.IsTurn.isInner_iff.2 (one_mem _))⟩
  mul_mem' := by
    rintro p q ⟨u, hu, c, h, hp⟩ ⟨v, hv, d, h', hq⟩
    obtain ⟨e, h1, h2⟩ := h'.exists_mul h
    refine ⟨_, mul_mem hv hu, e, h1, fun x => ?_⟩
    obtain ⟨A, B, hA, hB, h3⟩ := hq x
    obtain ⟨C, hC, h4⟩ := (hp (q x)).exists_eq hB
    exact ⟨A, C, hA, hC, by rw [h2, h3, h4]⟩
  inv_mem' := by
    rintro p ⟨u, hu, c, h, hp⟩
    refine ⟨u⁻¹, inv_mem hu, _, h.symm, fun x => ?_⟩
    obtain ⟨A, B, hA, hB, hAB⟩ := hp (p⁻¹ x)
    exact ⟨B, A, hB.trans (p.apply_symm_apply x), hA,
      h.carry.injective (h.carry_symm_carry.trans hAB.symm)⟩

/-- The permutations of the classes by free symmetries. -/
theorem Symmetries.carries_perm {Γ : Type*} (s : N.Symmetries Γ) (g : Γ) (x : N.CriticalClass) :
    Carries (s.isTurn g) x (s.perm g x) := by
  obtain ⟨A, rfl⟩ := x.exists_rep
  exact ⟨A, ⟨_, (s.isFreeSymmetry g).isCritical_carry.2 A.2⟩, rfl, rfl, rfl⟩

variable {G : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- They act freely. -/
theorem IsUniformGroup.eq_one_of_apply_eq (hG : N.IsUniformGroup G)
    {p : Equiv.Perm N.CriticalClass} (hp : p ∈ N.permutations G) (hx : p x = x) : p = 1 := by
  obtain ⟨u, hu, c, h, hp⟩ := hp
  obtain ⟨A, B, hA, hB, h1⟩ := hp x
  refine Equiv.ext fun y => ?_
  obtain ⟨A', B', hA', hB', h2⟩ := hp y
  have h3 := hG.isGaugeEquivalent_carry h hu A.2 A'.2
    (h1 ▸ Quotient.exact (hB.trans (hx.trans hA.symm)))
  rw [h2] at h3
  exact hB'.symm.trans ((Quotient.sound h3).trans hA')

/-- **The orbits** of the permutations. -/
theorem IsUniformGroup.orbit_eq_iff (hG : N.IsUniformGroup G) :
    orbit G x = orbit G y ↔ ∃ p ∈ N.permutations G, p x = y := by
  refine Quot.eq.trans ⟨fun h => ?_, fun ⟨p, ⟨u, hu, c, h, hp⟩, hx⟩ =>
    hx ▸ .rel _ _ ⟨u, hu, c, h, hp x⟩⟩
  induction h with
  | rel x y h1 =>
    obtain ⟨u, hu, c, h, A, B, hA, rfl, h1⟩ := h1
    obtain ⟨p, hp⟩ := exists_perm (hG.keeps h hu)
    obtain ⟨C, hC, h3⟩ := (hp x).exists_eq hA
    exact ⟨p, ⟨u, hu, c, h, hp⟩, hC.symm.trans (congrArg _ (Subtype.ext (h3.symm.trans h1)))⟩
  | refl x => exact ⟨1, one_mem _, rfl⟩
  | symm x y _ h1 =>
    obtain ⟨p, hp, rfl⟩ := h1
    exact ⟨p⁻¹, inv_mem hp, p.symm_apply_apply x⟩
  | trans x y z _ _ h1 h2 =>
    obtain ⟨p, hp, rfl⟩ := h1
    obtain ⟨q, hq, rfl⟩ := h2
    exact ⟨q * p, mul_mem hq hp, rfl⟩

theorem IsSymmetryGroup.eq_one_of_apply_eq (hG : N.IsSymmetryGroup G)
    {p : Equiv.Perm N.CriticalClass} (hp : p ∈ N.permutations G) (hx : p x = x) : p = 1 :=
  hG.isUniformGroup.eq_one_of_apply_eq hp hx

theorem IsSymmetryGroup.orbit_eq_iff (hG : N.IsSymmetryGroup G) :
    orbit G x = orbit G y ↔ ∃ p ∈ N.permutations G, p x = y := hG.isUniformGroup.orbit_eq_iff

end SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

omit [T2Space M] in
/-- There are connections with given limits. -/
theorem nonempty_withLimits (W : F.Ends N ε) (x : ∀ k, (N k).CriticalClass) :
    (W.withLimits x).Nonempty := by
  obtain ⟨B, hB, h⟩ := exists_isConnection_eq (Φ := W.toEnd) W.isEndSystem fun k => (x k).out.2.1
  exact ⟨B, B, 1, hB, .of_isNear (.refl T B), fun k => ⟨(x k).out, Quotient.out_eq _, h k⟩⟩

variable {W : F.Ends N ε} {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {A b : M → FormSpace} {u : ∀ k, (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {x y : ∀ k, (N k).CriticalClass}

private theorem carry_mem_of_carries (h : F.IsTurn F V b)
    (hu : ∀ k, (N k).bundle.IsTurn (N k).bundle (u k) (c k)) {R : ℝ} (hR : 0 ≤ R)
    (hV : ∀ k, ∀ p : ℝ × (N k).Slice, R < ε k * p.1 → V ((W.endAt k).map p) = u k p.2)
    (hxy : ∀ k, SliceDatum.Carries (hu k) (x k) (y k)) (hA : A ∈ W.withLimits x) :
    h.carry A ∈ W.withLimits y := by
  obtain ⟨A₀, R₁, h1, h2, h3⟩ := hA
  refine ⟨h.carry A₀, max R₁ R, h.isConnection_carry.2 h1, h.inClass_carry.2 h2, fun k => ?_⟩
  obtain ⟨B, hB, h4⟩ := h3 k
  obtain ⟨B', hB', h5⟩ := (hxy k).exists_eq hB
  refine ⟨B', hB', fun t y ht => ?_⟩
  rw [← h5]
  exact (h.carry_map_eq_iff (hu k) hR (hV k) ((le_max_right _ _).trans_lt ht)).2
    (h4 t y ((le_max_left _ _).trans_lt ht))

/-- **Automorphisms which do not depend on the time** far out move limits as their slices do. -/
theorem carry_mem_withLimits_iff (h : F.IsTurn F V b)
    (hu : ∀ k, (N k).bundle.IsTurn (N k).bundle (u k) (c k)) {R : ℝ} (hR : 0 ≤ R)
    (hV : ∀ k, ∀ p : ℝ × (N k).Slice, R < ε k * p.1 → V ((W.endAt k).map p) = u k p.2)
    (hxy : ∀ k, SliceDatum.Carries (hu k) (x k) (y k)) :
    h.carry A ∈ W.withLimits y ↔ A ∈ W.withLimits x := by
  refine ⟨fun hA => ?_, carry_mem_of_carries h hu hR hV hxy⟩
  have h1 : h.symm.carry (h.carry A) = A := h.carry.injective h.carry_symm_carry
  refine h1 ▸ carry_mem_of_carries h.symm (fun k => (hu k).symm) hR
    (fun k p hp => congrArg LinearIsometryEquiv.symm (hV k p hp)) (fun k => ?_) hA
  obtain ⟨B, C, hB, hC, h2⟩ := hxy k
  exact ⟨C, B, hC, hB, (hu k).carry.injective ((hu k).carry_symm_carry.trans h2.symm)⟩

variable (hG : ∀ k, (N k).IsUniformGroup (G k))
include hG

/-- **Static automorphisms** permute the limits of connections as their slices do. -/
theorem exists_carries (hV : V ∈ W.staticSymmetries G) :
    ∃ p : ∀ k, Equiv.Perm (N k).CriticalClass,
      (∀ k, ∃ c, ∃ h : (N k).bundle.IsTurn (N k).bundle (W.sliceHom k V) c,
        ∀ x, SliceDatum.Carries h x (p k x)) ∧
          ∀ b, ∀ h : F.IsTurn F V b, ∀ x A, A ∈ W.withLimits x →
            h.carry A ∈ W.withLimits fun k => p k (x k) := by
  have huG := sliceHom_mem hV
  choose c hc using fun k => (N k).bundle.exists_isTurn ((hG k).le_automorphisms (huG k))
  choose p hp using fun k => SliceDatum.exists_perm ((hG k).keeps (hc k) (huG k))
  exact ⟨p, fun k => ⟨c k, hc k, hp k⟩, fun b h x A => (carry_mem_withLimits_iff h hc zero_le_one
    (fun k p => apply_eq_sliceHom hV) fun k => hp k (x k)).2⟩

/-- **Automorphisms permute the limits** of connections. -/
theorem exists_permutations {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ W.symmetries G) :
    ∃ p : ∀ k, Equiv.Perm (N k).CriticalClass, (∀ k, p k ∈ (N k).permutations (G k)) ∧
      ∀ b, ∀ h : F.IsTurn F U b, ∀ x A, A ∈ W.withLimits x →
        h.carry A ∈ W.withLimits fun k => p k (x k) := by
  obtain ⟨v, hv, V, hV, hUV⟩ :=
    exists_mem_staticSymmetries (fun k => (hG k).innerAutomorphisms_le) hU
  obtain ⟨b', h1⟩ := exists_isTurn hV
  obtain ⟨p, hp, h2⟩ := exists_carries hG hV
  refine ⟨p, fun k => ⟨_, sliceHom_mem hV k, hp k⟩, fun b h x A hA => ?_⟩
  obtain ⟨A₀, r, hA₀, hA, hx⟩ := hA
  obtain ⟨B₀, r', hB₀, hB, hx'⟩ := h2 b' h1 x A₀ ⟨A₀, r, hA₀, .of_isNear (.refl T A₀), hx⟩
  have h3 := h.isGaugeEquivalent_of_conj h1 hv hUV hA₀
  exact ⟨B₀, r', hB₀, (h.inClass_carry.2 hA).trans (hB.of_isGaugeEquivalent h3.symm), hx'⟩

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
