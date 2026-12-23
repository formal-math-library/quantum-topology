/-
Overlaps of a subgroup with the cosets of an action.
-/
import Canon.Lemmas.GroupTheory.DehnFilling.Family
import Canon.Lemmas.GroupTheory.Quasiconvex.BrokenLine
import Canon.Lemmas.GroupTheory.Quasiconvex.Subgroups

/-!
# Overlaps with the cosets of an action

Let a group act on a set with finitely many orbits, each point having the coset
`DehnFilling.carrier` of the stabiliser of its representative.

## Main results

* `Subgroup.exists_finite_cover_near`: up to a subgroup `K`, finitely many cosets come near `K`.
* `Subgroup.exists_dist_le_of_finite_inf`: a coset whose stabiliser meets `K` in a finite set
  stays near `K` only on a bounded set.
* `Subgroup.exists_near_carrier`: a point nearly between `1` and an element of a stabiliser, far
  from both, is near the coset of the stabiliser.
* `Subgroup.IsQuasiconvex.exists_finite_cover_infinite`: up to a quasiconvex subgroup, finitely
  many stabilisers meet it in an infinite set.
-/

namespace Subgroup

open MulAction SimpleGraph DehnFilling
open scoped Pointwise

variable {G : Type*} [Group G] {S : Set G} {α : Type*} [MulAction G α]
  [Finite (orbitRel.Quotient G α)]


omit [Finite (orbitRel.Quotient G α)] in
/-- Conjugation by `x ∈ K` carries the common part of `K` and a stabiliser to that of the
translated point. -/
theorem conj_mem_inf_stabilizer {K : Subgroup G} {x z : G} {b : α} (hx : x ∈ K)
    (hz : z ∈ K ⊓ stabilizer G (x⁻¹ • b)) : x * z * x⁻¹ ∈ K ⊓ stabilizer G b :=
  mem_inf.2 ⟨K.mul_mem (K.mul_mem hx hz.1) (K.inv_mem hx), mem_stabilizer_iff.2 (by
    rw [mul_smul, mul_smul, mem_stabilizer_iff.1 hz.2, smul_inv_smul])⟩

omit [Finite (orbitRel.Quotient G α)] in
/-- The common part of `K` and a stabiliser stays finite under translation by elements of `K`. -/
theorem finite_inf_stabilizer_smul {K : Subgroup G} {x : G} {b : α} (hx : x ∈ K)
    (h : ((K ⊓ stabilizer G b : Subgroup G) : Set G).Finite) :
    ((K ⊓ stabilizer G (x • b) : Subgroup G) : Set G).Finite := by
  refine (h.preimage (f := fun z => x⁻¹ * z * x⁻¹⁻¹) fun p _ q _ e => ?_).subset fun z hz => ?_
  · simpa using e
  · exact conj_mem_inf_stabilizer (inv_mem hx) (by rwa [inv_inv])

/-- Up to `K`, finitely many points have a coset near `K`. -/
theorem exists_finite_cover_near (hS : closure S = ⊤) (hfin : S.Finite) (K : Subgroup G) (r : ℕ) :
    ∃ F : Set α, F.Finite ∧ ∀ b : α, ∀ x ∈ K, (∃ y ∈ carrier G b, (mulCayley S).dist x y ≤ r) →
      x⁻¹ • b ∈ F := by
  refine ⟨Set.image2 (fun g c => g • c) {g | (mulCayley S).dist 1 g ≤
    r} (Set.range (orbitRep G : α → α)),
    (finite_setOf_dist_mulCayley_le hS hfin 1 r).image2 _ finite_range_orbitRep,
    fun b x _ ⟨y, hy, hxy⟩ => ⟨x⁻¹ * y, ?_, orbitRep G b, ⟨b, rfl⟩, ?_⟩⟩
  · simpa [← dist_mulCayley_eq_dist_one hS] using hxy
  · show (x⁻¹ * y) • orbitRep G b = x⁻¹ • b
    rw [mul_smul, show y • orbitRep G b = b from hy]

/-- A coset whose stabiliser meets `K` in a finite set stays near `K` only on a bounded set. -/
theorem exists_dist_le_of_finite_inf (hS : closure S = ⊤) (hfin : S.Finite) (K : Subgroup G)
    (r : ℕ) :
    ∃ R : ℕ, ∀ b : α, ((K ⊓ stabilizer G b : Subgroup G) : Set G).Finite → ∀ w w' : G,
      (∃ x ∈ K, (mulCayley S).dist w x ≤ r) → (∃ y ∈ carrier G b, (mulCayley S).dist w y ≤ r) →
      (∃ x ∈ K, (mulCayley S).dist w' x ≤ r) → (∃ y ∈ carrier G b, (mulCayley S).dist w' y ≤ r) →
        (mulCayley S).dist w w' ≤ R := by
  classical
  have hG := connected_mulCayley hS
  obtain ⟨F, hF, hcover⟩ := exists_finite_cover_near (α := α) hS hfin K (r + r)
  have hbound : ∀ b : α, ∃ R : ℕ, ((K ⊓ stabilizer G b : Subgroup G) : Set G).Finite →
      (∃ g ∈ carrier G b, (mulCayley S).dist 1 g ≤ r + r) → ∀ v v' : G,
        (∃ x ∈ K, (mulCayley S).dist v x ≤ r) → (∃ y ∈ carrier G b, (mulCayley S).dist v y ≤ r) →
        (∃ x ∈ K, (mulCayley S).dist v' x ≤ r) → (∃ y ∈ carrier G b, (mulCayley S).dist v' y ≤
          r) → (mulCayley S).dist v v' ≤ R := by
    intro b
    by_cases hfinite : ((K ⊓ stabilizer G b : Subgroup G) : Set G).Finite
    swap
    · exact ⟨0, fun h => absurd h hfinite⟩
    obtain ⟨R, hR⟩ := exists_near_inf hS hfin K (stabilizer G b) (3 * r)
    obtain ⟨D, hD⟩ := ((hfinite.prod hfinite).image fun p => (mulCayley S).dist p.1 p.2).bddAbove
    refine ⟨R + D + R, fun _ ⟨g, hg, hg1⟩ v v' hv hvb hv' hvb' => ?_⟩
    have hstab : ∀ u : G, (∃ y ∈ carrier G b, (mulCayley S).dist u y ≤ r) →
        ∃ y ∈ stabilizer G b, (mulCayley S).dist u y ≤ 3 * r := by
      rintro u ⟨y, hy, huy⟩
      refine ⟨y * g⁻¹, ?_, hG.dist_triangle.trans (Nat.add_le_add huy ?_ |>.trans (by omega :
        r + (r + r) ≤ 3 * r))⟩
      · have hg' : g⁻¹ • b = orbitRep G b := inv_smul_eq_iff.2 (Eq.symm hg)
        rw [mem_stabilizer_iff, mul_smul, hg']
        exact hy
      · rw [dist_mulCayley_eq_dist_one hS, inv_mul_cancel_left, SimpleGraph.dist_comm,
          dist_mulCayley_eq_dist_one hS, inv_inv, mul_one]
        exact hg1
    have hK : ∀ u : G, (∃ x ∈ K, (mulCayley S).dist u x ≤ r) →
      ∃ x ∈ K, (mulCayley S).dist u x ≤ 3 * r :=
      fun u ⟨x, hx, h⟩ => ⟨x, hx, h.trans (by omega)⟩
    obtain ⟨z, hz, hzv⟩ := hR v (hK v hv) (hstab v hvb)
    obtain ⟨z', hz', hzv'⟩ := hR v' (hK v' hv') (hstab v' hvb')
    have hzz : (mulCayley S).dist z z' ≤ D := hD ⟨(z, z'), ⟨hz, hz'⟩, rfl⟩
    have h1 := hG.dist_triangle (u := v) (v := z) (w := v')
    have h2 := hG.dist_triangle (u := z) (v := z') (w := v')
    rw [SimpleGraph.dist_comm (u := z') (v := v')] at h2
    omega
  choose R hR using hbound
  obtain ⟨R₀, hR₀⟩ := (hF.image R).bddAbove
  refine ⟨R₀, fun b hb w w' ⟨x, hx, hwx⟩ ⟨y, hy, hwy⟩ ⟨x', hx', hwx'⟩ ⟨y', hy', hwy'⟩ => ?_⟩
  have hxy : (mulCayley S).dist x y ≤ r + r := by
    have := hG.dist_triangle (u := x) (v := w) (w := y)
    rw [SimpleGraph.dist_comm (u := x) (v := w)] at this
    omega
  have hmove : ∀ {u z : G}, z ∈ carrier G b → (mulCayley S).dist u z ≤ r →
      ∃ z' ∈ carrier G (x⁻¹ • b), (mulCayley S).dist (x⁻¹ * u) z' ≤ r := fun {u z} hz h =>
    ⟨x⁻¹ * z, by rw [carrier_smul]; exact Set.smul_mem_smul_set hz,
      by rwa [dist_mulCayley_mul_left hS]⟩
  rw [← dist_mulCayley_mul_left hS x⁻¹]
  refine (hR _ (finite_inf_stabilizer_smul (inv_mem hx) hb) ⟨x⁻¹ * y, ?_, ?_⟩ _ _
    ⟨x⁻¹ * x, mul_mem (inv_mem hx) hx, by rwa [dist_mulCayley_mul_left hS]⟩ (hmove hy hwy)
    ⟨x⁻¹ * x', mul_mem (inv_mem hx) hx', by rwa [dist_mulCayley_mul_left hS]⟩
    (hmove hy' hwy')).trans
    (hR₀ ⟨_, hcover b x hx ⟨y, hy, hxy⟩, rfl⟩)
  · rw [carrier_smul]
    exact Set.smul_mem_smul_set hy
  · rwa [← dist_mulCayley_eq_dist_one hS]

/-- A point that is nearly between `1` and an element `h` of a stabiliser, and far from both, is
near the coset of the stabiliser. -/
theorem exists_near_carrier (hS : closure S = ⊤) {δ : ℕ}
    (hδ : ∀ x y z w : G, (mulCayley S).dist x z + (mulCayley S).dist y w ≤
      max ((mulCayley S).dist x y + (mulCayley S).dist z w) ((mulCayley S).dist x w +
      (mulCayley S).dist y z) + δ)
    (hqc : ∀ a : α, (stabilizer G a).IsQuasiconvex S) :
    ∃ r : ℕ, ∀ b : α, ∀ u ∈ carrier G b, ∀ h ∈ stabilizer G b, ∀ (η : ℕ) (w : G),
      (mulCayley S).dist 1 w + (mulCayley S).dist w h ≤ (mulCayley S).dist 1 h + η →
        2 * (mulCayley S).dist 1 u + η + 2 * δ < 2 * (mulCayley S).dist 1 w →
      2 * (mulCayley S).dist 1 u + η + 2 * δ < 2 * (mulCayley S).dist w h →
        ∃ y ∈ carrier G b, (mulCayley S).dist w y ≤ η + r := by
  have hG := connected_mulCayley hS
  choose κ hκ using fun a => (hqc a).exists_walk_bound hS
  obtain ⟨κ₀, hκ₀⟩ := ((finite_range_orbitRep (G := G) (α := α)).image κ).bddAbove
  refine ⟨3 * δ + κ₀, fun b u hu h hh η w hw h1 h2 => ?_⟩
  have hhu : (mulCayley S).dist h (h * u) = (mulCayley S).dist 1 u := by
    rw [dist_mulCayley_eq_dist_one hS, inv_mul_cancel_left]
  have e1 := hδ u 1 w h
  have t1 := hG.dist_triangle (u := 1) (v := u) (w := w)
  rw [SimpleGraph.dist_comm (u := u) (v := (1 : G))] at e1
  have e2 := hδ (h * u) h w u
  have t2 := hG.dist_triangle (u := h) (v := h * u) (w := w)
  rw [SimpleGraph.dist_comm (u := h) (v := u), SimpleGraph.dist_comm (u := h * u) (v := h),
    SimpleGraph.dist_comm (u := w) (v := u), SimpleGraph.dist_comm (u := h * u) (v := u),
    SimpleGraph.dist_comm (u := h * u) (v := w), hhu, SimpleGraph.dist_comm (u := h) (v := w)]
    at e2
  rw [SimpleGraph.dist_comm (u := h * u) (v := w), hhu, SimpleGraph.dist_comm (u := h) (v := w)]
    at t2
  have hbetween : (mulCayley S).dist u w + (mulCayley S).dist w (h * u) ≤
    (mulCayley S).dist u (h * u) + (η + 2 * δ) := by omega
  have hk : u⁻¹ * (h * u) ∈ stabilizer G (orbitRep G b) := by
    rw [← mul_assoc]
    exact (mem_stabilizer_carrier_iff hu h).2 hh
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist 1 (u⁻¹ * (h * u))
  let q : (mulCayley S).Walk u (h * u) :=
    (p.map (mulCayleyTranslate S u).toHom).copy (mul_one u) (mul_inv_cancel_left u (h * u))
  have hq : q.length = (mulCayley S).dist u (h * u) := by
    rw [show q.length = (p.map (mulCayleyTranslate S u).toHom).length from Walk.length_copy ..,
      Walk.length_map, hp, ← dist_mulCayley_eq_dist_one hS]
  obtain ⟨v, hv, hwv⟩ := exists_mem_support_dist_le hG hδ q hq hbetween
  rw [show q.support = (p.map (mulCayleyTranslate S u).toHom).support from Walk.support_copy ..,
    Walk.support_map, List.mem_map] at hv
  obtain ⟨v', hv', rfl⟩ := hv
  obtain ⟨z, hz, hvz⟩ := hκ _ 1 (one_mem _) _ hk p hp v' hv'
  refine ⟨u * z, (mem_carrier_iff hu _).2 (by rwa [inv_mul_cancel_left]), ?_⟩
  have hle : κ (orbitRep G b) ≤ κ₀ := hκ₀ ⟨_, ⟨b, rfl⟩, rfl⟩
  have h3 := hG.dist_triangle (u := w) (v := u * v') (w := u * z)
  rw [dist_mulCayley_mul_left hS] at h3
  have h4 : (mulCayley S).dist w (u * v') ≤ η + 2 * δ + δ := hwv
  omega

/-- Up to a quasiconvex subgroup, finitely many stabilisers meet it in an infinite set. -/
theorem IsQuasiconvex.exists_finite_cover_infinite (hS : closure S = ⊤) (hfin : S.Finite) {δ : ℕ}
    (hδ : ∀ x y z w : G, (mulCayley S).dist x z + (mulCayley S).dist y w ≤
      max ((mulCayley S).dist x y + (mulCayley S).dist z w) ((mulCayley S).dist x w +
      (mulCayley S).dist y z) + δ)
    (hqc : ∀ a : α, (stabilizer G a).IsQuasiconvex S) {L : Subgroup G} (hL : L.IsQuasiconvex S) :
    ∃ F : Set α, F.Finite ∧ ∀ b : α, ((L ⊓ stabilizer G b : Subgroup G) : Set G).Infinite →
      ∃ x ∈ L, x⁻¹ • b ∈ F := by
  have hG := connected_mulCayley hS
  obtain ⟨r, hr⟩ := exists_near_carrier hS hδ hqc
  obtain ⟨κ, hκ⟩ := hL.exists_walk_bound hS
  obtain ⟨F, hF, hcover⟩ := exists_finite_cover_near (α := α) hS hfin L (κ + r)
  refine ⟨F, hF, fun b hb => ?_⟩
  obtain ⟨u, hu⟩ := carrier_nonempty (G := G) b
  obtain ⟨h, hh, hhlong⟩ : ∃ h ∈ L ⊓ stabilizer G b, 4 * ((mulCayley S).dist 1 u + δ + 1) <
    (mulCayley S).dist 1 h := by
    by_contra hall
    push Not at hall
    exact hb ((finite_setOf_dist_mulCayley_le hS hfin 1 _).subset hall)
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist 1 h
  have hi : (mulCayley S).dist 1 h / 2 ≤ p.length := by omega
  obtain ⟨h1, h2⟩ := p.dist_getVert_of_length_eq_dist hp hG hi
  obtain ⟨x, hx, hwx⟩ :=
    hκ 1 (one_mem L) h hh.1 p hp _ (p.getVert_mem_support ((mulCayley S).dist 1 h / 2))
  obtain ⟨y, hy, hwy⟩ :=
    hr b u hu h hh.2 0 (p.getVert ((mulCayley S).dist 1 h / 2)) (by omega) (by omega)
    (by omega)
  refine ⟨x, hx, hcover b x hx ⟨y, hy, ?_⟩⟩
  have h3 := hG.dist_triangle (u := x) (v := p.getVert ((mulCayley S).dist 1 h / 2)) (w := y)
  rw [SimpleGraph.dist_comm (u := x) (v := p.getVert ((mulCayley S).dist 1 h / 2))] at h3
  omega

end Subgroup
