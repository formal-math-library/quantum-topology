/-
Angles between a quasiconvex subgroup and a stabiliser.
-/
import Canon.Lemmas.GroupTheory.Quasiconvex.Enlargement.NormalForm
import Canon.Lemmas.GroupTheory.Quasiconvex.Enlargement.Overlap

/-!
# Angles between a quasiconvex subgroup and a stabiliser

Let `L` be a quasiconvex subgroup and `P` the stabiliser of a point of an almost malnormal family.
An element of `L` outside `P` may be short, but then it separates two cosets of `P` that have
bounded overlap.  So consecutive pieces `a s` of a normal form have bounded Gromov product as
soon as the factors in `P` are long, however short the factors in `L` are.

## Main results

* `Subgroup.dist_mul_le_of_angle`: an angle extends across a long factor.
* `Subgroup.exists_piece_angle`: the bounds on the angles of pieces.
-/

namespace Subgroup

open MulAction SimpleGraph DehnFilling

variable {G : Type*} [Group G] {S : Set G}


/-- The length of the inverse. -/
theorem dist_one_inv (hS : closure S = ⊤) (g : G) : (mulCayley S).dist 1 g⁻¹ =
    (mulCayley S).dist 1 g := by
  rw [SimpleGraph.dist_comm (u := 1) (v := g), dist_mulCayley_eq_dist_one hS g, mul_one]

/-- The distance to a product is the length of the second factor. -/
theorem dist_self_mul (hS : closure S = ⊤) (g h : G) : (mulCayley S).dist g (g * h) =
    (mulCayley S).dist 1 h := by
  rw [dist_mulCayley_eq_dist_one hS, inv_mul_cancel_left]

/-- An angle between `u` and `x` extends to `u` and `x t` when `x` is long. -/
theorem dist_mul_le_of_angle (hS : closure S = ⊤) {δ : ℕ}
    (hδ : ∀ x y z w : G, (mulCayley S).dist x z + (mulCayley S).dist y w ≤
      max ((mulCayley S).dist x y + (mulCayley S).dist z w) ((mulCayley S).dist x w +
      (mulCayley S).dist y z) + δ)
    {u x t : G} {c c' : ℕ} (h1 : (mulCayley S).dist 1 u + (mulCayley S).dist 1 x ≤
      (mulCayley S).dist 1 (u * x) + c)
    (h2 : (mulCayley S).dist 1 x + (mulCayley S).dist 1 t ≤
      (mulCayley S).dist 1 (x * t) + c') (hx : c + c' + δ < 2 * (mulCayley S).dist 1 x) :
    (mulCayley S).dist 1 u + (mulCayley S).dist 1 (x * t) ≤
      (mulCayley S).dist 1 (u * (x * t)) + (c + δ) := by
  have h := hδ 1 u (u * x) (u * (x * t))
  rw [dist_self_mul hS u (x * t), dist_self_mul hS u x,
    show (mulCayley S).dist (u * x) (u * (x * t)) = (mulCayley S).dist 1 t by rw [← mul_assoc,
      dist_self_mul hS]] at h
  omega

variable {α : Type*} [MulAction G α] [Finite (orbitRel.Quotient G α)]

/-- **Angles of pieces.** For a quasiconvex `L` and a point `a` of an almost malnormal family with
quasiconvex stabilisers there is a bound for the angles between `x ∈ stab a` and `t ∈ L`, between
`s ∈ L` and a piece `x t`, and between two pieces `x' s` and `x t`, where the elements of `L` are
shortest modulo the common part, `s` is outside `stab a`, and `x` is long. -/
theorem exists_piece_angle (hS : closure S = ⊤) (hfin : S.Finite) {δ : ℕ}
    (hδ : ∀ x y z w : G, (mulCayley S).dist x z + (mulCayley S).dist y w ≤
      max ((mulCayley S).dist x y + (mulCayley S).dist z w) ((mulCayley S).dist x w +
      (mulCayley S).dist y z) + δ)
    {a : α} (hP : (stabilizer G a).IsQuasiconvex S)
    (hmal : ∀ b : α, a ≠ b → ((stabilizer G a ⊓ stabilizer G b : Subgroup G) : Set G).Finite)
    {L : Subgroup G} (hL : L.IsQuasiconvex S) :
    ∃ C : ℕ, δ ≤ C ∧ ∀ x ∈ stabilizer G a, ∀ t ∈ L, IsShortest S (L ⊓ stabilizer G a) t →
      (mulCayley S).dist 1 x + (mulCayley S).dist 1 t ≤ (mulCayley S).dist 1 (x * t) + C ∧
        (C < (mulCayley S).dist 1 x → ∀ s ∈ L,
        IsShortest S (L ⊓ stabilizer G a) s⁻¹ →
        (mulCayley S).dist 1 s + (mulCayley S).dist 1 (x * t) ≤
          (mulCayley S).dist 1 (s * (x * t)) + C ∧
        (s ∉ stabilizer G a → IsShortest S (L ⊓ stabilizer G a) s →
          ∀ x' ∈ stabilizer G a, (mulCayley S).dist 1 (x' * s) + (mulCayley S).dist 1 (x * t) ≤
            (mulCayley S).dist 1 (x' * s * (x * t)) + C)) := by
  have hG := connected_mulCayley hS
  obtain ⟨c, hc⟩ := hL.exists_turn_bound hS hfin hδ hP
  -- the two angles between an element of `L` and one of the stabiliser
  have hright : ∀ x ∈ stabilizer G a, ∀ t ∈ L, IsShortest S (L ⊓ stabilizer G a) t →
      (mulCayley S).dist 1 x + (mulCayley S).dist 1 t ≤ (mulCayley S).dist 1 (x * t) + c :=
        fun x hx t ht hmin => by
    have h := hc t ht x⁻¹ (inv_mem hx) hmin
    rw [dist_one_inv hS, dist_mulCayley_eq_dist_one hS t, ← mul_inv_rev, dist_one_inv hS] at h
    omega
  have hleft : ∀ s ∈ L, IsShortest S (L ⊓ stabilizer G a) s⁻¹ → ∀ x ∈ stabilizer G a,
      (mulCayley S).dist 1 s + (mulCayley S).dist 1 x ≤ (mulCayley S).dist 1 (s * x) + c :=
        fun s hs hmin x hx => by
    have h := hc s⁻¹ (inv_mem hs) x hx hmin
    rwa [dist_one_inv hS, dist_mulCayley_eq_dist_one hS s⁻¹, inv_inv] at h
  obtain ⟨κ, hκ⟩ := hP.exists_walk_bound hS
  obtain ⟨g₀, hg₀⟩ := carrier_nonempty (G := G) a
  set r := 2 * c + 4 * δ + κ + (mulCayley S).dist 1 g₀ with hr
  obtain ⟨R, hR⟩ := exists_dist_le_of_finite_inf (α := α) hS hfin (stabilizer G a) r
  -- the angle at the end of a piece
  have hpiece : ∀ x' ∈ stabilizer G a, ∀ s ∈ L, s ∉ stabilizer G a →
      IsShortest S (L ⊓ stabilizer G a) s → IsShortest S (L ⊓ stabilizer G a) s⁻¹ →
      ∀ x ∈ stabilizer G a,
        (mulCayley S).dist 1 (x' * s) + (mulCayley S).dist 1 x ≤
          (mulCayley S).dist 1 (x' * s * x) + (max (c + δ) (2 * R + 1)) := by
    intro x' hx' s hs hsP hmin hmin' x hx
    have h1 := hright x' hx' s hs hmin
    have h2 := hleft s hs hmin' x hx
    have h3 := hδ 1 x' (x' * s) (x' * s * x)
    rw [dist_self_mul hS (x' * s) x, dist_self_mul hS x' s,
      show (mulCayley S).dist x' (x' * s * x) = (mulCayley S).dist 1 (s * x) by rw [mul_assoc,
        dist_self_mul hS]] at h3
    by_cases hshort : (mulCayley S).dist 1 (x' * s) + (mulCayley S).dist 1 x ≤
      (mulCayley S).dist 1 (x' * s * x) + (c + δ)
    · omega
    have hs2 : 2 * (mulCayley S).dist 1 s ≤ 2 * c + δ := by omega
    set u := x' * s with hu
    set t := ((mulCayley S).dist 1 u +
      (mulCayley S).dist 1 x - (mulCayley S).dist 1 (u * x)) / 2 with ht
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist 1 u⁻¹
    obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist 1 x
    have hux : (mulCayley S).dist u⁻¹ x = (mulCayley S).dist 1 (u * x) :=
      by rw [dist_mulCayley_eq_dist_one hS, inv_inv]
    have hlen := dist_one_inv hS u
    have ht' : 2 * t + (mulCayley S).dist u⁻¹ x ≤ (mulCayley S).dist 1 u⁻¹ +
      (mulCayley S).dist 1 x := by omega
    have hpq := dist_getVert_getVert_le hG hδ p q hp hq ht'
    have htri := hG.dist_triangle (u := 1) (v := u⁻¹) (w := x)
    have htri' := hG.dist_triangle (u := 1) (v := x) (w := u⁻¹)
    rw [SimpleGraph.dist_comm (u := x) (v := u⁻¹)] at htri'
    obtain ⟨hp1, hp2⟩ := p.dist_getVert_of_length_eq_dist hp hG (i := t) (by omega)
    obtain ⟨hq1, -⟩ := q.dist_getVert_of_length_eq_dist hq hG (i := t) (by omega)
    obtain ⟨z₁, hz₁, hqz⟩ := hκ 1 (one_mem _) x hx q hq _ (q.getVert_mem_support t)
    -- the point on the first geodesic follows the translated stabiliser
    obtain ⟨m, hm⟩ := hG.exists_walk_length_eq_dist 1 x'⁻¹
    let m' : (mulCayley S).Walk s⁻¹ u⁻¹ :=
      (m.map (mulCayleyTranslate S s⁻¹).toHom).copy (mul_one _) (by rw [hu, mul_inv_rev]; rfl)
    have hm' : m'.length = (mulCayley S).dist s⁻¹ u⁻¹ := by
      rw [show m'.length = (m.map (mulCayleyTranslate S s⁻¹).toHom).length from
        Walk.length_copy .., Walk.length_map, hm, hu, mul_inv_rev, dist_self_mul hS]
    have hbetween : (mulCayley S).dist s⁻¹ (p.getVert t) + (mulCayley S).dist (p.getVert t) u⁻¹ ≤
      (mulCayley S).dist s⁻¹ u⁻¹ + 2 * (mulCayley S).dist 1 s := by
      have h4 := hG.dist_triangle (u := s⁻¹) (v := 1) (w := p.getVert t)
      rw [SimpleGraph.dist_comm (u := s⁻¹) (v := 1), dist_one_inv hS] at h4
      rw [show (mulCayley S).dist s⁻¹ u⁻¹ = (mulCayley S).dist 1 x' by rw [hu, mul_inv_rev,
        dist_self_mul hS, dist_one_inv hS]]
      have h5 : (mulCayley S).dist 1 u ≤ (mulCayley S).dist 1 x' + (mulCayley S).dist 1 s := by
        have := hG.dist_triangle (u := 1) (v := x') (w := x' * s)
        rwa [dist_self_mul hS x' s] at this
      omega
    obtain ⟨v, hv, hpv⟩ := exists_mem_support_dist_le hG hδ m' hm' hbetween
    rw [show m'.support = (m.map (mulCayleyTranslate S s⁻¹).toHom).support from
      Walk.support_copy .., Walk.support_map, List.mem_map] at hv
    obtain ⟨v', hv', rfl⟩ := hv
    obtain ⟨z₂, hz₂, hvz⟩ := hκ 1 (one_mem _) _ (inv_mem hx') m hm v' hv'
    have hne : a ≠ s⁻¹ • a := fun h => hsP (mem_stabilizer_iff.2 (by
      conv_lhs => rw [h, smul_inv_smul]))
    have hcar : ∀ z ∈ stabilizer G a, s⁻¹ * (z * g₀) ∈ carrier G (s⁻¹ • a) := fun z hz => by
      rw [carrier_smul]
      refine Set.smul_mem_smul_set ?_
      show (z * g₀) • orbitRep G a = a
      rw [mul_smul, show g₀ • orbitRep G a = a from hg₀]
      exact hz
    have hRt := hR (s⁻¹ • a) (hmal _ hne) 1 (q.getVert t) ⟨1, one_mem _, by simp⟩
      ⟨_, hcar 1 (one_mem _), ?_⟩ ⟨z₁, hz₁, by omega⟩ ⟨_, hcar z₂ hz₂, ?_⟩
    · rw [hq1] at hRt
      omega
    · have h4 := hG.dist_triangle (u := 1) (v := s⁻¹) (w := s⁻¹ * (1 * g₀))
      rw [dist_self_mul hS, dist_one_inv hS, one_mul] at h4
      rw [one_mul]
      omega
    · have h4 := hG.dist_triangle (u := q.getVert t) (v := p.getVert t)
        (w := s⁻¹ * (z₂ * g₀))
      have h5 := hG.dist_triangle (u := p.getVert t) (v := s⁻¹ * v') (w := s⁻¹ * (z₂ * g₀))
      have h6 := hG.dist_triangle (u := v') (v := z₂) (w := z₂ * g₀)
      rw [dist_mulCayley_mul_left hS] at h5
      rw [dist_self_mul hS] at h6
      rw [SimpleGraph.dist_comm (u := q.getVert t) (v := p.getVert t)] at h4
      have h7 : (mulCayley S).dist (p.getVert t) (s⁻¹ * v') ≤ 2 * (mulCayley S).dist 1 s + δ := hpv
      omega
  refine ⟨max (c + δ) (2 * R + 1) + c + 2 * δ, by omega, fun x hx t ht hmin => ?_⟩
  have h1 := hright x hx t ht hmin
  refine ⟨by omega, fun hlong s hs hmin' => ⟨?_, fun hsP hmins x' hx' => ?_⟩⟩
  · have := dist_mul_le_of_angle hS hδ (hleft s hs hmin' x hx) h1 (by omega)
    omega
  · have := dist_mul_le_of_angle hS hδ (hpiece x' hx' s hs hsP hmins hmin' x hx) h1 (by omega)
    omega

end Subgroup
