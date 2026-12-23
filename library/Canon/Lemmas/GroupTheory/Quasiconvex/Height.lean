/-
Finite height of quasiconvex subgroups.
-/
import Canon.Lemmas.GroupTheory.Quasiconvex.Walks
import Mathlib.Data.Fintype.Lattice

/-!
# Conjugates of quasiconvex subgroups with infinite intersection

When conjugates `gᵢ Hᵢ gᵢ⁻¹` of quasiconvex subgroups of a hyperbolic group meet in an infinite
set, a point far along an element of the intersection is within a uniform distance of all the
cosets `gᵢ Hᵢ`. Hence (Gitik–Mitra–Rips–Sageev):

* a quasiconvex subgroup has finite height;
* only finitely many double cosets `K g H` give infinite intersections `K ∩ g H g⁻¹`.
-/

namespace Subgroup

open SimpleGraph
open scoped Pointwise

variable {G : Type*} [Group G] {S : Set G} {k : ℝ}

/-- Cosets whose conjugate subgroups have infinite intersection pass near one point. -/
theorem exists_near_cosets_of_infinite (hS : closure S = ⊤) (hfin : S.Finite)
    (hk : (mulCayley S).IsCentredHyperbolic k) {ι : Type*} [Finite ι] (g : ι → G)
    (H : ι → Subgroup G) {κ : ℕ}
    (hκ : ∀ i, ∀ b ∈ H i, ∀ p : (mulCayley S).Walk 1 b, p.length = (mulCayley S).dist 1 b →
      ∀ v ∈ p.support, ∃ x ∈ H i, (mulCayley S).dist v x ≤ κ)
    (hinf : {x : G | ∀ i, (g i)⁻¹ * x * g i ∈ H i}.Infinite) :
    ∃ w : G, ∀ i, ∃ x ∈ H i, (mulCayley S).dist w (g i * x) ≤ 14 * ⌊k⌋₊ + κ := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => (mulCayley S).dist 1 (g i)).bddAbove
  obtain ⟨j, hj, hjM⟩ := (hinf.sdiff
    (finite_setOf_dist_mulCayley_le hS hfin 1 (2 * (M + 14 * ⌊k⌋₊ + 1)))).nonempty
  simp only [Set.mem_ofPred_eq] at hj hjM
  obtain ⟨p, hp⟩ := hk.1.exists_walk_length_eq_dist 1 j
  set n := p.length / 2 with hn
  refine ⟨p.getVert n, fun i => ?_⟩
  obtain ⟨h1, h2⟩ := p.dist_getVert_of_length_eq_dist hp hk.1 (i := n) (by omega)
  obtain ⟨q, hq⟩ := hk.1.exists_walk_length_eq_dist 1 ((g i)⁻¹ * j * g i)
  let q' := q.map (mulCayleyTranslate S (g i)).toHom
  have hend : mulCayleyTranslate S (g i) ((g i)⁻¹ * j * g i) = j * g i := by
    change g i * _ = _
    simp [mul_assoc]
  have hstart : mulCayleyTranslate S (g i) 1 = g i := mul_one _
  have hq' : q'.length = (mulCayley S).dist (mulCayleyTranslate S (g i) 1)
      (mulCayleyTranslate S (g i) ((g i)⁻¹ * j * g i)) := by
    rw [Iso.dist_apply _ hk.1, Walk.length_map, hq]
  have hgM : (mulCayley S).dist 1 (g i) ≤ M := hM ⟨i, rfl⟩
  obtain ⟨w, hw, hwv⟩ := hk.exists_near_opposite p q' hp hq' (p.getVert_mem_support n)
    (by
      change (mulCayley S).dist 1 (mulCayleyTranslate S (g i) 1) + _ < _
      rw [hstart, (mulCayley S).dist_comm (u := p.getVert n), h1]
      omega)
    (by
      change (mulCayley S).dist j (mulCayleyTranslate S (g i) ((g i)⁻¹ * j * g i)) + _ < _
      rw [hend, dist_mulCayley_eq_dist_one hS j, inv_mul_cancel_left, h2]
      omega)
  rw [Walk.support_map, List.mem_map] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨x, hx, hux⟩ := hκ i _ (hj i) q hq u hu
  refine ⟨x, hx, (hk.1.dist_triangle (v := g i * u)).trans ?_⟩
  rw [dist_mulCayley_mul_left hS]
  exact Nat.add_le_add hwv hux

/-- **Finite height**: there is a bound on the number of different cosets of a quasiconvex
subgroup of a hyperbolic group whose conjugates of the subgroup have infinite intersection. -/
theorem IsQuasiconvex.exists_height_bound (hS : closure S = ⊤) (hfin : S.Finite)
    (hk : (mulCayley S).IsCentredHyperbolic k) {H : Subgroup G} (hH : H.IsQuasiconvex S) :
    ∃ N : ℕ, ∀ F : Finset G, Set.InjOn (QuotientGroup.mk : G → G ⧸ H) (F : Set G) →
      {x : G | ∀ g ∈ F, g⁻¹ * x * g ∈ H}.Infinite → F.card ≤ N := by
  obtain ⟨κ, hκ⟩ := hH.exists_walk_bound hS
  set B := (finite_setOf_dist_mulCayley_le hS hfin 1 (14 * ⌊k⌋₊ + κ)).toFinset
  refine ⟨B.card, fun F hF hinf => ?_⟩
  obtain ⟨w, hw⟩ := exists_near_cosets_of_infinite hS hfin hk (fun g : F => g.1) (fun _ => H)
    (fun _ => hκ 1 H.one_mem) (hinf.mono fun x hx i => (Set.mem_ofPred_eq ▸ hx :) i.1 i.2)
  choose x hx hd using hw
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun g => w⁻¹ * (g.1 * x g)) (fun g _ => ?_)
    fun g _ g' _ hgg' => Subtype.ext (hF g.2 g'.2 ?_)
  · simp only [B, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [← dist_mulCayley_eq_dist_one hS]
    exact hd g
  · refine QuotientGroup.eq.2 ?_
    have h : g'.1 * x g' = g.1 * x g := (mul_left_cancel hgg').symm
    rw [show g.1⁻¹ * g'.1 = x g * (x g')⁻¹ by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]]
    exact H.mul_mem (hx g) (H.inv_mem (hx g'))

/-- For quasiconvex subgroups `K` and `H` of a hyperbolic group only finitely many double cosets
`K g H` give infinite intersections of `K` with `g H g⁻¹`. -/
theorem IsQuasiconvex.exists_finite_doubleCoset (hS : closure S = ⊤) (hfin : S.Finite)
    (hk : (mulCayley S).IsCentredHyperbolic k) {K H : Subgroup G} (hK : K.IsQuasiconvex S)
    (hH : H.IsQuasiconvex S) :
    ∃ B : Set G, B.Finite ∧ ∀ g : G, {x : G | x ∈ K ∧ g⁻¹ * x * g ∈ H}.Infinite →
      ∃ a ∈ K, ∃ b ∈ B, ∃ c ∈ H, g = a * b * c := by
  obtain ⟨κ, hκ⟩ := hK.exists_walk_bound hS
  obtain ⟨μ, hμ⟩ := hH.exists_walk_bound hS
  refine ⟨_, finite_setOf_dist_mulCayley_le hS hfin 1 (2 * (14 * ⌊k⌋₊ + (κ + μ))),
    fun g hg => ?_⟩
  obtain ⟨w, hw⟩ := exists_near_cosets_of_infinite hS hfin hk
    (fun i : Bool => if i then g else 1) (fun i => if i then H else K) (κ := κ + μ)
    (fun i => by
      cases i
      · intro b hb p hp v hv
        obtain ⟨x, hx, h⟩ := hκ 1 K.one_mem b (by simpa using hb) p hp v hv
        exact ⟨x, by simpa using hx, by omega⟩
      · intro b hb p hp v hv
        obtain ⟨x, hx, h⟩ := hμ 1 H.one_mem b (by simpa using hb) p hp v hv
        exact ⟨x, by simpa using hx, by omega⟩)
    (hg.mono fun x hx i => by cases i <;> simp [hx.1, hx.2])
  obtain ⟨a, ha, hda⟩ := hw false
  obtain ⟨c, hc, hdc⟩ := hw true
  simp only [Bool.false_eq_true, if_false, if_true, one_mul] at ha hda hc hdc
  refine ⟨a, ha, a⁻¹ * (g * c), ?_, c⁻¹, H.inv_mem hc, by simp⟩
  rw [Set.mem_ofPred_eq, ← dist_mulCayley_eq_dist_one hS]
  have := hk.1.dist_triangle (u := a) (v := w) (w := g * c)
  rw [(mulCayley S).dist_comm (u := a) (v := w)] at this
  omega

end Subgroup
