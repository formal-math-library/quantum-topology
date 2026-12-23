/-
The hits inside a ring and inside its shadow.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafLevels
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafRing
import Canon.Lemmas.FurtherProofs.GraphManifold.ShadowHits

/-!
# Hits inside rings

A closed chain of steps in a leaf plane encloses finitely many hits with the closed transversals.
This number does not grow when the chain passes to a leaf plane nearby.

## Main results

* `finite_hits`: the number of hits inside a compact set is finite.
* `IsShadow.isNear_of_isRing`: closed chains remain closed in their shadow.
* `exists_encard_hits_le_of_isRing`: the number of hits does not grow through a shadow.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [MetricSpace Y] {F : CodimensionFoliation 3 1 Y} {S : Set (HeightChart Y)}
  {T : Type*} [MetricSpace T] {γ : C(T, Y)} {E ε r ρ s w η ω : ℝ} {p q : ℂ → Y} {m : ℕ}
  {x x' : ℕ → ℂ} {K D : Set ℂ} {φ : ℂ → ℂ}

/-- **The number of hits inside a compact set is finite.** -/
theorem finite_hits [CompactSpace T] (hS : IsCoorientation F S) (hE : IsBoxSize S E) (hE0 : 0 < E)
    (hγ : IsDenseTransversal F ε γ) (hp : IsLeafPlane F p) (hK : IsCompact K) :
    (hits γ p K).Finite := by
  obtain ⟨ρ, hρ, hinj⟩ := hγ.exists_injective
  have hs : 0 < min ρ E / 2 := by positivity
  obtain ⟨t, -, ht⟩ := (isCompact_univ.prod (isCompact_filled hK)).elim_nhds_subcover
    (fun u : T × ℂ => Metric.ball u.1 (ρ / 2) ×ˢ {z | IsNear p (min ρ E / 2) u.2 z}) fun u _ =>
      prod_mem_nhds (Metric.ball_mem_nhds _ (half_pos hρ)) (eventually_isNear hp.continuous hs u.2)
  refine (t.finite_toSet.biUnion fun u _ => Set.Subsingleton.finite (s := hits γ p K ∩
    Metric.ball u.1 (ρ / 2) ×ˢ {z | IsNear p (min ρ E / 2) u.2 z}) ?_).subset fun v hv => ?_
  · rintro ⟨a, b⟩ ⟨⟨h1, -⟩, h2, h3⟩ ⟨a', b'⟩ ⟨⟨h1', -⟩, h2', h3'⟩
    have h4 : IsNear p (min ρ E) b b' := (h3.symm.trans h3').mono (add_halves _).le
    obtain rfl : a = a' := by
      refine hinj _ _ ((dist_triangle_right a a' u.1).trans_lt ?_) ?_
      · exact (add_lt_add h2 h2').trans_eq (add_halves ρ)
      · obtain ⟨δ, hδ⟩ := h4
        rw [h1, h1']
        exact ⟨δ.map hp.continuous_of, fun t t' => (hδ t t').trans_le (min_le_left _ _)⟩
    exact Prod.ext rfl (hp.eq_of_isNear hS hE (h4.mono (min_le_right _ _)) (h1.symm.trans h1'))
  · obtain ⟨u, hu, hvu⟩ := mem_iUnion₂.1 (ht ⟨mem_univ v.1, hv.2⟩)
    exact mem_iUnion₂.2 ⟨u, hu, hv, hvu⟩

/-- **Closed chains remain closed in their shadow.**  Let the set `D` contain a ring of the plane
over `p`, and let `φ` be a shadow of `D` on the plane over `q`.  Then a chain in the latter plane
with images close to those of the first one stays near the shadow of this one, and it closes up. -/
theorem IsShadow.isNear_of_isRing (hφ : IsShadow p q η D φ) (hK : IsRing γ r ρ w m p x K)
    (hKD : K ⊆ D) (hηs : η ≤ s) (hr : 5 * r + 2 * η ≤ ω)
    (hω : ∀ a b, IsNear q (3 * s) a b → dist (q a) (q b) < ω → IsNear q s a b)
    (hx' : ∀ i < m, IsNear q s (x' i) (x' (i + 1)))
    (hd : ∀ i ≤ m, dist (q (φ (x i))) (q (x' i)) < ω) (h0 : IsNear q η (φ (x 0)) (x' 0))
    (hm : dist (q (x' 0)) (q (x' m)) < ω) :
    (∀ i ≤ m, IsNear q s (φ (x i)) (x' i)) ∧ IsNear q s (x' 0) (x' m) := by
  have hs : 0 < s := h0.pos.trans_le hηs
  have h1 : ∀ i ≤ m, ∀ j ≤ m, ¬ AreApart m i j → IsNear q s (φ (x i)) (φ (x j)) :=
    fun i hi j hj h => by
      obtain ⟨δ, hδK, hδ⟩ := hK.exists_path i hi j hj h
      simpa using hφ.isNear_path hs (fun a b hab => hω a b (hab.mono (by linarith))) hr
        (fun t => hKD (hδK t)) (fun t => by simpa using hδ 0 t) 1
  have h2 := isNear_of_chain hω (x := fun i => φ (x i))
    (fun i hi => h1 i hi.le (i + 1) hi (by unfold AreApart; omega)) hx' hd (h0.mono hηs)
  exact ⟨h2, hω _ _ ((((h2 0 (Nat.zero_le m)).symm.trans (h1 0 (Nat.zero_le m) m le_rfl
    (by unfold AreApart; omega))).trans (h2 m le_rfl)).mono (by linarith)) hm⟩

/-- **The number of hits inside a ring does not grow through a shadow**, if the ring in the shadow
does not touch itself. -/
theorem exists_encard_hits_le_of_isRing [CompactSpace Y] [CompactSpace T] (hS : IsCoorientation F S)
    (hγ : IsDenseTransversal F ε γ) (hρ : 0 < ρ) :
    ∃ s > 0, ∀ r > 0, 5 * r ≤ 3 * s → ∀ w ≤ 1, ∀ p q, IsLeafPlane F p → IsLeafPlane F q →
      ∀ (m : ℕ) (x x' : ℕ → ℂ) (K K' D : Set ℂ) (φ : ℂ → ℂ), IsRing γ r ρ w m p x K →
      IsRing γ r ρ w m q x' K' → IsOpen D → SimplyConnectedSpace D → filled K ⊆ D →
      (∀ a ∈ D, a ∈ filled K ∨ ∃ i ≤ m, IsStep γ r ρ p w (x i) a) → IsShadow p q s D φ →
      (∀ i ≤ m, IsNear q s (φ (x i)) (x' i)) →
      (∀ i ≤ m, ∀ j ≤ m, AreApart m i j →
        ∀ b, IsStep γ r ρ q w (x' i) b → ¬ IsStep γ r ρ q w (x' j) b) →
      (hits γ q K').encard ≤ (hits γ p K).encard := by
  obtain ⟨s, hs, H⟩ := exists_encard_hits_le hS hγ hρ
  refine ⟨s, hs, fun r hr hrs w hw p q hp hq m x x' K K' D φ hK hK' hD hDs hKD hDK hφ hφx hx' => ?_⟩
  have hw' : ∀ {p a b}, IsStep γ r ρ p w a b → ∀ t, ρ < dist (p b) (γ t) :=
    fun h => h.symm.lt_dist hw
  refine H p q hp hq K K' D φ hK'.isCompact hD hDs hKD
    (fun a ha => (hDK a ha).imp_right fun ⟨i, _, h⟩ => hw' h)
    (fun a ha => let ⟨i, _, h⟩ := hK.exists_isStep a ha; hw' h)
    (fun a ha => let ⟨i, _, h⟩ := hK'.exists_isStep a ha; hw' h) hφ (Iic m) (fun i => x i)
    (fun i => x' i) (fun i => {v | IsStep γ r ρ q w (x' i) v}) (fun i => hφx i i.2)
    (fun i => IsStep.isOpen_setOf hr hρ hq.continuous) (fun i v hv => ?_) (fun v hv => ?_)
    (fun i => hK.mem i i.2) fun i j ⟨b, hi, hj⟩ => ?_
  · exact (IsStep.isNear hr hv).mono ((mul_le_of_le_one_left hr.le hw).trans (by linarith))
  · obtain ⟨i, hi, h⟩ := hK'.exists_isStep v hv
    exact mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
  · obtain ⟨δ, hδK, hδ⟩ := hK.exists_path i i.2 j j.2 fun h => hx' i i.2 j j.2 h b hi hj
    exact ⟨δ, hδK, fun t u => (hδ t u).trans_le hrs⟩

end FurtherProofs.GraphManifold
