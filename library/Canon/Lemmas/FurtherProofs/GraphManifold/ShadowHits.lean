/-
The number of places where leaf planes meet the transversals does not grow through a shadow.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafHits
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlaneLocal
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafShadow
import Canon.Lemmas.FurtherProofs.GraphManifold.NearLogarithm

/-!
# Hits and shadows

Let a loop in a leaf plane, together with the part inside, cast a shadow on a leaf plane nearby.
The plane nearby meets the closed transversals inside the shadow of the loop at most as often as the
given plane does inside the loop, if both loops stay away from the transversals.

## Main results

* `exists_encard_hits_le`: the number of hits does not grow.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [MetricSpace Y] [CompactSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {T : Type*} [MetricSpace T] {γ : C(T, Y)} {ε ρ : ℝ}

/-- **The number of hits does not grow through a shadow.**  Let the part `D` of the leaf plane `p`,
which is simply connected and contains the part inside `K`, cast a shadow on the leaf plane `q`.
Let small open pieces around points near the shadows of points of `K` cover `K'`, such that pieces
that meet belong to points joined by short paths in `K`.  If `K` and `K'` stay away from the
transversals, then `q` meets them inside `K'` at most as often as `p` does inside `K`. -/
theorem exists_encard_hits_le (hS : IsCoorientation F S) (hγ : IsDenseTransversal F ε γ)
    (hρ : 0 < ρ) :
    ∃ r > 0, ∀ (p q : ℂ → Y), IsLeafPlane F p → IsLeafPlane F q →
      ∀ (K K' D : Set ℂ) (φ : ℂ → ℂ), IsCompact K' → IsOpen D → SimplyConnectedSpace D →
      filled K ⊆ D → (∀ a ∈ D, a ∈ filled K ∨ ∀ t, ρ < dist (p a) (γ t)) →
      (∀ a ∈ K, ∀ t, ρ < dist (p a) (γ t)) → (∀ a ∈ K', ∀ t, ρ < dist (q a) (γ t)) →
      IsShadow p q r D φ →
      ∀ (ι : Type) (x x' : ι → ℂ) (R : ι → Set ℂ), (∀ i, IsNear q r (φ (x i)) (x' i)) →
      (∀ i, IsOpen (R i)) → (∀ i, ∀ v ∈ R i, IsNear q r (x' i) v) → K' ⊆ ⋃ i, R i →
      (∀ i, x i ∈ K) →
      (∀ i j, (R i ∩ R j).Nonempty → ∃ δ : Path (x i) (x j), (∀ t, δ t ∈ K) ∧
        ∀ t u, dist (p (δ t)) (p (δ u)) < 3 * r) →
      (hits γ q K').encard ≤ (hits γ p K).encard := by
  -- the constants, each one small for the ones before
  obtain ⟨E, hE, hES⟩ := hS.exists_isBoxSize
  obtain ⟨ρ₀, hρ₀, hinj⟩ := hγ.exists_injective
  obtain ⟨s₃, hs₃, hs₃ρ, hs₃E⟩ : ∃ s > 0, s ≤ ρ₀ / 8 ∧ s ≤ E / 8 :=
    ⟨min (ρ₀ / 8) (E / 8), by positivity, by simp⟩
  obtain ⟨ω₃, hω₃, hnear₃⟩ := exists_isNear_of_dist_lt hS hES (half_lt_self hE) hs₃
  obtain ⟨ρ₂, hρ₂, hρ₂ρ, hρ₂ρ₀, hρ₂ω⟩ : ∃ s > 0, s ≤ ρ ∧ s ≤ ρ₀ / 4 ∧ s ≤ ω₃ / 2 :=
    ⟨min ρ (min (ρ₀ / 4) (ω₃ / 2)), by positivity, by simp⟩
  obtain ⟨η, hη, hhit⟩ := hγ.exists_hit ρ₂ hρ₂
  obtain ⟨ρ₁, hρ₁, hρ₁s, hρ₁η⟩ : ∃ s > 0, s ≤ s₃ ∧ s ≤ η / 2 :=
    ⟨min s₃ (η / 2), by positivity, by simp⟩
  obtain ⟨s₀, hs₀, hlog⟩ := exists_log_of_isBoxSize hS hρ₁
  obtain ⟨s, hs, hss, hsE⟩ : ∃ s > 0, s ≤ s₀ / 8 ∧ s ≤ E / 4 :=
    ⟨min (s₀ / 8) (E / 4), by positivity, by simp⟩
  obtain ⟨ω₁, hω₁, hnear₁⟩ := exists_isNear_of_dist_lt hS hES (half_lt_self hE) hs
  obtain ⟨r, hr, hrs, hrω₃, hrω₁, hrη⟩ : ∃ r > 0, r ≤ s ∧ r ≤ ω₃ / 4 ∧ r ≤ ω₁ / 5 ∧ r ≤ η / 2 :=
    ⟨min s (min (ω₃ / 4) (min (ω₁ / 5) (η / 2))), by positivity, by simp⟩
  refine ⟨r, hr, fun p q hp hq K K' D φ hK' hD _ hKD hclear hK hKq hφ ι x x' R hx hR hRx hKR hxK
    hadj => ?_⟩
  have key : ∀ u ∈ hits γ q K', ∃ v ∈ hits γ p K, dist u.1 v.1 < ρ₂ ∧
      IsNear q (s₃ + ρ₁) (φ v.2) u.2 := by
    intro u hu
    -- the hit is near the shadow of a point
    obtain ⟨a, ha, hau⟩ : ∃ a ∈ D, IsNear q ρ₁ (φ a) u.2 := by
      by_contra! h
      obtain ⟨L, hL, hLe⟩ := exists_log_of_isNear hq.continuous (s := s) (ρ := ρ₁) (z := u.2)
        (fun w hw => by
          obtain ⟨L, hL, hLe⟩ := hlog q hq w u.2 hw
          exact ⟨L, hL.mono fun v hv => IsNear.mono hv (by linarith),
            fun v hv => hLe v (hv.mono (by linarith))⟩) hD
        (fun a ha => ((hφ.eventually_isNear a ha).and (hD.mem_nhds ha)).mono fun b hb =>
          (hb.1 hb.2).mono hrs) h (fun i => hKD (subset_filled K (hxK i)))
        (fun i => (hx i).mono hrs) hR (fun i v hv => (hRx i v hv).mono hrs) hKR
        (fun i j hij => by
          obtain ⟨δ, hδ, hδr⟩ := hadj i j hij
          have hδD : ∀ t, δ t ∈ D := fun t => hKD (subset_filled K (hδ t))
          exact ⟨δ, fun t => ⟨hδD t, hφ.isNear_path hs (r := 3 * r) (fun a b hab => hnear₁ q hq a b
            (hab.mono (by linarith))) (by linarith) hδD (fun t => by simpa using hδr 0 t) t⟩⟩)
      refine notMem_filled_of_log hK' (fun h => ?_) hL hLe hu.2
      have := hKq u.2 h u.1
      rw [hu.1, dist_self] at this
      linarith
    -- so there is a hit near this point
    obtain ⟨t, ht, hat⟩ := hhit (p a) u.1 (by
      rw [hu.1]
      linarith [dist_triangle (p a) (q (φ a)) (q u.2), hφ.dist_lt a ha, hau.dist_lt])
    obtain ⟨z, hz, δ, hδ⟩ := IsNear.exists_lift hat hp rfl
    have hz : p z = γ t := (Leafwise.of F).injective hz
    have hδz : ∀ v, dist (p (δ v)) (γ t) < ρ := fun v => by
      have : dist (p (δ v)) (p (δ 1)) < ρ₂ := hδ v 1
      rw [δ.target, hz] at this
      exact this.trans_le hρ₂ρ
    have haK : a ∈ filled K := (hclear a ha).resolve_right fun h =>
      (h t).not_gt (by simpa using hδz 0)
    have hδK : ∀ v, δ v ∈ filled K := fun v => by
      by_contra h
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := inter_nonempty_of_mem_filled (isPreconnected_range δ.continuous)
        ⟨0, δ.source⟩ ⟨v, rfl⟩ haK h
      exact (hK _ hw t).not_gt (hδz w)
    have h2 := hφ.isNear_path hs₃ (r := ρ₂) (ω := ω₃) (fun a b hab => hnear₃ q hq a b
      (hab.mono (by linarith))) (by linarith) (fun v => hKD (hδK v))
      (fun v => by
        have : dist (p (δ 0)) (p (δ v)) < ρ₂ := hδ 0 v
        rwa [δ.source] at this) 1
    rw [δ.target] at h2
    exact ⟨(t, z), ⟨hz.symm, by simpa using hδK 1⟩, ht, h2.symm.trans hau⟩
  obtain ⟨t₀, -⟩ := hγ.exists_isLeafNear (p 0)
  have : Nonempty T := ⟨t₀⟩
  choose! f hf hft hfz using key
  refine encard_le_encard_of_injOn hf fun u hu v hv huv => ?_
  have h1 := hfz v hv
  rw [← huv] at h1
  have h2 := (hfz u hu).symm.trans h1
  have h3 : u.1 = v.1 := by
    refine hinj _ _ ?_ ?_
    · have := hft v hv
      rw [← huv] at this
      linarith [dist_triangle_right u.1 v.1 (f u).1, hft u hu]
    · obtain ⟨δ, hδ⟩ := h2
      rw [hu.1, hv.1]
      exact ⟨δ.map hq.continuous_of, fun t t' => (hδ t t').trans_le (by linarith)⟩
  exact Prod.ext h3 (hq.eq_of_isNear hS hES (h2.mono (by linarith)) (by rw [← hu.1, ← hv.1, h3]))

end FurtherProofs.GraphManifold
