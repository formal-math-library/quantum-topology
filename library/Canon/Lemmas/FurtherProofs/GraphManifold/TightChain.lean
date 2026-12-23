/-
Closed chains in a family of leaf planes.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.HitCover
import Canon.Lemmas.FurtherProofs.GraphManifold.RingHits
import Canon.Lemmas.FurtherProofs.GraphManifold.ShadowLimit
import Canon.Lemmas.FurtherProofs.GraphManifold.ShadowNear

/-!
# Tight chains

Chains of steps in a family of leaf planes are considered that have almost the same images in the
foliated space.  If they do not touch themselves, then either all of them close up or none does.

## Main definitions

* `IsTight γ r ρ s w η m y q x`: the chain `x 0`, ..., `x m` is tight.

## Main results

* `exists_isNear_of_isTight`: if one chain of a family closes up, then all do.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [MetricSpace Y] {F : CodimensionFoliation 3 1 Y} {S : Set (HeightChart Y)}
  {T : Type*} [MetricSpace T] {γ : C(T, Y)} {E ε ρ : ℝ}

/-- A chain `x 0`, ..., `x m` of steps of size less than `w` in the plane over `q` is *tight* if its
images are close to `y 0`, ..., `y m`, and if it closes up by such a step and does not touch itself
when its ends are near. -/
structure IsTight (γ : C(T, Y)) (r ρ s w η : ℝ) (m : ℕ) (y : ℕ → Y) (q : ℂ → Y) (x : ℕ → ℂ) :
    Prop where
  isStep : ∀ i < m, IsStep γ r ρ q w (x i) (x (i + 1))
  dist_lt : ∀ i ≤ m, dist (q (x i)) (y i) < η
  isStep_of_isNear : IsNear q s (x 0) (x m) → IsStep γ r ρ q w (x m) (x 0)
  not_isStep : IsNear q s (x 0) (x m) → ∀ i ≤ m, ∀ j ≤ m, AreApart m i j →
    ∀ b, IsStep γ r ρ q w (x i) b → ¬ IsStep γ r ρ q w (x j) b

/-- **If one chain of a family closes up, then all do.** -/
theorem exists_isNear_of_isTight [CompactSpace Y] [CompactSpace T] (hS : IsCoorientation F S)
    (hE : IsBoxSize S E) (hE0 : 0 < E) (hγ : IsDenseTransversal F ε γ) (hε : 16 * ε ≤ E)
    (hρ : 0 < ρ) :
    ∃ s > 0, 16 * s ≤ E ∧ ∃ r > 0, r ≤ s ∧ ∃ η > 0, ∀ w ≤ 1, ∀ (m : ℕ) (y : ℕ → Y), y 0 = y m →
      ∀ P : ℝ → ℂ → Y, (∀ h, IsLeafPlane F (P h)) → ∀ X : ℕ → ℝ → ℂ,
      Continuous (fun h => P h (X 0 h)) → ∀ U : Set ℝ, IsOpen U → IsPreconnected U →
      (∀ h ∈ U, IsTight γ r ρ s w η m y (P h) fun i => X i h) → ∀ h₀ ∈ U,
      IsNear (P h₀) s (X 0 h₀) (X m h₀) → ∀ h ∈ U, IsNear (P h) s (X 0 h) (X m h) := by
  obtain ⟨s₀, hs₀, H⟩ := exists_encard_hits_le_of_isRing hS hγ hρ
  obtain ⟨s, hs, hss, hsE⟩ : ∃ s > 0, s ≤ s₀ ∧ 16 * s ≤ E :=
    ⟨min s₀ (E / 16), by positivity, min_le_left _ _, by linarith [min_le_right s₀ (E / 16)]⟩
  obtain ⟨ω, hω, hωs⟩ := exists_isNear_of_dist_lt hS hE (r := 3 * s) (by linarith) hs
  obtain ⟨r, hr, hrs, hrω⟩ : ∃ r > 0, 5 * r ≤ s ∧ 10 * r ≤ ω :=
    ⟨min (s / 5) (ω / 10), by positivity, by linarith [min_le_left (s / 5) (ω / 10)],
      by linarith [min_le_right (s / 5) (ω / 10)]⟩
  obtain ⟨η, hη, hηs, hηω⟩ : ∃ η > 0, η ≤ s ∧ 6 * η ≤ ω :=
    ⟨min s (ω / 6), by positivity, min_le_left _ _, by linarith [min_le_right s (ω / 6)]⟩
  refine ⟨s, hs, hsE, r, hr, by linarith, η, hη,
    fun w hw m y hy P hP X hX U hU hUc ht h₀ hh₀ h0 => ?_⟩
  -- rings pass to the planes nearby
  have key : ∀ h ∈ U, ∀ h' ∈ U, ∀ K D φ, IsRing γ r ρ w m (P h) (fun i => X i h) K → IsOpen D →
      SimplyConnectedSpace D → filled K ⊆ D →
      (∀ a ∈ D, a ∈ filled K ∨ ∃ i ≤ m, IsStep γ r ρ (P h) w (X i h) a) →
      IsShadow (P h) (P h') η D φ → IsNear (P h') η (φ (X 0 h)) (X 0 h') →
      ∃ K', IsRing γ r ρ w m (P h') (fun i => X i h') K' ∧
        (hits γ (P h') K').encard ≤ (hits γ (P h) K).encard := by
    intro h hh h' hh' K D φ hK hD hDs hKD hDK hφ hφ0
    have hKD' : K ⊆ D := (subset_filled K).trans hKD
    have hn : ∀ {a b}, IsStep γ r ρ (P h') w a b → IsNear (P h') s a b := fun hab =>
      (hab.isNear hr).mono ((mul_le_of_le_one_left hr.le hw).trans (by linarith))
    obtain ⟨h1, h2⟩ := hφ.isNear_of_isRing (s := s) (ω := ω) (x' := fun i => X i h') hK hKD' hηs
      (by linarith) (hωs _ (hP h')) (fun i hi => hn ((ht h' hh').isStep i hi)) (fun i hi => by
        linarith [dist_triangle4 (P h' (φ (X i h))) (P h (X i h)) (y i) (P h' (X i h')),
          hφ.dist_lt _ (hKD' (hK.mem i hi)), (ht h hh).dist_lt i hi, (ht h' hh').dist_lt i hi,
          dist_comm (P h (X i h)) (P h' (φ (X i h))), dist_comm (y i) (P h' (X i h'))])
      hφ0 (by
        have h3 := (ht h' hh').dist_lt 0 (Nat.zero_le m)
        rw [hy] at h3
        linarith [dist_triangle_right (P h' (X 0 h')) (P h' (X m h')) (y m),
          (ht h' hh').dist_lt m le_rfl])
    obtain ⟨K', hK'⟩ := exists_isRing hr hw (ht h' hh').isStep ((ht h' hh').isStep_of_isNear h2)
    exact ⟨K', hK', H r hr (by linarith) w hw _ _ (hP h) (hP h') m _ _ K K' D φ hK hK' hD hDs hKD
      hDK (hφ.mono (hηs.trans hss) subset_rfl) (fun i hi => (h1 i hi).mono hss)
      ((ht h' hh').not_isStep h2)⟩
  -- a bound for the number of hits
  obtain ⟨K₀, hK₀⟩ := exists_isRing hr hw (ht h₀ hh₀).isStep ((ht h₀ hh₀).isStep_of_isNear h0)
  obtain ⟨k, hk⟩ :=
    (finite_hits hS hE hE0 hγ (hP h₀) hK₀.isCompact).exists_encard_eq_coe
  let M : Set ℝ := {h | h ∈ U ∧ ∃ K, IsRing γ r ρ w m (P h) (fun i => X i h) K ∧
    (hits γ (P h) K).encard ≤ k}
  have hM : U ⊆ M := by
    refine hUc.subset_of_closure_inter_subset (isOpen_iff_mem_nhds.2 fun h ⟨hh, K, hK, hKk⟩ => ?_)
      ⟨h₀, hh₀, hh₀, K₀, hK₀, hk.le⟩ fun h ⟨hhM, hh⟩ => ?_
    · obtain ⟨D, hD, hKD, hDb, hDs, hDK⟩ := hK.exists_nhds hr hρ (hP h).continuous
      filter_upwards [hU.mem_nhds hh, eventually_exists_isShadow hS (hP h) hP (a := X 0 h)
        (x := X 0) hX.continuousAt hDb hη] with h' hh' ⟨φ, hφ, hφ0⟩
      obtain ⟨K', hK', hKK'⟩ := key h hh h' hh' K D φ hK hD hDs hKD hDK hφ hφ0
      exact ⟨hh', K', hK', hKK'.trans hKk⟩
    · have := mem_closure_iff_comap_neBot.1 hhM
      have hε0 : 0 < ε := (hγ.exists_isLeafNear (P h 0)).choose_spec.pos
      choose K hK hKk using fun j : M => j.2.2
      choose D hD hKD hDb hDs hDK using fun j => (hK j).exists_nhds hr hρ (hP j).continuous
      choose e he using fun j : M => exists_cover_filled hγ (hP j) (r := r) (K := K j)
        (x := fun i : Fin (m + 1) => X i j) (fun v hv => by
          obtain ⟨i, hi, h⟩ := (hK j).exists_isStep v hv
          exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, (h.isNear hr).mono (mul_le_of_le_one_left hr.le hw)⟩)
        (hKk j)
      obtain ⟨j, φ, hφ, hφ0⟩ := (frequently_exists_isShadow hS hE (r := ε + r) (by linarith) (hP h)
        (fun j : M => hP j) hD hDs (e := fun j => Fin.append (fun i : Fin (m + 1) => X i j) (e j))
        (fun j b hb => by
          rcases hDK j b hb with hb | ⟨i, hi, hb⟩
          · obtain ⟨i, hi⟩ := he j b hb
            exact ⟨Fin.natAdd _ i, by rwa [Fin.append_right]⟩
          · refine ⟨Fin.castAdd _ ⟨i, Nat.lt_succ_of_le hi⟩, ?_⟩
            rw [Fin.append_left]
            exact (hb.isNear hr).mono ((mul_le_of_le_one_left hr.le hw).trans (by linarith)))
        (x := fun j => X 0 j)
        (fun j => hKD j (subset_filled _ ((hK j).mem 0 (Nat.zero_le m)))) (a := X 0 h)
        (hX.continuousAt.tendsto.comp tendsto_comap) hη).exists
      obtain ⟨K', hK', hKK'⟩ := key j j.2.1 h hh (K j) (D j) φ (hK j) (hD j) (hDs j) (hKD j) (hDK j)
        hφ hφ0
      exact ⟨hh, K', hK', hKK'.trans (hKk j)⟩
  intro h hh
  obtain ⟨-, K, hK, -⟩ := hM hh
  obtain ⟨δ, -, hδ⟩ := hK.exists_path 0 (Nat.zero_le m) m le_rfl (by unfold AreApart; omega)
  exact ⟨δ, fun t u => (hδ t u).trans_le hrs⟩

end FurtherProofs.GraphManifold
