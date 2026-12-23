/-
Paths in a leaf plane that avoid the closed transversals of a taut foliation.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafHits
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlaneLocal
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlaneSlide
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Clear paths

A leaf plane meets the closed transversals of a taut foliation in a countable set.  So two points
of the plane with the same image can be moved a little, in the same way, to points which are joined
by a path off the transversals.

## Main results

* `IsLeafPlane.countable_hits`: the places where a leaf plane meets the transversals.
* `IsLeafPlane.exists_clear_path`: the path off the transversals.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [MetricSpace Y] [CompactSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {T : Type*} [MetricSpace T] [CompactSpace T] {γ : C(T, Y)} {ε : ℝ}
  {p : ℂ → Y}

/-- A leaf plane meets the closed transversals in a countable set. -/
theorem IsLeafPlane.countable_hits (hS : IsCoorientation F S) (hγ : IsDenseTransversal F ε γ)
    (hp : IsLeafPlane F p) : {z | ∃ t, γ t = p z}.Countable := by
  obtain ⟨ρ, hρ, h⟩ := hγ.exists_injective
  obtain ⟨s, hs, hsS⟩ := hS.exists_isBoxSize
  obtain ⟨c, -, hc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := {u : T × ℂ | γ u.1 = p u.2}) (f := fun u => {u}) fun ⟨t, z⟩ hu => by
      rw [mem_nhdsWithin_iff_eventually]
      filter_upwards [(Metric.eventually_nhds_iff.2 ⟨ρ, hρ, fun _ h => h⟩ :
        ∀ᶠ t' in 𝓝 t, dist t' t < ρ).prod_inl_nhds z,
        (eventually_isNear hp.continuous (lt_min hρ hs) z).prod_inr_nhds t] with ⟨t', z'⟩ h1 h2 h3
      obtain ⟨δ, hδ⟩ := h2.mono (min_le_left _ _)
      obtain rfl : t = t' := h t t' (by rwa [dist_comm]) ⟨(δ.map hp.continuous_of).cast
        (congrArg _ hu) (congrArg _ h3), by simpa using hδ⟩
      rw [hp.eq_of_isNear hS hsS (h2.mono (min_le_right _ _)) (hu.symm.trans h3)]
      rfl
  refine (hc.image Prod.snd).mono ?_
  rintro z ⟨t, ht⟩
  exact ⟨(t, z), by simpa using hcover ht, rfl⟩

/-- **Clear paths.**  Two points of a leaf plane with the same image can be moved a little to points
with the same image which are joined by a path off the closed transversals. -/
theorem IsLeafPlane.exists_clear_path (hS : IsCoorientation F S) (hγ : IsDenseTransversal F ε γ)
    (hp : IsLeafPlane F p) {a b : ℂ} (hab : p a = p b) (hne : a ≠ b) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (c d : ℂ) (δ : Path c d), IsNear p θ a c ∧ IsNear p θ b d ∧ p c = p d ∧ c ≠ d ∧
      ∃ ρ > 0, ∀ s t, ρ < dist (p (δ s)) (γ t) := by
  have hH := hp.countable_hits hS hγ
  have hr : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  -- move the first point off the transversals
  obtain ⟨c, hc, δ, hδ⟩ := (hH.dense_compl ℝ).exists_mem_open
    (isOpen_setOf_isNear hp.continuous θ a) ⟨a, .refl p hθ a⟩
  -- and the second one in the same way
  obtain ⟨d, e, he⟩ := hp.exists_lift ((δ.map hp.continuous_of).cast (congrArg _ hab.symm) rfl)
  have he' : ∀ t, p (e t) = p (δ t) := fun t => (Leafwise.of F).injective (he t)
  have hcd : p c = p d := by simpa using (he' 1).symm
  have hne' : c ≠ d := fun h => hne <| by
    have := congrFun (IsCoveringMap.eq_of_comp_eq hp δ.continuous e.continuous
      (funext fun t => (he t).symm) 1 (by simp [h])) 0
    simpa using this
  obtain ⟨η, hη⟩ := (hH.isPathConnected_compl_of_one_lt_rank hr).joinedIn c hc d fun ⟨t, ht⟩ =>
    hc ⟨t, ht.trans hcd.symm⟩
  refine ⟨c, d, η, ⟨δ, hδ⟩, ⟨e, by simpa [he'] using hδ⟩, hcd, hne', ?_⟩
  obtain ⟨t₀, -⟩ := hγ.exists_isLeafNear (p a)
  obtain ⟨⟨s, t⟩, -, hm⟩ := isCompact_univ.exists_isMinOn ⟨((0 : I), t₀), mem_univ _⟩
    (f := fun z : I × T => dist (p (η z.1)) (γ z.2))
    (((hp.continuous.comp η.continuous).comp continuous_fst).dist
      (γ.continuous.comp continuous_snd)).continuousOn
  have h0 : 0 < dist (p (η s)) (γ t) := dist_pos.2 fun h => hη s ⟨t, h.symm⟩
  exact ⟨_, half_pos h0, fun s' t' => (half_lt_self h0).trans_le (hm (mem_univ (s', t')))⟩

end FurtherProofs.GraphManifold
