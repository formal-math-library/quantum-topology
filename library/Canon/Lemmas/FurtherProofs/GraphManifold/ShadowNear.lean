/-
Bounded parts of a leaf plane cast shadows on the leaf planes nearby.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlaneSlide
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafShadow

/-!
# Shadows on the leaf planes nearby

If points of leaf planes come close to a point of a leaf plane, then in the end every bounded part
of this plane has a shadow on those planes.  The shadow is a step function: the points of a finite
net slide to those planes, and every other point follows one of them.

## Main results

* `eventually_exists_isShadow`: a bounded part of a leaf plane has shadows on the planes nearby.
-/

open Set Filter Topology Topology.Pseudogroup

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [MetricSpace Y] {F : CodimensionFoliation 3 1 Y} {S : Set (HeightChart Y)}
  {J : Type*} {l : Filter J} {η : ℝ}

/-- **Shadows on the leaf planes nearby.**  If the points `x j` of leaf planes come close to the
point `a` of a leaf plane, then a bounded part of this plane has, in the end, shadows on those
planes, with the shadow of `a` near `x j`. -/
theorem eventually_exists_isShadow (hS : IsCoorientation F S) {p : ℂ → Y} (hp : IsLeafPlane F p)
    {q : J → ℂ → Y} (hq : ∀ j, IsLeafPlane F (q j)) {a : ℂ} {x : J → ℂ}
    (hx : Tendsto (fun j => q j (x j)) l (𝓝 (p a))) {D : Set ℂ} (hD : Bornology.IsBounded D)
    (hη : 0 < η) :
    ∀ᶠ j in l, ∃ φ : ℂ → ℂ, IsShadow p (q j) η D φ ∧ IsNear (q j) η (φ a) (x j) := by
  obtain ⟨s, rfl, hs, hn⟩ := hp.exists_slides hS hq hx
  have hη' : 0 < η / 4 := by positivity
  obtain ⟨t, -, ht⟩ := (hD.insert a).isCompact_closure.elim_nhds_subcover
    (fun b => {c | IsNear p (η / 4) b c}) fun b _ => eventually_isNear hp.continuous hη' b
  have key : ∀ b ∈ insert a D, ∃ e ∈ t, IsNear p (η / 4) e b := fun b hb => by
    simpa using ht (subset_closure hb)
  choose! e het he using key
  have h1 : ∀ᶠ j in l, ∀ b ∈ t, dist (q j (s b j)) (p b) < η / 4 :=
    (eventually_all_finset t).2 fun b _ => (hs b).eventually (Metric.ball_mem_nhds _ hη')
  have h2 : ∀ᶠ j in l, ∀ b ∈ t, ∀ c ∈ insert a t, IsNear p (3 * (η / 4)) b c →
      IsNear (q j) (3 * (η / 4)) (s b j) (s c j) :=
    (eventually_all_finset t).2 fun b _ => (eventually_all_finset _).2 fun c _ =>
      eventually_imp_distrib_left.2 (hn _ b c)
  filter_upwards [h1, h2] with j h1 h2
  refine ⟨fun b => s (e b) j, ⟨fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
  · linarith [dist_triangle_left (p b) (q j (s (e b) j)) (p (e b)), (he b (.inr hb)).dist_lt,
      h1 _ (het b (.inr hb)), dist_comm (q j (s (e b) j)) (p (e b))]
  · filter_upwards [eventually_isNear hp.continuous hη' b] with c hc hcD
    exact (h2 _ (het b (.inr hb)) _ (Finset.mem_insert_of_mem (het c (.inr hcD)))
      ((((he b (.inr hb)).trans hc).trans (he c (.inr hcD)).symm).mono (by linarith))).mono
        (by linarith)
  · exact (h2 _ (het a (.inl rfl)) a (Finset.mem_insert_self ..)
      ((he a (.inl rfl)).mono (by linarith))).mono (by linarith)

end FurtherProofs.GraphManifold
