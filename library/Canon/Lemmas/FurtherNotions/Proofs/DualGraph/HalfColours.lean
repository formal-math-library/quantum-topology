/-
The ribbons of a graph with coupons on the ribbons of another graph.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.WithCoupons

/-!
# The ribbons between the coupons

If a graph in a bordism gets a coupon on every ribbon, each ribbon of the new graph lies in one half
of a ribbon of the old one, and it has a free end only if this half has one.

## Main definitions

* `FurtherNotions.DualGraph.IsMiddle`: the parameters of the points where ribbons are divided.

## Main results

* `FurtherNotions.DualGraph.exists_half_of_mem`: the points of the new graph lie in halves of ribbons.
* `FurtherNotions.DualGraph.exists_half_of_ribbon`: a ribbon of the new graph lies in one half.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter DGGPR

noncomputable section

universe v u

namespace FurtherNotions.DualGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {G H : CobordismGraph (S := S) (S' := S') W} {ψ ψ' : ℝ × ℝ × ℝ → W.carrier}
  {β : Fin G.diagram.graph.ribbons → ℝ × ℝ × ℝ → W.carrier}
  {m : Fin G.diagram.graph.ribbons → ℝ}

/-- The ribbon `r` passes the coupon in its cube `β r` at the parameter `m r`. -/
def IsMiddle (G : CobordismGraph (S := S) (S' := S') W) (ψ : ℝ × ℝ × ℝ → W.carrier)
    (β : Fin G.diagram.graph.ribbons → ℝ × ℝ × ℝ → W.carrier)
    (m : Fin G.diagram.graph.ribbons → ℝ) : Prop :=
  ∀ r, m r ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand r (m r) ∈ openCube ∧
    ψ (G.diagram.strand r (m r)) = β r (1 / 2, 1 / 2, 5 / 8)

/-- The ribbons are divided somewhere. -/
theorem exists_isMiddle (hψ : IsClosedChart G ψ)
    (hG : ∀ r, G.diagram.graph.annular r = false) (hβ : HasCubes G β) : ∃ m, IsMiddle G ψ β m := by
  choose m hm hcube he _ using fun r => exists_strand_eq_axis hψ hG
    (hβ.isOrientedCube r).1.continuous (hβ.part_eq r) (hβ.exists_mem r)
    (show (5 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  exact ⟨m, fun r => ⟨hm r, hcube r, he r⟩⟩

/-- A point of the graph with coupons lies in a half of a ribbon, of the colour of the point. -/
theorem exists_half_of_mem (hψ : IsClosedChart G ψ) (hm : IsMiddle G ψ β m)
    {f : ∀ r, G.diagram.colouring.ribbon r ⟶ G.diagram.colouring.ribbon r}
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ (withCoupons G β f).1) :
    ∃ b, z.1 ∈ half G ψ m b ∧ z.2.2.2 = G.diagram.colouring.ribbon b.1 := by
  obtain ⟨hz, hgap⟩ := hz
  obtain ⟨h, _, ⟨r, u, hu, a, -, b, -, c, rfl⟩, hcube, rfl⟩ := (G.mem_figure_fst_iff _).1 hz
  have e : ψ (G.diagram.strand r u) = G.chart h (G.diagram.strand r u) := hψ.eqOn h hcube
  have hne : u ≠ m r := by
    rintro rfl
    exact hgap r (5 / 8) (by norm_num) (e.symm.trans (hm r).2.2)
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact ⟨(r, false), ⟨u, hu, by simp [outward, h'], e⟩, rfl⟩
  · exact ⟨(r, true), ⟨u, hu, by simp [outward, h'], e⟩, rfl⟩

/-- A free end of a ribbon is drawn on a face of the cube. -/
theorem notMem_openCube_of_isFree {A B : Boundary C} (D : Diagram A B)
    {b : Fin D.graph.ribbons × Bool} (hb : D.graph.IsFree b) :
    D.strand b.1 (level b.2) ∉ openCube := by
  obtain ⟨top, a, -, -, -, hv, -⟩ := D.free_end b hb
  rw [hv]
  rintro ⟨-, h⟩
  cases top
  · exact h.1.false
  · exact h.2.false

/-- **A ribbon of the graph with coupons lies in one half of a ribbon**, and it has a free end only
if this half has one. -/
theorem exists_half_of_ribbon (hψ : IsClosedChart G ψ)
    (hG : ∀ r, G.diagram.graph.annular r = false) (hm : IsMiddle G ψ β m)
    (hψ' : IsClosedChart H ψ')
    {f : ∀ r, G.diagram.colouring.ribbon r ⟶ G.diagram.colouring.ribbon r}
    (hH : H.figure = withCoupons G β f) (ρ : Fin H.diagram.graph.ribbons) :
    ∃ b, (∀ s ∈ Icc (0 : ℝ) 1, H.diagram.strand ρ s ∈ openCube →
        ψ' (H.diagram.strand ρ s) ∈ half G ψ m b) ∧
      H.diagram.colouring.ribbon ρ = G.diagram.colouring.ribbon b.1 ∧
      ∀ ε, H.diagram.graph.IsFree (ρ, ε) → G.diagram.graph.IsFree b := by
  let J : Set ℝ := {s | s ∈ Icc (0 : ℝ) 1 ∧ H.diagram.strand ρ s ∈ openCube}
  have hIoo : Ioo (0 : ℝ) 1 ⊆ J := fun s hs => ⟨Ioo_subset_Icc_self hs,
    H.diagram.strand_mem_openCube ρ s (Ioo_subset_Icc_self hs) fun e _ he => by
      cases e <;> simp [level] at he <;> linarith [hs.1, hs.2]⟩
  have hJ : _root_.IsPreconnected J := by
    refine Set.OrdConnected.isPreconnected ⟨fun x hx y hy z hz => ?_⟩
    rcases hz.1.eq_or_lt with rfl | h1
    · exact hx
    rcases hz.2.eq_or_lt with rfl | h2
    · exact hy
    exact hIoo ⟨hx.1.1.trans_lt h1, h2.trans_le hy.1.2⟩
  have hmem : ∀ s ∈ J, ∃ b, ψ' (H.diagram.strand ρ s) ∈ half G ψ m b ∧
      H.diagram.colouring.ribbon ρ = G.diagram.colouring.ribbon b.1 := by
    intro s hs
    have h : H.nhd.Nonempty :=
      ⟨_, H.support_subset_nhd ⟨H.diagram.strand_mem_support ρ hs.1, hs.2⟩⟩
    have hz : pushPoint (H.chart h) (H.diagram.strand ρ s,
        ((1 : ℝ) * outward (H.diagram.graph.dir ρ)) • deriv (H.diagram.strand ρ) s,
        (1 : ℝ) • H.diagram.framing ρ s + (0 : ℝ) • deriv (H.diagram.strand ρ) s,
        H.diagram.colouring.ribbon ρ) ∈ H.figure.1 :=
      (H.mem_figure_fst_iff _).2 ⟨h, _, ⟨ρ, s, hs.1, 1, one_pos, 1, one_pos, 0, rfl⟩, hs.2, rfl⟩
    rw [hH] at hz
    obtain ⟨b, hb, hc⟩ := exists_half_of_mem hψ hm hz
    exact ⟨b, by rw [hψ'.eqOn h hs.2]; exact hb, hc⟩
  obtain ⟨b, hb, hc⟩ := hmem (1 / 2) (hIoo (by norm_num))
  have hcont : ContinuousOn (fun s => ψ' (H.diagram.strand ρ s)) (Icc 0 1) :=
    hψ'.continuousOn.comp (H.diagram.strand_contDiff ρ).continuous.continuousOn
      fun u hu => H.diagram.strand_mem_support ρ hu
  have hall : ∀ s ∈ J, ψ' (H.diagram.strand ρ s) ∈ half G ψ m b := fun s hs =>
    mem_half_of_isPreconnected hψ hG hJ (hcont.mono fun s hs => hs.1)
      (fun s hs => (hmem s hs).imp fun _ h => h.1) (hIoo (by norm_num)) hb hs
  refine ⟨b, fun s hs hc => hall s ⟨hs, hc⟩, hc, fun ε hε => by_contra fun hfree => ?_⟩
  obtain ⟨u, hu, h0, e⟩ := closure_minimal (by
        rintro _ ⟨s, hs, rfl⟩
        exact half_subset_closedHalf m b (hall s (hIoo hs))) (isClosed_closedHalf hψ m b)
    (((hcont _ (level_mem ε)).mono Ioo_subset_Icc_self).mem_closure_image
      (by rw [closure_Ioo zero_ne_one]; exact level_mem ε))
  refine notMem_openCube_of_isFree H.diagram hε (hψ'.mem_openCube
    (H.diagram.strand_mem_support ρ (level_mem ε)) ?_)
  rw [← e]
  refine hψ.mem_interior (G.diagram.strand_mem_support b.1 hu)
    (G.diagram.strand_mem_openCube b.1 u hu fun e he hue => ?_)
  by_cases hb : e = b.2
  · exact hfree (by rwa [hb] at he)
  · refine notMem_openCube_of_isFree G.diagram he ?_
    have h1 := (hm b.1).1
    have h2 : level e = m b.1 := by
      rw [hue] at h0
      cases h3 : b.2 <;> cases e <;> simp [h3, outward, level] at h0 hb ⊢ <;>
        linarith [h1.1, h1.2]
    rw [h2]
    exact (hm b.1).2.1

end FurtherNotions.DualGraph

end
