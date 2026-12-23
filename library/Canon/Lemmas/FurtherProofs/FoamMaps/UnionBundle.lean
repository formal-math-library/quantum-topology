/-
Bifold bundles extend to more charts.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.FramedBundles

/-!
# Bifold bundles in more charts

A bifold bundle is given by its changes of frames in the charts of an atlas.  It has frames in all
other charts with convex domains: near each point they come from those of a chart of the atlas.

## Main results

* `InstantonWeb.BifoldBundle.exists_isPart_union`: the bundle in the charts of two atlases.
-/

open scoped Manifold ContDiff
open Set Filter GaugeAnalysis FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open InstantonWeb.FlatModel (isRotation_one)

noncomputable section

namespace InstantonWeb.BifoldBundle

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A A' : BifoldAtlas n I M S}

/-- **Bundles extend to more charts** with convex domains.  Copies of charts may have the same
frames. -/
theorem exists_isPart_union (P : BifoldBundle A) (h : A.HasLifts A') (h' : A'.HasLifts A)
    (hA' : ∀ j, Convex ℝ (A'.domain j)) {K : Type*} {s : K → A.Index} {s' : K → A'.Index}
    (hs : ∀ k, A.IsCopy A' (s k) (s' k)) (hP : ∀ k l x, s' k = s' l →
      A.IsRegularPoint (s k) x → P.transition (s k) (s l) x x = 1) :
    ∃ R : BifoldBundle (A.union A' h h'), P.IsPart R Sum.inl ∧
      ∀ k x, A.IsRegularPoint (s k) x → R.transition (.inl (s k)) (.inr (s' k)) x x = 1 := by
  have hf := BifoldAtlas.isPart_inl h h'
  have hd (i : A.Index) : (A.union A' h h').domain (.inl i) ⊆ A.domain i := subset_rfl
  have h1 (j : A'.Index) : ∃ V : Coord n → End3, (∀ y, IsRotation (V y)) ∧
      (∀ x ∈ A'.domain j, IsFrameAt (B := A.union A' h h') P .inl (.inr j) V x) ∧
      ∀ k, s' k = j → ∀ x, A.IsRegularPoint (s k) x → V x = frame P (s k) x := by
    by_cases hj : ∃ k, s' k = j
    · obtain ⟨k, rfl⟩ := hj
      refine ⟨frame P (s k), isRotation_frame _, fun x hx => ⟨s k, A'.domain (s' k), id,
        ⟨A'.isOpen_domain _, subset_rfl, (hs k).domain_eq.ge, contDiffOn_id, fun r hr =>
          (hs k).eqOn_chart ((hs k).domain_eq.ge hr)⟩, hx, .refl _ _ _⟩, fun l hl x hx => ?_⟩
      have h2 : x ∈ A.domain (s k) := (hs k).domain_eq.ge (hl ▸ (hs l).domain_eq.le hx.1)
      have h3 : A.chart (s l) x = A.chart (s k) x := by
        rw [(hs l).eqOn_chart hx.1, hl, (hs k).eqOn_chart h2]
      have h4 := transition_mul_frame (P := P) hx (isRegularPoint_of_eq hx h2 h3) h3
      rw [← h4, hP l k x hl hx, one_mul]
    rcases (A'.domain j).eq_empty_or_nonempty with h0 | ⟨x₀, -⟩
    · exact ⟨1, fun _ => isRotation_one, fun x hx => (h0.le hx).elim,
        fun k hk => (hj ⟨k, hk⟩).elim⟩
    · have : Nonempty A.Index := ⟨(A.exists_chart (A'.chart j x₀)).choose⟩
      have h2 (x) (hx : x ∈ A'.domain j) : ∃ i U φ, (A.union A' h h').IsLift (.inr j) (.inl i) U φ ∧
          x ∈ U := by
        obtain ⟨i, y, hy, e⟩ := A.exists_chart (A'.chart j x)
        obtain ⟨U, φ, hU, hxU, hUd, -, hφ⟩ := h' j i x hx y hy e.symm
        exact ⟨i, U, φ, ⟨hU, hUd, hφ⟩, hxU⟩
      choose! i U φ hφ hxU using h2
      obtain ⟨V, hV⟩ := exists_isFrameOn (BifoldConnection.dense_setOf_isFree (A'.axes j))
        (T := fun x y => frame P (i x) (φ x y))
        (fun x y => isRotation_frame _ _) (fun x hx => by
          filter_upwards [(hφ x hx).1.mem_nhds (hxU x hx)] with y hy
          have hyd := (hφ x hx).2.1 hy
          exact isSmoothChange_frame hf hd (hφ x hx) (hφ y hyd) hy (hxU y hyd))
        (A'.isOpen_domain j) (hA' j)
      exact ⟨V, hV.1, fun x hx => ⟨i x, U x, φ x, hφ x hx, hxU x hx, hV.2 x hx⟩,
        fun k hk => (hj ⟨k, hk⟩).elim⟩
  choose V hVr hV hVs using h1
  let g : (A.union A' h h').Index → Coord n → End3 := Sum.elim (frame P) V
  have hr : ∀ b y, IsRotation (g b y) := Sum.rec isRotation_frame hVr
  have hg : ∀ b, ∀ x ∈ (A.union A' h h').domain b, IsFrameAt P Sum.inl b (g b) x := Sum.rec
    (fun i x hx => ⟨i, A.domain i, id, .refl (A := A.union A' h h') (.inl i), hx, .refl _ _ _⟩) hV
  obtain ⟨R, hR, hRg⟩ := exists_isPart_of_frames hf hd Sum.inl_injective hr (fun _ => rfl)
    (fun hl hx => (hg _ _ (hl.2.1 hx)).isSmoothChange hf hd (hr _) hl hx (hg _ _ (hl.2.2.1 hx)))
    fun hx _ _ => hg _ _ hx
  refine ⟨R, hR, fun k x hx => ?_⟩
  have e := (hs k).eqOn_chart hx.1
  refine (hRg (.inl (s k)) (.inr (s' k)) x x hx (isRegularPoint_of_eq (A := A.union A' h h')
    (i := .inl (s k)) (j := .inr (s' k)) hx ((hs k).domain_eq.le hx.1) e) e).trans ?_
  show V (s' k) x * star (frame P (s k) x) = 1
  rw [hVs _ k rfl x hx, mul_star_of_isRotation (isRotation_frame _ _)]

end InstantonWeb.BifoldBundle
