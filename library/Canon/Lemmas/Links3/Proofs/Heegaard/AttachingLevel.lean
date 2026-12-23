import Canon.Lemmas.Links3.Proofs.Heegaard.CarriedSide

/-!
# Attaching circles on a level of a flow

The points of a level that come from a given rest point of middle height form an attaching circle:
any parametrisation of it bounds an embedded disc below the level. Off these circles the points come
from the rest points of least height, and a carried circle that crosses the level is cut by it into
arcs.

## Main definitions

* `Published3.Links.FlowCircle.IsAttaching`: the family of attaching circles.

## Main results

* `Published3.Links.FlowCircle.IsAttaching.exists_disc`: the discs bounded by the circles.
* `Published3.Links.FlowCircle.IsAttaching.isSide`: a carried circle is cut into arcs.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.FlowCircle

open Canon FlowCone

variable {Y : Type*} [TopologicalSpace Y] {S : Type*} [TopologicalSpace S] {m k : ℕ}

/-- The surface `S` is the level `c` of a flow, `a i` is the set of its points that come from the
rest point `q i`, and the other rest points below the level have the height `lo`. -/
structure IsAttaching (ψ : ℝ → Y → Y) (g : Y → ℝ) (C : Set Y) (lo c : ℝ) (ι : S → Y)
    (a : Fin m → Set S) (q : Fin m → Y) : Prop where
  lo_lt : lo < c
  isEmbedding : IsEmbedding ι
  range_eq : range ι = {x | g x = c}
  isClosed : ∀ i, IsClosed (a i)
  mem : ∀ i, q i ∈ C ∧ lo < g (q i) ∧ g (q i) < c
  eq_or : ∀ p ∈ C, g p ≤ c → g p = lo ∨ ∃ i, q i = p
  mem_iff : ∀ i y, y ∈ a i ↔ Tendsto (fun t => ψ t (ι y)) atBot (𝓝 (q i))

namespace IsAttaching

variable [CompactSpace Y] [T2Space Y] {ψ : ℝ → Y → Y} {g : Y → ℝ} {C : Set Y} {K : Circle → Y}
  {lo hi c : ℝ} {ι : S → Y} {a : Fin m → Set S} {q : Fin m → Y} {w z : Fin k → S}
  (hψ : IsLyapunovFlow ψ g C) (h : IsAttaching ψ g C lo c ι a q)
include hψ h

/-- A circle of the surface all of whose points come from one rest point bounds a disc below the
level. -/
theorem exists_disc {i : Fin m} {γ : Circle → Y} (hγ : IsEmbedding γ) (hr : range γ = ι '' a i) :
    ∃ F : closedBall (0 : ℂ) 1 → Y, IsEmbedding F ∧ range F ⊆ {x | g x ≤ c} ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ {x | c ≤ g x} ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ u := by
  refine IsBase.exists_disc hψ (h.mem i).1 hγ.continuous hγ.injective
    ⟨isCompact_range hγ.continuous, ?_, ?_, (h.mem i).2.2⟩ <;> rw [hr] <;> rintro _ ⟨y, hy, rfl⟩
  · exact (h.mem_iff i y).1 hy
  · exact h.range_eq.le (mem_range_self y)

omit [TopologicalSpace S] h in
/-- Each point comes from a rest point that is not higher. -/
theorem exists_source (x : Y) : ∃ p ∈ C, g p ≤ g x ∧ Tendsto (fun t => ψ t x) atBot (𝓝 p) := by
  obtain ⟨p, hp, hlim⟩ := hψ.reverse.exists_tendsto x
  have hlim' : Tendsto (fun t => ψ t x) atBot (𝓝 p) := by
    simpa [comp_def] using hlim.comp tendsto_neg_atBot_atTop
  refine ⟨p, hp, ?_, hlim'⟩
  by_cases hx : x ∈ C
  · simp only [hψ.fixed x hx] at hlim'
    exact (congrArg g (tendsto_nhds_unique tendsto_const_nhds hlim')).ge
  · simpa using (hψ.reverse.height_lt hx hlim).le

/-- A carried circle does not meet the sets `a i`. -/
theorem notMem (hK : IsCarried ψ g C K lo hi) (hc : c < hi) {y : S} (hy : ι y ∈ range K) :
    y ∉ ⋃ i, a i := fun hya => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hya
  obtain ⟨u, hu⟩ := hy
  have hyc : g (K u) = c := hu ▸ h.range_eq.le (mem_range_self y)
  have huC : K u ∉ C := fun huC => by
    rcases hK.height_eq u huC with e | e
    · exact h.lo_lt.ne (e.symm.trans hyc)
    · exact hc.ne (hyc.symm.trans e)
  obtain ⟨-, p, -, hp, -, hlim⟩ := hK.height_mem hψ huC (h.lo_lt.trans hc)
  rw [hu] at hlim
  rw [tendsto_nhds_unique hlim ((h.mem_iff i y).1 hi)] at hp
  exact (h.mem i).2.1.ne' hp

/-- A carried circle that crosses the surface upwards in the points `w i` and downwards in the
points `z i`, or the other way round, is divided into arcs by the level. -/
theorem isSide (hK : IsCarried ψ g C K lo hi) (hc : c < hi)
    (hcard : Nat.card {p // p ∈ C ∧ g p = lo} = k)
    (hcomp : ∀ y ∈ (⋃ i, a i)ᶜ, ∃! i, w i ∈ connectedComponentIn (⋃ i, a i)ᶜ y)
    (hz : Injective z) (hpre : ι ⁻¹' range K = range w ∪ range z) {e : ℝ}
    (hw : ∀ i s, K (Circle.exp s) = ι (w i) → 0 < e * deriv (fun θ => g (K (Circle.exp θ))) s)
    (hz' : ∀ i s, K (Circle.exp s) = ι (z i) → e * deriv (fun θ => g (K (Circle.exp θ))) s < 0) :
    IsSide ψ g C K lo hi c ι (⋃ i, a i) w z := by
  have hwA : ∀ i, w i ∉ ⋃ i, a i := fun i => h.notMem hψ hK hc (hpre.ge (Or.inl ⟨i, rfl⟩))
  refine ⟨hK, h.lo_lt, hc, fun x => ?_, h.isEmbedding, h.range_eq, isClosed_iUnion_of_finite
    h.isClosed, fun y hy => ?_, hcard, hwA,
    fun i => h.notMem hψ hK hc (hpre.ge (Or.inr ⟨i, rfl⟩)), fun i j hij => ?_, fun i j hij => ?_,
    hz, hpre, fun i j s t hs ht => ?_, fun i j s t hs ht => ?_, hcomp⟩
  · obtain ⟨p, hp, hpx, -⟩ := exists_source hψ x
    refine le_trans ?_ hpx
    by_contra! hlt
    rcases h.eq_or p hp (hlt.trans h.lo_lt).le with e | ⟨i, rfl⟩
    · exact hlt.ne e
    · exact hlt.not_gt (h.mem i).2.1
  · obtain ⟨p, hp, hpy, hlim⟩ := exists_source hψ (ι y)
    have hpc : g p ≤ c := hpy.trans_eq (h.range_eq.le (mem_range_self y))
    refine ⟨p, hp, (h.eq_or p hp hpc).resolve_right ?_, hlim⟩
    rintro ⟨i, rfl⟩
    exact hy (mem_iUnion.2 ⟨i, (h.mem_iff i y).2 hlim⟩)
  · obtain ⟨u, hu⟩ := hpre.ge (Or.inl ⟨i, rfl⟩)
    rw [← Circle.exp_arg u] at hu
    exact (hw i _ hu).asymm (hz' j _ (hij ▸ hu))
  · exact (hcomp _ (hwA i)).unique (mem_connectedComponentIn (hwA i))
      (hij ▸ mem_connectedComponentIn (hwA i))
  · nlinarith [mul_pos (hw i s hs) (hw j t ht), sq_nonneg e]
  · nlinarith [mul_pos_of_neg_of_neg (hz' i s hs) (hz' j t ht), sq_nonneg e]

end IsAttaching

end Published3.Links.FlowCircle
