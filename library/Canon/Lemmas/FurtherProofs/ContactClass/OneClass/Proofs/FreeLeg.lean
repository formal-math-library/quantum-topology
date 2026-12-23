/-
Explicit pages in which a trajectory of the Liouville field avoids a given closed set.
-/
import Canon.Lemmas.Knot.ThinTube
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.PageHomogeneity
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.MovedBook
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.ExplicitPage
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Exit

/-!
# A free way to the binding

If a closed set misses a point of the binding and does not disconnect the page, then the page has
explicit coordinates in which the trajectory of the Liouville field from a given point to the
binding ends near this point and misses the set: the tubes are made so thin that a point just before
the end of such a trajectory lies off them, and an isotopy that keeps the pages and the set carries
this point to the given one.

## Main results

* `FurtherProofs.ContactClass.exists_isBookPage_of_notMem`: the coordinates.
-/

open Set Function Filter FarFloer.Contact FarFloer.Contact.BandedDisc ContactClass Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) P] {j : P → M} {d : ℕ} {e : Fin d × Bool → Fin (2 * d)}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

/-- Near each point of the binding a trajectory ends between the bands. -/
theorem exists_hasDirection_binding (h : IsBookPage o π T H j B lam φ) {N : Set M} (hN : IsOpen N)
    {i : Fin n} {t₀ : ℝ} (h0 : L i t₀ ∈ N) :
    ∃ p y v, j p ∈ N ∧ B.height (φ p) = 0 ∧ HasDirection B (φ p) y v ∧
      ∀ k : ℕ, (y : Real.Angle) ≠ (Real.pi * k / d : ℝ) := by
  obtain ⟨ε, hε, hεN⟩ := Metric.eventually_nhds_iff_ball.1
    ((L.contMDiff i).continuous.continuousAt.eventually (hN.mem_nhds h0))
  have hg : ∀ t, ∃ p, j p = L i t := fun t =>
    h.range_page.superset (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩))
  choose g hg using hg
  have hρ : 0 < min ε Real.pi := lt_min hε Real.pi_pos
  by_contra! hcon
  refine infinite_of_injOn_mapsTo (f := fun t => φ (g t)) (fun s hs t ht hst => ?_) (fun t ht => ?_)
    (Ioo_infinite (show t₀ - min ε Real.pi < t₀ + min ε Real.pi by linarith))
    (finite_setOf_height_eq_zero B)
  · have h1 := congrArg j (h.injective_coord hst)
    rw [hg, hg] at h1
    obtain ⟨-, m, hm⟩ := L.injective h1
    have hπ := min_le_right ε Real.pi
    have h2 : |(m : ℝ) * (2 * Real.pi)| < 1 * (2 * Real.pi) := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_mul_iff_left₀ Real.two_pi_pos] at h2
    have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    rw [hm0, Int.cast_zero, zero_mul] at hm
    linarith
  · have h1 : B.height (φ (g t)) = 0 := by
      rw [h.height_eq_zero_iff, hg]
      exact mem_iUnion.2 ⟨i, t, rfl⟩
    refine ⟨h1, fun ⟨y, v, hyv, hy⟩ => ?_⟩
    have h2 : t ∈ Metric.ball t₀ ε := by
      rw [Real.ball_eq_Ioo]
      exact Ioo_subset_Ioo (by linarith [min_le_left ε Real.pi])
        (by linarith [min_le_left ε Real.pi]) ht
    obtain ⟨k, hk⟩ := hcon (g t) y v (by rw [hg]; exact hεN t h2) h1 hyv
    exact hy k hk

/-- Near each point of the binding a trajectory ends between the bands, and its last piece is near
the point. -/
theorem exists_free_trajectory [T2Space Y] [CompactSpace P] (h : IsBookPage o π T H j B lam φ)
    {N : Set M} (hN : IsOpen N) {i : Fin n} {t₀ : ℝ} (h0 : L i t₀ ∈ N) :
    ∃ p y v, j p ∉ (⋃ i, range (L i)) ∧ HasDirection B (φ p) y v ∧
      (∀ k : ℕ, (y : Real.Angle) ≠ (Real.pi * k / d : ℝ)) ∧
      ∀ p' y' v', HasDirection B (φ p') y' v' → (y' : Real.Angle) = y → v ≤ v' → j p' ∈ N := by
  obtain ⟨p, y, v, hp, hp0, hpy, hy⟩ := exists_hasDirection_binding h hN h0
  have hφ := h.contMDiff_coord.continuous.isClosedEmbedding h.injective_coord
  have hpN : j ⁻¹' N ∈ 𝓝 p := h.contMDiff_page.continuous.continuousAt (hN.mem_nhds hp)
  rw [hφ.isInducing.nhds_eq_comap] at hpN
  obtain ⟨U, hU, hUN⟩ := hpN
  obtain ⟨v₀, hv₀, h1⟩ := hpy.exists_lt hU
  obtain ⟨q, -, hq⟩ := h1 v₀ ⟨le_rfl, hv₀.le⟩
  have hpos : 0 < B.height q := hq.height_pos hpy rfl hv₀ hp0.ge
  obtain ⟨p₀, rfl⟩ : q ∈ range φ := h.range_coord.superset hpos.le
  refine ⟨p₀, y, v₀, fun hx => hpos.ne' ((h.height_eq_zero_iff p₀).2 hx), hq, hy,
    fun p' y' v' hp' hyy hv' => ?_⟩
  have hvv : v' ≤ v := by
    by_contra! hlt
    exact (hpy.height_pos hp' hyy.symm hlt (h.range_coord.subset ⟨p', rfl⟩)).ne' hp0
  obtain ⟨q', hq'U, hq'⟩ := h1 v' ⟨hv', hvv⟩
  exact hUN (show φ p' ∈ U from hp'.eq hq' hyy ▸ hq'U)

/-- **Explicit coordinates of a page with a free way from a point to the binding.**  A closed set
`S` does not contain the binding, does not disconnect the page and misses the point `w`.  Then the
page has explicit coordinates in which the trajectory of the Liouville field from `w` to the binding
misses `S`. -/
theorem exists_isBookPage_of_notMem [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hB : IsSupportingOpenBook.IsOpenBook o L π) (hn : 0 < n) {S : Set M} (hS : IsClosed S)
    (hSL : ¬(⋃ i, range (L i)) ⊆ S)
    (hconn : IsPreconnected (({q | π q = -1} \ ⋃ j, range (L j)) \ S)) {w : M}
    (hw : w ∈ ({q | π q = -1} \ ⋃ j, range (L j)) \ S) :
    ∃ (T : Knot.Tube L) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (P : Type) (_ : TopologicalSpace P)
      (_ : ChartedSpace (EuclideanHalfSpace 2) P) (_ : IsManifold (𝓡∂ 2) ∞ P) (_ : CompactSpace P)
      (_ : T2Space P) (_ : ConnectedSpace P) (j : P → M) (d : ℕ) (e : Fin d × Bool → Fin (2 * d))
      (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y)
      (_ : IsManifold (𝓡 2) ∞ Y) (_ : T2Space Y) (B : BandedPlane e Y)
      (lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ) (φ : P → Y),
      IsBookPage o π T (fun t => H t) j B lam φ ∧ bookFunction π T w = -1 ∧
      ∃ (p : P) (y v : ℝ), j p = w ∧ φ p ∉ B.skeleton ∪ B.cocores ∧ HasDirection B (φ p) y v ∧
        (∀ k : ℕ, (y : Real.Angle) ≠ (Real.pi * k / d : ℝ)) ∧
        ∀ p' y' v', HasDirection B (φ p') y' v' → (y' : Real.Angle) = y → v ≤ v' → j p' ∉ S := by
  obtain ⟨T, H, P, _, _, _, _, _, _, j, d, e, Y, _, _, _, _, B, lam, φ, h⟩ :=
    exists_isBookPage hB hn
  obtain ⟨q, hq, h0⟩ := not_subset.1 hSL
  obtain ⟨l, t₀, rfl⟩ := mem_iUnion.1 hq
  obtain ⟨p, y, v, hpL, hpy, hy, hfree⟩ := exists_free_trajectory h hS.isOpen_compl h0
  obtain ⟨r, hr, hr1, hpr⟩ := T.exists_notMem_closedTube_scale hpL
  obtain ⟨ψ, ⟨hψ, hψ0, -⟩, hψS, hψB, hψπ, hψw⟩ :=
    exists_isotopy_apply_eq_of_page L.isClosed_carrier hB.1 hS.isOpen_compl hconn (x := j p)
      ⟨⟨(h.range_page.subset ⟨p, rfl⟩).resolve_left hpL, hpL⟩, hfree p y v hpy rfl le_rfl⟩ hw
  obtain ⟨T', hT', h'⟩ := (h.scale hr hr1).exists_comp_diffeomorph
    (o.preserves_of_diffeomorph_family ψ hψ hψ0 1) (hψB 1) fun x hx => (hψπ 1 x hx).2
  refine ⟨T', fun t => ((ψ 1).symm.trans (H t)).trans (ψ 1), P, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ψ 1 ∘ j,
    d, e, Y, _, _, ‹_›, ‹_›, B, lam, φ, h', ?_, p, y, v, hψw, hpy.notMem_skeleton hy, hpy, hy,
    fun p' y' v' hp' hyy hv' hm => hfree p' y' v' hp' hyy hv' ?_⟩
  · rw [bookFunction_of_notMem h'.angle_tube, hw.1.1]
    intro hm
    obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hm
    exact hpr (mem_iUnion.2 ⟨i, q, hq, (ψ 1).injective ((hT' i q).symm.trans (he.trans hψw.symm))⟩)
  · have h1 := hψS 1 _ fun h => h hm
    exact (ψ 1).injective h1 ▸ hm

end FurtherProofs.ContactClass
