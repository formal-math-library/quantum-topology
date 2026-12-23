/-
The points of a tangle at the levels of flat disks are moved to the plane of the diagram.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.PlaneRow
import Canon.Lemmas.Kirby.EmbeddedTangle.RegularLevels
import Mathlib.Analysis.Complex.Convex

/-!
# Rows at the levels of the disks

Flat disks lie at different regular levels of a tangle.  An isotopy that keeps the heights moves, at
each of these levels, the points of the tangle to the plane `y = 0` and the disk to a disk around a
point of this plane.

## Main results

* `Kirby.exists_carries_row`: the isotopy.
-/

open Set Function Filter Metric Topology TangleB Manifold
open RibbonGraphB (discCoords)
open scoped ContDiff

noncomputable section

namespace Kirby

variable {a c m : ℕ}

/-- The horizontal section of an open box. -/
def boxSection (w : ℝ) : Set ℂ :=
  {u | 0 < u.re ∧ u.re < w ∧ -1 < u.im ∧ u.im < 1}

theorem discCoords_mem_openBox {w h z : ℝ} {u : ℂ} :
    discCoords (z, u) ∈ openBox w h ↔ u ∈ boxSection w ∧ z ∈ Ioo 0 h := by
  simp only [RibbonGraphB.discCoords_apply, openBox, boxSection, mem_ofPred_eq, mem_Ioo]
  tauto

theorem isOpen_boxSection (w : ℝ) : IsOpen (boxSection w) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))))

theorem isPreconnected_boxSection (w : ℝ) : IsPreconnected (boxSection w) := by
  refine Convex.isPreconnected ?_
  exact (convex_halfSpace_re_gt 0).inter ((convex_halfSpace_re_lt w).inter
    ((convex_halfSpace_im_gt (-1)).inter (convex_halfSpace_im_lt 1)))

/-- **Rows at the levels of the disks.** -/
theorem exists_carries_row {T : TangleB a c} {H : Fin m → ℝ} (hH : Injective H) {q : Fin m → ℂ}
    {ε : Fin m → ℝ} (hε : ∀ i, 0 < ε i)
    (hq : ∀ i, ∀ u ∈ closedBall (q i) (ε i), discCoords (H i, u) ∈ openBox T.width T.height)
    (hreg : ∀ i, ∀ j ∈ T.jets, j.1.2.2 = H i →
      j.2.2.2 ≠ 0 ∧ dist (discCoords.symm j.1).2 (q i) ≠ ε i) :
    ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T₁ : TangleB a c) (x r : Fin m → ℝ), Carries Θ T T₁ ∧
      ∀ i, 0 < r i ∧ (fun u => Θ 1 (discCoords (H i, u))) '' closedBall (q i) (ε i) =
          (fun u => discCoords (H i, u)) '' closedBall (x i : ℂ) (r i) ∧
        ∀ j ∈ T₁.jets, j.1.2.2 = H i → j.2.2.2 ≠ 0 ∧ j.1.2.1 = 0 ∧ |j.1.1 - x i| ≠ r i := by
  let P : Fin m → Set ℂ := fun i => (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
    (discCoords.symm j.1).2) '' {j | j ∈ T.jets ∧ j.1.2.2 = H i}
  have hHI : ∀ i, H i ∈ Ioo 0 T.height := fun i =>
    (discCoords_mem_openBox.1 (hq i _ (mem_closedBall_self (hε i).le))).2
  have hmem : ∀ i, ∀ j ∈ T.jets, j.1.2.2 = H i →
      (discCoords.symm j.1).2 ∈ boxSection T.width ∧ (discCoords.symm j.1).1 ∈ Ioo 0 T.height :=
    fun i j hj hz => by
      rw [← discCoords_mem_openBox, Prod.mk.eta, discCoords.apply_symm_apply]
      exact mem_openBox_of_mem_jets hj (hz ▸ hHI i)
  choose Φ x r hΦ hr hΦq hΦP using fun i => exists_isSupportedFamily_row (isOpen_boxSection T.width)
    (isPreconnected_boxSection T.width) T.width_pos (fun x hx => by
      simpa [boxSection] using hx) (P := P i) ((T.finite_jets_height_eq fun κ t ht hz => ⟨0, by
        rw [zero_add, iteratedDeriv_one, T.deriv_comp_height]
        exact (hreg i _ (T.mem_jets_iff_comp.2 ⟨κ, t, ht, rfl⟩) hz).1⟩).image _) (by
      rintro _ ⟨j, ⟨hj, hz⟩, rfl⟩
      exact (hmem i j hj hz).1) (hε i) (fun u hu => (discCoords_mem_openBox.1 (hq i u hu)).1) (by
      rintro _ ⟨j, ⟨hj, hz⟩, rfl⟩
      exact (hreg i j hj hz).2)
  obtain ⟨V, hV, hVd⟩ := exists_isOpen_disjoint (K := fun i => ({H i} : Set ℝ)) (isOpen_Ioo (a := 0)
    (b := T.height)) (fun i => isClosed_singleton) (fun i => singleton_nonempty _)
    (fun i j hij => disjoint_singleton.2 (hH.ne hij)) (fun i => singleton_subset_iff.2 (hHI i))
  choose β hβ _ hβ1 C hC hCV hβ0 using fun i =>
    exists_contDiff_eq_one_near (isCompact_singleton (x := H i)) (hV i).1 (hV i).2.1
  have hO := fun i => isSupportedFamily_conj discCoords
    ((hΦ i).fibre_snd (hβ i) (hC i) (hCV i) (hβ0 i))
  have hOd : Pairwise (Disjoint on fun i => discCoords '' (V i ×ˢ boxSection T.width)) :=
    fun i j hij => (disjoint_image_iff discCoords.injective).2 (disjoint_prod.2 (Or.inl (hVd hij)))
  obtain ⟨Θ, hΘ, hΘO⟩ := exists_supportedFamily_iUnion hOd hO
  obtain ⟨T₁, hT₁⟩ := exists_carries (T := T) (hΘ.mono (iUnion_subset fun i => by
    rintro _ ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
    exact discCoords_mem_openBox.2 ⟨hu, (hV i).2.2 hz⟩))
  -- the heights are kept
  have hheight : ∀ p, (Θ 1 p).2.2 = p.2.2 := fun p => by
    by_cases hp : ∃ i, p ∈ discCoords '' (V i ×ˢ boxSection T.width)
    · obtain ⟨i, hi⟩ := hp
      rw [hΘO i 1 p hi]
      rfl
    · rw [hΘ.eq_of_notMem 1 fun h => hp (mem_iUnion.1 h)]
  have hΘe : ∀ i, ∀ u ∈ boxSection T.width, Θ 1 (discCoords (H i, u)) = discCoords (H i, Φ i 1 u) :=
    fun i u hu => by
      rw [hΘO i 1 _ (mem_image_of_mem _ ⟨singleton_subset_iff.1 (hV i).2.1, hu⟩),
        discCoords.symm_apply_apply, (hβ1 i).self_of_nhdsSet _ rfl, one_mul]
  refine ⟨Θ, T₁, x, r, hT₁, fun i => ⟨hr i, ?_, fun j hj hz => ?_⟩⟩
  · rw [← hΦq i, image_image]
    exact image_congr fun u hu => hΘe i u (discCoords_mem_openBox.1 (hq i u hu)).1
  · obtain ⟨p, hp, rfl⟩ := hT₁.mem_jets_iff.1 hj
    have hpz : p.1.2.2 = H i := (hheight p.1).symm.trans hz
    have hpe : Θ 1 p.1 = discCoords (H i, Φ i 1 (discCoords.symm p.1).2) := by
      rw [← hΘe i _ (hmem i p hp hpz).1, ← hpz]
      rfl
    obtain ⟨h1, h2⟩ := hΦP i _ (mem_image_of_mem _ ⟨hp, hpz⟩)
    refine ⟨?_, ?_, ?_⟩
    · rw [fderiv_height (φ := id) ((hΘ.contDiff 1).differentiable (by simp) _) differentiableAt_id
        (Eventually.of_forall hheight), fderiv_id]
      exact (hreg i p hp hpz).1
    · rw [hpe]
      exact h1
    · rw [hpe]
      rwa [Complex.dist_of_im_eq (h1.trans (Complex.ofReal_im _).symm), Real.dist_eq,
        Complex.ofReal_re] at h2

end Kirby

end
