/-
Surfaces between the graphs of two functions and surfaces between two times.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.TimeMap
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Track

/-!
# Surfaces between two graphs

A surface in the product of the line with a 3-manifold is a bordism between two links also if it is
cut along the graphs of two functions.  A change of the time makes it a surface between two times.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsSurface.exists_isIsomorphism_of_graphs`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join OrbifoldSpace SliceType

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] {G : Ground Y}
  {𝒮 : Type*} [SliceType 𝒮] {E E' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
  {K K' : G.LinkSlice 𝒮} {X X' : Bordism (fun _ : Unit => K.slice) fun _ : Unit => K'.slice}

/-- **Surfaces between two graphs and between two times** give isomorphic bordisms, if they are
carried to each other by a change of the time. -/
theorem Bordism.IsSurface.exists_isIsomorphism_of_graphs {s s' : ℝ} {h h' : C(Y, ℝ)}
    (hX : X.IsSurface G (Ioo s s' ×ˢ univ : Set (ℝ × Y)) (fun _ => K.neck E s one_half_pos)
      fun _ => K'.neck E s' one_half_pos)
    (hX' : X'.IsSurface G (between (M := ConeManifold E') (Homeomorph.refl (ℝ × Y)) h h')
      (fun _ => graphNeck (Homeomorph.refl (ℝ × Y)) K.point h one_half_pos)
      fun _ => graphNeck (Homeomorph.refl (ℝ × Y)) K'.point h' one_half_pos)
    {u : ℝ × Y → ℝ} (hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ u)
    (hu' : ∀ p : ℝ × Y, 0 < deriv (fun t => u (t, p.2)) p.1)
    (h1 : ∀ p, |p.1 - s| ≤ 1 / 2 → u p = h p.2 + (p.1 - s))
    (h2 : ∀ p, |p.1 - s'| ≤ 1 / 2 → u p = h' p.2 + (p.1 - s'))
    (hG : ∀ y ∈ G.core, ∀ᶠ z in 𝓝 y, ∀ t, u (t, z) = u (t, y))
    (h0 : ∀ p, p ∈ E.zeros ↔ (u p, p.2) ∈ E'.zeros) {a b : ℝ} (ha : s + 1 / 2 < a)
    (hb : b < s' - 1 / 2) (hC : ∀ p, p.1 < a ∨ b < p.1 ∨ p.2 ∈ G.region →
      ∃ C : ConeStructure (𝓡 3) Y, p ∈ C.stillSet E ∧ (u p, p.2) ∈ C.stillSet E') :
    ∃ i V, X.IsIsomorphism X' i V := by
  have : Nonempty (datum K.slice).Slice := K.point.surjective.nonempty
  have hm (y : Y) : StrictMono fun t => u (t, y) := strictMono_of_deriv_pos fun t => hu' (t, y)
  have h3 (y : Y) : u (s, y) = h y := by
    rw [h1 (s, y) (by simp)]
    simp
  have h4 (y : Y) : u (s', y) = h' y := by
    rw [h2 (s', y) (by simp)]
    simp
  refine hX.exists_isIsomorphism_of_isCompact hX' (φ := fun p => (u p, p.2))
    (fun p => isLocalDiffeomorphAt_time hu (hu' p))
    (isOpenEmbedding_time hu.continuous hm).injective h0 ?_ (fun p hp => hp)
    (A := (Icc a b ×ˢ univ) \ univ ×ˢ G.region) (W := Ioo (s + 1 / 2) (s' - 1 / 2) ×ˢ G.coreᶜ)
    ((isCompact_Icc.prod isCompact_univ).diff (isOpen_univ.prod G.isOpen_region)) (fun p hp => ?_)
    (isOpen_Ioo.prod G.isClosed_core.isOpen_compl)
    (fun p hp => ⟨⟨ha.trans_le hp.1.1.1, hp.1.1.2.trans_lt hb⟩,
      fun h => hp.2 ⟨trivial, G.core_subset h⟩⟩)
    (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩)
    (fun p hp => ⟨fun h => h.2 hp, fun t => u (t, p.2), ?_, fun t => hu' (t, p.2), ?_⟩)
    (fun p hp => ?_) fun p hp => ?_
  · ext ⟨t, y⟩
    constructor
    · rintro ⟨⟨r, y⟩, ⟨hr, -⟩, h5⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
      exact ⟨h3 y ▸ hm y hr.1, h4 y ▸ hm y hr.2⟩
    · rintro ⟨h5, h6⟩
      have h7 : s < s' := (hm y).lt_iff_lt.1 ((h3 y).trans_lt ((h5.trans h6).trans_eq (h4 y).symm))
      obtain ⟨r, hr, h8⟩ := intermediate_value_Ioo h7.le
        (hu.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
          (show t ∈ Ioo (u (s, y)) (u (s', y)) from ⟨(h3 y).trans_lt h5, h6.trans_eq (h4 y).symm⟩)
      exact ⟨(r, y), ⟨hr, trivial⟩, Prod.ext h8 rfl⟩
  · refine ⟨.of_forall fun q => rfl, hC p ?_⟩
    by_contra! h
    exact hp ⟨⟨⟨h.1, h.2.1⟩, trivial⟩, fun h' => h.2.2 h'.2⟩
  · exact contMDiff_iff_contDiff.1 (hu.comp (contMDiff_id.prodMk contMDiff_const))
  · filter_upwards [continuous_snd.continuousAt.eventually (hG p.2 hp)] with q hq
    exact Prod.ext (hq q.1) rfl
  · have hp1 : p.1 ∈ Ioo (-1 : ℝ) 1 := ((isGraphNeck_graphNeck (Homeomorph.refl (ℝ × Y)) K.point
      (.const Y s) one_half_pos).source_eq.le hp).1
    refine ⟨fun h => ?_, Prod.ext ((h1 (s + 1 / 2 * p.1, K.point p.2) ?_).trans ?_) rfl⟩
    · have h5 : s + 1 / 2 < s + 1 / 2 * p.1 := h.1.1
      linarith [hp1.2]
    · rw [add_sub_cancel_left, abs_le]
      constructor <;> linarith [hp1.1, hp1.2]
    · rw [add_sub_cancel_left]
      rfl
  · have hp1 : p.1 ∈ Ioo (-1 : ℝ) 1 := ((isGraphNeck_graphNeck (Homeomorph.refl (ℝ × Y)) K'.point
      (.const Y s') one_half_pos).source_eq.le hp).1
    refine ⟨fun h => ?_, Prod.ext ((h2 (s' + 1 / 2 * p.1, K'.point p.2) ?_).trans ?_) rfl⟩
    · have h5 : s' + 1 / 2 * p.1 < s' - 1 / 2 := h.1.2
      linarith [hp1.1]
    · rw [add_sub_cancel_left, abs_le]
      constructor <;> linarith [hp1.1, hp1.2]
    · rw [add_sub_cancel_left]
      rfl

end FurtherProofs.Orbifold
