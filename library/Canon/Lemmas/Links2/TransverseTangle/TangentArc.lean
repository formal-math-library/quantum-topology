/-
The central curve of an arc of the half-plane that touches a line.
-/
import Canon.Lemmas.Skein.HalfPlaneArc
import Canon.Lemmas.Skein.TangleConnected
import Canon.Skein.TangleLift

/-!
# An arc that touches a line

The arc `Skein.HalfPlaneArc.tangent` of the closed half-plane touches the line `a = 1` at one point
and stays on one side of it.  However this arc is presented by a band, the central curve of the band
runs through the point of contact, and it is not transverse to the line there.

* `Published2.TransverseTangle.exists_core_not_isTransverseAtB`
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.HalfPlaneArc Skein.HalfPlaneBand

namespace Published2.TransverseTangle

/-- **The central curve of the tangent arc.** In every presentation of the arc that touches the line
`a = 1` some central curve meets the line without crossing it transversally. -/
theorem exists_core_not_isTransverseAtB {X : Set (EuclideanHalfSpace 2)} {n m : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ} {a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (h : IsTangleParam (𝓡∂ 2) X b a)
    (he : bandSystemSet b a = arcSet tangentX 0 1 (fun u => u) (1 / 10)) :
    ∃ j, ∃ t ∈ Ioo (0 : ℝ) 1, (a j (t, 0)).1 ∈ line ∧
      ¬ IsTransverseAtB (𝓡∂ 2) line (fun t => (a j (t, 0)).1) t := by
  have : T2Space (EuclideanHalfSpace 2) := Topology.IsEmbedding.subtypeVal.t2Space
  have hx0 : tangentX 0 = 0 := (tangentX_eq_zero_iff 0 (by norm_num)).2 (Or.inl rfl)
  have hx1 : tangentX 1 = 0 := (tangentX_eq_zero_iff 1 (by norm_num)).2 (Or.inr rfl)
  have hconn : IsPreconnected (bandSystemSet b a) := by
    have hp := isTangleParam_arc (y₀ := 0) (r := 1 / 10) (Fin.elim0) contDiff_tangentX
      tangentX_nonneg tangentX_eq_zero_iff one_ne_zero contDiff_id (by norm_num) (by norm_num)
    rw [he, ← bandSystemSet_eq_arcSet Fin.elim0 tangentX 0 1 (fun u => u) (by norm_num),
      bandSystemSet_single]
    exact (isPreconnected_Icc.prod isPreconnected_Icc).image _ (hp.1.2.1 0).continuousOn
  have hP : ∀ u : ℝ, u = 0 ∨ u = 1 →
      ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), (a j (t, 0)).1 = pt 0 u := fun u hu => by
    have hu' : tangentX u = 0 := by rcases hu with rfl | rfl <;> assumption
    obtain ⟨j, t, ht, s, hs, hst⟩ := h.exists_end_of_mem_boundary (p := (pt 0 u, u))
      (he ▸ ⟨u, by rcases hu with rfl | rfl <;> norm_num, by simp [curve, hu'], by norm_num⟩) (by
        rw [ModelWithCorners.boundary_of_boundaryless_right]
        exact ⟨pt_mem_boundary_iff.2 le_rfl, mem_univ _⟩)
    exact ⟨j, t, ht, by rw [← (h.2.1 j t ht s hs).2, hst]⟩
  obtain ⟨j, t₀, ht₀, h₀⟩ := hP 0 (Or.inl rfl)
  obtain ⟨j', t₁, ht₁, h₁⟩ := hP 1 (Or.inr rfl)
  have hI : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> norm_num
  have hR : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ bandRect := fun t ht => ⟨ht, by norm_num⟩
  -- both ends belong to the same band
  obtain rfl : j' = j := by
    obtain ⟨r, hr, e⟩ : a j' (t₁, 0) ∈ a j '' bandRect := by
      rw [← h.bandSystemSet_eq_image_of_isPreconnected hconn j]
      exact Or.inr (mem_iUnion.2 ⟨j', _, hR t₁ (hI t₁ ht₁), rfl⟩)
    exact (h.1.2.2.2.1 j j' r hr _ (hR t₁ (hI t₁ ht₁)) e).1.symm
  have hc : ContinuousOn (fun t => (a j' (t, 0)).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn ((h.1.2.1 j').continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ => (t, (0 : ℝ))).continuousOn hR)
  have hv : ContinuousOn (fun t => (a j' (t, 0)).1.val 1) (Icc 0 1) :=
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val).comp_continuousOn hc
  obtain ⟨t, ht, hth⟩ : (1 / 2 : ℝ) ∈ (fun t => (a j' (t, 0)).1.val 1) '' Icc 0 1 :=
    isPreconnected_Icc.intermediate_value (hI t₀ ht₀) (hI t₁ ht₁) hv
      (by simp only [h₀, h₁, pt_val_one]; constructor <;> norm_num)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a j' (t, 0) ∈ arcSet tangentX 0 1 (fun u => u) (1 / 10) :=
    fun t ht => he ▸ Or.inr (mem_iUnion.2 ⟨j', _, hR t ht, rfl⟩)
  have hline : (a j' (t, 0)).1 ∈ line := by
    obtain ⟨u, -, hu, -⟩ := hmem t ht
    have hth' : (a j' (t, 0)).1.val 1 = 1 / 2 := hth
    rw [hu, curve, pt_val_one] at hth'
    have hu' : u = 1 / 2 := by linarith
    change (a j' (t, 0)).1.val 0 = 1
    rw [hu, curve, pt_val_zero, hu', tangentX]
    norm_num
  have htI : t ∈ Ioo (0 : ℝ) 1 := by
    have hb : ¬ (t = 0 ∨ t = 1) := fun e => by
      have h1 := (h.1.2.2.2.2.1 j' _ (hR t ht)).2 e
      rw [ModelWithCorners.boundary_of_boundaryless_right] at h1
      have h2 : (a j' (t, 0)).1.val 0 = 1 := hline
      rw [(mem_boundary_iff _).1 h1.1] at h2
      norm_num at h2
    exact ⟨ht.1.lt_of_ne fun e => hb (Or.inl e.symm), ht.2.lt_of_ne fun e => hb (Or.inr e)⟩
  refine ⟨j', t, htI, hline, not_transverse_line_of_eventually_le
    (hc.continuousAt (Icc_mem_nhds htI.1 htI.2)) ?_ hline⟩
  filter_upwards [Icc_mem_nhds htI.1 htI.2] with x hx
  exact val_zero_le_one_of_mem_tangent (hmem x hx)

end Published2.TransverseTangle
