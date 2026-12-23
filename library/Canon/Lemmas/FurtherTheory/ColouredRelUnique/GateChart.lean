/-
Coordinates of the open cells and of the gates of a banded graph.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.CellChart
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Walk
import Canon.Lemmas.Skein.StripGraph.EndChart
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coordinates at the cells and at the gates

The open cells are smooth planes, and at a marked point on an end of a strip there are coordinates
with values in all of `ℂ` in which the open strip is the left half plane and the open disc of the
vertex the right one.

## Main results

* `FurtherTheory.ColouredRelUnique.openCell_strip`, `FurtherTheory.ColouredRelUnique.openCell_disc`.
* `FurtherTheory.ColouredRelUnique.exists_openCellChart`,
  `FurtherTheory.ColouredRelUnique.exists_gateChart`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Skein OpenPartialHomeomorph

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]

/-- The interior of a closed cell is its open cell. -/
theorem interior_image_closedBall {φ : ℂ → F} (hφ : ContinuousOn φ (closedBall 0 1))
    (hinj : InjOn φ (closedBall 0 1)) :
    interior (φ '' closedBall 0 1) = φ '' ball 0 1 :=
  (subset_image_ball_of_isOpen hφ hinj isOpen_interior interior_subset).antisymm
    (interior_maximal (image_mono ball_subset_closedBall) (isOpen_image_ball hφ hinj))

variable {nV nE : ℕ} {G : StripGraph F nV nE}

/-- The open strip. -/
theorem openCell_strip (e : Fin nE) :
    openCell G (.inr e) = G.strip e '' (Ioo 0 1 ×ˢ Ioo (-1) 1) := by
  obtain ⟨φ, hφ, hinj, him, himo⟩ := G.exists_strip_param e
  rw [openCell, Sum.elim_inr, ← him, interior_image_closedBall hφ hinj, himo]

/-- The open disc. -/
theorem openCell_disc {φ : ℂ → F} {v : Fin nV} (hφ : ContinuousOn φ (closedBall 0 1))
    (hinj : InjOn φ (closedBall 0 1)) (him : φ '' closedBall 0 1 = G.disc v) :
    openCell G (.inl v) = φ '' ball 0 1 := by
  rw [openCell, Sum.elim_inl, ← him, interior_image_closedBall hφ hinj]

omit [T2Space F] in
/-- The open cells of the pointed surface lie in its interior. -/
theorem openCell_subset_interior {c : Fin nV ⊕ Fin nE}
    (hc : ∀ v, c = .inl v → (G.halfEdges v).card ≠ 1) :
    openCell G c ⊆ interior G.pointSurface := by
  refine interior_mono ?_
  rcases c with v | e
  · exact fun x hx => .inl (mem_iUnion₂.2 ⟨v, hc v rfl, hx⟩)
  · exact fun x hx => .inr (mem_iUnion.2 ⟨e, hx⟩)

/-- The marked points lie in no open cell. -/
theorem endPoint_notMem_openCell (colour : Fin nE → ℕ) (e : Fin nE) (b : Bool)
    (k : Fin (colour e)) (c : Fin nV ⊕ Fin nE) : G.endPoint colour e b k ∉ openCell G c := by
  intro h
  rcases c with v | e'
  · obtain ⟨φ, hφ, hinj, him, hd⟩ := G.exists_disc_param v
    rw [openCell_disc hφ hinj him] at h
    exact Set.disjoint_left.1 (hd e) h (G.endPoint_mem_strip colour e b k)
  · rw [openCell_strip] at h
    obtain ⟨q, hq, he⟩ := h
    obtain ⟨-, h2⟩ := G.strip_injective e' e q ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
      _ ⟨by cases b <;> simp, Ioo_subset_Icc_self (cableCentre_mem_Ioo k)⟩ he
    have := hq.1
    rw [h2] at this
    cases b <;> simp at this

variable [IsManifold (𝓡 2) ∞ F]

/-- An open cell is a plane. -/
theorem exists_openCellChart (c : Fin nV ⊕ Fin nE) :
    ∃ ψ : OpenPartialHomeomorph F ℂ, ψ.source = openCell G c ∧ ψ.target = univ ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ.symm univ := by
  rcases c with v | e
  · obtain ⟨φ, hφ, hinj, him, -⟩ := G.exists_disc_param v
    rw [openCell_disc hφ hinj him]
    exact exists_cellChart hφ hinj
  · obtain ⟨φ, hφ, hinj, -, himo⟩ := G.exists_strip_param e
    rw [openCell_strip, ← himo]
    exact exists_cellChart hφ hinj

/-- **Coordinates at a gate.** -/
theorem exists_gateChart (colour : Fin nE → ℕ) (e : Fin nE) (b : Bool) (k : Fin (colour e)) :
    ∃ E : OpenPartialHomeomorph F ℂ, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E E.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E.symm univ ∧ E.target = univ ∧
      G.endPoint colour e b k ∈ E.source ∧ E (G.endPoint colour e b k) = 0 ∧
      (∀ x ∈ E.source, (x ∈ openCell G (.inr e) ↔ (E x).re < 0) ∧
        (x ∈ openCell G (.inl (G.ends e b)) ↔ 0 < (E x).re)) ∧
      ((G.halfEdges (G.ends e b)).card ≠ 1 → E.source ⊆ interior G.pointSurface) := by
  obtain ⟨φ, hφ, hinj, him, hd⟩ := G.exists_disc_param (G.ends e b)
  obtain ⟨E₀, hE, hE', h0, hp, hside⟩ :=
    G.exists_endChart e b hφ hinj him hd (cableCentre_mem_Ioo k)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 E₀.open_target 0 h0
  let u := univBall (0 : ℂ) r
  have hut : u.target = ball 0 r := univBall_target _ hr
  have hus : u.source = univ := univBall_source _ _
  let E : OpenPartialHomeomorph F ℂ := E₀.trans u.symm
  have hsrc : ∀ x, x ∈ E.source ↔ x ∈ E₀.source ∧ E₀ x ∈ ball 0 r := fun x => by
    simp only [E, trans_source, symm_source, hut, mem_inter_iff, mem_preimage]
  have htgt : E.target = univ := by
    ext z
    simp only [E, trans_target, symm_target, hus, mem_inter_iff, mem_preimage, mem_univ, true_and,
      iff_true, symm_symm]
    exact hball (hut ▸ u.map_source (hus ▸ mem_univ z))
  have hsign : ∀ z : ℂ, ∃ l : ℝ, 0 < l ∧ u z = l • z := fun z => by
    refine ⟨r * (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹,
      mul_pos hr (inv_pos.2 (Real.sqrt_pos.2 (by positivity))), ?_⟩
    simp [u, univBall, hr, univUnitBall_apply, unitBallBall]
    ring
  have hre : ∀ x ∈ E.source, ∃ l : ℝ, 0 < l ∧ (E₀ x).re = l * (E x).re := by
    intro x hx
    obtain ⟨hx0, hxb⟩ := (hsrc x).1 hx
    obtain ⟨l, hl, he⟩ := hsign (E x)
    have : u (E x) = E₀ x := u.right_inv (hut ▸ hxb)
    rw [this] at he
    exact ⟨l, hl, by rw [he]; simp⟩
  have hpd : G.endPoint colour e b k ∈ E₀.source := by
    rw [show G.endPoint colour e b k = E₀.symm 0 from hp.symm]
    exact E₀.map_target h0
  have hp0 : E₀ (G.endPoint colour e b k) = 0 := by
    rw [show G.endPoint colour e b k = E₀.symm 0 from hp.symm, E₀.right_inv h0]
  have hpE : G.endPoint colour e b k ∈ E.source :=
    (hsrc _).2 ⟨hpd, by rw [hp0]; exact mem_ball_self hr⟩
  have hhalf : ∀ x ∈ E.source, (x ∈ openCell G (.inr e) ↔ (E x).re < 0) ∧
      (x ∈ openCell G (.inl (G.ends e b)) ↔ 0 < (E x).re) := by
    intro x hx
    obtain ⟨hx0, -⟩ := (hsrc x).1 hx
    obtain ⟨l, hl, he⟩ := hre x hx
    have h := hside _ (E₀.map_source hx0)
    rw [E₀.left_inv hx0, he] at h
    rw [openCell_strip, openCell_disc hφ hinj him]
    exact ⟨h.1.trans ⟨fun h => neg_of_mul_neg_right h hl.le, fun h => mul_neg_of_pos_of_neg hl h⟩,
      h.2.trans ⟨fun h => pos_of_mul_pos_right h hl.le, fun h => mul_pos hl h⟩⟩
  refine ⟨E, ?_, ?_, htgt, hpE, ?_, hhalf, fun hv => interior_maximal ?_ E.open_source⟩
  · exact ((contDiffOn_univBall_symm (c := (0 : ℂ)) (r := r) (n := ⊤)).contMDiffOn).comp
      (hE.mono fun x hx => ((hsrc x).1 hx).1) fun x hx => ((hsrc x).1 hx).2
  · exact hE'.comp ((contDiff_univBall (c := (0 : ℂ)) (r := r) (n := ⊤)).contMDiff.contMDiffOn)
      fun z _ => hball (hut ▸ u.map_source (hus ▸ mem_univ z))
  · show u.symm (E₀ _) = 0
    rw [hp0]
    exact univBall_symm_apply_center _ _
  · intro x hx
    rcases lt_trichotomy (E x).re 0 with h | h | h
    · exact .inr (mem_iUnion.2 ⟨e, interior_subset (((hhalf x hx).1).2 h)⟩)
    · -- on the middle line the point is a limit of points of the disc
      have hcl : IsClosed (G.disc (G.ends e b)) :=
        him ▸ ((isCompact_closedBall _ _).image_of_continuousOn hφ).isClosed
      refine .inl (mem_iUnion₂.2 ⟨_, hv, hcl.mem_of_tendsto
        (f := fun s : ℝ => E.symm (E x + s)) (b := 𝓝[>] (0 : ℝ)) ?_ ?_⟩)
      · have hc : ContinuousAt (fun s : ℝ => E.symm (E x + s)) 0 := by
          refine ContinuousAt.comp ?_ (by fun_prop)
          exact E.continuousAt_symm (htgt ▸ mem_univ _)
        have := hc.tendsto
        simp only [Complex.ofReal_zero, add_zero, E.left_inv hx] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        have hm : E.symm (E x + s) ∈ E.source := E.map_target (htgt ▸ mem_univ _)
        refine interior_subset (((hhalf _ hm).2).2 ?_)
        rw [E.right_inv (htgt ▸ mem_univ _)]
        simpa [h] using hs
    · exact .inl (mem_iUnion₂.2 ⟨_, hv, interior_subset (((hhalf x hx).2).2 h)⟩)

end FurtherTheory.ColouredRelUnique
