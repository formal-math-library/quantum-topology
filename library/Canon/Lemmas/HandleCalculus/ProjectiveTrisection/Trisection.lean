/-
The trisection of genus one of the complex projective plane.
-/
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.DiagramOf
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Faces
import Canon.Lemmas.HandleCalculus.Trisection.OfDiagram

/-!
# The trisection of genus one of the projective plane

The regions of the projective plane in which one homogeneous coordinate is the largest are balls,
and any two of them meet in the smooth solid torus of the points `[1 : a : b]` with `|a| = 1` and
`|b| ≤ 1`.  So they are a trisection of genus one with parameters zero.

* `HandleCalculus.ProjectiveTrisection.isTrisection_piece`.
-/

open Set Metric Function Topology
open scoped Real ContDiff Manifold
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane (chartInv vec vec_self vec_succAbove)
open HandleCalculus.Stabilising (E3 ringSq discCoord circleCoord torusPoint torusDomain)

noncomputable section

namespace HandleCalculus.ProjectiveTrisection

/-- The order in which the chart of a region lists the two coordinates. -/
def chartOrder (c : Fin 3) : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
  if c = 2 then ContinuousLinearEquiv.prodComm ℝ ℂ ℂ else ContinuousLinearEquiv.refl ℝ _

/-- The points of a region in its chart. -/
theorem piecePoint_eq_chartInv (c : Fin 3) (x : ℂ × ℂ) :
    piecePoint c x = chartInv (-c) (toR4 (chartOrder c x)) := by
  refine congrArg Kirby.ProjectivePlane.mk (Subtype.ext (funext ?_))
  change ∀ l, pieceVec c x l = vec (-c) (toR4.symm (toR4 (chartOrder c x))) l
  rw [ContinuousLinearEquiv.symm_apply_apply, forall_index c]
  obtain ⟨h0, h1, h2⟩ := pieceVec_apply c x
  rw [h0, h1, h2, vec_self]
  refine ⟨rfl, ?_⟩
  by_cases hc : c = 2
  · subst hc
    rw [chartOrder, if_pos rfl, show (-2 : Fin 3) + 1 = (-2 : Fin 3).succAbove 1 from rfl,
      show (-2 : Fin 3) + 2 = (-2 : Fin 3).succAbove 0 from rfl, vec_succAbove, vec_succAbove]
    exact ⟨rfl, rfl⟩
  · rw [chartOrder, if_neg hc]
    obtain ⟨e1, e2⟩ := (by decide : ∀ c : Fin 3, c ≠ 2 →
      -c + 1 = (-c).succAbove 0 ∧ -c + 2 = (-c).succAbove 1) c hc
    rw [e1, e2, vec_succAbove, vec_succAbove]
    exact ⟨rfl, rfl⟩

/-- The common part of two regions, read from the solid torus. -/
def smoothFace (c : Fin 3) (q : E3) : ProjectivePlane :=
  piecePoint c (circleCoord q, discCoord q)

/-- The face in the chart of a region. -/
def faceCoord (c : Fin 3) (q : E3) : EuclideanSpace ℝ (Fin 4) :=
  toR4 (chartOrder c (circleCoord q, discCoord q))

/-- The face in its chart is smooth. -/
theorem contDiffAt_faceCoord (c : Fin 3) {q : E3} (hq : q ∈ torusDomain) :
    ContDiffAt ℝ ∞ (faceCoord c) q :=
  ((toR4.contDiff.comp (chartOrder c).contDiff).contDiffAt).comp q
    ((Stabilising.contDiffAt_circleCoord hq.1).prodMk Stabilising.contDiff_discCoord.contDiffAt)

/-- The face in its chart is an immersion. -/
theorem injective_fderiv_faceCoord (c : Fin 3) {q : E3} (hq : q ∈ torusDomain) :
    Injective (fderiv ℝ (faceCoord c) q) := by
  let g : EuclideanSpace ℝ (Fin 4) → E3 := fun x =>
    torusPoint ((chartOrder c).symm (toR4.symm x)).2 ((chartOrder c).symm (toR4.symm x)).1
  have hgf : ∀ q : E3, (chartOrder c).symm (toR4.symm (faceCoord c q)) =
      (circleCoord q, discCoord q) := fun q => by simp [faceCoord]
  have hg : DifferentiableAt ℝ g (faceCoord c q) := by
    have h1 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) =>
        (((chartOrder c).symm (toR4.symm x)).2, ((chartOrder c).symm (toR4.symm x)).1))
        (faceCoord c q) := by fun_prop
    refine (ContDiffAt.comp (g := fun q : ℂ × ℂ => torusPoint q.1 q.2) (faceCoord c q)
      (Stabilising.contDiffAt_torusPoint ?_ ?_) h1).differentiableAt (by simp)
    · rw [hgf]
      simp [discCoord]
      linarith [hq.1]
    · rw [hgf]
      exact norm_ne_zero_iff.1 (by rw [Stabilising.norm_circleCoord hq.1]; exact one_ne_zero)
  have hid : g ∘ faceCoord c =ᶠ[𝓝 q] id := by
    filter_upwards [Stabilising.isOpen_torusDomain.mem_nhds hq] with y hy
    have h := Stabilising.torusPoint_coords hy.1 one_pos
    rw [one_smul] at h
    simp only [comp_apply, g, hgf, h, id]
  have hc := fderiv_comp q hg ((contDiffAt_faceCoord c hq).differentiableAt (by simp))
  rw [hid.fderiv_eq, fderiv_id] at hc
  exact fun v w hvw => (DFunLike.congr_fun hc v).trans ((congrArg _ hvw).trans
    (DFunLike.congr_fun hc w).symm)

/-- The points of the solid torus with given coordinates. -/
theorem smoothFace_torusPoint (c : Fin 3) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ ≤ 1) :
    discCoord (torusPoint b a) = b ∧ smoothFace c (torusPoint b a) = piecePoint c (a, b) := by
  obtain ⟨-, h2, h3⟩ := Stabilising.coords_torusPoint (Stabilising.re_pos_of_norm_le hb)
    (norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero))
  rw [ha, inv_one, one_smul] at h3
  exact ⟨h2, by rw [smoothFace, h2, h3]⟩

/-- **The faces** are smooth solid tori bounded by the common part of the regions. -/
theorem exists_smoothFace (c : Fin 3) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) → ProjectivePlane) (U : Set (EuclideanSpace ℝ (Fin 3))),
      IsOpen U ∧ Manifold3.smoothHandlebody 1 ⊆ U ∧ ContMDiffOn (𝓡 3) (𝓡 4) ∞ h U ∧
      (∀ x ∈ Manifold3.smoothHandlebody 1, Injective (mfderiv (𝓡 3) (𝓡 4) h x)) ∧
      InjOn h (Manifold3.smoothHandlebody 1) ∧
      h '' Manifold3.smoothHandlebody 1 = piece (c + 2) ∩ piece c ∧
      h '' frontier (Manifold3.smoothHandlebody 1) = ⋂ c', piece c' := by
  have hsub := Stabilising.smoothHandlebody_one_subset
  have he : smoothFace c = chartInv (-c) ∘ faceCoord c := funext fun q =>
    piecePoint_eq_chartInv c _
  have hl := isLocalDiffeomorph_chartInv (-c)
  have hiff : ∀ {q : E3}, q ∈ torusDomain →
      (smoothFace c q ∈ piece c ↔ ‖discCoord q‖ ≤ 1) ∧
      (smoothFace c q ∈ piece (c + 1) ↔ 1 ≤ ‖discCoord q‖) ∧
      (smoothFace c q ∈ piece (c + 2) ↔ ‖discCoord q‖ ≤ 1) := fun {q} hq => by
    have h := piecePoint_mem_piece_iff c (circleCoord q, discCoord q)
    simpa only [smoothFace, Stabilising.norm_circleCoord hq.1, le_refl, true_and, and_self] using h
  refine ⟨smoothFace c, torusDomain, Stabilising.isOpen_torusDomain, hsub, fun q hq => ?_,
    fun q hq => ?_, fun q hq q' hq' h => ?_, ?_, ?_⟩
  · rw [he]
    exact ((hl _).contMDiffAt.comp q (contDiffAt_faceCoord c hq).contMDiffAt).contMDiffWithinAt
  · rw [he, mfderiv_comp q ((hl _).contMDiffAt.mdifferentiableAt (by simp))
      ((contDiffAt_faceCoord c (hsub hq)).contMDiffAt.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    exact ((hl (faceCoord c q)).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (injective_fderiv_faceCoord c (hsub hq))
  · have h1 := injective_piecePoint c h
    have e := Stabilising.torusPoint_coords (hsub hq).1 one_pos
    have e' := Stabilising.torusPoint_coords (hsub hq').1 one_pos
    rw [← e, ← e', show discCoord q = discCoord q' from congrArg Prod.snd h1,
      show circleCoord q = circleCoord q' from congrArg Prod.fst h1]
  · refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨q, hq, rfl⟩
      have h := (Stabilising.mem_smoothHandlebody_one_iff q).1 hq
      exact ⟨(hiff (hsub hq)).2.2.2 h, (hiff (hsub hq)).1.2 h⟩
    · obtain ⟨x, -, rfl⟩ := (piece_eq_image c).le hp.2
      obtain ⟨h0, -, h2⟩ := piecePoint_mem_piece_iff c x
      obtain ⟨h3, h4⟩ := smoothFace_torusPoint c (le_antisymm (h0.1 hp.2).1 (h2.1 hp.1).1)
        (h0.1 hp.2).2
      exact ⟨_, (Stabilising.mem_smoothHandlebody_one_iff _).2 (h3.symm ▸ (h0.1 hp.2).2), h4⟩
  · refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨q, hq, rfl⟩
      have h := (Stabilising.mem_frontier_smoothHandlebody_one_iff q).1 hq
      have hq' := hsub ((Stabilising.mem_smoothHandlebody_one_iff q).2 h.le)
      refine mem_iInter.2 fun c' => ?_
      obtain rfl | rfl | rfl := (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2) c c'
      exacts [(hiff hq').1.2 h.le, (hiff hq').2.1.2 h.ge, (hiff hq').2.2.2 h.le]
    · rw [mem_iInter] at hp
      obtain ⟨x, -, rfl⟩ := (piece_eq_image c).le (hp c)
      obtain ⟨h0, h1, h2⟩ := piecePoint_mem_piece_iff c x
      obtain ⟨h3, h4⟩ := smoothFace_torusPoint c
        (le_antisymm (h0.1 (hp c)).1 (h2.1 (hp (c + 2))).1) (h0.1 (hp c)).2
      exact ⟨_, (Stabilising.mem_frontier_smoothHandlebody_one_iff _).2
        (h3.symm ▸ le_antisymm (h0.1 (hp c)).2 (h1.1 (hp (c + 1))).1), h4⟩

/-- **The projective plane has a trisection of genus one** with parameters zero. -/
theorem isTrisection_piece : IsTrisection 1 0 piece where
  iUnion_eq := iUnion_piece
  piece c := isSectorTube_tube.exists_piece (exists_piece_clause c)
  inter := exists_smoothFace

end HandleCalculus.ProjectiveTrisection

end
