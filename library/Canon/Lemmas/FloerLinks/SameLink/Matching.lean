/-
Two drawings of one link differ by a homeomorphism that respects crossings and over branches.
-/
import Canon.Lemmas.FloerLinks.SameLink.Moves
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.Match

/-!
# Matching crossings

Of the two drawings the placement of one followed by the inverse placement of the other is an
isotopy end that carries diagram onto diagram.  At a crossing the higher of the two points of the
link is on the over segment in both drawings, so near it the over branch goes into the over branch.

## Main results

* `FloerLinks.SameLink.exists_matchesCrossings`: the homeomorphism between two drawings.
-/

open Set Filter Topology AffineMap GlFoam FoamCat
open scoped Manifold

noncomputable section

namespace FloerLinks.SameLink

variable {D D' : DrawnDiagram} {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {k k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- **Two drawings differ by a homeomorphism that respects crossings**, isotopic to the identity
and carrying the one diagram onto the other. -/
theorem exists_matchesCrossings (hd : Draws D L k) (hd' : Draws D' L k') :
    (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = k.trans k'.symm x) ∧
      (k.trans k'.symm) '' diagramSupport D = diagramSupport D' ∧
      ∃ σ, MatchesCrossings D D' (k.trans k'.symm) σ := by
  obtain ⟨ψ, σ, hψ, himg, hσ⟩ := Placement.exists_renumbering hd hd'
  have hg : ∀ x, ψ.toFun 1 x = k.trans k'.symm x := fun x =>
    ((k'.symm_apply_eq).2 (hψ x).symm).symm
  rw [image_congr fun x _ => hg x] at himg
  refine ⟨⟨ψ, hg⟩, himg, σ, fun c s s' hx => ?_⟩
  have hp : Placement.IsCrossPoint D c (point D (D.overEdge c) s) := by
    obtain ⟨rfl, rfl⟩ := eq_params_of_crossesAt hx
    refine ⟨mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (overParam_mem c), rfl⟩, ?_⟩
    rw [show point D (D.overEdge c) (overParam D c) = point D (D.underEdge c) (underParam D c)
      from hx]
    exact mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (underParam_mem c), rfl⟩
  have hp' := hσ c _ hp
  rw [hg] at hp'
  refine ⟨hp'.2, ?_⟩
  obtain ⟨comp, u, H⟩ := DrawingCode.exists_isTracing hd
  obtain ⟨comp', u', H'⟩ := DrawingCode.exists_isTracing hd'
  -- the parameters of the crossing point on the four segments
  obtain ⟨rfl, rfl⟩ := eq_params_of_crossesAt hx
  have hs := overParam_mem c (D := D)
  have hs' := underParam_mem c (D := D)
  have ht := overParam_mem (σ c) (D := D')
  have ht' := underParam_mem (σ c) (D := D')
  have hpt : k.trans k'.symm (point D (D.overEdge c) (overParam D c)) =
      point D' (D'.overEdge (σ c)) (overParam D' (σ c)) :=
    Placement.crossPoint_unique hp' ⟨mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self ht, rfl⟩, by
      rw [point_overParam (σ c)]
      exact mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self ht', rfl⟩⟩
  set x := L (comp (D.overEdge c)) (u (D.overEdge c) (overParam D c))
  set y := L (comp (D.underEdge c)) (u (D.underEdge c) (underParam D c))
  set x' := L (comp' (D'.overEdge (σ c))) (u' (D'.overEdge (σ c)) (overParam D' (σ c)))
  set y' := L (comp' (D'.underEdge (σ c))) (u' (D'.underEdge (σ c)) (underParam D' (σ c)))
  have hyx : y 2 < x 2 := H.over c _ (Ioo_subset_Icc_self hs) _ (Ioo_subset_Icc_self hs') hx
  have hyx' : y' 2 < x' 2 :=
    H'.over (σ c) _ (Ioo_subset_Icc_self ht) _ (Ioo_subset_Icc_self ht') (point_overParam (σ c))
  have ex : planeProj x = k (point D (D.overEdge c) (overParam D c)) :=
    H.proj _ _ (Ioo_subset_Icc_self hs)
  have ey : planeProj x = planeProj y :=
    ex.trans ((congrArg k hx).trans (H.proj _ _ (Ioo_subset_Icc_self hs')).symm)
  have ex' : planeProj x = planeProj x' := by
    rw [ex, H'.proj _ _ (Ioo_subset_Icc_self ht)]
    exact ((congrArg k' hpt.symm).trans (k'.apply_symm_apply _)).symm
  have ey' : planeProj x = planeProj y' := by
    rw [ex', H'.proj _ _ (Ioo_subset_Icc_self ht), H'.proj _ _ (Ioo_subset_Icc_self ht')]
    exact congrArg k' (point_overParam (σ c))
  have hmem : ∀ {i : Fin n} {θ : ℝ}, L i θ ∈ L.carrier := fun {i θ} => mem_iUnion.2 ⟨i, θ, rfl⟩
  have hxy : x ≠ y := fun e => hyx.ne (by rw [e])
  have hover : x = x' := by
    rcases DrawingCode.eq_or_eq_of_double hd.2.1 hmem hmem (z := x') hmem hxy ey ex' with e | e
    · exact e.symm
    exfalso
    rcases DrawingCode.eq_or_eq_of_double hd.2.1 hmem hmem (z := y') hmem hxy ey ey' with e' | e'
    · rw [e, e'] at hyx'
      exact hyx.not_gt hyx'
    · rw [e, e'] at hyx'
      exact lt_irrefl _ hyx'
  -- a parameter on the over segment of the second drawing near the crossing
  have hne := D'.tail_ne_head (D'.overEdge (σ c))
  have hpartner := DrawingCode.eventually_partner H H' hs ht hover
  have hlim : Tendsto (fun r => r - overParam D c) (𝓝 (overParam D c)) (𝓝 0) := by
    simpa using (continuous_sub_right (overParam D c)).tendsto (overParam D c)
  set e' := D'.overEdge (σ c)
  set t := overParam D' (σ c)
  obtain ⟨δ, hδ, hδt⟩ := Metric.isOpen_iff.1 isOpen_Ioo t ht
  have hclose : ∀ᶠ r in 𝓝 (overParam D c),
      dist (k.trans k'.symm (point D (D.overEdge c) r)) (point D' e' t) <
        δ * dist (D'.tail e') (D'.head e') := by
    have hc : Continuous fun r => k.trans k'.symm (point D (D.overEdge c) r) :=
      (k.trans k'.symm).continuous.comp lineMap_continuous
    exact hc.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds
      (by rw [hpt]; exact Metric.mem_ball_self (mul_pos hδ (dist_pos.2 hne))))
  filter_upwards [hlim.eventually hpartner, hclose] with r ⟨a, ha, _⟩ hr
  rw [add_sub_cancel] at ha
  have e : k.trans k'.symm (point D (D.overEdge c) r) = point D' e' (t + a) :=
    (k'.symm_apply_eq).2 ha
  refine mem_segment_iff.2 ⟨t + a, Ioo_subset_Icc_self (hδt ?_), e.symm⟩
  rw [e, point, point, dist_lineMap_lineMap] at hr
  exact Metric.mem_ball.2 (lt_of_mul_lt_mul_right hr dist_nonneg)

end FloerLinks.SameLink
