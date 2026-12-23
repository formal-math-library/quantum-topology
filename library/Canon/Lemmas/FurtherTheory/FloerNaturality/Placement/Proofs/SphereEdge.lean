/-
Diagrams of genus zero have stabilisation edges.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.OneRegion
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.SphereBall
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.SphereSum
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.SumDiagram
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.SphereNeck
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageEdges

/-!
# Stabilisation edges in genus zero

A bend of the surface of a vertex of genus zero is a stabilisation of the vertex, when it lies in a
ball which meets the surface in the unit disc of a coordinate onto the plane. The neck is long and
all discs are constant, so this is an edge to a vertex of genus one.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_stabilisation_of_sphereBend`: the edge of a bend.
* `FurtherTheory.FloerNaturality.Placement.exists_stabilisation_of_genus_eq_zero`: an edge.
-/

open Set Topology Function Metric Filter HeegaardFloer FloerAnalysis
  FloerAnalysis.StabilisationExample FloerTheory.StageEdges
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- **A bend of a vertex of genus zero is a stabilisation** with a long neck and constant discs,
when it lies in a ball that meets the surface in the disc of a coordinate with tori as sums. -/
theorem exists_stabilisation_of_sphereBend
    (hgen : ∀ D : AnalyticDiagram X.orientation, (GenericPaths D).Nonempty)
    (n : FloerVertex X f s) (hn : n.diagram.genus = 0) {V : Set X.carrier}
    {ψ : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin 3))}
    (hB : Grid.IsBendIn n.diagram.upperBodyᶜ V ψ) (hw : X.basepoint ∉ ψ.source)
    {z : OpenPartialHomeomorph n.diagram.Surface ℂ}
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω n.diagram.Surface)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hzw : n.diagram.basepoint ∉ z.symm '' closedBall 0 1)
    (hsum : ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ (e₁ : OpenPartialHomeomorph n.diagram.Surface AngleTorus)
      (e₂ : OpenPartialHomeomorph AngleTorus AngleTorus),
      IsPlumbing z torusCoordinate ε e₁ e₂ ∧ ∀ y, e₂ y = y)
    {c : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin 3))}
    (hcm : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier) (hct : closedBall 0 1 ⊆ c.target)
    (hmem : ∀ x, x ∈ z.symm '' closedBall 0 1 ↔ n.diagram.inclusion x ∈ c.symm '' closedBall 0 1)
    (h0 : ψ.symm 0 ∈ n.diagram.inclusion '' (z.symm '' ball 0 1))
    (hin : ∀ x, n.diagram.inclusion x ∈ ψ.source → ‖ψ (n.diagram.inclusion x)‖ < 71 →
      x ∈ z.symm '' closedBall 0 1)
    (hout : ∀ x ∉ c.symm '' closedBall 0 1, x ∈ V ↔ x ∈ n.diagram.upperBodyᶜ) :
    ∃ (n' : FloerVertex X f s) (K : StabilisationDatum n.diagram n.path) (ε : ℝ)
      (J' : n'.diagram.StructurePath), n'.diagram.upperBody = Vᶜ ∧
      n.diagram.IsAdmissibleFor .minus s ∧ K.IsGeneralPosition s ∧
      IsStretchedStabilisation K ε n'.diagram J' ∧ IsLongNeck K ε s J' ∧ K.chart = z ∧
      ∀ x y φ, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ) J'
        (torus (range ∘ n'.diagram.lower)) (torus (range ∘ n'.diagram.upper)) x y φ,
        ∀ w, u w = x := by
  let D := n.diagram
  have hg : D.genus = 0 := hn
  have hS := FloerTheory.GradingDefect.isOfType_surface D
  have := hS.compactSpace
  have := hS.connectedSpace
  have hsc := D.isDiagram.complexStructure
  have hemp : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun i => absurd i.2 (by omega)⟩
  have hdisj : Disjoint (z.symm '' closedBall 0 1)
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}) := by
    rwa [iUnion_of_empty, iUnion_of_empty, union_empty, empty_union, disjoint_singleton_right]
  have hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
      (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal :=
    fun p ⟨k, _⟩ => hemp.elim k
  have hJ := n.mem_generic.1
  obtain ⟨E, q, α, β, g, hEl, hEu, hg, hq, hl, hu, hgb, hgx, hEb, hconn⟩ :=
    exists_sphereSum D hn hB (n.inclusion_basepoint ▸ hw)
  have hH := hsc.isHeegaardSplitting
  have hH' := E.isDiagram.complexStructure.isHeegaardSplitting
  have hcl : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hct)).isClosed
  have hupp : ∀ x ∉ c.symm '' closedBall 0 1, x ∈ E.upperBody ↔ x ∈ D.upperBody := fun x hx => by
    rw [hEu, mem_compl_iff, hout x hx, mem_compl_iff, not_not]
  have hlow : ∀ x ∉ c.symm '' closedBall 0 1, x ∈ E.lowerBody ↔ x ∈ D.lowerBody := fun x hx => by
    rw [← Grid.closure_compl_snd hH, ← Grid.closure_compl_snd hH', mem_closure_iff_frequently,
      mem_closure_iff_frequently]
    exact frequently_congr <| by
      filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy using not_congr (hupp y hy)
  have hgx' : ∀ x ∉ z.symm '' closedBall 0 1, E.inclusion (g x) = D.inclusion x := fun x hx =>
    hgx x fun hs => not_lt.1 fun hlt => hx (hin x hs hlt)
  have hrig : ∀ p ∈ crossingTuples D, IsRigid p := fun p _ =>
    (isRigid_iff (injective_of_subsingleton p)).2 fun v => ⟨0, Subsingleton.elim _ _⟩
  have hsing : ∀ (A : Set E.Surface) (b : Fin (D.genus + 1 - 1) → Set E.Surface),
      insert A (range b) = {A} := fun A b => by rw [range_eq_empty, insert_empty_eq]
  obtain ⟨ε, D', J', hstr, hsym, h₁, h₂, h₃, h₄, h₅⟩ := (eventually_exists_stretched hzm hz hdisj
    hnear hJ hrig (p := q) (by
      obtain ⟨x, hx, he⟩ := h0
      exact hsc.isEmbedding.injective (he.trans hq.symm) ▸ hx) hg (hl.trans (hsing _ _).symm)
    (hu.trans (hsing _ _).symm) hgb hcm hct
    (Set.ext fun y => ⟨fun ⟨hy, x, hx⟩ => ⟨x, (hmem x).2 (hx ▸ hy), hx⟩,
      fun ⟨x, hx, he⟩ => ⟨he ▸ (hmem x).1 hx, x, he⟩⟩) hgx'
    (fun y hy => by
      by_contra hyK
      obtain ⟨x, hx⟩ : E.inclusion y ∈ range D.inclusion := by
        have hy' := E.isDiagram.complexStructure.range_eq.le (mem_range_self y)
        rw [hsc.range_eq]
        exact ⟨(hlow _ hyK).1 hy'.1, (hupp _ hyK).1 hy'.2⟩
      have hxz : x ∉ z.symm '' closedBall 0 1 := fun h => hyK (hx ▸ (hmem x).1 h)
      exact hy ⟨x, hxz, E.isDiagram.complexStructure.isEmbedding.injective ((hgx' x hxz).trans hx)⟩)
    (Set.ext fun x => and_congr_left fun hx => hlow x hx)
    (Set.ext fun x => and_congr_left fun hx => hupp x hx)).exists
  -- the vertex
  have hcirc : ∀ {k m : ℕ} (a : Fin k → Circle → X.carrier) (b : Fin m → Circle → E.Surface)
      (δ : Circle → E.Surface),
      (range fun i => range (a i)) = (range fun i => range (E.inclusion ∘ b i)) →
      range (range ∘ b) = {range δ} → Manifold3.circleSet a = E.inclusion '' range δ :=
    fun a b δ h h' => by
      have h1 : (fun i => range (E.inclusion ∘ b i)) = image E.inclusion ∘ (range ∘ b) :=
        funext fun i => range_comp _ _
      rw [Manifold3.circleSet, ← sUnion_range, h, h1, range_comp, h', image_singleton,
        sUnion_singleton]
  have hadm' : ∀ f, D'.IsAdmissibleFor f s := fun f => isAdmissibleFor_of_isPreconnected D' (by
    rw [h₁, h₂, ← E.isDiagram.complexStructure.range_eq, hcirc _ _ _ h₃ hl, hcirc _ _ _ h₄ hu,
      ← image_union]
    exact hconn) f s
  have hadm : D.IsAdmissibleFor .minus s := isAdmissibleFor_of_isPreconnected D (by
    rw [Manifold3.circleSet, Manifold3.circleSet, iUnion_of_empty, iUnion_of_empty, union_empty,
      sdiff_empty]
    exact hH.isConnected_inter.isPreconnected) _ s
  obtain ⟨J₁, hJ₁⟩ := hgen D'
  exact ⟨⟨D', J₁, (h₅.trans hEb).trans n.inclusion_basepoint, hadm' f, hJ₁⟩,
    steepDatum hzm hz hdisj hnear hJ, ε, J', h₂.trans hEu, hadm,
    fun _ _ _ _ _ _ _ _ ⟨_, _, k, _⟩ => hemp.elim k, hstr,
    isLongNeck_of_genus_eq_zero hn hzm hz hdisj hnear hJ hsum hstr hsym s, rfl,
    fun _ _ _ _ hu => eq_start_of_genus_eq_zero hn hzm hz hdisj hnear hJ hsum hstr hu⟩

/-- **A vertex of genus zero has a stabilisation** to one of genus one, with a long neck and
constant discs. -/
theorem exists_stabilisation_of_genus_eq_zero
    (hgen : ∀ D : AnalyticDiagram X.orientation, (GenericPaths D).Nonempty)
    (n : FloerVertex X f s) (hn : n.diagram.genus = 0) :
    ∃ (n' : FloerVertex X f s) (K : StabilisationDatum n.diagram n.path) (ε : ℝ)
      (J' : n'.diagram.StructurePath), 0 < n'.diagram.genus ∧
      n.diagram.IsAdmissibleFor .minus s ∧ K.IsGeneralPosition s ∧
      IsStretchedStabilisation K ε n'.diagram J' ∧ IsLongNeck K ε s J' ∧
      ∀ x y φ, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ) J'
        (torus (range ∘ n'.diagram.lower)) (torus (range ∘ n'.diagram.upper)) x y φ,
        ∀ w, u w = x := by
  set D := n.diagram
  have hS := FloerTheory.GradingDefect.isOfType_surface D
  have := hS.compactSpace
  have := hS.connectedSpace
  have hsc := D.isDiagram.complexStructure
  have := SmoothEmbedding.isManifold_real D.Surface
  obtain ⟨z, hzm, hzs, hzt, hsum⟩ := exists_sphereChart (hn ▸ hS) D.basepoint
  have hz : closedBall (0 : ℂ) 1 ⊆ z.target := hzt ▸ subset_univ _
  have hzw : D.basepoint ∉ z.symm '' closedBall 0 1 := by
    rintro ⟨v, hv, he⟩
    exact (hzs ▸ fun h => h rfl : D.basepoint ∉ z.source) (he ▸ z.map_target (hz hv))
  -- the ball
  obtain ⟨hzo, hzo'⟩ := contMDiffOn_omega_and_symm
    ((contMDiffOn_of_mem_maximalAtlas hzm).mdifferentiableOn (by simp))
  obtain ⟨c, hcm, hct, hcz⟩ := exists_planeChart hsc.isHeegaardSplitting hsc.contMDiff
    hsc.isEmbedding hsc.injective_mfderiv hsc.range_eq (Stab.contMDiffOn_real hzo)
    (Stab.contMDiffOn_real hzo') hzt
  have hmem : ∀ x, (D.inclusion x ∈ c.symm '' closedBall 0 1 ↔ x ∈ z.symm '' closedBall 0 1) ∧
      (D.inclusion x ∈ c.symm '' ball 0 1 ↔ x ∈ z.symm '' ball 0 1) := fun x => by
    simp only [c.symm_image_eq_source_inter_preimage (hct ▸ subset_univ _),
      z.symm_image_eq_source_inter_preimage (hzt ▸ subset_univ _), mem_inter_iff, (hcz x).1]
    exact ⟨and_congr_right fun hx => by simp [(hcz x).2 hx],
      and_congr_right fun hx => by simp [(hcz x).2 hx]⟩
  have hF : IsClosed (c.symm '' ball 0 1)ᶜ :=
    (c.symm.isOpen_image_of_subset_source isOpen_ball fun v _ => hct.ge (mem_univ v)).isClosed_compl
  -- a bend in the ball
  obtain ⟨V, ψ, hB, hoff, h0⟩ := Grid.exists_isBendIn hsc.isHeegaardSplitting hsc.contMDiff
    hsc.isEmbedding hsc.injective_mfderiv hsc.range_eq hF (p := z.symm 0)
    fun h => h ((hmem _).2.2 (mem_image_of_mem _ (mem_ball_self one_pos)))
  have hψ : ∀ x ∈ ψ.source, x ∈ c.symm '' ball 0 1 := fun x hx =>
    not_not.1 fun h => disjoint_left.1 hoff hx h
  have hball : ∀ x ∉ c.symm '' closedBall 0 1, x ∉ ψ.source := fun x hx hs =>
    hx (image_mono ball_subset_closedBall (hψ x hs))
  obtain ⟨n', K, ε, J', -, hadm, hpos, hstr, hlong, -, hu⟩ := exists_stabilisation_of_sphereBend
    hgen n hn hB (fun h => hzw ((hmem _).1.1 (n.inclusion_basepoint.symm ▸
      image_mono ball_subset_closedBall (hψ _ h)))) hzm hz hzw hsum hcm (hct ▸ subset_univ _)
    (fun x => (hmem x).1.symm) (by
      obtain ⟨x, hx⟩ := hsc.range_eq.ge h0
      exact ⟨x, (hmem x).2.1 (hx.symm ▸ hψ _ (ψ.map_target (hB.mem_target 0))), hx⟩)
    (fun x hx _ => (hmem x).1.1 (image_mono ball_subset_closedBall (hψ _ hx)))
    fun x hx => hB.mem_iff_out x (hball x hx)
  exact ⟨n', K, ε, J', hstr.1 ▸ Nat.succ_pos _, hadm, hpos, hstr, hlong, hu⟩

end FurtherTheory.FloerNaturality.Placement

end
