/-
A bend of the surface of a diagram is a stretched stabilisation.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.SumDiagram
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.SurfaceSteps
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.StageSurface

/-!
# Bends as stretched stabilisations

Let a stage be stabilised inside a ball, and let a diagram over the stage have a holomorphic disc in
the ball. Then the connected sums with a torus at the centre of the disc lie, for long necks, in the
manifold as diagrams over the stabilised stage.

## Main results

* `FurtherTheory.FloerNaturality.Placement.isSide_of_isOver`: the side of a diagram.
* `FurtherTheory.FloerNaturality.Placement.eventually_exists_over`: the sums.
-/

open Set Topology Function Metric Filter HeegaardFloer FloerAnalysis FloerTheory.StageEdges
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

variable {X : BasedThreeManifold} {A B : MOV.Stage X.toClosed}
  {D E : AnalyticDiagram X.orientation}

/-- The body of a stage under a diagram is a side. -/
theorem isSide_of_isOver (hA : A.IsOver D) : MOV.IsSide A.side := by
  have h := hA.isDiagramOverStage
  obtain ⟨B, hside, hB, -⟩ := exists_stage_isDiagramOverStage (M := X.toClosed) D h.genus_pos
  exact compl_injective (h.2.2.1.symm.trans hB.2.2.1) ▸ hside

/-- The surface of a diagram lies between the bodies of the stage. -/
theorem mem_range_inclusion_iff (hA : A.IsOver D) (x : X.carrier) :
    x ∈ range D.inclusion ↔ x ∈ closure A.side ∧ x ∉ A.side := by
  rw [D.isDiagram.complexStructure.range_eq, hA.lowerBody_eq, hA.upperBody_eq]
  rfl

/-- **Stretched stabilisations over a stage.** -/
theorem eventually_exists_over {z : OpenPartialHomeomorph D.Surface ℂ}
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hdisj : Disjoint (z.symm '' closedBall 0 1)
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}))
    (hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
      (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal)
    {J : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hrig : ∀ q ∈ crossingTuples D, IsRigid q) (hA : A.IsOver D) (hB : B.IsOver E)
    {q : A.diagram.Surface} {f : OpenPartialHomeomorph A.diagram.Surface B.diagram.Surface}
    (hf : A.diagram.IsStabilisationMap B.diagram q f)
    (hw : range B.diagram.w = f '' range A.diagram.w)
    {c : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin 3))}
    (hcm : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier) (hc : closedBall 0 1 ⊆ c.target)
    (hq : A.map q ∈ D.inclusion '' (z.symm '' ball 0 1))
    (hmem : ∀ x, x ∈ z.symm '' closedBall 0 1 ↔ D.inclusion x ∈ c.symm '' closedBall 0 1)
    (hmap : ∀ x, A.map x ∉ c.symm '' closedBall 0 1 → B.map (f x) = A.map x)
    (hside : ∀ x ∉ c.symm '' closedBall 0 1, x ∈ B.side ↔ x ∈ A.side) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (D' : AnalyticDiagram X.orientation) (J' : D'.StructurePath),
      IsStretchedStabilisation (steepDatum hzm hz hdisj hnear hJ) ε D' J' ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D'.nearDiagonal D'.metric J' ∧
      B.IsOver D' := by
  have hgA := hA.isDiagramOverStage.genus_pos
  have hgB := hB.isDiagramOverStage.genus_pos
  obtain ⟨e, ⟨heo, hel, heu, hew⟩, he⟩ := hA.isDiagramOverStage.exists_pointedDiffeomorphism
    (isSide_of_isOver hA) (by omega)
  obtain ⟨e', ⟨heo', hel', heu', hew'⟩, he'⟩ := hB.isDiagramOverStage.exists_pointedDiffeomorphism
    (isSide_of_isOver hB) (by omega)
  obtain ⟨a, b, k, -, hab, hsrc, htgt, hfs, hfs', hor, hfl, hfu⟩ := hf
  have ht : IsTorusSum q (B.diagram.lower a) (B.diagram.upper b) f :=
    ⟨B.diagram.lower_isSmoothEmbedding a, B.diagram.upper_isSmoothEmbedding b, ⟨k, hab⟩,
      B.diagram.transverse a b, hsrc, htgt, hfs, hfs', hor⟩
  have ht' := (ht.diffeomorph_trans e heo (e.apply_symm_apply q)).trans_diffeomorph e'.symm
    fun x _ => BP.det_mfderiv_symm_pos e' (fun x => heo' x (mem_univ x)) x
  set F := (e.toHomeomorph.toOpenPartialHomeomorph ≫ₕ f) ≫ₕ
    e'.symm.toHomeomorph.toOpenPartialHomeomorph
  have hF : ∀ x, F x = e'.symm (f (e x)) := fun x => rfl
  have hFe : ∀ x, E.inclusion (F x) = B.map (f (e x)) := fun x => by
    rw [← he', hF, e'.apply_symm_apply]
  -- outside the ball nothing has changed
  set K := c.symm '' closedBall 0 1
  have hK : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (c.continuousOn_symm.mono hc)).isClosed
  have hcl : ∀ x ∉ K, x ∈ closure B.side ↔ x ∈ closure A.side := fun x hx => by
    rw [mem_closure_iff_frequently, mem_closure_iff_frequently]
    refine frequently_congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using hside y hy
  have hrange : ∀ x ∉ K, x ∈ range E.inclusion ↔ x ∈ range D.inclusion := fun x hx => by
    rw [mem_range_inclusion_iff hA, mem_range_inclusion_iff hB, hcl x hx, hside x hx]
  have hfc : ∀ x ∉ z.symm '' closedBall 0 1, E.inclusion (F x) = D.inclusion x := fun x hx => by
    rw [hFe, ← he]
    refine hmap _ ?_
    rw [he]
    exact fun h => hx ((hmem x).2 h)
  have hEi := E.isDiagram.complexStructure.isEmbedding.injective
  -- the circles
  have hcirc : ∀ {m n m' n' : ℕ} (c : Fin n → Circle → D.Surface)
      (c₁ : Fin m → Circle → A.diagram.Surface) (c' : Fin n' → Circle → E.Surface)
      (c₁' : Fin m' → Circle → B.diagram.Surface) (δ : Circle → B.diagram.Surface),
      (range fun i => range (e ∘ c i)) = range (range ∘ c₁) →
      (range fun i => range (e' ∘ c' i)) = range (range ∘ c₁') →
      range (range ∘ c₁') = insert (range δ) (range fun i => range (f ∘ c₁ i)) →
      range (range ∘ c') = insert (range (e'.symm ∘ δ)) (range fun i => F '' range (c i)) :=
    fun c c₁ c' c₁' δ h1 h2 h3 => by
    have h4 : range ∘ c' = image e'.symm ∘ fun i => range (e' ∘ c' i) := funext fun i =>
      ((range_comp e'.symm (e' ∘ c' i)).symm.trans
        (congrArg range (funext fun t => e'.symm_apply_apply _))).symm
    have h5 : (fun i => range (f ∘ c₁ i)) = image f ∘ (range ∘ c₁) := funext fun i => range_comp _ _
    have h6 : (fun i => F '' range (c i)) = image e'.symm ∘ image f ∘ fun i => range (e ∘ c i) :=
      funext fun i => by
        rw [comp_apply, comp_apply, range_comp, image_image, image_image]
        rfl
    rw [h4, range_comp, h2, h3, image_insert_eq, h5, range_comp, ← h1, ← range_comp, ← range_comp,
      ← range_comp, h6]
  have hbase : F D.basepoint = E.basepoint := by
    obtain ⟨_, ⟨_, rfl⟩, hm⟩ : f (e D.basepoint) ∈ e' '' range fun _ : Fin 1 => E.basepoint :=
      hew'.ge (hw.ge (mem_image_of_mem f (hew.le (mem_image_of_mem e (mem_range_self 0)))))
    exact (congrArg e'.symm hm.symm).trans (e'.symm_apply_apply _)
  have hp : e.symm q ∈ z.symm '' ball 0 1 := by
    obtain ⟨y, hy, hyq⟩ := hq
    have : e y = q := A.placed.isEmbedding.injective ((he y).trans hyq)
    rw [← this]
    exact (e.symm_apply_apply y).symm ▸ hy
  have hcD : K ∩ range D.inclusion = D.inclusion '' (z.symm '' closedBall 0 1) := by
    ext x
    constructor
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, (hmem y).2 hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hmem y).1 hy, mem_range_self y⟩
  have hcE : ∀ y ∉ F '' (z.symm '' closedBall 0 1)ᶜ, E.inclusion y ∈ K := fun y hy => by
    by_contra hyK
    obtain ⟨x, hx⟩ := (hrange _ hyK).1 (mem_range_self y)
    have hxK : x ∉ z.symm '' closedBall 0 1 := fun h => hyK (hx ▸ (hmem x).1 h)
    exact hy ⟨x, hxK, hEi ((hfc x hxK).trans hx)⟩
  have hL : E.lowerBody \ K = D.lowerBody \ K := by
    rw [hA.lowerBody_eq, hB.lowerBody_eq]
    exact Set.ext fun x => and_congr_left (hcl x)
  have hU : E.upperBody \ K = D.upperBody \ K := by
    rw [hA.upperBody_eq, hB.upperBody_eq]
    exact Set.ext fun x => and_congr_left fun hx => not_congr (hside x hx)
  filter_upwards [eventually_exists_stretched hzm hz hdisj hnear hJ hrig hp ht'
    (hcirc D.lower A.diagram.lower E.lower B.diagram.lower (B.diagram.lower a) hel hel' hfl)
    (hcirc D.upper A.diagram.upper E.upper B.diagram.upper (B.diagram.upper b) heu heu' hfu)
    hbase hcm hc hcD hfc hcE hL hU] with ε hε
  obtain ⟨D', J', h1, h2, h3, h4, h5, h6, h7⟩ := hε
  exact ⟨D', J', h1, h2, h3.trans hB.lowerBody_eq, h4.trans hB.upperBody_eq, h5.trans hB.lower_eq,
    h6.trans hB.upper_eq, hB.basepoint_eq.trans (congrArg singleton h7.symm)⟩

end FurtherTheory.FloerNaturality.Placement

end
