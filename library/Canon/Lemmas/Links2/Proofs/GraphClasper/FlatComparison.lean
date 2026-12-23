/-
A flat graph clasper and a clasper in space with the same incidences and twists.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.Carried
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Lemmas.Clasper.AtlasCompare
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.RootedSlab.BallChart
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Links2.Proofs.GraphClasper.Image
import Canon.Lemmas.Links2.Proofs.GraphClasper.Surgery

/-!
# Comparison with a flat graph clasper

Two graph claspers with the same incidences and twists have neighbourhoods that correspond under a
diffeomorphism.  If one of them is flat and its charts cover a star-shaped slab, this diffeomorphism
extends from a compact part of the slab to the whole space.

## Main result

* `Published2.Links.GraphClasper.exists_diffeomorph_of_isAtlas`: the diffeomorphism of the space.
* `Published2.Links.GraphClasper.exists_isCarriedLink_of_isAtlas`: it carries the framed link of the
  flat clasper onto that of a clasper of the proofs. -/

open Clasper Set Function
open Canon.ClasperCharts (Space3)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.GraphClasper

variable {nl nd nn ne : ℕ} {leaf₀ : Fin nl → Set (ℝ × ℂ)} {diskLeaf₀ : Fin nd → Set (ℝ × ℂ)}
  {node₀ : Fin nn → Set (ℝ × ℂ)} {edge₀ : Fin ne → Set (ℝ × ℂ)} {leaf : Fin nl → Set Space3}
  {diskLeaf : Fin nd → Set Space3} {node : Fin nn → Set Space3} {edge : Fin ne → Set Space3}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ₀ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → ℝ × ℂ} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → Space3}
  {γ₀ : Set (ℝ × ℂ)} {γ : Set Space3}

/-- **A clasper in space looks like the flat clasper with the same incidences and twists.**  Let the
charts `χ₀` of a flat clasper cover the slab of heights less than `1` over a star-shaped open set
`U` of the plane.  For a compact part `A` of `U` and a height `r < 1` some orientation-preserving
diffeomorphism of the space carries the flat clasper, as far as it lies over `A` in heights at most
`r`, to the clasper with the charts `χ`. -/
theorem exists_diffeomorph_of_isAtlas
    (h₀ : IsAtlas stdOr γ₀ leaf₀ diskLeaf₀ node₀ edge₀ ends twist χ₀)
    (h : IsAtlas (Manifold.Orientation.euclidean 3) γ leaf diskLeaf node edge ends twist χ)
    {U A : Set ℂ} {c₀ : ℂ} (hU : IsOpen U) (hstar : StarConvex ℝ c₀ U) (hc₀ : c₀ ∈ U)
    (hcov : Ioo (-1 : ℝ) 1 ×ˢ U ⊆ ⋃ c, χ₀ c '' chartDomain c) (hA : IsCompact A) (hAU : A ⊆ U)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ Φ : Space3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space3,
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) Φ ∧
      ∀ c, ∀ p ∈ chartDomain c, χ₀ c p ∈ Icc (-r) r ×ˢ A →
        Φ (modelToEuclidean (χ₀ c p)) = χ c p := by
  obtain ⟨J, hJ, hJinj, hJsm, hJor⟩ := h₀.exists_comparison h
  obtain ⟨j, τ, R, hj, hjinj, hjor, hjJ, -, hRA, hτ⟩ :=
    exists_ballChart_eqOn (o := Manifold.Orientation.euclidean 3) (j := J) hr hr1 hU hstar hc₀
      (fun q hq => (hJsm q (hcov hq)).contMDiffWithinAt) (hJinj.mono hcov)
      (fun q hq => hJor q (hcov hq)) hA hAU
  obtain ⟨s, hs, hsK⟩ := (((isCompact_Icc (a := -r) (b := r)).prod hA).image
    modelToEuclidean.continuous).isBounded.subset_closedBall_lt 0 0
  let S : Space3 ≃L[ℝ] Space3 := ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne')
  have hS : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) S := by
    refine Manifold.Orientation.euclidean_preserves_of_det_pos S ?_
    have h1 : (S.toLinearEquiv : Space3 →ₗ[ℝ] Space3) = s • LinearMap.id := rfl
    rw [h1, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos hs _
  have hm : (Manifold.Orientation.euclidean 3).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      modelToEuclidean.symm :=
    Manifold.Orientation.Preserves.diffeomorph_symm (f := modelToEuclidean.toDiffeomorph)
      preserves_modelToEuclidean
  have hi' : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (j ∘ (modelToEuclidean.symm ∘ S)) := fun v =>
    (hjor _).comp ((hm _).comp (hS v)
      (modelToEuclidean.symm.contDiff.contMDiff.mdifferentiable one_ne_zero _)
      (S.contDiff.contMDiff.mdifferentiable one_ne_zero v)) (hj.mdifferentiable (by simp) _)
      ((modelToEuclidean.symm.contDiff.comp S.contDiff).contMDiff.mdifferentiable one_ne_zero v)
  obtain ⟨g, hg, -, hgeq⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    (Manifold.Orientation.euclidean 3) isOpen_univ isPreconnected_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) (i := S)
    (i' := j ∘ (modelToEuclidean.symm ∘ S))
    (hS.isLocalDiffeomorph S.contDiff.contMDiff) S.injective hS (fun _ => mem_univ _)
    (hi'.isLocalDiffeomorph (hj.comp
      (modelToEuclidean.symm.contDiff.comp S.contDiff).contMDiff))
    (hjinj.comp (modelToEuclidean.symm.injective.comp S.injective)) hi' fun _ => mem_univ _
  refine ⟨g, hg _, fun c p hp hpK => ?_⟩
  have hq := hsK (mem_image_of_mem modelToEuclidean hpK)
  have h1 := hgeq (S.symm (modelToEuclidean (χ₀ c p))) ?_
  · rw [S.apply_symm_apply] at h1
    rw [h1, comp_apply, comp_apply, S.apply_symm_apply, modelToEuclidean.symm_apply_apply,
      (hjJ _).1, hRA hpK.2, hτ hpK.1]
    exact hJ c p hp
  · rw [mem_closedBall_zero_iff] at hq ⊢
    have h2 : S.symm (modelToEuclidean (χ₀ c p)) = s⁻¹ • modelToEuclidean (χ₀ c p) := rfl
    rw [h2, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_one₀ hs]
    exact hq

/-- The standard orientations of the space in the two parts of the library agree. -/
theorem ofOther_standardOrientation :
    Manifold.Orientation.ofOther (Canon.standardOrientation 3) =
      Manifold.Orientation.euclidean 3 := by
  rw [← Manifold.Orientation.toOther_euclidean]
  rfl

/-- **A clasper of the proofs and a flat official one with the same incidences.**  Let `P` be a
graph clasper of the proofs in space, whose constituents are numbered kind by kind by `f`, and let
`χ₀` be the charts of a flat official clasper with the same incidences; the twists of its edges may
be corrected by turning leaves and disk-leaves over.  If the charts `χ₀` cover a star-shaped slab,
some orientation-preserving diffeomorphism of the space carries the framed link of the flat clasper
onto that of `P`. -/
theorem exists_isCarriedLink_of_isAtlas {o : Manifold.Orientation (𝓡 3) Space3}
    (ho : o = Manifold.Orientation.euclidean 3) (P : Canon.GraphClasper o.toOther)
    (f : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin P.numConstituents) (hf : ∀ c, P.kind (f c) = kindOf c)
    {edge₀ : Fin P.numEdges → Set (ℝ × ℂ)} {twist : Fin P.numEdges → Bool}
    (h₀ : IsAtlas stdOr γ₀ leaf₀ diskLeaf₀ node₀ edge₀ (StarModel.starEnds P f hf) twist χ₀)
    {S : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool} (hS : ∀ v, S (.inr (.inr v)) = false)
    (hSt : turnTwist (StarModel.starEnds P f hf) twist S = ModelBridge.backModel.edgeTwist P)
    {U A : Set ℂ} {c₀ : ℂ} (hU : IsOpen U) (hstar : StarConvex ℝ c₀ U) (hc₀ : c₀ ∈ U)
    (hcov : Ioo (-1 : ℝ) 1 ×ˢ U ⊆ ⋃ c, χ₀ c '' chartDomain c) (hA : IsCompact A) (hAU : A ⊆ U)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (htube : ∀ x t w, ‖w‖ ≤ 1 →
      χ₀ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) ∈ Icc (-r) r ×ˢ A) :
    ∃ D : Space3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space3, Canon.IsOrientationPreserving o.toOther o.toOther D ∧
      ∀ τ : Fin P.numEdges × Bool → Circle × ℂ → Space3, Canon.IsFramedLinkTubes o.toOther τ →
        (∀ x t w, ‖w‖ ≤ 1 → τ (StarModel.starEnds P f hf x) (Circle.exp t, w) =
          modelToEuclidean (χ₀ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))) →
        P.IsCarriedLink D (Equiv.refl _) τ := by
  subst ho
  obtain ⟨ψ, hψ⟩ := ModelBridge.exists_backModel_isCarrying
  obtain ⟨τ', D', hD', -, -, hτ', -, hcar⟩ := ModelBridge.backModel.exists_carriedLink hψ f hf
  have h₁ := h₀.turn S
  have hslot : ∀ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3,
      (if S (endConstituent x) then -endSlot x else endSlot x) = endSlot x := by
    rintro (l | d | ⟨v, k⟩)
    · exact ite_eq_right_iff.2 fun _ => neg_zero
    · exact ite_eq_right_iff.2 fun _ => neg_zero
    · exact if_neg (by simp [endConstituent, hS])
  have hplace : ∀ x, turnPlace S x = x := by
    rintro (l | d | ⟨v, k⟩)
    · rfl
    · rfl
    · exact congrArg (fun k => Sum.inr (Sum.inr (v, k))) (hslot (.inr (.inr (v, k))))
  rw [show (turnPlace S).trans (StarModel.starEnds P f hf) = StarModel.starEnds P f hf from
    Equiv.ext fun x => congrArg (StarModel.starEnds P f hf) (hplace x), hSt] at h₁
  obtain ⟨Φ, hΦ, hΦeq⟩ := exists_diffeomorph_of_isAtlas h₁
    (ModelBridge.backModel.isAtlas_starChart P f hf) hU hstar hc₀
    (by simpa only [image_comp, turn_image_chartDomain] using hcov) hA hAU hr hr1
  refine ⟨Φ.trans D', ?_, fun τ hτ hτeq => ?_⟩
  · rw [Manifold.Orientation.preserves_toOther_iff] at hD' ⊢
    exact hΦ.diffeomorph_trans hD'
  have key : ∀ i, ∃ σ : Circle ≃ Circle, ∀ z (s : ℝ), |s| ≤ 1 →
      (Φ.trans D') (τ i (z, s)) = D' (τ' i (σ z, s)) := by
    intro i
    obtain ⟨x, rfl⟩ := (StarModel.starEnds P f hf).surjective i
    have h2 : ∀ t (s : ℝ), |s| ≤ 1 →
        (Φ.trans D') (τ (StarModel.starEnds P f hf x) (Circle.exp t, s)) =
          D' (τ' (StarModel.starEnds P f hf x)
            (Circle.exp (turn (S (endConstituent x)) (t, (s : ℂ))).1, s)) := by
      intro t s hs
      have hs' : ‖(s : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real]
      set b := S (endConstituent x) with hb
      have h3 : turn b (t, (s : ℂ)) = ((turn b (t, (s : ℂ))).1, (s : ℂ)) := by
        cases b <;> simp [turn, turnOver]
      have h4 : turn b (slotRot (endSlot x) (stdTube (turn b (t, (s : ℂ))))) =
          slotRot (endSlot x) (stdTube (t, s)) := by
        rw [turn_slotRot, turn_stdTube, turn_turn, hslot]
      have h5 := hΦeq (endConstituent x) (slotRot (endSlot x) (stdTube (turn b (t, (s : ℂ))))) (by
        rw [h3]
        exact slotRot_stdTube_mem_chartDomain_of_norm_le_two x _ (hs'.trans one_le_two)) (by
        rw [comp_apply, h4]
        exact htube x t s hs')
      rw [comp_apply, h4, ← hτeq x t s hs', h3, ← hτ' x _ s hs'] at h5
      exact congrArg D' h5
    cases hb : S (endConstituent x)
    · refine ⟨Equiv.refl _, fun z s hs => ?_⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [h2 t s hs, hb]
      rfl
    · refine ⟨Equiv.inv _, fun z s hs => ?_⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [h2 t s hs, hb]
      exact congrArg (fun z => D' (τ' _ (z, (s : ℂ)))) (Circle.exp_neg t)
  refine ⟨hτ, fun i => ?_, fun i z => ?_⟩
  · obtain ⟨σ, hσ⟩ := key i
    rw [← hcar.core i]
    have h6 : (fun z => (Φ.trans D') (τ i (z, 0))) = (fun z => D' (τ' i (z, 0))) ∘ σ :=
      funext fun z => by simpa using hσ z 0 (by simp)
    exact (congrArg range h6).trans (σ.surjective.range_comp _)
  · obtain ⟨σ, hσ⟩ := key i
    filter_upwards [hcar.plane i (σ z), Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos]
      with s hs hs'
    rw [hσ z s (abs_le.2 hs')]
    exact hs

/-- A flat graph clasper as one in the space `ℝ³`: the official image under the linear coordinates.
-/
def inSpace (G : Clasper.GraphClasper stdOr (∅ : Set (ℝ × ℂ))) :
    Clasper.GraphClasper (Manifold.Orientation.euclidean 3) (∅ : Set Space3) :=
  Published2.GraphClasper.image G _ ∅ modelToEuclidean (exists_isOpen_of_diffeomorph G
    modelToEuclidean.toDiffeomorph preserves_modelToEuclidean fun _ => Iff.rfl)

/-- The framed link of a flat graph clasper in space. -/
theorem exists_isSurgeryTube_inSpace {G : Clasper.GraphClasper stdOr (∅ : Set (ℝ × ℂ))}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → ℝ × ℂ}
    (h : IsAtlas stdOr ∅ G.leaf G.diskLeaf G.node G.edge ends twist χ) :
    ∃ (U : Set Space3) (τ : Fin G.numEdges × Bool → Circle × ℂ → Space3),
      (inSpace G).IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧
      Canon.IsFramedLinkTubes (Canon.standardOrientation 3) τ ∧
      ∀ x t w, ‖w‖ ≤ 1 → τ (ends x) (Circle.exp t, w) =
        modelToEuclidean (χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) := by
  have h' : IsAtlas (Manifold.Orientation.euclidean 3) ∅ (inSpace G).leaf (inSpace G).diskLeaf
      (inSpace G).node (inSpace G).edge ends twist fun c => modelToEuclidean ∘ χ c :=
    Published2.GraphClasper.isAtlas_comp h isOpen_univ (fun _ _ _ => mem_univ _)
      modelToEuclidean.contDiff.contMDiff.contMDiffOn modelToEuclidean.injective.injOn
      fun x _ => ⟨BoundarylessManifold.isInteriorPoint, preserves_modelToEuclidean x, Iff.rfl⟩
  obtain ⟨τ, hl, hτ⟩ := exists_isFramedLinkTubes h'
  rw [Manifold.Orientation.toOther_euclidean] at hl
  exact ⟨_, τ, ⟨ends, twist, _, h', rfl, hτ⟩, hl, hτ⟩

end Published2.Links.GraphClasper
