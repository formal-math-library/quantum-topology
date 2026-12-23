/-
Lasagna diagrams in the unit ball are readings of diagrams in 4-balls.
-/
import Canon.Lemmas.Lasagna.EverySphere.Proofs.Extension
import Canon.Lemmas.Lasagna.GlTwo.Reading.Transfer
import Canon.Models.LasagnaBall.InducedIsotopy
import Canon.FurtherTheorems.LinksInSpheres.Extension

/-!
# Diagrams in the unit ball and diagrams in 4-balls

A diagram in a 4-ball is read in the unit ball of `ℝ⁴` by a chart of the ball. Here we go the other
way: every diagram of the unit ball is such a reading, and what holds for diagrams of the unit ball
(a diffeomorphism, an isotopy, an insertion) holds for the diagrams of which they are readings.

## Main results

* `Lasagna.BallDiagram.exists_of_diagram`: every diagram of the unit ball is a reading.
* `Lasagna.BallDiagram.IsReading.exists_isCarriedTo`: diffeomorphic diagrams.
* `Lasagna.BallDiagram.IsReading.isIsotopicRel_of_diagram`: isotopic diagrams.
* `Lasagna.BallDiagram.IsReading.isGluing`: inserted diagrams.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function FurtherTheorems.LinksInSpheres

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The closed unit ball of `ℝ⁴` as an oriented 4-ball. -/
def FourBall.unit : FourBall where
  carrier := Manifold.ClosedBall 4
  orientation := Manifold.ClosedBall.orientation 4
  exists_isUnitBall' := ⟨Manifold.ClosedBall.val, isUnitBall_iff_exists_diffeomorph.2
    ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => rfl⟩⟩

theorem FourBall.isUnitBall_unit :
    IsUnitBall FourBall.unit.orientation (Manifold.ClosedBall.val : Manifold.ClosedBall 4 → E4) :=
  isUnitBall_iff_exists_diffeomorph.2
    ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => rfl⟩

/-- A differential takes the span of two vectors to that of their images. -/
theorem tangentMap_mem_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] (f : M → N) {v a b : TangentBundle I M} (ha : a.proj = v.proj)
    (hb : b.proj = v.proj)
    (h : (v.snd : E) ∈ Submodule.span ℝ ({(a.snd : E), (b.snd : E)} : Set E)) :
    ((tangentMap I I' f v).snd : E') ∈ Submodule.span ℝ
      ({((tangentMap I I' f a).snd : E'), ((tangentMap I I' f b).snd : E')} : Set E') := by
  obtain ⟨x, v⟩ := v
  obtain ⟨x₁, a⟩ := a
  obtain ⟨x₂, b⟩ := b
  change x₁ = x at ha
  change x₂ = x at hb
  subst x₁ x₂
  let D : E →L[ℝ] E' := mfderiv I I' f x
  show D v ∈ Submodule.span ℝ ({D a, D b} : Set E')
  obtain ⟨α, β, he⟩ := (Submodule.mem_span_pair (R := ℝ) (M := E)).1 h
  refine Submodule.mem_span_pair.2 ⟨α, β, ?_⟩
  exact ((D.map_add _ _).trans (congrArg₂ (· + ·) (D.map_smul α _) (D.map_smul β _))).symm.trans
    (congrArg D he)

/-- A family of fields of the unit ball is continuous if its image in `ℝ⁴` is. -/
theorem IsUnitBall.continuousOn_field {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W} {j : W → E4} (hj : IsUnitBall o j)
    {G : ℝ × W → TangentBundle (𝓡∂ 4) W} {H : ℝ × E4 → E4}
    (hG : ∀ x : ℝ × W, tangentMap (𝓡∂ 4) (𝓡 4) j (G x) = ⟨j x.2, H (x.1, j x.2)⟩)
    {s : Set (ℝ × E4)} (hH : ContinuousOn H s) {r : Set (ℝ × W)}
    (hr : ∀ x ∈ r, (x.1, j x.2) ∈ s) : ContinuousOn G r := by
  have hj' : ContinuousOn (fun x : ℝ × W => (x.1, j x.2)) r :=
    (continuous_fst.prodMk (hj.contMDiff.continuous.comp continuous_snd)).continuousOn
  have h₁ : ContinuousOn (fun x : ℝ × W => (j x.2, H (x.1, j x.2))) r :=
    (hj.contMDiff.continuous.comp continuous_snd).continuousOn.prodMk (hH.comp hj' hr)
  have h₂ : ContinuousOn
      (fun x : ℝ × W => (⟨j x.2, H (x.1, j x.2)⟩ : TangentBundle (𝓡 4) E4)) r :=
    (tangentBundleModelSpaceHomeomorph (𝓡 4)).symm.continuous.comp_continuousOn h₁
  have h₃ := ContinuousOn.comp (g := tangentMapWithin (𝓡 4) (𝓡∂ 4) hj.inv (closedBall 0 1))
    (hj.contMDiffOn_inv.continuousOn_tangentMapWithin (by simp) uniqueMDiffOn_closedBall) h₂
    fun x _ => hj.mem_closedBall x.2
  have h₄ : ∀ x : ℝ × W, tangentMapWithin (𝓡 4) (𝓡∂ 4) hj.inv (closedBall 0 1)
      (⟨j x.2, H (x.1, j x.2)⟩ : TangentBundle (𝓡 4) E4) = G x := fun x =>
    hj.injective_tangentMap ((hj.tangentMap_tangentMapWithin_inv
      (v := (⟨j x.2, H (x.1, j x.2)⟩ : TangentBundle (𝓡 4) E4))
      (hj.mem_closedBall x.2)).trans (hG x).symm)
  exact h₃.congr fun x _ => (h₄ x).symm

/-- The identity carries a diagram of the unit ball to itself. -/
theorem Diagram.isCarriedTo_refl {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Diagram L T) : IsCarriedTo (Diffeomorph.refl (𝓡 4) E4 ∞) (Equiv.refl ι)
      (fun _ => Diffeomorph.refl (𝓡 3) S3 ∞) D.ball L D.surface D.ball L D.surface :=
  ⟨by simp [Diffeomorph.coe_refl], by simp [tangentMap_id, Diffeomorph.coe_refl],
    by simp [tangentMap_id, Diffeomorph.coe_refl], fun i => by simp [Diffeomorph.coe_refl],
    fun i p => rfl, fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
    fun i => (L i).isMappedTo_refl⟩

namespace BallDiagram

variable {ι : Type} [Finite ι] {X : ι → LinkInSphere} {L : ι → SphereLink} {T : SphereLink}

/-- **Every diagram of the unit ball of `ℝ⁴` is a reading** of a diagram in the closed unit ball. -/
theorem exists_of_diagram (D₀ : Diagram L T) (g : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : ∀ i, (X i).sphere.orientation.Preserves (Manifold.sphereOrientation 3) (g i))
    (hX : ∀ i, (X i).link.IsMappedTo (g i) (L i)) :
    ∃ D : BallDiagram FourBall.unit X (ofSphereLink T),
      D.IsReading Manifold.ClosedBall.val g (Diffeomorph.refl (𝓡 3) S3 ∞) D₀ := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hj := FourBall.isUnitBall_unit
  obtain ⟨K, hK⟩ := T.exists_isMappedTo_of_injOn (f := ((↑) : S3 → E4)) isOpen_univ
    (subset_univ _) contMDiff_coe_sphere.contMDiffOn Subtype.val_injective.injOn
    fun x _ => injective_mvfderiv_subtypeVal_sphere x
  have hs := Manifold.ClosedBall.isBoundary_sphereInclusion 3
  obtain ⟨bd, hbd⟩ := T.exists_isMappedTo_of_injOn (f := Manifold.ClosedBall.sphereInclusion 3)
    isOpen_univ (subset_univ _) (Manifold.ClosedBall.contMDiff_sphereInclusion 3).contMDiffOn
    hs.2.1.injective.injOn fun x _ => hs.2.2.2.1 x
  have hbK : bd.IsMappedTo (Manifold.ClosedBall.val : Manifold.ClosedBall 4 → E4) K := by
    rw [← hbd.comp_iff ((Manifold.ClosedBall.contMDiff_sphereInclusion 3).mdifferentiable (by simp))
      fun x => Manifold.ClosedBall.contMDiff_val.mdifferentiableAt (by simp)]
    exact hK
  obtain ⟨F, hb, hc, hf, hn⟩ := hj.exists_filling hbK hK D₀
  refine ⟨⟨fun i => (F.ball i).image, F.surface, Manifold.ClosedBall.sphereInclusion 3,
    fun i x => (F.ball i).sphereMap (g i x), ⟨Manifold.ClosedBall.contMDiff_sphereInclusion 3, hs⟩,
    bd, L, F, rfl, hbd, fun i => ⟨rfl, g i, hg i, hX i, fun _ => rfl⟩⟩, hj, fun i => ⟨hg i, hX i,
      fun x => ?_⟩, ⟨Manifold.Orientation.preserves_diffeomorph_refl _, T.isMappedTo_refl,
        fun x => rfl⟩, fun i => ?_, hc, hf, hn⟩
  · exact (hb i _ (sphere_subset_closedBall (g i x).2)).symm
  · exact (image_image _ _ _).trans (image_congr (hb i)).symm

variable {ι' : Type} [Finite ι'] {B B' : FourBall} {X' : ι' → LinkInSphere} {Y Y' : LinkInSphere}
  {L' : ι' → SphereLink} {T' : SphereLink}

/-- **Diffeomorphic diagrams of the unit ball** are readings of diffeomorphic diagrams. -/
theorem IsReading.exists_isCarriedTo {D : BallDiagram B X Y} {D' : BallDiagram B' X' Y'}
    {j : B.carrier → E4} {j' : B'.carrier → E4}
    {k : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {k' : ∀ i, (X' i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {k₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {k₀' : Y'.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {D₀ : Diagram L T} {D₀' : Diagram L' T'} (h : D.IsReading j k k₀ D₀)
    (h' : D'.IsReading j' k' k₀' D₀') {f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {e : ι ≃ ι'}
    {g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {g₀ : S3 → S3}
    (hG : Lasagna.IsCarriedTo f e g D₀.ball L D₀.surface D₀'.ball L' D₀'.surface)
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hB : f '' closedBall 0 1 = closedBall 0 1) (hg₀ : ∀ p : S3, f p = g₀ p)
    {l : ∀ i, (X i).sphere.carrier → (X' (e i)).sphere.carrier}
    (hl : ∀ i x, k' (e i) (l i x) = g i (k i x)) {l₀ : Y.sphere.carrier → Y'.sphere.carrier}
    (hl₀ : ∀ x, k₀' (l₀ x) = g₀ (k₀ x)) :
    ∃ φ : B.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B'.carrier, B.orientation.Preserves B'.orientation φ ∧
      D.IsCarriedTo φ e l l₀ D' := by
  have hj := h.isUnitBall
  have hj' := h'.isUnitBall
  have hfj : IsUnitBall B.orientation (f ∘ j) := ⟨hj.1, f.contMDiff.comp hj.contMDiff,
    f.injective.comp hj.injective, by rw [range_comp, hj.range_eq, hB], fun x =>
      (hf (j x)).comp (hj.2.2.2.2 x) (f.mdifferentiable (by simp) _)
        (hj.contMDiff.mdifferentiableAt (by simp))⟩
  obtain ⟨a, ha, haj⟩ := isUnitBall_iff_exists_diffeomorph.1 hfj
  obtain ⟨b, hb, hbj⟩ := isUnitBall_iff_exists_diffeomorph.1 hj'
  have hφ : ∀ x, j' (b.symm (a x)) = f (j x) := fun x => by
    rw [← hbj, b.apply_symm_apply, haj, comp_apply]
  have hc : j' ∘ (a.trans b.symm) = f ∘ j := funext hφ
  have ht : tangentMap (𝓡∂ 4) (𝓡 4) j' ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (a.trans b.symm) =
      tangentMap (𝓡 4) (𝓡 4) f ∘ tangentMap (𝓡∂ 4) (𝓡 4) j := by
    rw [← tangentMap_comp (hj'.contMDiff.mdifferentiable (by simp))
      ((a.trans b.symm).mdifferentiable (by simp)), hc,
      tangentMap_comp (f.mdifferentiable (by simp)) (hj.contMDiff.mdifferentiable (by simp))]
  have hi := hj'.injective
  have hti := hj'.injective_tangentMap
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hG
  refine ⟨a.trans b.symm, ha.diffeomorph_trans hb.diffeomorph_symm, fun i => ?_, ?_, ?_, ?_,
    fun i x => ?_, fun x => ?_⟩
  · refine hi.image_injective ?_
    rw [← image_comp, hc, image_comp, h.removed, h4, h'.removed]
  · refine hi.image_injective ?_
    rw [← image_comp, hc, image_comp, h.surface.1, h1, h'.surface.1]
  · refine (hti.prodMap hti).image_injective ?_
    rw [← image_comp, Prod.map_comp_map, ht, ← Prod.map_comp_map, image_comp, h.surface.2.1, h2,
      h'.surface.2.1]
  · refine hti.image_injective ?_
    rw [← image_comp, ht, image_comp, h.surface.2.2, h3, h'.surface.2.2]
  · refine hi ((hφ _).trans ?_)
    rw [(h.inner i).2.2, h5, (h'.inner (e i)).2.2, hl]
  · refine hi ((hφ _).trans ?_)
    rw [h.outer.2.2, hg₀, h'.outer.2.2, hl₀]

/-- **Isotopic diagrams of the unit ball** are readings of isotopic diagrams. -/
theorem IsReading.isIsotopicRel_of_diagram {D D' : BallDiagram B X Y} {j : B.carrier → E4}
    {g : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {g₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {D₀ D₀' : Diagram L T} (h : D.IsReading j g g₀ D₀) (h' : D'.IsReading j g g₀ D₀')
    (h₀ : D₀.IsIsotopicRel D₀') : D.IsIsotopicRel D' := by
  obtain ⟨hb, F, H, hF, hF0, hfix, hS, hfr, hH, hHn, hHb, hn0, hn1⟩ := h₀
  have hj := h.isUnitBall
  have hball : ∀ t, F t '' closedBall 0 1 = closedBall 0 1 := fun t => by
    have hB := GlTwo.image_eq_of_fixed hF hF0 Metric.isOpen_ball isClosed_closedBall
      ball_subset_closedBall (fun t y hy => (hfix t ⟨y, mem_sphere_zero_iff_norm.2 (le_antisymm
        (mem_closedBall_zero_iff.1 hy.1) (not_lt.1 fun h => hy.2 (mem_ball_zero_iff.2 h)))⟩).1) t
    rw [← closure_ball (0 : E4) one_ne_zero]
    exact ((F t).toHomeomorph.image_closure _).trans (congrArg closure hB)
  have hin : ∀ t i, F t '' (D₀.ball i).image = (D₀.ball i).image := fun t i => by
    have hsub : range (D₀.ball i).sphereMap ⊆ (D₀.ball i).image := by
      rintro _ ⟨p, rfl⟩
      exact ⟨p, sphere_subset_closedBall p.2, rfl⟩
    have hcl : IsClosed (D₀.ball i).image := by
      obtain ⟨U, -, hUc, hb, -, -, -⟩ := (D₀.ball i).exists_open'
      exact ((isCompact_closedBall 0 1).image_of_continuousOn (hb.continuousOn.mono hUc)).isClosed
    have hB := GlTwo.image_eq_of_fixed hF hF0 (D₀.ball i).isOpen_image_ball hcl
      (image_mono ball_subset_closedBall) (fun t y hy => by
        rw [GlTwo.image_ball_eq_diff, Set.sdiff_sdiff_right_self] at hy
        obtain ⟨q, rfl⟩ := hy.2
        exact (hfix t q).2 i) t
    rw [GlTwo.image_ball_eq_diff] at hB
    have hR : F t '' range (D₀.ball i).sphereMap = range (D₀.ball i).sphereMap := by
      rw [← range_comp]
      exact congrArg range (funext fun q => (hfix t q).2 i)
    rw [← Set.sdiff_union_of_subset hsub, image_union, hB, hR]
  have hf : IsBallIsotopy fun t => F t :=
    { contDiff := hF
      map_zero := hF0
      fix_sphere := fun t x hx => (hfix t ⟨x, hx⟩).1
      bijOn := fun t => ⟨fun x hx => hball t ▸ mem_image_of_mem _ hx, (F t).injective.injOn,
        fun y hy => (hball t).symm ▸ hy⟩
      bijective_fderiv := fun t x _ => by
        rw [← mfderiv_eq_fderiv]
        exact ((F t).mfderivToContinuousLinearEquiv (by simp) x).bijective }
  obtain ⟨ψ, hψ, hψ0, -, hψj⟩ := hj.exists_isotopy hf
  have hti := hj.injective_tangentMap
  have ht : tangentMap (𝓡∂ 4) (𝓡 4) j ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) =
      tangentMap (𝓡 4) (𝓡 4) (F 1) ∘ tangentMap (𝓡∂ 4) (𝓡 4) j := by
    rw [← tangentMap_comp (hj.contMDiff.mdifferentiable (by simp))
      ((ψ 1).mdifferentiable (by simp)), ← tangentMap_comp ((F 1).mdifferentiable (by simp))
      (hj.contMDiff.mdifferentiable (by simp)), show j ∘ ψ 1 = F 1 ∘ j from funext (hψj 1)]
  -- the framings in the ball
  let G : ℝ → ∀ x : B.carrier, TangentSpace (𝓡∂ 4) x := fun t x =>
    (LinearEquiv.ofBijective (mfderiv (𝓡∂ 4) (𝓡 4) j x).toLinearMap (hj.bijective_mfderiv x)).symm
      (H t (j x))
  have hG : ∀ t x, mfderiv (𝓡∂ 4) (𝓡 4) j x (G t x) = H t (j x) := fun t x =>
    (LinearEquiv.ofBijective (mfderiv (𝓡∂ 4) (𝓡 4) j x).toLinearMap
      (hj.bijective_mfderiv x)).apply_symm_apply _
  have hGt : ∀ t x, tangentMap (𝓡∂ 4) (𝓡 4) j ⟨x, G t x⟩ = ⟨j x, H t (j x)⟩ := fun t x =>
    congrArg (Bundle.TotalSpace.mk (j x)) (hG t x)
  have hn : ∀ t, tangentMap (𝓡∂ 4) (𝓡 4) j ''
      ((fun x => (⟨x, G t x⟩ : TangentBundle (𝓡∂ 4) B.carrier)) '' D'.surface.carrier) =
      (fun y => (⟨y, H t y⟩ : TangentBundle (𝓡 4) E4)) '' D₀'.surface.carrier := fun t => by
    rw [← h'.surface.1, image_image, image_image]
    exact image_congr fun x _ => hGt t x
  refine ⟨funext fun i => hj.injective.image_injective ?_, funext fun x => hj.injective ?_,
    funext fun i => funext fun x => hj.injective ?_, ψ, G, hψ, hψ0, fun t => ⟨fun x => ?_,
      fun i => ⟨?_, fun x => ?_⟩⟩, ?_, ?_, ?_, fun t ht p hp => ?_, fun t ht x hx => ?_, ?_, ?_⟩
  · rw [h.removed, h'.removed]
    exact image_congr (hb i)
  · rw [h.outer.2.2, h'.outer.2.2]
  · rw [(h.inner i).2.2, (h'.inner i).2.2]
    exact hb i _ (sphere_subset_closedBall (g i x).2)
  · refine hj.injective ?_
    rw [hψj, h.outer.2.2]
    exact (hfix t _).1
  · refine hj.injective.image_injective ?_
    rw [← image_comp, show j ∘ ψ t = F t ∘ j from funext (hψj t), image_comp, h.removed, hin]
  · refine hj.injective ?_
    rw [hψj, (h.inner i).2.2]
    exact (hfix t _).2 i
  · refine hj.injective.image_injective ?_
    rw [← image_comp, show j ∘ ψ 1 = F 1 ∘ j from funext (hψj 1), image_comp, h.surface.1, hS,
      h'.surface.1]
  · refine (hti.prodMap hti).image_injective ?_
    rw [← image_comp, Prod.map_comp_map, ht, ← Prod.map_comp_map, image_comp, h.surface.2.1, hfr,
      h'.surface.2.1]
  · exact hj.continuousOn_field (G := fun x => ⟨x.2, G x.1 x.2⟩) (fun x => hGt x.1 x.2) hH
      fun x hx => ⟨hx.1, h'.surface.1 ▸ mem_image_of_mem _ hx.2⟩
  · intro hmem
    refine hHn t ht _ (h'.surface.2.1 ▸ mem_image_of_mem _ hp) ?_
    have key := tangentMap_mem_span (I' := 𝓡 4) j (v := ⟨p.1.proj, G t p.1.proj⟩) (a := p.1)
      (b := p.2) rfl (D'.surface.proj_snd_eq_of_mem_frames hp) hmem
    rwa [hGt] at key
  · refine (hj.bijective_mfderiv x).1 ?_
    rw [hG, hG]
    exact hHb t ht _ (h'.boundary_eq ▸ mem_image_of_mem _ hx)
  · refine hti.image_injective ?_
    rw [hn, ← hn0, ← image_comp, ht, image_comp, h.surface.2.2]
  · refine hti.image_injective ?_
    rw [hn, ← hn1, h'.surface.2.2]

end BallDiagram

/-- Every diagram of the unit ball is a reading in the given spheres. -/
theorem Diagram.exists_isReading {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    (D₀ : Diagram L T) :
    ∃ E : BallDiagram FourBall.unit (fun i => ofSphereLink (L i)) (ofSphereLink T),
      E.IsReading Manifold.ClosedBall.val (fun _ => Diffeomorph.refl (𝓡 3) S3 ∞)
        (Diffeomorph.refl (𝓡 3) S3 ∞) D₀ :=
  BallDiagram.exists_of_diagram (X := fun i => ofSphereLink (L i)) D₀
    (fun _ => Diffeomorph.refl (𝓡 3) S3 ∞)
    (fun _ => Manifold.Orientation.preserves_diffeomorph_refl _) fun i => (L i).isMappedTo_refl

variable {ι₁ ι₂ : Type} {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink} {K T : SphereLink}

/-- **Inserted diagrams of the unit ball** are readings of glued diagrams. -/
theorem BallDiagram.IsReading.isGluing [Finite ι₁] [Finite ι₂] {X₁ : ι₁ → LinkInSphere}
    {X₂ : ι₂ → LinkInSphere} {Z Y : LinkInSphere} {D₁ : Diagram L₁ K}
    {D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T} {D : Diagram (Sum.elim L₁ L₂) T}
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) {B₁ B : FourBall}
    {E₁ : BallDiagram B₁ X₁ Z} {E₂ : BallDiagram B (fun i : Option ι₂ => i.elim Z X₂) Y}
    {E : BallDiagram B (Sum.elim X₁ X₂) Y} {j₁ : B₁.carrier → E4} {j : B.carrier → E4}
    {k₁ : ∀ i, (X₁ i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {k : Z.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {k₂ : ∀ i, (X₂ i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {k₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (h₁ : E₁.IsReading j₁ k₁ k D₁)
    (h₂ : E₂.IsReading j (fun i => match i with | none => k | some i => k₂ i) k₀ D₂)
    (h₀ : E.IsReading j (fun i => match i with | .inl i => k₁ i | .inr i => k₂ i) k₀ D) :
    E₁.IsGluing E₂ E := by
  obtain ⟨hl, hr, hc, hf, hn⟩ := h
  have hj₁ := h₁.isUnitBall
  have hj := h₂.isUnitBall
  obtain ⟨U, -, hU, hbs, hbi, hbo, -⟩ := (D₂.ball none).exists_open'
  have hbj : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ ((D₂.ball none).toFun ∘ j₁) :=
    hbs.comp_contMDiff hj₁.contMDiff fun x => hU (hj₁.mem_closedBall x)
  have hmem : ∀ x, (D₂.ball none).toFun (j₁ x) ∈ closedBall (0 : E4) 1 := fun x =>
    ball_subset_closedBall (D₂.image_subset' none (mem_image_of_mem _ (hj₁.mem_closedBall x)))
  obtain ⟨φ, hφ, hφj⟩ : ∃ φ : B₁.carrier → B.carrier, ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ φ ∧
      ∀ x, j (φ x) = (D₂.ball none).toFun (j₁ x) :=
    ⟨fun x => hj.inv ((D₂.ball none).toFun (j₁ x)), hj.contMDiffOn_inv.comp_contMDiff hbj hmem,
      fun x => hj.apply_inv (hmem x)⟩
  have hcomp : j ∘ φ = (D₂.ball none).toFun ∘ j₁ := funext hφj
  have ht : tangentMap (𝓡∂ 4) (𝓡 4) j ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) φ =
      tangentMap (𝓡 4) (𝓡 4) (D₂.ball none).toFun ∘ tangentMap (𝓡∂ 4) (𝓡 4) j₁ := funext fun v => by
    rw [comp_apply, comp_apply, ← tangentMap_comp_at v (hj.contMDiff.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp)), hcomp, tangentMap_comp_at v
        ((D₂.ball none).mdifferentiableAt_toFun (hj₁.mem_closedBall _))
        (hj₁.contMDiff.mdifferentiableAt (by simp))]
  have hi := hj.injective
  have hti := hj.injective_tangentMap
  refine ⟨φ, hφ, fun x y hxy => hj₁.injective (hbi (hU (hj₁.mem_closedBall x))
    (hU (hj₁.mem_closedBall y)) ?_), fun x => ?_, hi.image_injective ?_, fun x => hi ?_,
    funext fun x => hi ?_, fun i => ⟨hi.image_injective ?_, fun x => hi ?_⟩,
    fun i => ⟨hi.image_injective ?_, fun x => hi ?_⟩, hi.image_injective ?_,
    (hti.prodMap hti).image_injective ?_, hti.image_injective ?_⟩
  · rw [← hφj, ← hφj, hxy]
  · refine Manifold.Orientation.PreservesAt.of_comp_left (hj.2.2.2.2 (φ x)) ?_
      (hj.contMDiff.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))
    rw [hcomp]
    exact (hbo _ (hU (hj₁.mem_closedBall x))).comp (hj₁.2.2.2.2 x)
      ((D₂.ball none).mdifferentiableAt_toFun (hj₁.mem_closedBall _))
      (hj₁.contMDiff.mdifferentiableAt (by simp))
  · rw [h₂.removed, ← range_comp, hcomp, range_comp, hj₁.range_eq]
    rfl
  · rw [hφj, h₁.outer.2.2]
    exact ((h₂.inner none).2.2 x).symm
  · rw [h₀.outer.2.2, h₂.outer.2.2]
  · rw [h₀.removed, ← image_comp, hcomp, image_comp, h₁.removed, Ball.image, Ball.image,
      image_image]
    exact image_congr (hl i)
  · exact ((h₀.inner (.inl i)).2.2 x).trans ((hl i _ (sphere_subset_closedBall (k₁ i x).2)).trans
      ((congrArg (D₂.ball none).toFun ((h₁.inner i).2.2 x).symm).trans (hφj _).symm))
  · rw [h₀.removed, h₂.removed]
    exact image_congr (hr i)
  · exact ((h₀.inner (.inr i)).2.2 x).trans ((hr i _ (sphere_subset_closedBall (k₂ i x).2)).trans
      ((h₂.inner (some i)).2.2 x).symm)
  · rw [h₀.surface.1, image_union, h₂.surface.1, ← image_comp, hcomp, image_comp, h₁.surface.1, hc]
  · rw [h₀.surface.2.1, image_union, h₂.surface.2.1, ← image_comp, Prod.map_comp_map, ht,
      ← Prod.map_comp_map, image_comp, h₁.surface.2.1, hf]
  · rw [h₀.surface.2.2, image_union, h₂.surface.2.2, ← image_comp, ht, image_comp, h₁.surface.2.2,
      hn]

end Lasagna

end
