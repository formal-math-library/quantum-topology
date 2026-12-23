/-
The base surface of a sewn surface.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transitivity
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.DiagramSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.MovedHandles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.PunctureFilling

/-!
# The base surface of a sewn surface

A closed Riemann surface sewn to a torus is, after surgery on a coordinate circle of the torus, the
old surface again, by a diffeomorphism that moves nothing off the disc of the sewing.

## Main definitions

* `FurtherProofs.FloerNaturality.BasedSurface.IsReadOn`: a based surface is a Riemann surface with
  a point.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.exists_isReadOn`;
* `FurtherProofs.FloerNaturality.exists_sewnBase`.
-/

noncomputable section

open Set Function Filter Topology Metric Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff Real

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- The based surface is the Riemann surface `S` with the point `w`, read by a diffeomorphism that
preserves the orientation. -/
structure BasedSurface.IsReadOn (F : BasedSurface) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] (w : S) (d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) : Prop where
  map_point : d w = F.point
  exists_preserves :
    have : IsManifold 𝓘(ℝ, ℂ) ∞ S := RiemannSurface.isManifold_real
    ∃ o : Manifold.Orientation 𝓘(ℝ, ℂ) S, (∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
        o.Preserves (.ofOther F.surface.orientation) d

/-- Every closed connected Riemann surface with a point is a based surface. -/
theorem BasedSurface.exists_isReadOn {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] (w : S) :
    ∃ (F : BasedSurface) (d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F), F.IsReadOn w d := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := RiemannSurface.isManifold_real
  obtain ⟨o, ho⟩ := Diag.exists_complexPositive_orientation S
  obtain ⟨F, _, _, _, o', d, hd⟩ := o.exists_overEuclidean (m := 2) Complex.finrank_real_complex
  have : T2Space F := d.toHomeomorph.t2Space
  have : CompactSpace F := d.toHomeomorph.compactSpace
  have : ConnectedSpace F := d.toHomeomorph.surjective.connectedSpace d.toHomeomorph.continuous
  exact ⟨{ surface := { carrier := F, orientation := o'.toOther }, point := d w }, d, rfl, o, ho,
    hd⟩

/-- A positive diffeomorphism of Riemann surfaces takes a based surface read on the one to the
other. -/
theorem BasedSurface.IsReadOn.comp {F : BasedSurface} {S T : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [TopologicalSpace T] [ChartedSpace ℂ T]
    [RiemannSurface T] {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {v : T} {g : T ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
    (hd : F.IsReadOn (g v) d) (hg : IsOrientationPreservingOn g univ) :
    F.IsReadOn v (g.trans d) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := RiemannSurface.isManifold_real
  have : IsManifold 𝓘(ℝ, ℂ) ∞ T := RiemannSurface.isManifold_real
  obtain ⟨o, ho, hdo⟩ := hd.exists_preserves
  obtain ⟨o', ho'⟩ := Diag.exists_complexPositive_orientation T
  exact ⟨hd.map_point, o', ho', fun x => (hdo (g x)).comp
    (Manifold.Orientation.preservesAt_of_det_mfderiv_pos (ho' x) (ho _) rfl (hg x trivial))
    (d.mdifferentiable (by simp) _) (g.mdifferentiable (by simp) _)⟩

section Sewn

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {c : BoundaryCoordinates S 1} (hc : (c.coord 0).target = ball 0 4)
  {w : S} (hw : w ∉ (c.coord 0).source) {F' : BasedSurface}
  {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} (hd' : F'.IsReadOn (oldMap c w) d')

include hc hw hd' in
/-- The coordinate circles of the torus miss the basepoint and meet once, transversally. -/
theorem exists_torusCurves : ∃ a b : SimpleClosedCurve (𝓡 2) F',
    a.range = d' '' (newMap c '' range torusLower) ∧
    b.range = d' '' (newMap c '' range torusUpper) ∧ F'.point ∉ a.range ∧ F'.point ∉ b.range ∧
    a.IsTransverse b ∧ ∃ x, a.range ∩ b.range = {x} := by
  have : CompactSpace (ModelSurface c) := d'.symm.toHomeomorph.compactSpace
  let C : MinusParity.Target := { Surface := ModelSurface c }
  obtain ⟨hl, hu⟩ := forall_and.1 mk_notMem_torusCoord_source
  have hsrc : ∀ y, y ∉ (torusCoordinates.coord 0).source → y ∈ (newMap c).source := fun y hy => by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates hy
  have hvl : ∀ s, velocity (newMap c ∘ torusLower) s = 1 := fun s =>
    (velocity_newMap_comp c hc hl s).trans (AngleTorus.deriv_chartAt_fst 1 s)
  have hvu : ∀ s, velocity (newMap c ∘ torusUpper) s = Complex.I := fun s =>
    (velocity_newMap_comp c hc hu s).trans (AngleTorus.deriv_chartAt_snd 1 s)
  have h₁ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (newMap c ∘ torusLower) :=
    isSmoothEmbedding_comp_piece (newMap c) (contMDiffOn_newMap c).1 (fun t => hsrc _ (hl t))
      (fun _ _ h => congrArg Prod.fst h) (AngleTorus.contMDiff_fst 1) fun s => by simp [hvl]
  have h₂ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (newMap c ∘ torusUpper) :=
    isSmoothEmbedding_comp_piece (newMap c) (contMDiffOn_newMap c).1 (fun t => hsrc _ (hu t))
      (fun _ _ h => congrArg Prod.snd h) (AngleTorus.contMDiff_snd 1) fun s => by simp [hvu]
  have hr : ∀ {a : Circle → AngleTorus}
      (h : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (newMap c ∘ a)),
      (MinusParity.circleCurve (C := C) d'.symm h).range = d' '' (newMap c '' range a) := by
    intro a h
    rw [← range_comp, ← MinusParity.image_range_circleCurve (C := C) d'.symm h, ← image_comp]
    simp
  have hpt : ∀ {a : Circle → AngleTorus}, Disjoint (torusCoordinates.coord 0).source (range a) →
      F'.point ∉ d' '' (newMap c '' range a) := by
    intro a ha
    rw [← hd'.map_point]
    rintro ⟨x, hx, he⟩
    refine oldMap_notMem_newMap_image c ?_ ha hc (d'.injective he ▸ hx)
    rw [oldMap_source]
    exact notMem_small_disc c hw
  refine ⟨_, _, hr h₁, hr h₂, hr h₁ ▸ hpt disjoint_torusCoord_source.1,
    hr h₂ ▸ hpt disjoint_torusCoord_source.2,
    MinusParity.isTransverse_circleCurve (C := C) d'.symm h₁ h₂ fun s t _ => ?_,
    d' (newMap c (torusLower 1)), ?_⟩
  · rw [hvl, hvu]
    simp
  · rw [hr, hr]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨t, rfl⟩, rfl⟩, he⟩
      have h := (newMap c).injOn (hsrc _ (hu t)) (hsrc _ (hl s)) (d'.injective he)
      rw [show s = 1 from (congrArg Prod.fst h).symm]
      rfl
    · rintro _ rfl
      exact ⟨⟨_, ⟨_, ⟨1, rfl⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨1, rfl⟩, rfl⟩, rfl⟩

include hc hw hd' in
/-- A sewn surface can be cut along the first coordinate circle of the torus. -/
theorem Cut.exists_torusLower :
    ∃ K : Cut F', K.curve.range = d' '' (newMap c '' range torusLower) := by
  obtain ⟨a, b, ha, -, hp, -, hab, x, hx⟩ := exists_torusCurves hc hw hd'
  exact ⟨⟨a, hp, F'.surface.isConnected_compl_of_isTransverse hab (ncard_eq_one.2 ⟨x, hx⟩),
    a.nonempty_cutAndCap.some⟩, ha⟩

variable {K : Cut F'} (hK : K.curve.range = d' '' (newMap c '' range torusLower))

include hc hw hd' hK in
/-- The second coordinate circle of the torus is dual to the first one. -/
theorem Cut.exists_dual_torusUpper :
    ∃ e : K.Dual, e.curve.range = d' '' (newMap c '' range torusUpper) := by
  obtain ⟨a, b, ha, hb, -, hp, hab, hx⟩ := exists_torusCurves hc hw hd'
  have hKa := hK.trans ha.symm
  exact ⟨⟨b, hp, .of_range_eq hab hKa rfl, hKa ▸ hx⟩, hb⟩

include hc hw hd' in
/-- **The base surface of a sewn surface.** After surgery on either coordinate circle of the torus
the surface sewn from `S` and the torus is `S` again: off the disc of the sewing the diffeomorphism
is the old piece. -/
theorem exists_sewnBase_of_dual {K : Cut F'} (e : K.Dual) (he : K.curve.range ∪ e.curve.range =
      d' '' (newMap c '' (range torusLower ∪ range torusUpper)))
    {F : BasedSurface} {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn w d) :
    ∃ β : Diffeo F K.base, ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x)) := by
  have : CompactSpace S := d.symm.toHomeomorph.compactSpace
  obtain ⟨T, hT, hTi, -, heT'⟩ := e.exists_plane isOpen_univ (subset_univ _)
  have heT := heT'.trans (image_subset_range T _)
  obtain ⟨f, hsrc, htgt, hfo, hf, hf', hor⟩ := exists_stabilisation_map c hc
  have hcoord : IsOpen ((c.coord 0).source ∩ c.coord 0 ⁻¹' ball 0 1) :=
    (c.coord 0).isOpen_inter_preimage isOpen_ball
  have hdisc : (c.coord 0).source ∩ c.coord 0 ⁻¹' ball 0 1 ⊆ (c.coord 0).symm '' closedBall 0 1 :=
    fun x hx => ⟨_, ball_subset_closedBall hx.2, (c.coord 0).left_inv hx.1⟩
  obtain ⟨δ, hδs, hδ0, hδO, hδ, hδ', -⟩ := exists_planeParametrisation (p := c.point 0)
    (hcoord.mem_nhds ⟨c.point_mem 0, by simp [c.coord_point 0]⟩)
  have hδl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ δ := fun z =>
    Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn δ hδ.contMDiffOn hδ' (hδs ▸ mem_univ z)
  have hδi : Injective δ := fun z z' h => δ.injOn (hδs ▸ mem_univ z) (hδs ▸ mem_univ z') h
  have hmem : ∀ x, d' x ∈ K.curve.range ∪ e.curve.range ↔ x ∉ f.target := fun x => by
    rw [he, htgt, notMem_compl_iff, ← image_union]
    exact d'.injective.mem_set_image
  have hfK : ∀ x ≠ c.point 0, d' (f x) ∉ K.curve.range := fun x hx h =>
    (hmem _).1 (.inl h) (f.map_source (hsrc ▸ hx))
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  obtain ⟨β, hβ⟩ := exists_diffeomorph_of_puncture (Y := K.base) (J := 𝓡 2)
    (f := fun x => K.cap.toFun (d' (f x))) hδl hδi
    (fun x hx => by
      rw [hδ0] at hx
      exact ((Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn f hf hf' (hsrc ▸ hx)).comp _ _
        (d'.isLocalDiffeomorph _)).comp _ _ (K.isLocalDiffeomorphAt_toFun (hfK x hx)))
    (by
      rw [hδ0]
      exact fun x hx y hy h => f.injOn (hsrc ▸ hx) (hsrc ▸ hy)
        (d'.injective (K.cap.leftInvOn.injOn (hfK x hx) (hfK y hy) h))) (T := T ∘ L)
    (fun z => (L.toDiffeomorph.isLocalDiffeomorph z).comp _ _ (hT _)) (hTi.comp L.injective)
    (by
      rw [L.surjective.range_comp, hδ0]
      refine Subset.trans (fun y hy => ?_) heT
      by_cases hyc : y ∈ K.cap.centres
      · exact .inl hyc
      have h1 := K.cap.mapsTo_invFun hyc
      by_cases hye : K.cap.invFun y ∈ e.curve.range
      · exact .inr ⟨_, ⟨hye, h1⟩, K.cap.rightInvOn hyc⟩
      have hq : d'.symm (K.cap.invFun y) ∈ f.target := by
        by_contra h
        have h := (hmem _).2 h
        rw [d'.apply_symm_apply] at h
        exact h.elim h1 hye
      refine absurd ⟨f.symm (d'.symm (K.cap.invFun y)), hsrc ▸ f.map_target hq, ?_⟩ hy
      simp only [f.right_inv hq, d'.apply_symm_apply]
      exact K.cap.rightInvOn hyc)
  -- the diffeomorphism is the old piece off a closed disc
  have hsub : (c.coord 0).symm '' closedBall 0 1 ⊆ (c.coord 0).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (c.coord 0).map_target (c.closedBall_subset 0 hz)
  have hβf : ∀ x ∉ (c.coord 0).symm '' closedBall 0 1, β x = K.cap.toFun (d' (f x)) := fun x hx =>
    hβ x fun ⟨z, hz⟩ => hx (hdisc (hδO (hz ▸ δ.map_source (hδs ▸ mem_univ z))))
  have hwD : w ∉ (c.coord 0).symm '' closedBall 0 1 := fun h => hw (hsub h)
  have hwp : w ≠ c.point 0 := fun h => hw (h ▸ c.point_mem 0)
  -- it preserves the orientation at the basepoint
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := RiemannSurface.isManifold_real
  have : IsManifold 𝓘(ℝ, ℂ) ∞ (ModelSurface c) := RiemannSurface.isManifold_real
  obtain ⟨o₀, ho₀, hdo₀⟩ := hd.exists_preserves
  obtain ⟨o, ho, hdo⟩ := hd'.exists_preserves
  have hws : w ∈ f.source := hsrc ▸ hwp
  have hfd := hf.contMDiffAt (f.open_source.mem_nhds hws)
  have hfw : PreservesOrientationAt o₀.toOther o.toOther f w := by
    show PreservesOrientation (differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f w).toLinearMap (o₀.toFun w)
      (o.toFun (f w))
    rw [ho₀, ho]
    exact (preservesOrientation_self_iff_det_pos _ _).2 (hor w hws)
  have hdw : PreservesOrientationAt o.toOther F'.surface.orientation d' (f w) :=
    (o.preserves_toOther_iff (.ofOther F'.surface.orientation) d').2 hdo (f w)
  have hβw : PreservesOrientationAt o₀.toOther K.base.surface.orientation β w := by
    refine PreservesOrientationAt.congr (N := K.base) (f := K.cap.toFun ∘ (d' ∘ f)) ?_
      (eventually_of_mem ((c.isClosed_symm_image_closedBall 0).isOpen_compl.mem_nhds hwD) hβf)
    exact PreservesOrientationAt.comp (K.cap.preservesOrientationAt _ (hfK w hwp))
      (hdw.comp hfw (d'.mdifferentiable (by simp) _) (hfd.mdifferentiableAt (by simp)))
      ((K.isLocalDiffeomorphAt_toFun (hfK w hwp)).mdifferentiableAt (by simp))
      ((d'.contMDiff.contMDiffAt.comp w hfd).mdifferentiableAt (by simp))
  have hp : d.symm.trans β F.point = K.base.point := by
    rw [← hd.map_point]
    refine (congrArg β (d.symm_apply_apply w)).trans ((hβf w hwD).trans ?_)
    rw [hfo hwD, hd'.map_point]
    rfl
  obtain ⟨k, hk⟩ := BasedSurface.exists_diffeo (d.symm.trans β) hp
    (PreservesOrientationAt.of_comp_right (f := d)
      ((o₀.preserves_toOther_iff (.ofOther F.surface.orientation) d).2 hdo₀ w)
      (hβw.congr (.of_forall fun x => congrArg β (d.symm_apply_apply x)))
      ((d.symm.trans β).mdifferentiable (by simp) _) (d.mdifferentiable (by simp) _))
  refine ⟨k, fun x hx => ?_⟩
  rw [hk]
  refine (congrArg β (d.symm_apply_apply x)).trans ((hβf x fun h => hx (hsub h)).trans ?_)
  rw [hfo fun h => hx (hsub h)]

include hc hw hd' hK in
/-- **The base surface of a sewn surface**, for the first coordinate circle of the torus. -/
theorem exists_sewnBase {F : BasedSurface} {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn w d) :
    ∃ β : Diffeo F K.base, ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x)) := by
  obtain ⟨e, he⟩ := Cut.exists_dual_torusUpper hc hw hd' hK
  exact exists_sewnBase_of_dual hc hw hd' e (by rw [hK, he, image_union, image_union]) hd

end Sewn

end FurtherProofs.FloerNaturality

end
