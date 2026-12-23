import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.CutSystem.Action.Proofs.Homotopic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurfaceDiagram.Image

/-!
# Freely homotopic smooth curves

Of two freely homotopic smooth curves of an oriented surface either both are null-homotopic, and
then each bounds a disc, or neither is, and then a diffeomorphism isotopic to the identity carries
one onto the other.

## Main results

* `FurtherProofs.DInvariant.Surface.exists_discs_or_exists_diffeomorph_isotopy`
-/

open Set Function Metric

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- A null-homotopic smooth simple closed curve bounds a disc of a chart. -/
theorem exists_disc_of_loopHomotopic_const {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [BoundarylessManifold (𝓡∂ 2) M] (o : Manifold.Orientation (𝓡∂ 2) M)
    (Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ M) (x : Canon.SimpleClosedCurve (𝓡 2) S) {δ : ℝ}
    (hδ : δ = 1 ∨ δ = -1) {p : M}
    (h : LoopHomotopic (fun s => Φ (x.toFun (δ * s))) fun _ => p) :
    ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
      closedBall 0 1 ⊆ e.target ∧ x.range = e.symm '' sphere 0 1 := by
  have hsys := isCurveSystem_diffeomorph_comp Φ (z := fun _ : Fin 1 => x) (δ := fun _ => δ)
    (fun _ => hδ) fun i j hij => absurd (Subsingleton.elim i j) hij
  have hdisc : BoundsSmoothDisk (range fun s => Φ (x.toFun (δ * s))) := by
    by_contra hd
    exact CurveIsotopy.not_nullHomotopic o hsys
      ⟨1, _, fun i => ⟨hsys.isSmoothSimpleClosedCurve i, hd⟩, hsys.pairwise_disjoint_range, rfl⟩
      0 p h
  have hr : (range fun s => Φ (x.toFun (δ * s))) = Φ '' x.range := by
    have h1 := iUnion_range_comp_mul Φ (z := fun _ : Fin 1 => x) (δ := fun _ => δ) fun _ => hδ
    rwa [iUnion_const, iUnion_const] at h1
  obtain ⟨e, -, -, hball, he⟩ := hdisc
  refine ⟨Φ.toHomeomorph.toOpenPartialHomeomorph.trans e, fun z hz => by simp [hball hz], ?_⟩
  rw [hr] at he
  rw [← image_id x.range, ← Φ.toHomeomorph.symm_comp_self, image_comp,
    show ⇑Φ.toHomeomorph = ⇑Φ from rfl, he, ← image_comp]
  rfl

/-- Two smooth simple closed curves of an oriented surface which are freely homotopic, up to
direction, either both bound discs of charts, or a diffeomorphism isotopic to the identity
carries the first onto the second. -/
theorem exists_discs_or_exists_diffeomorph_isotopy (o : Manifold.Orientation (𝓡 2) S)
    (x y : Canon.SimpleClosedCurve (𝓡 2) S) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h : LoopHomotopic x.toFun fun s => y.toFun (ε * s)) :
    (∃ e e' : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
      (closedBall 0 1 ⊆ e.target ∧ x.range = e.symm '' sphere 0 1) ∧
      closedBall 0 1 ⊆ e'.target ∧ y.range = e'.symm '' sphere 0 1) ∨
    ∃ (g : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S) (G : I → S ≃ₜ S), Continuous (fun q : I × S => G q.1 q.2) ∧
      G 0 = Homeomorph.refl S ∧ G 1 = g.toHomeomorph ∧ g '' x.range = y.range := by
  obtain ⟨M, _, _, _, o', Φ, -⟩ :=
    Manifold.exists_overHalfSpace (m := 2) finrank_euclideanSpace_fin o
  have : T2Space M := Φ.toHomeomorph.t2Space
  have : BoundarylessManifold (𝓡∂ 2) M := ⟨fun p =>
    ((Φ.symm.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint⟩
  have hh : LoopHomotopic (fun s => Φ (x.toFun (1 * s))) fun s => Φ (y.toFun (ε * s)) := by
    simpa [Function.comp_def] using h.comp Φ.contMDiff.continuous
  by_cases hnull : ∃ p, LoopHomotopic (fun s => Φ (x.toFun (1 * s))) fun _ => p
  · obtain ⟨p, hp⟩ := hnull
    obtain ⟨e, he⟩ := exists_disc_of_loopHomotopic_const o' Φ x (.inl rfl) hp
    obtain ⟨e', he'⟩ := exists_disc_of_loopHomotopic_const o' Φ y hε (hh.symm.trans hp)
    exact .inl ⟨e, e', he, he'⟩
  refine .inr ?_
  push Not at hnull
  have hγ := isCurveSystem_diffeomorph_comp Φ (z := fun _ : Fin 1 => x) (δ := fun _ => 1)
    (fun _ => .inl rfl) fun i j hij => absurd (Subsingleton.elim i j) hij
  have hγ' := isCurveSystem_diffeomorph_comp Φ (z := fun _ : Fin 1 => y) (δ := fun _ => ε)
    (fun _ => hε) fun i j hij => absurd (Subsingleton.elim i j) hij
  obtain ⟨-, Ψ, h1, h0, him⟩ :=
    CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic o' hγ hγ' (fun _ => hnull) fun _ => hh
  rw [iUnion_range_comp_mul Φ (fun _ => .inl rfl), iUnion_range_comp_mul Φ fun _ => hε,
    iUnion_const, iUnion_const] at him
  let G : I → S ≃ₜ S := fun t => Φ.toHomeomorph.trans
    ((Skein.SurfaceDiagram.timeMap Ψ.toHomeomorph h1 t).trans Φ.toHomeomorph.symm)
  let g : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S :=
    Φ.trans ((Skein.SurfaceDiagram.timeDiffeo Ψ h1 1).trans Φ.symm)
  refine ⟨g, G, ?_, Homeomorph.ext fun p => ?_, Homeomorph.ext fun p => ?_, ?_⟩
  · exact Φ.toHomeomorph.symm.continuous.comp (continuous_snd.comp (Ψ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (Φ.toHomeomorph.continuous.comp continuous_snd))))
  · show Φ.symm (Ψ (((0 : I) : ℝ), Φ p)).2 = p
    rw [Set.Icc.coe_zero, h0, Φ.symm_apply_apply]
  · rfl
  · rw [show ⇑g = Φ.symm ∘ (fun p => (Ψ (1, p)).2) ∘ Φ from rfl,
      image_comp, image_comp, him, ← image_comp]
    simp

end FurtherProofs.DInvariant.Surface
