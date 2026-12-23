/-
The core circle of the meridian band of the surgery diagram is the meridian of the surgery.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.MeridianLinking
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalDiagram

/-!
# The meridian on the diagram of a surgery

The diagram of a surgery has its surface in the surgered manifold through the map of a filling,
which is a surgery map.  The core circle of the band of the meridian goes to the image of a
meridian of the tube, so it has the class of `FarFloer.Cosmetic.exists_isLinkingValue_meridian`.

## Main results

* `FarFloer.Cosmetic.isSurgeryMap_extend`
* `FarFloer.Cosmetic.exists_complexDiagram_filling`
* `FarFloer.Cosmetic.exists_meridianCurves`
-/

noncomputable section

open Set Function Metric Canon Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer
  KnotFloer.SurgeryFormula FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula
open scoped Manifold ContDiff Real

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open _root_.FarFloer.Cosmetic
open FurtherProofs.RationalSurgery

section Filling

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
  {p q r s : ℤ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **The map of a filling is a surgery map.** -/
theorem isSurgeryMap_extend (hTo : T.PreservesOrientation oY)
    (Fl : Filling oY T p q r s M oM) :
    IsSurgeryMap oY T (fun _ => p) (fun _ => q) oM Fl.extend := by
  have he : (fun y : K.complement => Fl.extend y) = Fl.e := funext fun y => Fl.extend_apply y
  refine ⟨inferInstance, hTo, fun _ => Fl.h, fun _ => r, fun _ => s, ?_⟩
  rw [he]
  refine ⟨Fl.isOpenEmbedding, Fl.contMDiff_e, Fl.orientation, fun _ => Fl.contMDiff_h,
    fun _ => Fl.preserves_h, ?_, fun _ => Fl.det, fun i y t u θ hy => ?_,
    fun i j t t' w w' hx => ?_, fun i t => ?_⟩
  · rw [iUnion_const]
    exact Fl.cover
  · rw [Fl.extend_apply]
    exact Fl.glue' i y t u θ hy
  · exact ⟨Subsingleton.elim i j, Fl.h_injective hx⟩
  · exact SurgeryData.core_notMem_range (T := T) (p := fun _ => p) (q := fun _ => q)
      (r := fun _ => r) (s := fun _ => s) (h := fun _ => Fl.h) Fl.isOpenEmbedding.isInducing
      (fun _ => Fl.contMDiff_h.continuous) Fl.glue' i t

end Filling

section Diagram

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {t : ℕ}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ}
  {L : ℤ → ℝ → ℝ} {γ : Circle → S}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}

/-- **The diagram of a surgery through the map of a filling**: the surface of the complex diagram
of `KnotFloer.SurgeryFormula.IsFractionalSystem.exists_complexDiagram`, named. -/
theorem exists_complexDiagram_filling
    (D : IsFractionalSystem T φ (level C ∘ Φ) F a₀ δ₀ σ q N ε b η L γ)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ)
    (hM : IsOrientedDehnSurgery oY T (fun _ => N) (fun _ => (q : ℤ)) oM)
    {wave : ℝ → ℝ} (hwave : Continuous wave) (hper : Periodic wave (2 * π))
    (hs : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (update (fun j => graphCircle (F.band j) wave) F.μ γ j))
    (hd : CurveFamily.IsCurveFamily (update (fun j => graphCircle (F.band j) wave) F.μ γ))
    (hc : IsPreconnected (circleSet (update (fun j => graphCircle (F.band j) wave) F.μ γ))ᶜ)
    (hcr : CurveFamily.Crosses F.lower (update (fun j => graphCircle (F.band j) wave) F.μ γ))
    {p : S} (hp : p ∉ circleSet F.lower ∪
      circleSet (update (fun j => graphCircle (F.band j) wave) F.μ γ)) :
    ∃ g : Y → M, IsSurgeryMap oY T (fun _ => N) (fun _ => (q : ℤ)) oM g ∧
      ∃ H₁ H₂ : Set M, IsComplexHeegaardDiagram oM (t + 1) 1 H₁ H₂
        (fun i => (g ∘ (level C ∘ Φ)) ∘ F.lower i)
        (fun i => (g ∘ (level C ∘ Φ)) ∘ update (fun j => graphCircle (F.band j) wave) F.μ γ i)
        ((g ∘ (level C ∘ Φ)) ∘ fun _ : Fin 1 => p) (g ∘ (level C ∘ Φ)) := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  obtain ⟨u, v, huv⟩ := D.strands.coprime
  obtain ⟨Fl⟩ := Filling.nonempty_of_isOrientedDehnSurgery hM (r := -u) (s := v)
    (show v * N - (q : ℤ) * (-u) = 1 by linarith)
  exact ⟨Fl.extend, isSurgeryMap_extend hM.2.1 Fl, _, _,
    h.isComplexDiagram Fl hφ hH hoS hΦ F.lower_isSmoothEmbedding hs F.lower_disjoint
      hd.disjoint F.lower_isPreconnected hc
      (fun k => by rw [← range_comp]; simpa only [range_comp] using D.frame.lower_disc k)
      (D.exists_upperDisc h hφ Fl hwave hper) hcr (w := p) hp⟩

end Diagram

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- **The core of the meridian band is the meridian.**  Under a surgery map the meridian of the
tube and the core circle of the band of the meridian of a tube frame are two curves of one
class. -/
theorem exists_meridianCurves {N : BordismB.ClosedOrientedManifold 3} {p q : Fin 1 → ℤ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T p q N.orientation g)
    {t : ℕ} {φ : Fin t → E3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {F : WindingFrame S (t + 1)}
    {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} (W : IsTubeFrame T φ ι F a₀ δ₀ σ) :
    ∃ c m : C(Circle, N.carrier), (∀ w : Circle, c w = g (T.circleTube 0 (1, (w : ℂ)))) ∧
      (∀ s : ℝ, m (Circle.exp s) = g (ι (F.band F.μ (s, 0)))) ∧
      curveLoopClass m = curveLoopClass c := by
  obtain ⟨_, hTo, _, _, _, he, -⟩ := hg
  have hmem : ∀ (a : ℝ) (w : Circle),
      T.circleTube 0 (Circle.exp a, (w : ℂ)) ∈ K.complement := fun a w => by
    rw [T.circleTube_exp]
    exact T.mem_complement 0 a (Circle.coe_ne_zero w)
  let G : C(ℝ × Circle, N.carrier) :=
    ⟨fun v => g (⟨T.circleTube 0 (Circle.exp v.1, (v.2 : ℂ)), hmem v.1 v.2⟩ : K.complement),
      he.continuous.comp (((T.isOpenEmbedding_circleTube 0).continuous.comp
        (by fun_prop)).subtype_mk _)⟩
  let at' : ℝ → C(Circle, ℝ × Circle) := fun a => ⟨fun w => (a, w), by fun_prop⟩
  have hh : (at' a₀).Homotopic (at' 0) :=
    ⟨{ toFun := fun v => ((1 - (v.1 : ℝ)) * a₀, v.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun z => by simp [at']
       map_one_left := fun z => by simp [at'] }⟩
  refine ⟨G.comp (at' 0), G.comp (at' a₀), fun w => ?_, fun s => ?_, ?_⟩
  · show g (T.circleTube 0 (Circle.exp 0, (w : ℂ))) = _
    rw [Circle.exp_zero]
  · rw [W.level_band (s, 0) (by simp), W.angle_zero]
    simp [G, at', T.circleTube_exp]
  · exact curveLoopClass_comp_of_homotopic ((ContinuousMap.Homotopic.refl G).comp hh)
      (ContinuousMap.id Circle)

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
