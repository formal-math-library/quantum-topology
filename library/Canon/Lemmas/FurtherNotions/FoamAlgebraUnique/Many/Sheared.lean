/-
Framings of surfaces of four-space changed by tangent vectors.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.SmoothField

/-!
# Sheared framings

A framing stays one when tangent vectors of the surface are added to it, and if nothing is added
on the boundary, a diagram with the new framing is isotopic to the old one.

## Main results

* `Lasagna.Surface.exists_sheared`: the surface with the new framing.
* `Lasagna.Diagram.exists_sheared`: the isotopic diagram.
-/

open scoped Manifold ContDiff Topology
open Set Function Bundle Module

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The vector `v` with its image under a linear map that depends on its point added. -/
def shearVec (A : E4 → E4 →L[ℝ] E4) (v : TangentBundle (𝓡 4) E4) : TangentBundle (𝓡 4) E4 :=
  ⟨v.proj, fibreVec v + A v.proj (fibreVec v)⟩

/-- **The surface with the new framing.** -/
theorem Surface.exists_sheared (S : Surface (𝓡 4) E4) {A : E4 → E4 →L[ℝ] E4}
    (hA : ContDiff ℝ ∞ A)
    (ht : ∀ q ∈ S.frames, ∀ n : E4, A q.1.proj n ∈
      Submodule.span ℝ ({fibreVec q.1, fibreVec q.2} : Set E4)) :
    ∃ S' : Surface (𝓡 4) E4, S'.carrier = S.carrier ∧ S'.boundary = S.boundary ∧
      S'.frames = S.frames ∧ S'.normal = shearVec A '' S.normal := by
  classical
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hii, hid, hν, hνp, hνt, hc, hb, hf, hn⟩ :=
    S.exists_parametrization'
  refine ⟨{
    carrier := S.carrier
    boundary := S.boundary
    frames := S.frames
    normal := shearVec A '' S.normal
    exists_parametrization' := ⟨X, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, oX, i, fun s => shearVec A (ν s), hi, hii, hid, ?_, fun s => hνp s,
      fun s w h => ?_, hc, hb, hf, by rw [hn, ← range_comp]; rfl⟩ }, rfl, rfl, rfl, rfl⟩
  · have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ fun s => fibreVec (ν s) :=
      (contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4) (n := ∞)).comp hν
    have h2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ fun s =>
        fibreVec (ν s) + A (ν s).proj (fibreVec (ν s)) := by
      have h3 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4 →L[ℝ] E4) ∞ fun s => A (ν s).proj := by
        simp only [hνp]
        exact hA.contMDiff.comp hi
      exact h1.add (h3.clm_apply h1)
    intro s
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨?_, ?_⟩
    · have : (fun s => (shearVec A (ν s)).proj) = i := funext hνp
      exact this ▸ hi s
    · exact (h2 s).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        simp [shearVec])
  · let o₂ := _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun s)
    let c : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    set b := c.adjustToOrientation o₂
    have hq : ((⟨i s, mfderiv (𝓡∂ 2) (𝓡 4) i s (b 0)⟩ : TangentBundle (𝓡 4) E4),
        (⟨i s, mfderiv (𝓡∂ 2) (𝓡 4) i s (b 1)⟩ : TangentBundle (𝓡 4) E4)) ∈ S.frames :=
      hf.ge ⟨s, b, c.orientation_adjustToOrientation o₂, rfl⟩
    obtain ⟨u, v, he⟩ := Submodule.mem_span_pair.1 (ht _ hq (fibreVec (ν s)))
    have hw : fibreVec (ν s) + A (ν s).proj (fibreVec (ν s)) = mfderiv (𝓡∂ 2) (𝓡 4) i s w :=
      eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
    rw [hνp] at hw
    refine hνt s (w - (u • b 0 + v • b 1)) (Bundle.TotalSpace.ext (hνp s) (heq_of_eq ?_))
    rw [map_sub, map_add, map_smul, map_smul]
    exact eq_sub_of_add_eq ((congrArg (fibreVec (ν s) + ·) he).trans hw)

namespace Diagram

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- **The isotopic diagram with the new framing.** -/
theorem exists_sheared (D : Diagram L T) {A : E4 → E4 →L[ℝ] E4} (hA : ContDiff ℝ ∞ A)
    (ht : ∀ q ∈ D.surface.frames, ∀ n : E4, A q.1.proj n ∈
      Submodule.span ℝ ({fibreVec q.1, fibreVec q.2} : Set E4))
    (hb : ∀ x ∈ D.surface.boundary, A x = 0) :
    ∃ D' : Diagram L T, D'.ball = D.ball ∧ D'.surface.carrier = D.surface.carrier ∧
      D'.surface.boundary = D.surface.boundary ∧ D'.surface.frames = D.surface.frames ∧
      D'.surface.normal = shearVec A '' D.surface.normal ∧ D.IsIsotopicRel D' := by
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := D.surface.exists_sheared hA ht
  obtain ⟨D', hball, rfl⟩ := D.exists_withSurface S hSc hSb hSf fun v hv hvb => by
    rw [hSn]
    exact ⟨v, hv, by simp [shearVec, hb _ hvb]⟩
  obtain ⟨n, hn, hnn, hnt⟩ := D.surface.exists_framingField
  refine ⟨D', hball, hSc, hSb, hSf, hSn, D.isIsotopicRel_of_homotopy D'
    (fun i p _ => by rw [hball]) hSc.symm hSf.symm (fun t x => n x + t • A x (n x)) ?_
    (fun t _ q hq h => hnt q hq ?_) (fun t _ x hx => by simp [hb x hx]) ?_ ?_⟩
  · have h2 : ContinuousOn (fun p : ℝ × E4 => n p.2) (Icc (0 : ℝ) 1 ×ˢ D.surface.carrier) :=
      hn.comp continuous_snd.continuousOn fun p hp => hp.2
    exact h2.add (continuous_fst.continuousOn.smul
      ((hA.continuous.comp continuous_snd).continuousOn.clm_apply h2))
  · exact (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ t (ht q hq _))).1 h
  · rw [hnn]
    exact image_congr fun x _ => by simp
  · rw [hSn, hnn, image_image]
    exact image_congr fun x _ => by simp [shearVec]

end Diagram

end Lasagna

end
