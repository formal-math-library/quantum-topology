/-
Bundles of two model connections which agree off a compact set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseRegauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.EqualFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MarkedNear
import Canon.Lemmas.FurtherProofs.SingularCobordism.MarkedCobordism
import Canon.Lemmas.FurtherProofs.SingularCobordism.Positive
import Canon.Lemmas.FurtherProofs.SingularCobordism.PrescribedFrames
import Canon.Lemmas.FurtherProofs.SingularCobordism.SmoothIsomorphisms

/-!
# Bundles of model connections which agree off a compact set

Two model connections over `ℝ × S³` for one surface and one sheet agree off a compact set.  Then
their bundles over the orbifold may be chosen to be the same there, and near each point they are
isomorphic.

## Main result

* `FurtherProofs.Orbifold.IsCobordism.exists_isRelative`
-/

open scoped Manifold Quaternion
open Set SingularInstanton
open Metric (sphere)
open FurtherProofs.InstantonKnot (component readPath)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

attribute [local instance] fact_finrank_four

variable {S P : Set (ℝ × ℍ[ℝ])} {G R : Gram4} {A A' : PairPath}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  {K C : Set (ConeManifold D)}

/-- The bundle of a model connection over the frames of another one. -/
private theorem exists_isCobordism_of_frame (hD : IsStructureOf D S G) (hP : IsSheet S P)
    (hA' : IsSingularModelAlong S P A') (hR : IsCobordismFrame (sliceComplement S P) G R)
    (hF : IsCobordism (sliceComplement S P) G A R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) :
    ∃ (T' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F' : QuaternionBundle T'), IsCobordism (sliceComplement S P) G A' R F'
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
      T.IsIdentification T' (.refl _) := by
  obtain ⟨T₁, F₁, h₁⟩ := hD.exists_quaternionBundle hP hA' hR
  have h1 : T.IsPositive T₁ (.refl _) := MetricFrame.isPositive_of_over (S := sphereFrame.cylinder)
    (r := fun p : ConeManifold D => (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (r' := fun p : ConeManifold D => (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (fun _ _ => rfl) (fun y _ => (ConeManifold.contMDiff_proj y).mdifferentiableAt (by simp))
    h₁.isPositiveOver hF.isPositiveOver fun x _ => ⟨_, isLift_refl x⟩
  have h2 : T.IsIsometry T₁ (.refl _) := h₁.isOrthonormalOver.isIsometry hF.isOrthonormalOver
    (fun y _ => (ConeManifold.contMDiff_proj y).mdifferentiableAt (by simp)) h1 (fun _ _ => rfl)
    fun y _ => mem_of_mem_of_subset (hF.dense y) (closure_mono fun z hz => ⟨hz, hz⟩)
  exact h₁.exists_isIdentification hD (fun t x hx => hx.2.1) h2 (fun _ _ => rfl)
    fun y hy h => hF.isGivenOver y hy h.2

/-- **Bundles of model connections which agree off a compact set** may be chosen to be the same off
this set, and they are isomorphic near each point. -/
theorem IsCobordism.exists_isRelative (hD : IsStructureOf D S G) (hP : IsSheet S P)
    (hA : IsSingularModelAlong S P A) (hA' : IsSingularModelAlong S P A')
    (hR : IsCobordismFrame (sliceComplement S P) G R)
    (hF : IsCobordism (sliceComplement S P) G A R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (hK : IsCompact K) (hKC : Disjoint K C)
    (hAA : ∀ q : ConeManifold D, q ∉ K → toQuaternion q.2 ∈ sliceComplement S P q.1 → ∀ μ,
      component A' μ q.1 (toQuaternion q.2) = component A μ q.1 (toQuaternion q.2)) :
    ∃ (T' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F' : QuaternionBundle T'), IsCobordism (sliceComplement S P) G A' R F'
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
      F'.IsRelative F C := by
  obtain ⟨T₁, F₁, h₁, hT₁⟩ := exists_isCobordism_of_frame hD hP hA' hR hF
  set r : ConeManifold D → ℝ × ℍ[ℝ] := fun q => (q.1, toQuaternion q.2)
  set V : Set (ConeManifold D) := {q | (r q).2 ∈ sliceComplement S P (r q).1}
  have hV : IsOpen V := hF.isOpen_complement
  have hVr : (proj ⁻¹' V : Set (Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D))) ⊆
      regular := fun y hy => hD.mem_regular_iff.2 hy.2.1
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  -- off the compact set the bundles are isomorphic
  obtain ⟨Q, hQ, hm, U, hU, hmul, h1, h2⟩ := QuaternionBundle.exists_regauge_isIdentification
    (F := F₁) (F' := F) (j := .ofSet Kᶜ hKo) hV hF.dense hVr fun x hx => by
      obtain ⟨O, U, hxO, ⟨hO, b, hb⟩, hU⟩ := IsCobordism.exists_isIsoOver (x := x) (a := 0)
        (u := fun _ => 1) (fun y hy => hVr hy) hT₁ hF h₁ (.of_forall fun y =>
          ⟨QuaternionBundle.isConnection_zero.1.isSmoothAt y, fun _ => rfl⟩) <| by
          filter_upwards [hKo.mem_nhds hx] with y hyK hy
          obtain ⟨h2, h3⟩ := hF.isSmoothAt_const hy 1
          refine ⟨h2, norm_one, ?_⟩
          have h4 : F.gaugeTransform (fun _ => 1) 0 y = 0 := PiLp.ext fun i => by
            simp [QuaternionBundle.gaugeTransform_apply, h3, Ring.lie_def]
          rw [h4, add_zero]
          simp only [readPath, hAA y hyK hy]
      obtain ⟨e, W, B, c, he⟩ := hb.exists_lift (x := x) hxO
      have hKp := hKo.preimage (continuous_proj (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))))
      have he' : OrbifoldSpace.IsLift (.ofSet Kᶜ hKo) x (e.restrOpen _ hKp) :=
        (he.toIsLift.restr hKp (by rwa [mem_preimage, proj_lift])).congr fun y hy => ⟨hy.2, rfl⟩
      refine ⟨_, he', he'.contMDiffOn, he'.contMDiffOn_symm, ?_, W,
        fun k l y hy => he.isBundleMap.isCovered k l y hy.1, fun y hy => ?_⟩
      · have h3 (z) (hz : z ∈ (e.restrOpen _ hKp).source) : proj (e z) = proj z := he'.proj_apply hz
        refine h₁.isReading.isIdentification hF.isReading (a := 0)
          (he'.contMDiffOn.mono inter_subset_left) (he'.contMDiffOn_symm.mono inter_subset_left)
          (fun z hz => ?_) (fun z hz => ?_) (fun z hz => hz.2) (fun z hz => ?_) fun z hz μ => ?_
        · exact (congrArg r (h3 z hz.1)).trans (Prod.ext (zero_add _).symm rfl)
        · exact (congrArg (· ∈ V) (h3 z hz.1)).mpr hz.2
        · exact congrArg (fun q => R (r q).1 (r q).2) (h3 z hz.1)
        · exact (congrArg (fun q => component A' μ (r q).1 (r q).2) (h3 z hz.1)).trans
            (hAA _ hz.1.2 hz.2 μ)
      · rw [(he.apply_eq hy.1.1 (.inr (hVr hy.2))).1]
        exact LinearIsometryEquiv.ext fun q => by simp [hU _ (he.proj_mem_source hy.1.1) hy.2]
  have h3 : IsCobordism (sliceComplement S P) G A' R (F₁.regauge hQ hm U hU hmul) r :=
    h₁.regauge fun y hy => h2 y fun x _ (hxy : x = y) => hxy ▸ hy
  have h4 : (T₁.regauge Q hQ hm).IsIdentification T₁ (.refl _) := by
    refine MetricFrame.isIdentification_refl (O := Kᶜ) (hO := hKo) ?_ fun i z hz => ?_
    · simpa using h1.symm.toIsIdentification.trans hT₁
    · show ∑ l, Q (proj z) i l • T₁.cover.frame l z = _
      simp [(h2 _ fun x hx (hxz : x = proj z) => (hz (hxz ▸ hx)).elim).1, Matrix.one_apply]
  have h5 : (T₁.regauge Q hQ hm).IsIdentification T (.refl _) := by simpa using h4.trans hT₁.symm
  refine ⟨_, _, h3, h5, ⟨K, hK.isClosed, hK, hKC, by simpa using h1.symm⟩, fun x => ?_⟩
  -- near each point they are, as both are marked by the sheet
  obtain ⟨O, hO, g, hxO, hg, -⟩ := (h3.isMarked hD hP hA').exists_isConjugation_near
    ConeManifold.isLocallyDouble ConeManifold.isSharp (hD.isMarking hP) (hF.isMarked hD hP hA)
    (j := .refl _) (fun x _ => ⟨_, isLift_refl x⟩) (fun _ _ => .rfl) (mem_univ x)
  obtain ⟨V₁, hV₁, hmul₁, -⟩ := hg.exists_isCovered
  obtain ⟨U₁, b, hb, -⟩ := ((h5.restrOpen hO).of_eqOnSource (i := .ofSet O hO)
    ⟨(univ_inter O).symm, fun _ _ => rfl⟩).exists_isBundleMap hmul₁ fun y hy => by
      obtain ⟨e, W, he⟩ := hV₁ y ⟨mem_univ y, hy⟩
      exact ⟨e, W, he.congr fun z hz => ⟨(he.proj_mem_source hz).2, rfl, rfl⟩⟩
  exact ⟨O, hO, U₁, b, hxO, hb⟩

end FurtherProofs.Orbifold
