/-
Every Spin^c structure of a rational homology sphere has generators, by counting.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldFlows
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.ClassCount
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.FrameExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Proofs.EulerDiagram

/-!
# Counting `Spin^c` structures of a rational homology sphere

A rational homology sphere with a diagram and a compatible field has at most as many classes of
fields without zeros as `H₁` has elements.  The generators of a diagram fall into exactly as many
classes of being joined by disks, so when each generator has a class and two of one class are
joined, every class has generators and its generators are closed under being joined.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2.6.

## Main results

* `FloerAnalysis.SpinClass.card_vectorFieldClass_le`: at most `|H₁|` classes.
* `FloerAnalysis.SpinClass.spinGenerators_nonempty_and_joined`: generators of every class.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **At most `|H₁|` classes** of fields without zeros, for a rational homology sphere with a
diagram that has a compatible field. -/
theorem card_vectorFieldClass_le (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) {w : ∀ q : Y, TangentSpace (𝓡 3) q}
    (hw : IsGeneratorSpinClass.IsCompatibleField D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i) w) :
    Finite (Manifold.VectorFieldClass (𝓡 3) Y) ∧
      Nat.card (Manifold.VectorFieldClass (𝓡 3) Y) ≤ Manifold3.firstHomologyOrder Y := by
  classical
  have : ConnectedSpace Y := hY.2.2.2.2.1
  obtain ⟨e, he⟩ := exists_isLocalFrameOn o
  obtain ⟨a, b, u, lab, hab, hnull, hfin, hcard, -, -⟩ :=
    CrossingRing.exists_label_of_isRationalHomologySphere hY D hg
  have hpt := D.isDiagram.isPointed
  have hH : D.lowerBody ∪ D.upperBody = univ :=
    hpt.isHeegaardSplitting.union_eq_univ
  obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨G, hGb, hGl, hGc⟩ :=
    exists_lowerFlow (isCompatibleField_neg hw) (union_comm D.upperBody D.lowerBody ▸ hH)
  let j : D.Surface ≃ₜ F.level := D.isDiagram.complexStructure.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (D.isDiagram.complexStructure.range_eq.trans hFl.symm))
  have hj : ∀ p, (j p : Y) = D.inclusion p := fun _ => rfl
  let a' : Fin D.genus → C(Circle, F.level) := fun i => (j : C(D.Surface, F.level)).comp (a i)
  let b' : Fin D.genus → C(Circle, F.level) := fun i => (j : C(D.Surface, F.level)).comp (b i)
  obtain ⟨hz, hzab⟩ := hpt.basepoint_mem 0
  have hzc : ∀ i, D.inclusion D.basepoint ∉ range (D.inclusion ∘ D.lower i) ∧
      D.inclusion D.basepoint ∉ range (D.inclusion ∘ D.upper i) := fun i =>
    ⟨fun h => hzab (Or.inl (mem_iUnion.2 ⟨i, h⟩)), fun h => hzab (Or.inr (mem_iUnion.2 ⟨i, h⟩))⟩
  obtain ⟨f, hf⟩ := exists_injective_to_degreeQuotient he F G (by rw [hFb, hGb, hH])
    (by rw [hFb, hGb, hFl]) (by rw [hGl, hFl, inter_comm]) (a := a') (b := b')
    (fun i => j.injective.comp (hab i).2.2.1) (fun i => j.injective.comp (hab i).2.2.2)
    (fun i => (congrArg range (funext fun r => (hj _).trans
      (congrArg D.inclusion (congrFun (hab i).1 r)))).trans (hFc i).symm)
    (fun i => (congrArg range (funext fun r => (hj _).trans
      (congrArg D.inclusion (congrFun (hab i).2.1 r)))).trans (hGc i).symm)
    (z := D.inclusion D.basepoint) (hFl ▸ hz) (fun i => hFc i ▸ (hzc i).1)
    (fun i => hGc i ▸ (hzc i).2)
  -- degrees along the upper circles
  set N := CrossingRing.degreeMatrix u b
  let dB : Bruschlinsky.H1 F.level →ₗ[ℤ] Fin D.genus → ℤ :=
    LinearMap.pi fun i => Bruschlinsky.degree (b' i)
  set S := (degreeKer a').map dB
  have hcol : Submodule.span ℤ (range N.transpose) ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, rfl⟩
    have hdeg : ∀ c : C(Circle, D.Surface),
        ((u m).comp (j.symm : C(F.level, D.Surface))).comp ((j : C(D.Surface, F.level)).comp c) =
          (u m).comp c := fun c =>
      ContinuousMap.ext fun r => congrArg (u m) (j.symm_apply_apply (c r))
    refine ⟨Bruschlinsky.cls ((u m).comp (j.symm : C(F.level, D.Surface))),
      mem_degreeKer.2 fun k => (congrArg Circle.degree (hdeg (a k))).trans (hnull m k),
      funext fun i => ?_⟩
    show Bruschlinsky.degree (b' i) (Bruschlinsky.cls _) = N.transpose m i
    rw [Bruschlinsky.degree_cls, hdeg]
    rfl
  have hcardN : Nat.card ((Fin D.genus → ℤ) ⧸ Submodule.span ℤ (range N.transpose)) =
      Manifold3.firstHomologyOrder Y :=
    (Matrix.natCard_quotient_span_range _).trans (by
      rw [Matrix.det_transpose, ← Matrix.natCard_quotient_span_range, hcard])
  have hne : Manifold3.firstHomologyOrder Y ≠ 0 := hcard ▸ Nat.card_pos.ne'
  have : Finite ((Fin D.genus → ℤ) ⧸ Submodule.span ℤ (range N.transpose)) :=
    Nat.finite_of_card_ne_zero (hcardN.trans_ne hne)
  have hsurj := Submodule.factor_surjective hcol
  have : Finite ((Fin D.genus → ℤ) ⧸ S) := Finite.of_surjective _ hsurj
  let h : Bruschlinsky.H1 F.level ⧸ (degreeKer a' ⊔ degreeKer b') →ₗ[ℤ] (Fin D.genus → ℤ) ⧸ S :=
    (degreeKer a' ⊔ degreeKer b').mapQ S dB (sup_le (Submodule.le_comap_map _ _) fun x hx => by
      show dB x ∈ S
      rw [show dB x = 0 from hx]
      exact zero_mem _)
  have hinj : Injective h := by
    refine (injective_iff_map_eq_zero h).2 fun x hx => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨k, hk, hkx⟩ := (Submodule.Quotient.mk_eq_zero S).1
      (show Submodule.Quotient.mk (p := S) (dB x) = 0 from hx)
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup.2
      ⟨k, hk, x - k, ?_, add_sub_cancel k x⟩)
    show dB (x - k) = 0
    rw [map_sub, hkx, sub_self]
  exact ⟨Finite.of_injective _ (hinj.comp hf),
    ((Nat.card_le_card_of_injective _ (hinj.comp hf)).trans
      (Nat.card_le_card_of_surjective _ hsurj)).trans hcardN.le⟩

/-- **Every class has generators, closed under being joined**, on a diagram of a rational homology
sphere in which each generator has a class and two generators of one class are joined. -/
theorem spinGenerators_nonempty_and_joined (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (hclass : ∀ x : D.Generator, ∃ s, x ∈ D.spinGenerators s)
    (hconv : ∀ s, ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s,
      Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) (y : D.SymProduct)))
    (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    (D.spinGenerators t).Nonempty ∧ ∀ x ∈ D.spinGenerators t, ∀ y : D.Generator,
      Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) (y : D.SymProduct)) → y ∈ D.spinGenerators t := by
  classical
  obtain ⟨a, b, u, lab, -, -, hfin, hcard, hlab, hodd⟩ :=
    CrossingRing.exists_label_of_isRationalHomologySphere hY D hg
  choose rep hrep using fun η => Set.nonempty_of_ncard_ne_zero (hodd η).pos.ne'
  choose cl hcl using hclass
  -- a label for each class
  have hinj : Injective fun η => cl (rep η) := fun η η' h => by
    have hy := hcl (rep η')
    rw [← show cl (rep η) = cl (rep η') from h] at hy
    exact (hrep η).symm.trans (((hlab _ _).1 (hconv _ _ (hcl (rep η)) _ hy)).trans (hrep η'))
  obtain ⟨-, -, w, hw, -⟩ := hcl (rep 0)
  obtain ⟨hfinite, hle⟩ := card_vectorFieldClass_le hY D hg hw
  have := hfinite
  have := hfin
  have hbij : Bijective fun η => cl (rep η) :=
    hinj.bijective_of_nat_card_le (hle.trans hcard.ge)
  have key : ∀ s, ∀ x ∈ D.spinGenerators s, cl (rep (lab x)) = s := fun s x hx => by
    obtain ⟨η, hη⟩ := hbij.2 s
    have h := hcl (rep η)
    rw [show cl (rep η) = s from hη] at h
    rw [← show cl (rep η) = s from hη, (hlab _ _).1 (hconv s x hx _ h), hrep η]
  obtain ⟨η, hη⟩ := hbij.2 t
  refine ⟨⟨rep η, hη ▸ hcl (rep η)⟩, fun x hx y hxy => ?_⟩
  rw [← key t x hx, (hlab x y).1 hxy, key (cl y) y (hcl y)]
  exact hcl y

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
