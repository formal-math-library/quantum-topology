/-
The smooth structure of the circle bundle over the irreducible locus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Frame

/-!
# The smooth structure of the circle bundle

The part of the circle bundle of a `RelatorLine` over the irreducible locus of the moduli space is a
manifold for which the local frames are smooth.  A smooth family of unit vectors gives a smooth map
to it, and near every point it has a smooth lift to the unit vectors.

## Main definitions and results

* `FurtherTheory.Faithful.RelatorLine.IsBundleAtlas`: atlases for which the frames are smooth.
* `FurtherTheory.Faithful.RelatorLine.exists_isBundleAtlas`: they exist.
* `FurtherTheory.Faithful.RelatorLine.IsBundleAtlas.contMDiffAt_toTotalIrr`: smooth families of
  vectors have smooth classes.
* `FurtherTheory.Faithful.RelatorLine.IsBundleAtlas.exists_lift`: smooth local lifts.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

attribute [local instance] finrank_real_complex_fact' in
/-- The inclusion of the circle in the complex numbers is smooth. -/
theorem contMDiff_coe_circle : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle => (c : ℂ)) :=
  contMDiff_coe_sphere (E := ℂ) (n := 1)

variable {g n : ℕ} {d : ZMod n}

namespace RelatorLine

variable {L : RelatorLine g n d}

/-- A rotated smooth family of vectors is smooth. -/
theorem IrrVector.contMDiffAt_rotate {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P]
    {f : P → L.IrrVector} {c : P → Circle} {p : P}
    (hf : ContMDiffAt I 𝓘(ℝ, L.Coord) ∞ (fun q => (f q).coord) p)
    (hc : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun q => (c q : ℂ)) p) :
    ContMDiffAt I 𝓘(ℝ, L.Coord) ∞ (fun q => ((f q).rotate (c q)).coord) p := by
  have h : ContDiff ℝ ∞ fun x : ℂ × L.Coord => (x.2.1, x.1 • x.2.2) := by fun_prop
  exact h.contMDiff.contMDiffAt.comp p (hc.prodMk_space hf)

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

/-- The vector at a position over the domain of a frame depends smoothly on the position. -/
theorem LocalFrame.contMDiffAt_rotate_vector (F : L.LocalFrame)
    {x : irreducibleModuli g n d × Circle} (hx : x.1 ∈ F.domain) :
    ContMDiffAt ((𝓡 (moduliDim g n)).prod (𝓡 1)) 𝓘(ℝ, L.Coord) ∞
      (fun y : irreducibleModuli g n d × Circle => ((F.vector y.1).rotate y.2).coord) x :=
  IrrVector.contMDiffAt_rotate ((F.contMDiffAt_vector x.1 hx).comp x contMDiffAt_fst)
    (contMDiff_coe_circle.contMDiffAt.comp x contMDiffAt_snd)

variable (L) in
/-- An atlas of the circle bundle over the irreducible locus for which the local frames identify
the bundle smoothly with the product of the base and the circle. -/
def IsBundleAtlas [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) L.TotalIrr] : Prop :=
  ∀ F : L.LocalFrame,
    ContMDiffOn (𝓡 (moduliDim g n + 1)) ((𝓡 (moduliDim g n)).prod (𝓡 1)) ∞ F.trivialisation
        F.trivialisation.source ∧
      ContMDiffOn ((𝓡 (moduliDim g n)).prod (𝓡 1)) (𝓡 (moduliDim g n + 1)) ∞
        F.trivialisation.symm F.trivialisation.target

variable (L) in
/-- The circle bundle over the irreducible locus is a manifold. -/
theorem exists_isBundleAtlas [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]
    (hA : IsModuliAtlas g n d) (hg : 0 < g) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) L.TotalIrr)
      (_ : IsManifold (𝓡 (moduliDim g n + 1)) ∞ L.TotalIrr), L.IsBundleAtlas := by
  let φ : (EuclideanSpace ℝ (Fin (moduliDim g n)) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n + 1)) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine exists_chartedSpace_of_openPartialHomeomorph ((𝓡 (moduliDim g n)).prod (𝓡 1))
    φ.toHomeomorph ?_ ?_ (fun F : L.LocalFrame => F.trivialisation) (fun q => ?_)
    fun F F' x hx => ?_
  · rw [← modelWithCornersSelf_prod]
    exact φ.contDiff.contMDiff
  · rw [← modelWithCornersSelf_prod]
    exact φ.symm.contDiff.contMDiff
  · obtain ⟨F, hF⟩ := L.exists_localFrame hA hg q.base
    exact ⟨F, hF⟩
  · refine ContMDiffAt.contMDiffWithinAt ?_
    have hx₁ : x.1 ∈ F.domain := hx.1.1
    have hx₂ : x.1 ∈ F'.domain := by
      have h : (F.point x).base ∈ F'.domain := hx.2
      rwa [F.base_point] at h
    have h₁ : ∀ y, (F'.trivialisation (F.trivialisation.symm y)).1 = y.1 := fun y => by
      rw [F'.trivialisation_fst, F.trivialisation_symm_apply, F.base_point]
    have h₂ : ContMDiffAt ((𝓡 (moduliDim g n)).prod (𝓡 1)) (𝓡 1) ∞
        (fun y => (F'.trivialisation (F.trivialisation.symm y)).2) x := by
      refine IrrVector.contMDiffAt_rotation hg (f := fun y => F'.vector y.1)
        ((F'.contMDiffAt_vector x.1 hx₂).comp x contMDiffAt_fst)
        (F.contMDiffAt_rotate_vector hx₁) (Filter.Eventually.of_forall fun y => ?_)
      have h := F'.point_trivialisation (F.trivialisation.symm y)
      rwa [LocalFrame.point, h₁] at h
    refine (contMDiffAt_fst.prodMk h₂).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => Prod.ext (h₁ y) rfl)

namespace IsBundleAtlas

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) L.TotalIrr]

/-- The projection of the bundle to the irreducible locus is smooth. -/
theorem contMDiff_base (hB : L.IsBundleAtlas) (hA : IsModuliAtlas g n d) (hg : 0 < g) :
    ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞
      (TotalIrr.base : L.TotalIrr → irreducibleModuli g n d) := fun q => by
  obtain ⟨F, hF⟩ := L.exists_localFrame hA hg q.base
  have h := (hB F).1.contMDiffAt (F.trivialisation.open_source.mem_nhds hF)
  exact (contMDiffAt_fst.comp q h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => (F.trivialisation_fst q).symm)

/-- The classes of a smooth family of vectors form a smooth family. -/
theorem contMDiffAt_toTotalIrr [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]
    (hB : L.IsBundleAtlas) (hA : IsModuliAtlas g n d) (hg : 0 < g) {E H P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace P] [ChartedSpace H P] {f : P → L.IrrVector} {p : P}
    (hf : ContMDiffAt I 𝓘(ℝ, L.Coord) ∞ (fun q => (f q).coord) p) :
    ContMDiffAt I (𝓡 (moduliDim g n + 1)) ∞ (fun q => (f q).toTotalIrr) p := by
  obtain ⟨F, hF⟩ := L.exists_localFrame hA hg (f p).rep.toModuli
  have h₁ := hA.contMDiffAt_toModuli hg (IrrVector.isSmoothFamilyAt_rep hf)
  have h₂ : ContMDiffAt I (𝓡 1) ∞ (fun q => (F.trivialisation (f q).toTotalIrr).2) p := by
    refine IrrVector.contMDiffAt_rotation hg (f := fun q => F.vector (f q).rep.toModuli)
      ((F.contMDiffAt_vector _ hF).comp p h₁) hf (Filter.Eventually.of_forall fun q => ?_)
    have h := F.point_trivialisation (f q).toTotalIrr
    rwa [LocalFrame.point, F.trivialisation_fst] at h
  have h₃ := (hB F).2.contMDiffAt (F.trivialisation.open_target.mem_nhds
    (x := ((f p).rep.toModuli, (F.trivialisation (f p).toTotalIrr).2)) ⟨hF, Set.mem_univ _⟩)
  refine (h₃.comp p (h₁.prodMk h₂)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  exact (F.point_trivialisation (f q).toTotalIrr).symm.trans
    (congrArg F.point (Prod.ext (F.trivialisation_fst _) rfl))

/-- Near every point the bundle has a smooth lift to the vectors. -/
theorem exists_lift (hB : L.IsBundleAtlas) (hA : IsModuliAtlas g n d) (hg : 0 < g)
    (q₀ : L.TotalIrr) :
    ∃ Λ : L.TotalIrr → L.IrrVector, (∀ q, (Λ q).toTotalIrr = q) ∧ ∀ᶠ q in 𝓝 q₀,
      ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, L.Coord) ∞ (fun q => (Λ q).coord) q := by
  obtain ⟨F, hF⟩ := L.exists_localFrame hA hg q₀.base
  refine ⟨fun q => (F.vector (F.trivialisation q).1).rotate (F.trivialisation q).2,
    F.point_trivialisation, ?_⟩
  filter_upwards [F.trivialisation.open_source.mem_nhds hF] with q hq
  exact (F.contMDiffAt_rotate_vector (F.trivialisation.map_source hq).1).comp q
    ((hB F).1.contMDiffAt (F.trivialisation.open_source.mem_nhds hq))

/-- The rotations of the bundle are smooth. -/
theorem contMDiff_rotate [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]
    (hB : L.IsBundleAtlas) (hA : IsModuliAtlas g n d) (hg : 0 < g) :
    ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) (𝓡 (moduliDim g n + 1)) ∞
      fun x : ℝ × L.TotalIrr => x.2.rotate (Circle.exp x.1) := fun x => by
  obtain ⟨Λ, hΛ, hΛs⟩ := hB.exists_lift hA hg x.2
  have h := hB.contMDiffAt_toTotalIrr hA hg (IrrVector.contMDiffAt_rotate
    (c := fun x : ℝ × L.TotalIrr => Circle.exp x.1) (p := x)
    (ContMDiffAt.comp (g := fun q => (Λ q).coord) x hΛs.self_of_nhds contMDiffAt_snd)
    ((contMDiff_coe_circle.comp contMDiff_circleExp).contMDiffAt.comp x contMDiffAt_fst))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  exact congrArg (TotalIrr.rotate (Circle.exp y.1)) (hΛ y.2).symm

/-- The projection of the bundle is a submersion. -/
theorem surjective_mfderiv_base [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]
    (hB : L.IsBundleAtlas) (hA : IsModuliAtlas g n d) (hg : 0 < g) (q : L.TotalIrr) :
    Function.Surjective (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n))
      (TotalIrr.base : L.TotalIrr → irreducibleModuli g n d) q) := by
  obtain ⟨F, hF⟩ := L.exists_localFrame hA hg q.base
  have hq : F.point (q.base, (F.trivialisation q).2) = q := by
    conv_rhs => rw [← F.point_trivialisation q, ← Prod.eta (F.trivialisation q)]
    rw [F.trivialisation_fst]
  have h : ContMDiffAt (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n + 1)) ∞
      (fun m => F.point (m, (F.trivialisation q).2)) q.base :=
    hB.contMDiffAt_toTotalIrr hA hg (IrrVector.contMDiffAt_rotate
      (c := fun _ => (F.trivialisation q).2) (F.contMDiffAt_vector _ hF) contMDiffAt_const)
  intro v
  have h₁ := mfderiv_comp_apply_of_eq (g := TotalIrr.base (L := L)) q.base
    ((hB.contMDiff_base hA hg q).mdifferentiableAt (by simp)) (h.mdifferentiableAt (by simp)) hq v
  rw [show TotalIrr.base ∘ (fun m => F.point (m, (F.trivialisation q).2)) = id from
    funext fun m => F.base_point _, mfderiv_id] at h₁
  exact ⟨_, h₁.symm⟩

end IsBundleAtlas

end RelatorLine

end FurtherTheory.Faithful
