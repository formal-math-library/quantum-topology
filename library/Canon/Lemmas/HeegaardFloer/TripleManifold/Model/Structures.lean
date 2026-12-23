/-
Almost complex structures on the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.PairClass
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Fields

/-!
# Almost complex structures from fields of the handlebodies

Vector fields of the handlebodies of a Heegaard triple without zeros give almost complex structures
of the four-manifold, and continuous families of them give one `Spin^c` structure.  Where the field
of a handlebody is the direction of the time or its opposite, it is a positive normal of the complex
tangencies.

## Main result

* `FloerAnalysis.TripleManifold.IsGluing.exists_pair`: the almost complex structures.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- The empty set is a compact one-manifold. -/
private theorem isEmbeddedOneManifold_empty {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] :
    IsEmbeddedOneManifold (∅ : Set X) := by
  refine ⟨0, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, .of_subsingleton _, ?_⟩
  ext x
  simp

namespace TripleManifold

open Manifold3 FloerTheory.NegativeDefinite.SpinC

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {V : Fin 3 → Type}
  [∀ i, TopologicalSpace (V i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)]
  {k : ∀ i, S × ℝ → V i} [∀ i, IsManifold (𝓡 3) ∞ (V i)] {φ : unitInterval → SideFields V}

/-- A member of a family of fields is a constant family. -/
theorem IsSideFamily.const (h : IsSideFamily k φ) (s : unitInterval) :
    IsSideFamily k fun _ => φ s where
  continuousOn_fst := h.continuousOn_fst.comp
    (f := fun q : (unitInterval × unitInterval) × V 0 => ((s, q.1.2), q.2)) (by fun_prop)
    fun _ hq => ⟨trivial, hq.2⟩
  continuousOn_snd := h.continuousOn_snd.comp
    (f := fun q : unitInterval × V 1 => (s, q.2)) (by fun_prop) fun _ hq => ⟨trivial, hq.2⟩
  continuousOn_trd := h.continuousOn_trd.comp
    (f := fun q : unitInterval × V 2 => (s, q.2)) (by fun_prop) fun _ hq => ⟨trivial, hq.2⟩
  fst_ne_zero _ := h.fst_ne_zero s
  snd_ne_zero _ := h.snd_ne_zero s
  trd_ne_zero _ := h.trd_ne_zero s
  exists_snd _ := h.exists_snd s
  exists_trd _ := h.exists_trd s

variable {X : Type} [TopologicalSpace X] {j : ∀ i, unitInterval × V i → X} {f : ℂ × S → X}
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [T2Space X] [CompactSpace X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  [CompactSpace S] [∀ i, T2Space (V i)] {d : ℕ} {g : Fin 3 → Fin d → Circle → S}
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oV : ∀ i, Manifold.Orientation (𝓡 3) (V i)}
  {w : ∀ i, ∀ y : V i, TangentSpace (𝓡 3) y}

/-- **Almost complex structures from fields of the handlebodies.** -/
theorem IsGluing.exists_pair (h : IsGluing k j f)
    (hj : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hjo : ∀ i, ((Manifold.Orientation.icc 0 1).prod (oV i)).Preserves oX (j i))
    (hV : ∀ i, IsOpenHandlebody oS (oV i) (g i) (k i))
    (hw : ∀ i q, w i (k i q) =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k i) q ((0 : ℂ), (1 : ℝ))) :
    ∃ P : {φ : SideFields V // IsSideFamily k fun _ => φ} → AlmostComplexPair oX,
      (∀ (φ) (hφ : IsSideFamily k φ),
        (P ⟨φ 0, hφ.const 0⟩).spinC = (P ⟨φ 1, hφ.const 1⟩).spinC) ∧
      ∀ φ, (P φ).punctures = ∅ ∧
        (∀ r, ∀ y ∈ (k 0 '' (univ ×ˢ Ioi 0))ᶜ, φ.1.fst r y = w 0 y →
          IsPositiveNormalAt (oV 0) (fun y => j 0 (r, y)) (P φ).J y (w 0 y)) ∧
        (∀ y ∈ (k 1 '' (univ ×ˢ Ioi 0))ᶜ, φ.1.snd y = -w 1 y →
          IsPositiveNormalAt (-oV 1) (fun y => j 1 (1, y)) (P φ).J y (-w 1 y)) ∧
        ∀ y ∈ (k 2 '' (univ ×ˢ Ioi 0))ᶜ, φ.1.trd y = -w 2 y →
          IsPositiveNormalAt (-oV 2) (fun y => j 2 (0, y)) (P φ).J y (-w 2 y) := by
  obtain ⟨T, v, hT, hv⟩ := h.exists_fields hj hjo hV hw
  obtain ⟨m⟩ : Nonempty (Metric4 X) := FloerAnalysis.exists_riemannianMetric_of_modelWithCorners
  let F (φ : {φ : SideFields V // IsSideFamily k fun _ => φ}) : IndependentFields X :=
    { points := ∅
      isInterior := by simp
      fst := T
      snd := v φ.1
      continuousOn_fst := hT.continuousOn
      continuousOn_snd := ((hv _ φ.2).1.comp (f := fun x => (0, x)) (by fun_prop)).continuousOn
      independent := fun x _ => (hv _ φ.2).2.1 0 x }
  refine ⟨fun φ => pairOfFields oX m (F φ), fun φ hφ => ?_, fun φ => ⟨rfl, ?_⟩⟩
  · refine pairOfFields_spinC_eq (C := ∅) isEmbeddedOneManifold_empty (by simp [F]) (by simp [F])
      (T := fun _ => T) (v := fun t => v (φ (projIcc 0 1 zero_le_one t)))
      (hT.comp continuous_snd).continuousOn
      ((hv φ hφ).1.comp (f := fun q : ℝ × X => (projIcc 0 1 zero_le_one q.1, q.2))
        (by fun_prop)).continuousOn (fun t _ x _ => (hv φ hφ).2.1 _ x) fun x _ => ⟨rfl, ?_, rfl, ?_⟩
    · exact congrArg (fun r => v (φ r) x) (projIcc_left _)
    · exact congrArg (fun r => v (φ r) x) (projIcc_right _)
  · refine (hv _ φ.2).2.2 0 _ (fun x => ?_) fun x => pairOfFields_J_fst (by simp [F])
    exact (pairOfFields oX m (F φ)).isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x (by
      simp [pairOfFields, F])

end TripleManifold

end FloerAnalysis
