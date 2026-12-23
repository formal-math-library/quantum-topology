/-
Families of sections which are smooth near a parameter and a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt

/-!
# Smoothness of families at a point

Families of sections over a part of a manifold are smooth near some points only.  A family is smooth
near a parameter and a point if it is so in one gauge about the point.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothFamilyAt`: smoothness of a family near a
  parameter and a point.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmoothFamilyAt_iff`: smoothness in any gauge.
* `FurtherProofs.InstantonKnot.MetricBundle.isSmoothFamily_iff_forall`: smooth families.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {F : MetricBundle T V}
  {f g : P → M → V} {p : P} {x : M} {k : T.Index}

variable (F) in
/-- Near `p` and `x` the sections `f q` are smooth in the parameter and the point together. -/
def IsSmoothFamilyAt (f : P → M → V) (p : P) (x : M) : Prop :=
  ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ (fun z : P × M => F.read (T.index x) (f z.1) z.2) (p, x)

namespace IsSmoothFamilyAt

theorem congr_of_eventuallyEq (hf : F.IsSmoothFamilyAt f p x)
    (h : ∀ᶠ z in 𝓝 (p, x), g z.1 z.2 = f z.1 z.2) : F.IsSmoothFamilyAt g p x :=
  ContMDiffAt.congr_of_eventuallyEq hf (h.mono fun _ hz => congrArg _ hz)

/-- The members of the family are smooth near the point. -/
theorem isSmoothAt (hf : F.IsSmoothFamilyAt f p x) : F.IsSmoothAt (f p) x :=
  ContMDiffAt.comp (g := fun z : P × M => F.read (T.index x) (f z.1) z.2) x hf
    (contMDiffAt_const.prodMk contMDiffAt_id)

theorem add (hf : F.IsSmoothFamilyAt f p x) (hg : F.IsSmoothFamilyAt g p x) :
    F.IsSmoothFamilyAt (fun q y => f q y + g q y) p x :=
  (ContMDiffAt.add hf hg).congr_of_eventuallyEq (.of_forall fun _ => map_add _ _ _)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → P → M → V}
    (hf : ∀ i ∈ s, F.IsSmoothFamilyAt (f i) p x) :
    F.IsSmoothFamilyAt (fun q y => ∑ i ∈ s, f i q y) p x :=
  (ContMDiffAt.sum hf).congr_of_eventuallyEq (.of_forall fun _ => map_sum _ _ _)

/-- A family is multiplied by a function. -/
theorem smul {φ : M → ℝ} (hφ : ContMDiffAt I 𝓘(ℝ) ∞ φ x) (hf : F.IsSmoothFamilyAt f p x) :
    F.IsSmoothFamilyAt (fun q y => φ y • f q y) p x :=
  (ContMDiffAt.smul (hφ.comp (p, x) contMDiffAt_snd) hf).congr_of_eventuallyEq
    (.of_forall fun _ => map_smul _ _ _)

end IsSmoothFamilyAt

variable [FiniteDimensional ℝ V]

/-- **Smoothness in any gauge.** -/
theorem isSmoothFamilyAt_iff (hk : x ∈ T.source k) : F.IsSmoothFamilyAt f p x ↔
    ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ (fun z : P × M => F.read k (f z.1) z.2) (p, x) := by
  have key {k l : T.Index} (hk : x ∈ T.source k) (hl : x ∈ T.source l)
      (h : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ (fun z : P × M => F.read l (f z.1) z.2) (p, x)) :
      ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ (fun z : P × M => F.read k (f z.1) z.2) (p, x) := by
    have h1 := (F.contMDiffAt_change hk hl).comp (p, x) (contMDiffAt_snd (I := 𝓘(ℝ, P)))
    exact (h1.clm_apply h).congr_of_eventuallyEq
      (.of_forall fun z => (F.change_read k l (f z.1) z.2).symm)
  exact ⟨key hk (T.mem_source_index x), key (T.mem_source_index x) hk⟩

/-- **Smooth families** are smooth at all parameters and points. -/
theorem isSmoothFamily_iff_forall (hU : IsOpen U) :
    F.IsSmoothFamily U f ↔ ∀ p ∈ U, ∀ x, F.IsSmoothFamilyAt f p x :=
  ⟨fun h _ hp x => (h (T.index x)).contMDiffAt ((hU.prod (T.isOpen_source _)).mem_nhds
    ⟨hp, T.mem_source_index x⟩), fun h _ z hz =>
      ((isSmoothFamilyAt_iff hz.2).1 (h z.1 hz.1 z.2)).contMDiffWithinAt⟩

/-- **Smooth families are carried to smooth families** by an identification. -/
theorem IsIdentification.isSmoothFamilyAt {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N n}
    {F' : MetricBundle T' V} {j : OpenPartialHomeomorph N M} (h : F'.IsIdentification F j) {y : N}
    (hy : y ∈ j.source) (hf : F.IsSmoothFamilyAt f p (j y)) :
    F'.IsSmoothFamilyAt (fun q z => f q (j z)) p y := by
  have hl : j.symm (j y) ∈ T'.source (T'.index y) := by
    rw [j.left_inv hy]
    exact T'.mem_source_index y
  have h1 := ((h.symm.contMDiffAt_transition (j.map_source hy) hl (T.mem_source_index _)).comp y
    (h.contMDiffAt hy)).comp (p, y) (contMDiffAt_snd (I := 𝓘(ℝ, P)))
  have h2 := ContMDiffAt.comp (g := fun z : P × M => F.read (T.index (j y)) (f z.1) z.2)
    (f := fun z : P × N => (z.1, j z.2)) (p, y) hf (contMDiffAt_fst.prodMk
      ((h.contMDiffAt hy).comp (p, y) contMDiffAt_snd))
  refine (h1.clm_apply h2).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (j.open_source.mem_nhds hy)] with z hz
  have h3 := j.left_inv hz
  simp [transition_apply, read, h3]

end FurtherProofs.InstantonKnot.MetricBundle
