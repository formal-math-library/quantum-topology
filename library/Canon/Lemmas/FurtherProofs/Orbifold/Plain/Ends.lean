/-
Four-manifolds with ends as orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Slices
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends

/-!
# Four-manifolds with ends as orbifolds

If an orbifold of dimension four with a bundle is a manifold with a bundle, then the ends of the
manifold are ends of the orbifold.  The connections with given limits are the same.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPlain W W₀`: the ends `W` of an orbifold are the
  ends `W₀` of a manifold.
* `FurtherProofs.Orbifold.MetricBundle.IsPlain.ends`: the ends of the manifold as ends of the
  orbifold.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.isPlain_cylinder`: the ends of a cylinder.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPlain.withLimits_eq`: the connections with given
  limits.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem MetricBundle.IsPlain.isSmoothFunction_iff {n : ℕ} {T : MetricFrame I M n}
    {S : InstantonKnot.MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F : MetricBundle T V} {G : InstantonKnot.MetricBundle S V}
    (h : F.IsPlain G) {f : M → ℝ} : IsSmoothFunction I f ↔ ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
  MetricBundle.isSmooth_trivial.symm.trans ((h.trivial ℝ).isSmooth_iff.trans
    InstantonKnot.MetricBundle.isSmooth_trivial)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {T : MetricFrame I M 4} {S : InstantonKnot.MetricFrame I M 4} {F : QuaternionBundle T}
  {G : InstantonKnot.QuaternionBundle S} {κ : Type*} {N : κ → SliceDatum J}
  {N₀ : κ → InstantonKnot.SliceDatum J} {ε : κ → ℝ}

attribute [local instance] plainSpace

/-- The ends `W` of an orbifold are the ends `W₀` of a manifold. -/
structure QuaternionBundle.Ends.IsPlain (W : F.Ends N ε) (W₀ : G.Ends N₀ ε) : Prop where
  slice_eq (k : κ) : plainSlice (N₀ k) = N k
  map_heq (k : κ) : HEq (W.endAt k).map (W₀.endAt k).map

namespace MetricBundle.IsPlain

variable (h : F.toMetricBundle.IsPlain G.toMetricBundle)
include h

/-- An end of the manifold as one of the orbifold. -/
private def endAt {N : InstantonKnot.SliceDatum J} {ε : ℝ} (e : G.EndAt N ε) :
    F.EndAt (plainSlice N) ε where
  map := e.map
  mem_source_map := e.mem_source_map
  isIdentification := h.isIdentification isPlain_plainSlice.cylinder e.isIdentification

/-- **The ends of the manifold** as ends of the orbifold. -/
def ends (W₀ : G.Ends N₀ ε) (hN : ∀ k, plainSlice (N₀ k) = N k) : F.Ends N ε where
  endAt k := hN k ▸ h.endAt (W₀.endAt k)
  sign_mul_self := W₀.sign_mul_self
  time := W₀.time
  isEndSystem := by
    obtain rfl : (fun k => plainSlice (N₀ k)) = N := funext hN
    exact
      { contMDiff := h.isSmoothFunction_iff.2 W₀.isEndSystem.contMDiff
        isCompact_le := W₀.isEndSystem.isCompact_le
        apply_map := W₀.isEndSystem.apply_map
        iUnion_target := W₀.isEndSystem.iUnion_target
        disjoint := W₀.isEndSystem.disjoint }

theorem isPlain_ends (W₀ : G.Ends N₀ ε) (hN : ∀ k, plainSlice (N₀ k) = N k) :
    (h.ends W₀ hN).IsPlain W₀ where
  slice_eq := hN
  map_heq k := by
    obtain rfl : (fun k => plainSlice (N₀ k)) = N := funext hN
    rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]

omit [J.Boundaryless] in
theorem isNear_iff {A B : M → FormSpace} : T.IsNear A B ↔ S.IsNear A B := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h.volume_eq ▸ h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h.volume_eq.symm ▸ h1, h2⟩

theorem inClass_iff {A B : M → FormSpace} : F.InClass A B ↔ G.InClass A B := by
  refine exists_congr fun u => ?_
  rw [← h.gaugeGroup_eq]
  exact and_congr_right fun hu => by rw [h.gaugeTransform_eq hu, h.isNear_iff]

end MetricBundle.IsPlain

/-- The ends of a cylinder. -/
theorem SliceDatum.isPlain_cylinder (N : InstantonKnot.SliceDatum J) :
    (plainSlice N).cylinder.IsPlain N.cylinder where
  slice_eq := by rintro (_ | _) <;> rfl
  map_heq := by rintro (_ | _) <;> rfl

namespace QuaternionBundle.Ends.IsPlain

variable {W : F.Ends N ε} {W₀ : G.Ends N₀ ε} (hW : W.IsPlain W₀)

/-- The classes of critical connections on the slices. -/
def classes (k : κ) : (N₀ k).CriticalClass ≃ (N k).CriticalClass := plainClassOf (hW.slice_eq k)

/-- The critical connections on the slices. -/
def critical (k : κ) : {B // (N₀ k).term.IsCritical B} ≃ {B // (N k).term.IsCritical B} :=
  hW.slice_eq k ▸ Equiv.subtypeEquivRight fun _ => isCritical_plainSlice.symm

omit [I.Boundaryless] in
theorem mk_critical_symm (k : κ) (B : {B // (N k).term.IsCritical B}) :
    (⟦(hW.critical k).symm B⟧ : (N₀ k).CriticalClass) = (hW.classes k).symm ⟦B⟧ := by
  obtain rfl : (fun k => plainSlice (N₀ k)) = N := funext hW.slice_eq
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  (h : F.toMetricBundle.IsPlain G.toMetricBundle)
include h

/-- **The connections with given limits** are the same. -/
theorem withLimits_eq (x : ∀ k, (N k).CriticalClass) :
    W.withLimits x = W₀.withLimits fun k => (hW.classes k).symm (x k) := by
  obtain ⟨x, rfl⟩ : ∃ y : ∀ k, (N₀ k).CriticalClass, (fun k => hW.classes k (y k)) = x :=
    ⟨_, funext fun k => (hW.classes k).apply_symm_apply (x k)⟩
  simp only [Equiv.symm_apply_apply]
  obtain rfl : (fun k => plainSlice (N₀ k)) = N := funext hW.slice_eq
  have h1 (k : κ) : (W.endAt k).map = (W₀.endAt k).map := eq_of_heq (hW.map_heq k)
  refine Set.ext fun A => exists_congr fun A₀ => exists_congr fun R => ?_
  refine and_congr h.isConnection_iff (and_congr h.inClass_iff (forall_congr' fun k => ?_))
  constructor
  · rintro ⟨B, hB, h2⟩
    refine ⟨⟨B.1, isCritical_plainSlice.1 B.2⟩, (plainClass (N₀ k)).injective hB, fun t y ht => ?_⟩
    exact (congrArg (fun e => A₀ (e (t, y))) (h1 k)).symm.trans (h2 t y ht)
  · rintro ⟨B, hB, h2⟩
    refine ⟨⟨B.1, isCritical_plainSlice.2 B.2⟩, congrArg (plainClass (N₀ k)) hB, fun t y ht => ?_⟩
    exact (congrArg (fun e => A₀ (e (t, y))) (h1 k)).trans (h2 t y ht)

/-- **The connections which tend to given critical connections** are the same. -/
theorem near_eq (B : ∀ k, {B // (N k).term.IsCritical B}) :
    W.near B = W₀.near fun k => (hW.critical k).symm (B k) := by
  obtain ⟨B, rfl⟩ : ∃ C : ∀ k, {B // (N₀ k).term.IsCritical B},
      (fun k => hW.critical k (C k)) = B :=
    ⟨_, funext fun k => (hW.critical k).apply_symm_apply (B k)⟩
  simp only [Equiv.symm_apply_apply]
  obtain rfl : (fun k => plainSlice (N₀ k)) = N := funext hW.slice_eq
  have h1 (k : κ) : (W.endAt k).map = (W₀.endAt k).map := eq_of_heq (hW.map_heq k)
  refine Set.ext fun A => exists_congr fun A₀ => exists_congr fun R => ?_
  refine and_congr h.isConnection_iff (and_congr h.isNear_iff (forall_congr' fun k =>
    forall_congr' fun t => forall_congr' fun y => imp_congr_right fun _ => ?_))
  exact (congrArg (fun e : OpenPartialHomeomorph (ℝ × (N₀ k).Slice) M => A₀ (e (t, y)) =
    InstantonKnot.liftForm ((B k).1 y)) (h1 k)).to_iff

end QuaternionBundle.Ends.IsPlain

end FurtherProofs.Orbifold
