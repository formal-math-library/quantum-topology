/-
Systems of closed curves and lines in the proofs and officially.
-/
import Canon.Lemmas.Port.Manifold.PlaneCurves.AmbientExtension
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.AmbientExtension
import Canon.Published2.EmbeddedCurve

/-!
# Systems of closed curves and lines

In the proofs a system of curves in a normed space consists of immersed closed curves and lines
without common or double points, each of which leaves every compact set.  The official notion
`Published2.EmbeddedCurve.IsCurveSystem` asks for a closed embedding of their disjoint union.  The
two agree for finitely many curves; in an infinite official system only finitely many curves meet a
given compact set, and this is the only difference.

## Main statements

* `Published2.Links.CurveSystem.isCurveSystem_iff_of_finite`: finitely many curves.
* `Published2.Links.CurveSystem.isCurveSystem_iff`: any number of curves.
* `Published2.Links.CurveSystem.portIsCurveSystem_iff`: the second copy of the notion of the proofs.
-/

open Set Topology

namespace Published2.Links.CurveSystem

/-- Two numbers are the same parameter of a curve of period `T` when they differ by a multiple of
the period. -/
theorem coe_eq_coe_iff {T s t : ℝ} : (s : AddCircle T) = t ↔ ∃ k : ℤ, t = s + k * T := by
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact exists_congr fun k => by rw [zsmul_eq_mul, eq_comm, sub_eq_iff_eq_add']

/-- A compact set of parameters of a closed curve or a line comes from a compact set of numbers. -/
theorem exists_isCompact_image_eq {T : ℝ} {K : Set (AddCircle T)} (hK : IsCompact K) :
    ∃ S : Set ℝ, IsCompact S ∧ K ⊆ (fun t : ℝ => (t : AddCircle T)) '' S := by
  obtain ⟨n, hn⟩ := hK.elim_directed_cover
    (fun n : ℕ => (fun t : ℝ => (t : AddCircle T)) '' Metric.ball 0 n)
    (fun n => QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball)
    (fun x _ => by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨n, hn⟩ := exists_nat_gt ‖t‖
      exact mem_iUnion.2 ⟨n, t, by simpa using hn, rfl⟩)
    (monotone_nat_of_le_succ fun n => image_mono (Metric.ball_subset_ball (by simp))).directed_le
  exact ⟨_, isCompact_closedBall 0 n, hn.trans (image_mono Metric.ball_subset_closedBall)⟩

/-- A periodic continuous curve is a continuous map of the circle, or of the line if the period is
zero. -/
theorem continuous_lift {X : Type*} [TopologicalSpace X] {T : ℝ} {f : ℝ → X} (hf : Continuous f)
    (hp : Function.Periodic f T) : Continuous fun x : AddCircle T => hp.lift x :=
  continuous_coinduced_dom.2 hf

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ι → ℝ} {c : ι → ℝ → F}

/-- **Systems of curves.**  Any number of closed curves and lines in a normed space form an official
system if and only if they form a system in the sense of the proofs and only finitely many of them
meet a given compact set. -/
theorem isCurveSystem_iff : EmbeddedCurve.IsCurveSystem p c ↔
    Canon.IsCurveSystem p c ∧ ∀ C, IsCompact C → {i | ∃ t, c i t ∈ C}.Finite := by
  constructor
  · intro h
    refine ⟨⟨h.contDiff, h.periodic, h.deriv_ne_zero, fun i j s t hst => ?_, fun i C hC => ?_⟩,
      fun C hC => ?_⟩
    · have := h.isClosedEmbedding.injective (a₁ := ⟨i, s⟩) (a₂ := ⟨j, t⟩) hst
      obtain rfl : i = j := congrArg Sigma.fst this
      exact ⟨rfl, coe_eq_coe_iff.1 (eq_of_heq (Sigma.mk.inj this).2)⟩
    · obtain ⟨S, hS, hKS⟩ := exists_isCompact_image_eq ((h.isClosedEmbedding.comp
        (IsClosedEmbedding.sigmaMk (i := i))).isCompact_preimage hC)
      refine ⟨S, hS, fun s hs => ?_⟩
      obtain ⟨t, ht, hst⟩ := hKS (show (s : AddCircle (p i)) ∈ _ from hs)
      obtain ⟨k, rfl⟩ := coe_eq_coe_iff.1 hst.symm
      exact ⟨k, ht⟩
    · let _ : TopologicalSpace ι := ⊥
      have : DiscreteTopology ι := ⟨rfl⟩
      have hK := (h.isClosedEmbedding.isCompact_preimage hC).image (f := Sigma.fst)
        (continuous_sigma fun i => continuous_const)
      refine hK.finite_of_discrete.subset ?_
      rintro i ⟨t, ht⟩
      exact ⟨⟨i, t⟩, ht, rfl⟩
  · rintro ⟨h, hfin⟩
    have hi : ∀ i, Continuous fun x : AddCircle (p i) => (h.periodic i).lift x := fun i =>
      continuous_lift (h.contDiff i).continuous (h.periodic i)
    have hcont : Continuous fun x : Σ i, AddCircle (p i) => (h.periodic x.1).lift x.2 :=
      continuous_sigma hi
    refine ⟨h.contDiff, h.deriv_ne, h.periodic, .of_continuous_injective_isClosedMap hcont ?_
      (isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun C hC => ?_⟩).isClosedMap⟩
    · rintro ⟨i, s⟩ ⟨j, t⟩ hst
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
      obtain ⟨rfl, k, hk⟩ := h.inj i j s t hst
      exact congrArg (Sigma.mk i) (coe_eq_coe_iff.2 ⟨k, hk⟩)
    · have hC' : ∀ i, IsCompact ((fun x : AddCircle (p i) => (h.periodic i).lift x) ⁻¹' C) := by
        intro i
        obtain ⟨S, hS, hSC⟩ := h.proper i C hC
        refine (hS.image (AddCircle.continuous_mk' (p i))).of_isClosed_subset
          (hC.isClosed.preimage (hi i)) fun x hx => ?_
        obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨k, hk⟩ := hSC s hx
        exact ⟨_, hk, (coe_eq_coe_iff.2 ⟨k, rfl⟩).symm⟩
      refine ((hfin C hC).isCompact_biUnion fun i _ => (hC' i).image
        (continuous_sigmaMk (i := i))).of_isClosed_subset (hC.isClosed.preimage hcont) ?_
      rintro ⟨i, x⟩ hx
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact mem_iUnion₂.2 ⟨i, ⟨t, hx⟩, _, hx, rfl⟩

/-- Finitely many closed curves and lines in a normed space form a system in the sense of the proofs
if and only if they form an official system. -/
theorem isCurveSystem_iff_of_finite [Finite ι] :
    Canon.IsCurveSystem p c ↔ EmbeddedCurve.IsCurveSystem p c :=
  ⟨fun h => isCurveSystem_iff.2 ⟨h, fun _ _ => toFinite _⟩, fun h => (isCurveSystem_iff.1 h).1⟩

/-- The two copies of the notion of the proofs agree, for any number of curves. -/
theorem portIsCurveSystem_iff_canon : Port.IsCurveSystem p c ↔ Canon.IsCurveSystem p c :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- Finitely many closed curves and lines in a normed space form a system in the sense of the second
copy of the notion of the proofs if and only if they form an official system. -/
theorem portIsCurveSystem_iff [Finite ι] :
    Port.IsCurveSystem p c ↔ EmbeddedCurve.IsCurveSystem p c :=
  portIsCurveSystem_iff_canon.trans isCurveSystem_iff_of_finite

end Published2.Links.CurveSystem
