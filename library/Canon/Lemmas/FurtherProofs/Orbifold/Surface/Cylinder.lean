/-
Parts of four-orbifolds between two graphs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Embedded
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.GraphNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.TimeMap

/-!
# Cylinders between graphs

A four-orbifold may contain a piece of the cylinder over a closed three-orbifold.  The part of it
between two graphs is a cylinder, if its ends are the halves of necks along the graphs.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsCylinder.exists_isIsomorphism_of_isEmbedded`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

namespace FurtherProofs.Orbifold

open InstantonKnot.Join OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : 𝒮}
  {X X' : Bordism (fun _ : Unit => N) fun _ : Unit => N}

/-- Cylinders as parts of the product of the line with the slice. -/
theorem Bordism.IsCylinder.exists_isEmbedded (h : X.IsCylinder) :
    ∃ a, X.IsEmbedded (datum N).bundle.cylinder univ (fun _ => .refl _) (fun _ => .refl _) a := by
  obtain ⟨j, hs, ht, hj, hin, hout⟩ := h
  have h1 (p : ℝ × (datum N).Slice) : j.symm (j p) = p := j.left_inv (hs.ge trivial)
  exact ⟨j.symm, ht, hs, hj.symm, fun _ p hp => (congrArg j.symm (hin p hp)).trans (h1 p),
    fun _ p hp => (congrArg j.symm (hout p hp)).trans (h1 p)⟩

/-- **The part between two graphs** in a piece of the cylinder over a slice is a cylinder.  Its ends
are the halves of necks along the graphs. -/
theorem Bordism.IsCylinder.exists_isIsomorphism_of_isEmbedded (hX' : X'.IsCylinder)
    {φ c c' : OpenPartialHomeomorph (ℝ × (datum N).Slice) M} {h h' : C((datum N).Slice, ℝ)}
    {ε ε' : ℝ} {hε : 0 < ε} {hε' : 0 < ε'} {a : OpenPartialHomeomorph X.Space M}
    (hX : X.IsEmbedded F (φ '' {p | h p.2 < p.1 ∧ p.1 < h' p.2}) (fun _ => earlyEnd c)
      (fun _ => lateEnd c') a)
    (hφ : (datum N).bundle.cylinder.AgreesAlong F.toMetricBundle φ)
    (hs : {p | h p.2 < p.1 ∧ p.1 < h' p.2} ⊆ φ.source) (hh : IsSmoothFunction (𝓡 3) h)
    (hh' : IsSmoothFunction (𝓡 3) h') (hlt : ∀ y, h y < h' y)
    (hc : ∀ p : ℝ × (datum N).Slice, p.1 ∈ Ioo 0 1 → c p = φ (graphLine h hε p))
    (hc' : ∀ p : ℝ × (datum N).Slice, p.1 ∈ Ioo (-1) 0 → c' p = φ (graphLine h' hε' p)) :
    ∃ j, X'.IsIsomorphism X j fun _ => .refl ℝ ℍ[ℝ] := by
  obtain ⟨b, hb⟩ := hX'.exists_isEmbedded
  obtain ⟨f, g, u, r, hf, hg, hu, hu0, hur, hr, hu1, hu2⟩ :=
    exists_time_between h.continuous h'.continuous hlt hε hε'
  have hu' : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) u := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × Cover (𝓡 3) (datum N).Slice =>
        h (proj q.2) + f q.1 + (h' (proj q.2) - h (proj q.2)) * g q.1 := by
      exact ((ContMDiff.comp hh contMDiff_snd).add (hf.contMDiff.comp contMDiff_fst)).add
        (((ContMDiff.comp hh' contMDiff_snd).sub (ContMDiff.comp hh contMDiff_snd)).mul
          (hg.contMDiff.comp contMDiff_fst))
    exact h1.congr fun q => hu _
  obtain ⟨J, hJs, hJ, hJF⟩ := (datum N).bundle.toMetricBundle.exists_agreesAlong_time hu' hu0
  have h1 := hJF.trans hφ
  have h2 : range J = {p | h p.2 < p.1 ∧ p.1 < h' p.2} := by rw [← hur, funext hJ]
  refine ⟨_, hb.isIsomorphism hX (V := fun _ => .refl ℝ ℍ[ℝ]) h1.isPositive (fun _ _ _ => rfl)
    h1.isCovered (fun p _ => ⟨hJs.ge trivial, hs (h2.le ⟨p, rfl⟩)⟩) ?_ hr (fun _ p hp => ⟨?_, rfl⟩)
      fun _ p hp => ⟨?_, rfl⟩⟩
  · rw [image_univ, OpenPartialHomeomorph.coe_trans, range_comp, h2]
  · refine Eq.trans ?_ (hc (earlyTime p.1, p.2) (earlyTime.map_source
      (hp.trans_le (neg_nonpos.2 hr)))).symm
    show φ (J p) = _
    rw [hJ, hu1 p hp.le]
    rfl
  · refine Eq.trans ?_ (hc' (lateTime p.1, p.2) (lateTime.map_source (hr.trans_lt hp))).symm
    show φ (J p) = _
    rw [hJ, hu2 p hp.le, sub_eq_add_neg, ← mul_neg]
    rfl

end FurtherProofs.Orbifold
