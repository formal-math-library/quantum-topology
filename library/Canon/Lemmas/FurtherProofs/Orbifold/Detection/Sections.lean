/-
Sections and connections over a trivial part of an orbifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Part
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Test

/-!
# Sections over a trivial part of an orbifold

Over a trivial part of an orbifold the sections of the bundle are functions, and connections are
one-forms on a manifold with a frame.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.isSmoothAt_iff`: smooth sections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.deriv_apply`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsPart.covForm_apply`: covariant derivatives.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.isConnection_onPart`: connections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)
open FarTopology.InstantonClosed (IsSmoothPath)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsPart

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U} {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {f : X → ℍ[ℝ]}

/-- Sections over the part are functions. -/
theorem isSmoothAt_iff (h : F.IsPart e A₀) {x : U} :
    F.IsSmoothAt f x.1.1 ↔ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y : U => f y.1.1) x := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge x
  have h2 : F.onRegular.read k (f ∘ val) =ᶠ[nhds x.1] f ∘ val := by
    filter_upwards [(T.onRegular.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.1 _
  rw [← F.isBelow_onRegular.isSmoothAt_comp_iff]
  exact (InstantonKnot.MetricBundle.isSmoothAt_iff hk).trans
    (h2.contMDiffAt_iff.trans contMDiffAt_subtype_iff.symm)

/-- The derivatives of a function over the part. -/
private theorem frameDeriv_eq (h : F.IsPart e A₀) {x : U} {g : RegularPart (𝓡 3) X → ℍ[ℝ]}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x.1) (i : Fin 3) :
    e.deriv i (fun y : U => g y.1) x = Manifold.frameDeriv T.onRegular.frame i g x.1 := by
  have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y : U => g y.1) x = mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x.1 :=
    (mfderiv_comp x hg ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)).trans
      (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x.1).comp (mfderiv_opens_subtype_val U x))
  rw [OrientedFrame.deriv, Manifold.frameDeriv, h1, h.toFun_eq]
  rfl

/-- The derivative of a section over the part. -/
theorem deriv_apply (h : F.IsPart e A₀) {x : U} (hf : F.IsSmoothAt f x.1.1) (i : Fin 3) :
    F.deriv i f x.1.1 = InstantonFloer.Closed.covDeriv e A₀ (fun y => f y.1.1) i x := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge x
  obtain ⟨-, hx, h2⟩ := (h1 x.1 hk).2
  have h3 : F.onRegular.read k (f ∘ val) =ᶠ[nhds x.1] f ∘ val := by
    filter_upwards [(T.onRegular.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.1 _
  have h4 : F.onRegular.toMetricBundle.IsSmoothAt (f ∘ val) x.1 :=
    F.isBelow_onRegular.isSmoothAt_comp_iff.2 hf
  have h5 : F.onRegular.deriv i (f ∘ val) x.1 = F.deriv i f x.1.1 :=
    F.isBelow_onRegular.deriv_comp hf.isDiffAt i
  have h6 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f ∘ val) x.1 :=
    contMDiffAt_subtype_iff.1 (h.isSmoothAt_iff.1 hf)
  have h7 : Manifold.frameDeriv T.onRegular.frame i (F.onRegular.read k (f ∘ val)) x.1 =
      e.deriv i (fun y : U => f y.1.1) x :=
    (congrArg (fun L : TangentSpace (𝓡 3) x.1 →L[ℝ] ℍ[ℝ] => L (T.onRegular.frame i x.1))
      h3.mfderiv_eq).trans (h.frameDeriv_eq (h6.mdifferentiableAt (by simp)) i).symm
  have h8 := InstantonKnot.MetricBundle.turn_deriv hk h4.isDiffAt i
  rw [(h1 x.1 hk).2.1, h7, h3.eq_of_nhds, F.onRegular.form_apply, h2, h5] at h8
  exact h8

/-- The covariant derivative over the part. -/
theorem covForm_apply (h : F.IsPart e A₀) {x : U} (hf : F.IsSmoothAt f x.1.1) (i : Fin 3) :
    F.covForm a f x.1.1 i =
      InstantonFloer.Closed.covDeriv e (A₀ + onPart U a) (fun y => f y.1.1) i x := by
  have h1 (p q r : ℍ[ℝ]) : ⁅p, r⁆ + ⁅q, r⁆ = ⁅p + q, r⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add]
    abel
  exact (congrArg (· + ⁅a x.1.1 i, f x.1.1⁆) (h.deriv_apply hf i)).trans
    ((add_assoc _ _ _).trans (congrArg _ (h1 _ _ _)))

/-- The model connection. -/
theorem isConnection (h : F.IsPart e A₀) : InstantonFloer.Closed.IsConnection A₀ := by
  refine fun i => ⟨fun x => ?_, fun x => ?_⟩
  · obtain ⟨k, hk, h1⟩ := h.exists_gauge x
    have h2 := (F.onRegular.contMDiffOn_potential k i).contMDiffAt
      ((T.onRegular.isOpen_source k).mem_nhds hk)
    refine ((h2.comp x contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_)
    filter_upwards [((T.onRegular.isOpen_source k).preimage continuous_subtype_val).mem_nhds hk]
      with z hz
    obtain ⟨h3, -, hz', h4⟩ := h1 z.1 hz
    simp [h3, h4, Matrix.one_apply]
  · obtain ⟨k, hk, h1⟩ := h.exists_gauge x
    exact (congrArg (fun q : ℍ[ℝ] => q.re) ((h1 x.1 hk).2.2.2 i)).symm.trans
      (F.onRegular.re_potential k i x.1)

/-- Paths of one-forms over the part. -/
theorem isSmoothPath_onPart (h : F.IsPart e A₀) {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnectionPath a) : IsSmoothPath fun t => onPart U (a t) := by
  intro i p
  obtain ⟨k, hk, h1⟩ := h.exists_gauge p.2
  have h2 := (F.isBelow_onRegular.forms.cylinder.isSmooth_comp ha.isSmooth k).contMDiffAt
    ((T.onRegular.cylinder.isOpen_source k).mem_nhds (x := (p.1, p.2.1)) hk)
  refine (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).contDiff.comp_contMDiffAt h2).comp p
    (contMDiff_id.prodMap contMDiff_subtype_val).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [((T.onRegular.isOpen_source k).preimage
    (continuous_subtype_val.comp continuous_snd)).mem_nhds hk] with z hz
  have h3 := F.onRegular.forms_turn_apply k z.2.1 (a z.1 z.2.1.1) i
  simp only [(h1 z.2.1 hz).1, (h1 z.2.1 hz).2.1, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at h3
  exact h3.symm

/-- One-forms over the part. -/
theorem isConnection_onPart (h : F.IsPart e A₀) (ha : F.IsConnection a) :
    InstantonFloer.Closed.IsConnection (onPart U a) := fun i =>
  ⟨(h.isSmoothPath_onPart ha.path i).comp (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id),
    fun x => ha.2 x.1.1 i⟩

end FurtherProofs.Orbifold.QuaternionBundle.IsPart
