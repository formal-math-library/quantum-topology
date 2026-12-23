/-
Connections over a part of an orbifold with a trivialisation.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Velocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.FrameBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Part

/-!
# Connections over a trivialised part

A trivialisation of a bundle over a part of an orbifold makes connections over the orbifold
connections on a manifold with a frame.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.isConnection_connection`: connections.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.isSmoothPath_connection`: their paths.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.covDeriv_eq`: covariant derivatives.
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Set TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)
open FarTopology.InstantonClosed (IsSmoothPath formVelocity)
open FurtherProofs.InstantonKnot (contMDiffAt_clm_of_apply formMap formMap_apply_eq
  isSmoothAt_forms_ofFrame pathVelocity re_apply_of_map_mul rotateForm rotateForm_apply)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U}

namespace QuaternionBundle.Trivialization

variable {F : QuaternionBundle T} {e : OrientedFrame o} (V : F.Trivialization e)
  {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- One-forms over the part are not larger. -/
theorem norm_form_le (i : Fin 3) (x : U) : ‖V.form a i x‖ ≤ ‖a x.1.1‖ := by
  have h1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (V.matrix_mem x)).1
  rw [← (rotateForm (V.matrix x) h1).norm_map, form, formMap_apply_eq, LinearIsometryEquiv.norm_map,
    ← rotateForm_apply _ h1]
  exact PiLp.norm_apply_le _ i

/-- The difference of two connections. -/
theorem connection_sub (a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    V.connection a - V.connection b = V.form (a - b) := by
  funext i x
  simp [form, connection]

/-- Lines of connections. -/
theorem connection_add_smul (a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (s : ℝ) :
    V.connection (a + s • b) = V.connection a + s • V.form b := by
  funext i x
  simp [form, connection, add_right_comm]

/-- The identifications of the fibres keep real parts. -/
private theorem re_toFibre_symm (x : U) (q : ℍ[ℝ]) : ((V.toFibre x).symm q).re = q.re := by
  conv_rhs => rw [← (V.toFibre x).apply_symm_apply q]
  exact (re_apply_of_map_mul (V.isBundleMap.map_mul x) _).symm

/-- One-forms over the regular part. -/
private theorem isSmoothAt_form {a : RegularPart (𝓡 3) X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {x : U}
    (ha : F.onRegular.forms.IsSmoothAt a x.1) (i : Fin 3) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun y : U => formMap (V.matrix y) ((V.toFibre y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y.1) i) x :=
  (isSmoothAt_forms_ofFrame e.isFrame).1 (V.isBundleMap.isSmoothAt_form (mem_univ x) ha) i

/-- One-forms over the part. -/
theorem isConnection_form (ha : F.IsConnection a) :
    InstantonFloer.Closed.IsConnection (V.form a) := fun i =>
  ⟨fun x => V.isSmoothAt_form (a := a ∘ val)
    ((F.toMetricBundle.isBelow_onRegular.forms.isSmooth_comp ha.1).isSmoothAt x.1) i, fun x => by
      rw [form, formMap_apply_eq, re_toFibre_symm]
      exact InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => by simp [ha.2]⟩

/-- The reference connection. -/
private theorem isConnection_potential :
    InstantonFloer.Closed.IsConnection fun i x => V.potential x i := fun i =>
  ⟨fun x => (isSmoothAt_forms_ofFrame e.isFrame).1 (V.isBundleMap.isSmoothAt_shift (mem_univ x)) i,
    fun x => V.isBundleMap.re_eq_zero x i⟩

/-- **Connections over the part.** -/
theorem isConnection_connection (ha : F.IsConnection a) :
    InstantonFloer.Closed.IsConnection (V.connection a) := fun i =>
  ⟨(V.isConnection_form ha i).1.add (V.isConnection_potential i).1, fun x =>
    (congrArg₂ (· + ·) ((V.isConnection_form ha i).2 x) ((V.isConnection_potential i).2 x)).trans
      (add_zero 0)⟩

/-- Paths of one-forms over the part. -/
theorem isSmoothPath_form {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnectionPath a) :
    IsSmoothPath fun t => V.form (a t) := by
  intro i p
  set k := T.onRegular.index p.2.1
  have hk : p.2.1 ∈ T.onRegular.source k := T.onRegular.mem_source_index _
  let L (y : U) : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
    PiLp.proj 2 (fun _ : Fin 3 => ℍ[ℝ]) i ∘L
      formMap (V.matrix y) ((V.toFibre y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L
        (F.onRegular.forms.turn k y.1).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContMDiffAt (𝓡 3) 𝓘(ℝ, (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →L[ℝ] ℍ[ℝ]) ∞ L p.2 := by
    refine contMDiffAt_clm_of_apply fun c => V.isSmoothAt_form
      (a := fun y => (F.onRegular.forms.turn k y).symm c) ?_ i
    refine (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2
      ((contMDiffAt_const (c := c)).congr_of_eventuallyEq (.of_forall fun y => ?_))
    exact (F.onRegular.forms.turn k y).apply_symm_apply c
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) ∞
      (fun q : ℝ × RegularPart (𝓡 3) X => F.onRegular.forms.turn k q.2 (a q.1 q.2.1))
        (p.1, p.2.1) :=
    (F.toMetricBundle.isBelow_onRegular.forms.cylinder.isSmooth_comp ha.isSmooth k).contMDiffAt
      ((T.onRegular.cylinder.isOpen_source k).mem_nhds hk)
  refine ((hL.comp p contMDiffAt_snd).clm_apply (h1.comp p (contMDiffAt_fst.prodMk
    (contMDiff_subtype_val.contMDiffAt.comp p contMDiffAt_snd)))).congr_of_eventuallyEq
      (.of_forall fun q => ?_)
  show V.form (a q.1) i q.2 = formMap _ _ ((F.onRegular.forms.turn k q.2.1).symm
    (F.onRegular.forms.turn k q.2.1 (a q.1 q.2.1.1))) i
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- **Paths of connections** over the part. -/
theorem isSmoothPath_connection {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnectionPath a) : IsSmoothPath fun t => V.connection (a t) := fun i =>
  (V.isSmoothPath_form ha i).add ((V.isConnection_potential i).1.comp contMDiff_snd)

/-- The velocity of a path of connections at a point. -/
theorem hasDerivAt_connection {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnectionPath a) (t : ℝ) (i : Fin 3) (x : U) :
    HasDerivAt (fun s => V.connection (a s) i x) (V.form (pathVelocity a t) i x) t := by
  let L : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
    PiLp.proj 2 (fun _ : Fin 3 => ℍ[ℝ]) i ∘L
      formMap (V.matrix x) ((V.toFibre x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
  have h1 : DifferentiableAt ℝ (fun s => a s x.1.1) t :=
    (InstantonKnot.MetricBundle.hasDerivAt_cylinder
      ((F.toMetricBundle.isBelow_onRegular.forms.cylinder.isSmooth_comp ha.isSmooth).isDiffAt
        (t, x.1))).differentiableAt
  exact (L.hasFDerivAt.comp_hasDerivAt t h1.hasDerivAt).add_const (V.potential x i)

/-- The velocity of a path of connections. -/
theorem formVelocity_connection {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnectionPath a) (t : ℝ) :
    formVelocity (fun t => V.connection (a t)) t = V.form (pathVelocity a t) :=
  funext fun i => funext fun x => (V.hasDerivAt_connection ha t i x).deriv

/-- Limits of connections at a point. -/
theorem tendsto_connection {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {l : Filter ℝ} {x : U}
    (h : Tendsto (fun t => a t x.1.1) l (𝓝 (b x.1.1))) (i : Fin 3) :
    Tendsto (fun t => V.connection (a t) i x) l (𝓝 (V.connection b i x)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.1 h))
  rw [← Pi.sub_apply, ← Pi.sub_apply, connection_sub]
  exact V.norm_form_le i x

/-- The part is positive. -/
private theorem isPositive : (InstantonKnot.MetricFrame.ofFrame e.isFrame).IsPositive T.onRegular
    (U.openPartialHomeomorphSubtypeCoe V.nonempty) :=
  ⟨V.isBundleMap.contMDiffOn, V.isBundleMap.contMDiffOn_symm, fun x hx => ⟨V.matrix x, by
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (V.matrix_mem x)).2]
    exact one_pos, fun i => V.isBundleMap.mfderiv_frame i hx⟩⟩

/-- Sections over the part. -/
theorem isSmoothAt_iff {f : X → ℍ[ℝ]} {x : U} : F.IsSmoothAt f x.1.1 ↔
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y : U => (V.toFibre y).symm (f y.1.1)) x := by
  rw [← F.toMetricBundle.isBelow_onRegular.isSmoothAt_comp_iff (x := x.1)]
  refine ⟨fun h => V.isBundleMap.isSmoothAt_comp (mem_univ x) h, fun h => ?_⟩
  set j := U.openPartialHomeomorphSubtypeCoe V.nonempty
  have h1 : j.symm x.1 = x := j.left_inv (mem_univ x)
  refine InstantonKnot.MetricBundle.IsSmoothAt.congr_of_eventuallyEq
    ((V.isBundleMap.symm V.isPositive).isSmoothAt_comp (j.map_source (mem_univ x))
      (φ := fun y : U => (V.toFibre y).symm (f y.1.1)) ?_) ?_
  · rw [h1]
    exact h
  · filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    have h2 : j.symm y = ⟨y, hy⟩ := j.left_inv (mem_univ (⟨y, hy⟩ : U))
    rw [h2]
    exact ((V.toFibre ⟨y, hy⟩).apply_symm_apply (f y.1)).symm

/-- Covariant derivatives over the part. -/
theorem covDeriv_eq {f : X → ℍ[ℝ]} {x : U} (hf : F.IsSmoothAt f x.1.1) (i : Fin 3) :
    InstantonFloer.Closed.covDeriv e (V.connection a) (fun y => (V.toFibre y).symm (f y.1.1)) i x =
      V.form (F.covForm a f) i x := by
  have h1 := V.isBundleMap.deriv_comp (x := x) (φ := f ∘ val) i (mem_univ x)
    (F.toMetricBundle.isBelow_onRegular.isDiffAt_comp hf.isDiffAt)
  have h2 (l : Fin 3) : F.onRegular.deriv l (f ∘ val) x.1 = F.deriv l f x.1.1 :=
    F.toMetricBundle.isBelow_onRegular.deriv_comp hf.isDiffAt l
  have h3 : e.deriv i (fun y => (V.toFibre y).symm (f y.1.1)) x =
      (V.toFibre x).symm (∑ l, V.matrix x i l • F.deriv l f x.1.1) -
        ⁅V.potential x i, (V.toFibre x).symm (f x.1.1)⁆ := by
    simp only [← h2]
    exact (InstantonKnot.MetricBundle.deriv_trivial i _ x).symm.trans h1
  have h4 : ∑ l, V.matrix x i l • F.covForm a f x.1.1 l =
      ∑ l, V.matrix x i l • F.deriv l f x.1.1 + ⁅∑ l, V.matrix x i l • a x.1.1 l, f x.1.1⁆ := by
    simp only [covForm_apply, Ring.lie_def, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  have hmul (p q : ℍ[ℝ]) : (V.toFibre x).symm (p * q) =
      (V.toFibre x).symm p * (V.toFibre x).symm q :=
    (V.toFibre x).injective (by simp [V.isBundleMap.map_mul])
  rw [InstantonFloer.Closed.covDeriv, h3, connection, form, form, formMap_apply_eq,
    formMap_apply_eq, h4, map_add]
  simp only [Ring.lie_def, map_sub, hmul, add_mul, mul_add]
  abel

end QuaternionBundle.Trivialization

end FurtherProofs.Orbifold
