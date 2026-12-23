/-
Regular instantons on isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Good.NearTerms
import Canon.Lemmas.FurtherProofs.Orbifold.PointIndex.FarOut
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Derivatives
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Carry

/-!
# Regular instantons on isomorphic bundles

Let two slice terms on isomorphic bundles over a closed three-orbifold have the same function of
corresponding connections.  If the critical connections of one of them are non-degenerate and its
instantons of small index are regular, then this is also true for the other one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isRegular`: critical connections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isRegularWith_empty`: instantons.
-/

open scoped Manifold Quaternion NNReal RealInnerProductSpace
open MeasureTheory Set
open FurtherProofs.InstantonKnot (formMap formMap_one_apply norm_formMap_one timeSlice toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

/-- Isomorphisms keep the index. -/
private theorem index_eq_of_forall {V V' W W' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
    (e : V ≃ₗ[ℝ] V') (f : W ≃ₗ[ℝ] W') {u : V →ₗ[ℝ] W} {u' : V' →ₗ[ℝ] W'}
    (h : ∀ x, u' (e x) = f (u x)) : u'.index = u.index := by
  have h1 : u.ker.map e.toLinearMap = u'.ker := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp [h]
  have h2 : u.range.map f.toLinearMap = u'.range := by
    ext y
    simp [h, e.surjective.exists, f.eq_symm_apply]
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    (e.ofSubmodules _ _ h1).finrank_eq, (Submodule.Quotient.equiv _ _ f h2).finrank_eq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [CompactSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F F' : QuaternionBundle T}
  {Φ : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : F.IsBundleMap F' (.refl N) Φ 1 c) {S : SliceTerm F}
  {S' : SliceTerm F'} (hS : ∀ a b, F.IsConnection a → F'.IsConnection b →
    (∀ x, a x = formMap 1 (Φ x).symm (b x) + c x) → S.function a = S'.function b)
  {b d : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
include h hS

/-- The derivatives of the gradients correspond. -/
private theorem deriv_eq (hb : F'.IsConnection b) (hd : F'.IsConnection d) (x : N) :
    S.deriv (h.isTurn.carry b) (fun x => formMap 1 (Φ x).symm (d x)) x =
      formMap 1 (Φ x).symm (S'.deriv b d x) := by
  have ht := h.isTurn
  have h1 := S.hasDerivAt_line (ht.isConnection_carry.2 hb) (ht.isConnection_formMap hd) x
  refine h1.unique (((formMap 1 ((Φ x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt 0
    (S'.hasDerivAt_line hb hd x)).congr_of_eventuallyEq (.of_forall fun s => ?_))
  refine h.toFun_eq hS (hb.add (hd.const_smul s)) (fun y => ?_) x
  rw [Pi.add_apply, ht.carry_apply, Pi.add_apply, map_add, Pi.smul_apply, Pi.smul_apply, map_smul]
  abel

/-- **Non-degenerate critical connections** on isomorphic bundles. -/
theorem isRegular (hr : S.IsRegular) : S'.IsRegular := by
  intro B hB v hv
  have ht := h.isTurn
  obtain ⟨G, h1, -, h2, -⟩ := h.exists_carry hS
  have hA : S.IsCritical (ht.carry B) := by
    refine (h2 _).1 ?_
    rwa [(h1 (ht.carry B) B).2 fun x => ht.carry_apply B x]
  have h3 := isSmooth_imaginaryPairs.1 v.isSmooth
  have hd := isConnection_snd v
  have hu := ht.isConnection_formMap hd
  -- the pair on the first bundle
  let u : SmoothSection F.imaginaryPairs := .mk F.imaginaryPairs (fun x => ⟨WithLp.toLp 2
    ((Φ x).symm (v x).1.fst, formMap 1 ((Φ x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (v x).1.snd),
      (InstantonKnot.re_apply_of_map_mul (ht.symm_mul x) _).trans (v x).2.1,
      hu.2 x⟩) (isSmooth_imaginaryPairs.2 ⟨MetricBundle.isSmooth_iff.2 fun x =>
        h.isSmoothAt_comp (mem_univ x) (h3.1.isSmoothAt x), hu.1⟩)
  have h4 (x : N) (i : Fin 3) : (u x).1.snd i = (Φ x).symm ((v x).1.snd i) :=
    formMap_one_apply _ _ _
  have h5 : S.hessian hA.1 u = 0 := by
    refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · have h6 := congrArg (fun w : SmoothSection F'.imaginaryPairs => (w x).1.fst) hv
      have h7 := ht.divergence_add_carry B (h3.2.isDiffAt x)
      rw [← hessian_fst hB.1.1] at h7
      refine (add_zero _).trans ((hessian_fst hA.1.1 u x).trans ?_)
      simp only [h4]
      exact h7.trans ((congrArg (Φ x).symm ((add_zero _).symm.trans h6)).trans (map_zero _))
    · refine PiLp.ext fun i => ?_
      have h6 := congrArg (fun w : SmoothSection F'.imaginaryPairs => (w x).1.snd i) hv
      have h7 := (congrArg (· + _) (hessian_snd hB.1.1 v x i)).symm.trans h6
      refine (congrArg (· + _) (hessian_snd hA.1.1 u x i)).trans ?_
      refine Eq.trans ?_ ((congrArg (Φ x).symm h7).trans (map_zero _))
      rw [map_add, map_sub]
      refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (ht.covExtDeriv_carry B (h3.2.isDiffAt x) _ _)
        (ht.covForm_carry B (h3.1.isDiffAt x) i)) ?_
      exact (congrArg (fun w : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => w i)
        (h.deriv_eq hS hB.1 hd x)).trans (formMap_one_apply _ _ _)
  have h6 := hr _ hA u h5
  refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · exact (map_eq_zero_iff _ (Φ x).symm.injective).1
      (congrArg (fun w : SmoothSection F.imaginaryPairs => (w x).1.fst) h6)
  · exact PiLp.ext fun i => (map_eq_zero_iff _ (Φ x).symm.injective).1
      ((h4 x i).symm.trans (congrArg (fun w : SmoothSection F.imaginaryPairs => (w x).1.snd i) h6))

variable {B a ψ : ℝ × N → FormSpace}

omit hS in
/-- The energies of corresponding connections. -/
private theorem sliceEnergy_carry (hB : F'.cylinder.IsConnection B) :
    F.sliceEnergy (h.isTurn.cylinder.carry B) = F'.sliceEnergy B :=
  funext fun t => integral_congr_ae (ae_of_all _ fun x => Finset.sum_congr rfl fun i _ => by
    rw [h.isTurn.cylinder.curvature_carry (hB.1.isDiffAt _), LinearIsometryEquiv.norm_map])

/-- Instantons correspond. -/
private theorem isInstanton_carry (hB : S'.IsInstanton B) :
    S.IsInstanton (h.isTurn.cylinder.carry B) where
  isConnection := h.isTurn.cylinder.isConnection_carry.2 hB.isConnection
  selfDualCurvature_add t ht y i := by
    have hB' := hB.isConnection
    have h1 := h.toFun_eq hS (hB'.isConnectionPath_timeSlice.isConnection t)
      (h.isTurn.carry_apply (timeSlice B t)) y
    have h2 (i j : Fin 4) := h.isTurn.cylinder.curvature_carry (hB'.1.isDiffAt (t, y)) i j
    have h3 := congrArg (Φ y).symm (hB.selfDualCurvature_add t ht y i)
    rw [h.isTurn.timeSlice_carry, h1, formMap_one_apply]
    rw [map_add, map_zero] at h3
    refine Eq.trans (congrArg (· + _) ?_) h3
    simp only [selfDualCurvature, h2, PropertyP.selfDual, map_add]
  integrable := by
    rw [h.sliceEnergy_carry hB.isConnection]
    exact hB.integrable

variable [SecondCountableTopology N]

/-- The linearised equations correspond. -/
private theorem deformation_add_deriv (hB : F'.cylinder.IsConnection B)
    (ha : F'.cylinder.IsConnection a) (p : ℝ × N) :
    F.cylinder.deformation (h.isTurn.cylinder.carry B)
        (fun q => formMap 1 ((Φ q.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a q)) p +
      S.line.deriv (h.isTurn.cylinder.carry B)
        (fun q => formMap 1 ((Φ q.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a q)) p =
      formMap 1 ((Φ p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (F'.cylinder.deformation B a p + S'.line.deriv B a p) := by
  rw [map_add]
  refine congrArg₂ (· + ·) (h.isTurn.cylinder.deformation_carry B (ha.1.isDiffAt p)) ?_
  have h1 : timeSlice (fun q => formMap 1 ((Φ q.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a q)) p.1 =
      fun x => (formMap 1 ((Φ x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (timeSlice a p.1 x) :
        PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :=
    funext fun x => PiLp.ext fun i =>
      (formMap_one_apply _ _ _).trans (formMap_one_apply (Φ x).symm (timeSlice a p.1 x) i).symm
  rw [SliceTerm.line_deriv, SliceTerm.line_deriv, h.isTurn.timeSlice_carry, h1,
    h.deriv_eq hS (hB.isConnectionPath_timeSlice.isConnection _)
      (ha.isConnectionPath_timeSlice.isConnection _)]
  refine PiLp.ext fun i => Eq.trans ?_ (formMap_one_apply (Φ p.2).symm _ i).symm
  refine Fin.cases (map_zero (Φ p.2).symm).symm (fun i => ?_) i
  exact formMap_one_apply _ _ _

/-- Obstructions correspond. -/
private theorem isObstruction_carry (hB : F'.cylinder.IsConnection B)
    (hψ : S'.line.IsObstruction B ψ) : S.line.IsObstruction (h.isTurn.cylinder.carry B)
      fun p => formMap 1 ((Φ p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (ψ p) := by
  have ht := h.isTurn.cylinder
  have hs := ht.isConnection_formMap
    ⟨F'.toMetricBundle.cylinder_values ▸ hψ.isSmooth, hψ.re_eq_zero⟩
  have hi (p : ℝ × N) (x y : FormSpace) : ⟪formMap 1 ((Φ p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) x,
      formMap 1 ((Φ p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) y⟫ = ⟪x, y⟫ := by
    simp only [PiLp.inner_apply, formMap_one_apply, LinearIsometryEquiv.inner_map_map]
  refine ⟨F.toMetricBundle.cylinder_values ▸ hs.1, hs.2, ?_, fun {a} ha hc => ?_⟩
  · exact hψ.memLp.congr_norm hs.1.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun p => (norm_formMap_one (Φ p.2).symm _).symm)
  · set d : ℝ × N → FormSpace := fun p => formMap 1 (((Φ p.2).symm).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a p)
    have hd : F'.cylinder.IsConnection d := ht.symm.isConnection_formMap ha
    have h1 : (fun p => formMap 1 ((Φ p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (d p)) = a :=
      funext fun p => PiLp.ext fun i => (formMap_one_apply (Φ p.2).symm _ i).trans <|
        (congrArg (Φ p.2).symm (formMap_one_apply _ _ _)).trans ((Φ p.2).symm.apply_symm_apply _)
    rw [← hψ.integral_eq_zero hd (hc.mono fun p hp h0 => hp (by simp [d, h0]))]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have h2 := h.deformation_add_deriv hS hB hd p
    rw [h1] at h2
    beta_reduce
    rw [h2, hi]

variable [T2Space N]

/-- The indices of the linearised equations are equal. -/
theorem index_carry {C C' : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C)
    (hC' : F'.cylinder.imaginaryForms.IsEmbedded C') (hB : F'.cylinder.IsConnection B)
    (hb : ∃ K, ∀ x, ‖B x‖ ≤ K) (hA : F.cylinder.IsConnection (h.isTurn.cylinder.carry B))
    (ha : ∃ K, ∀ x, ‖h.isTurn.cylinder.carry B x‖ ≤ K) :
    (S.line.sliceDeriv hA ha hC 0).toLinearMap.index =
      (S'.line.sliceDeriv hB hb hC' 0).toLinearMap.index := by
  have ht := h.isTurn.cylinder
  obtain ⟨e, he, -⟩ := ht.exists_jetEquiv
  obtain ⟨f, hf⟩ := ht.exists_lpEquiv
  refine index_eq_of_forall e.toLinearEquiv f.toLinearEquiv fun J => ?_
  refine MetricBundle.jets_induction (P := fun J => S.line.sliceDeriv hA ha hC 0 (e J) =
    f (S'.line.sliceDeriv hB hb hC' 0 J)) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun J w _ hJ => Lp.ext ?_) J
  filter_upwards [Perturbation.toForm_sliceDeriv (P := S.line) hA ha hC ((he J w).2 hJ),
    hf (S'.line.sliceDeriv hB hb hC' 0 J),
    Perturbation.toForm_sliceDeriv (P := S'.line) hB hb hC' hJ] with x h1 h2 h3
  refine toForm.injective ?_
  rw [h1, h2, ht.toForm_variation, h3]
  simp only [ht.toForm_variation]
  exact h.deformation_add_deriv hS hB (isConnection_toForm hJ.isSmooth) x

/-- **Regular instantons** on isomorphic bundles. -/
theorem isRegularWith_empty {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C)
    (hC' : F'.cylinder.imaginaryForms.IsEmbedded C) {k : ℤ}
    (hk : ∀ A ∈ S.smallInstantons hC k, S.IsRegularWith ∅ A) :
    ∀ A ∈ S'.smallInstantons hC' k, S'.IsRegularWith ∅ A := by
  rintro B ⟨hB, hb, hi⟩ ψ hψ -
  have hA := h.isInstanton_carry hS hB
  have ha := (h.isTurn.cylinder.isField_carry.2 ⟨hB.isConnection, hb⟩).2
  have h1 := hk _ ⟨hA, ha, by rwa [h.index_carry hS hC hC' hB.isConnection hb]⟩ _
    (h.isObstruction_carry hS hB.isConnection hψ) (by simp)
  refine funext fun p => PiLp.ext fun i => (map_eq_zero_iff _ (Φ p.2).symm.injective).1 ?_
  exact (formMap_one_apply _ _ _).symm.trans (congrArg (fun a : FormSpace => a i) (congrFun h1 p))

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap
