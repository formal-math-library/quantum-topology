/-
Pairs of a section and a one-form over a framed covering.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.CoverTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Index.RegularTerm

/-!
# The extended Hessian over a framed covering

The extended Hessian acts on pairs of a section and a one-form.  On the covering these are forms in
dimension four which the group carries along, and the extended Hessian is the operator on the
slices.

## Main definitions

* `FurtherProofs.InstantonKnot.TwistedCover.pullPair C u`: pairs as functions on the covering.
* `FurtherProofs.InstantonKnot.TwistedCover.pairMap C`: the smooth pairs as smooth twisted forms.

## Main results

* `FurtherProofs.InstantonKnot.TwistedCover.Carries.pullPair_hessian`: the extended Hessian.
* `FurtherProofs.InstantonKnot.TwistedCover.Carries.isRegular`: non-degenerate critical points.
* `FurtherProofs.InstantonKnot.TwistedCover.bijective_pairMap`: smooth twisted forms are pairs.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace twistForm imaginaryForms smoothTwisted)

noncomputable section

namespace FurtherProofs.InstantonKnot.TwistedCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {T : MetricFrame I M 3} {G : Type*}
  [Group G] [MulAction G N] {e : Fin 3 → (x : N) → TangentSpace I' x} {F : QuaternionBundle T}
  {he : IsLocalFrameOn I' E ∞ e univ} {q : G → ℍ[ℝ]} (C : TwistedCover F he q)

/-- A pair of a section and a one-form as a function on the covering. -/
def pullPair (u : M → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) (x : N) : FormSpace :=
  WithLp.toLp 2 (Fin.cons (C.pull (fun y => (u y).fst) x) fun i =>
    C.pullForm (fun y => (u y).snd) i x)

/-- The inner products of pairs. -/
theorem inner_pullPair (u v : M → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) (x : N) :
    ⟪C.pullPair u x, C.pullPair v x⟫ = ⟪u (C.toFun x), v (C.toFun x)⟫ := by
  have h1 : ⟪C.pullPair u x 0, C.pullPair v x 0⟫ = ⟪(u (C.toFun x)).fst, (v (C.toFun x)).fst⟫ :=
    (C.fibre x).symm.inner_map_map _ _
  have h2 : ∑ i : Fin 3, ⟪C.pullPair u x i.succ, C.pullPair v x i.succ⟫ =
      ⟪(u (C.toFun x)).snd, (v (C.toFun x)).snd⟫ :=
    C.sum_inner_pullForm (fun y => (u y).snd) (fun y => (v y).snd) x
  rw [PiLp.inner_apply, Fin.sum_univ_succ, h1, h2]
  rfl

theorem pullPair_eq_zero_iff {u : M → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])} {x : N} :
    C.pullPair u x = 0 ↔ u (C.toFun x) = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ), inner_pullPair, inner_self_eq_zero]

theorem pullPair_add (u v : M → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) :
    C.pullPair (u + v) = C.pullPair u + C.pullPair v := funext fun x => PiLp.ext fun i =>
  Fin.cases (map_add (C.fibre x).symm (u (C.toFun x)).fst (v (C.toFun x)).fst) (fun i =>
    congrFun (congrFun (C.pullForm_add (fun y => (u y).snd) fun y => (v y).snd) i) x) i

theorem pullPair_smul (c : ℝ) (u : M → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) :
    C.pullPair (c • u) = c • C.pullPair u := funext fun x => PiLp.ext fun i =>
  Fin.cases (map_smul (C.fibre x).symm c (u (C.toFun x)).fst) (fun i =>
    congrFun (congrFun (C.pullForm_smul c fun y => (u y).snd) i) x) i

/-- The group carries the pairs along. -/
theorem isCarried_pullPair {u : M → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
    (hu : ∀ y, u y ∈ pairsIn imaginary (valuesIn 3 imaginary)) :
    PropertyP.IsCarried (twistForm q) imaginaryForms (C.pullPair u) where
  mem x i := by
    refine Fin.cases ((C.re_fibre_symm x _).trans (hu (C.toFun x)).1) (fun i => ?_) i
    show (C.pullForm (fun y => (u y).snd) i x).re = 0
    rw [pullForm_apply, re_fibre_symm]
    exact QuaternionBundle.re_sum_eq_zero fun l => by
      rw [Quaternion.re_smul, show _ = (0 : ℝ) from (hu (C.toFun x)).2 l, smul_zero]
  smul g x := by
    ext i : 1
    rw [PropertyP.twistForm_apply]
    refine Fin.cases ?_ (fun i => ?_) i
    · exact C.isTwisted_pull (fun y => (u y).fst) g x
    · exact C.isTwisted_pullForm (fun y => (u y).snd) i g x

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M]
  [CompactSpace M] [MeasurableSpace N] [BorelSpace N] [T2Space N] [BoundarylessManifold I' N]

section

variable [MeasurableSpace M] [BorelSpace M] {C} {S : SliceTerm F} {P : PropertyP.SliceTerm he q}
  {A : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The extended Hessian** on the covering. -/
theorem Carries.pullPair_hessian (h : C.Carries S P) (hA : F.IsConnection A)
    (u : SmoothSection F.imaginaryPairs) (x : N) :
    C.pullPair (fun y => (S.hessian hA u y).1) x = WithLp.toLp 2 (Fin.cons
      (PropertyP.covDivergence he (C.pullForm A) (C.pullForm fun y => (u y).1.snd) x) fun i =>
        PropertyP.covExtDeriv he (C.pullForm A) (C.pullForm fun y => (u y).1.snd) (i + 1) (i + 2)
          x - PropertyP.covDeriv e (C.pullForm A) (C.pull fun y => (u y).1.fst) i x +
            P.deriv (C.pullForm A) (C.pullForm fun y => (u y).1.snd) i x) := by
  have hu := QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth
  have ha := isConnection_snd u
  have h1 (y : M) : (S.hessian hA u y).1 = (F.hessian hA.1 u y).1 + (S.hessianTerm hA u y).1 := rfl
  have h2 (y : M) : (S.hessian hA u y).1.fst = F.covDivergence A (fun y => (u y).1.snd) y := by
    rw [h1, WithLp.add_fst, QuaternionBundle.hessian_fst, SliceTerm.hessianTerm_fst, add_zero]
    rfl
  have h3 (y : M) : (S.hessian hA u y).1.snd =
      (WithLp.toLp 2 fun i => F.covExtDeriv A (fun y => (u y).1.snd) (i + 1) (i + 2) y) -
        F.covForm A (fun y => (u y).1.fst) y + S.deriv A (fun y => (u y).1.snd) y := by
    ext1 i
    rw [h1, WithLp.add_snd, PiLp.add_apply, QuaternionBundle.hessian_snd, SliceTerm.hessianTerm_snd]
    rfl
  have hu1 := MetricBundle.isSmooth_iff.1 hu.1 (C.toFun x)
  have hu2 := MetricBundle.isSmooth_iff.1 hu.2 (C.toFun x)
  have hA1 := MetricBundle.isSmooth_iff.1 hA.1 (C.toFun x)
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · show C.pull (fun y => (S.hessian hA u y).1.fst) x = PropertyP.covDivergence he _ _ x
    rw [funext h2, C.covDivergence_pullForm hu2]
  · show C.pullForm (fun y => (S.hessian hA u y).1.snd) i x = PropertyP.covExtDeriv he _ _ _ _ x -
      PropertyP.covDeriv e _ _ i x + P.deriv _ _ i x
    rw [funext h3, C.covExtDeriv_pullForm hA1 hu2, C.covDeriv_pull hu1.isDiffAt,
      ← h.pullForm_deriv hA ha]
    show formMap _ _ (_ - _ + _) i = _
    rw [map_add, map_sub]
    rfl

/-- **Non-degenerate critical points** on the covering are non-degenerate. -/
theorem Carries.isRegular [BoundarylessManifold I M] (h : C.Carries S P)
    (hP : ∀ A, P.IsCritical A → P.IsRegular A) : S.IsRegular := fun A hA u hu => by
  have h1 (x : N) := h.pullPair_hessian hA.1 u x
  have h2 (x : N) : C.pullPair (fun y => (S.hessian hA.1 u y).1) x = 0 :=
    C.pullPair_eq_zero_iff.2 (by rw [hu]; rfl)
  have hu' := QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth
  obtain ⟨hf, ha⟩ := hP _ (h.isCritical_iff.2 hA) (C.pull fun y => (u y).1.fst)
    (C.pullForm fun y => (u y).1.snd) (C.contMDiff_pull_iff.2 hu'.1)
    (fun x => (C.re_fibre_symm x _).trans (u (C.toFun x)).2.1) (C.isTwisted_pull _)
    (C.isConnection_pullForm_iff.2 (isConnection_snd u))
    (fun x => congrArg (· 0) ((h1 x).symm.trans (h2 x)))
    (fun i x => sub_eq_zero.1 ((sub_add_eq_add_sub _ _ _).symm.trans
      (congrArg (· i.succ) ((h1 x).symm.trans (h2 x)))))
  refine DFunLike.ext _ _ fun y => ?_
  obtain ⟨x, rfl⟩ := C.surjective y
  refine Subtype.ext (C.pullPair_eq_zero_iff (u := fun y => (u y).1).1 (PiLp.ext fun i => ?_))
  exact Fin.cases (congrFun hf x) (fun i => congrFun (congrFun ha i) x) i

end

variable [CompactSpace N] [Fintype G]

/-- The smooth pairs as smooth twisted forms. -/
def pairMap : SmoothSection F.imaginaryPairs →ₗ[ℝ]
    ↥(smoothTwisted (twistForm q) imaginaryForms he) where
  toFun u :=
    have hu := QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth
    have ha := C.isConnection_pullForm_iff.2 (isConnection_snd u)
    ⟨C.pullPair fun y => (u y).1, PropertyP.mem_smoothTwisted C.isTwist
      (PropertyP.isTwistedSymbol_sliceSymbol C.isTwist).source
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
        (contMDiff_pi_space.2 fun i =>
          Fin.cases (C.contMDiff_pull_iff.2 hu.1) (fun i => (ha i).1) i))
      (C.isCarried_pullPair fun y => (u y).2)⟩
  map_add' u v := Subtype.ext (C.pullPair_add (fun y => (u y).1) fun y => (v y).1)
  map_smul' c u := Subtype.ext (C.pullPair_smul c fun y => (u y).1)

/-- **The smooth pairs are the smooth twisted forms.** -/
theorem bijective_pairMap : Function.Bijective C.pairMap := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => DFunLike.ext _ _ fun y => ?_, fun w => ?_⟩
  · obtain ⟨x, rfl⟩ := C.surjective y
    exact Subtype.ext (C.pullPair_eq_zero_iff (u := fun y => (u y).1).1
      (congrFun (congrArg Subtype.val hu) x))
  · have hw := PropertyP.isSmoothJet_smoothJet w
    have hb := PropertyP.isConnection_succ w.2
    have hf : PropertyP.IsTwisted q (PropertyP.components w.1 0) := fun g x =>
      congrArg (· 0) (hw.isCarried.smul g x)
    have h1 := C.pull_push hf
    have h2 := C.pullForm_pushForm fun i => (hb i).2.2
    have h3 := C.isConnection_pullForm_iff.1 (h2 ▸ hb)
    refine ⟨.mk _ (fun y => ⟨WithLp.toLp 2 (C.push (PropertyP.components w.1 0) y,
      C.pushForm (fun i => PropertyP.components w.1 i.succ) y),
        (C.re_fibre _ _).trans (hw.isCarried.mem _ 0), h3.2 y⟩)
          (QuaternionBundle.isSmooth_imaginaryPairs.2 ⟨C.contMDiff_pull_iff.1 ?_, h3.1⟩),
            Subtype.ext (funext fun x => PiLp.ext fun i => Fin.cases (congrFun h1 x)
              (fun i => congrFun (congrFun h2 i) x) i)⟩
    have h4 : ContMDiff I' 𝓘(ℝ, ℍ[ℝ]) ∞ (PropertyP.components w.1 0) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contDiff.comp_contMDiff hw.contMDiff
    exact h1.symm ▸ h4

end FurtherProofs.InstantonKnot.TwistedCover
