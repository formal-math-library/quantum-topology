/-
Balls with the same coupons fill a surface in one way.
-/
import Canon.Lemmas.DefectTQFT.Collar.Diffeomorphic
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift
import Canon.Lemmas.FurtherNotions.FRSGluing.VerticalCollar
import Canon.Lemmas.FurtherNotions.SurfaceGluing.SphereFillings

/-!
# Balls with the same coupons fill a surface in one way

Two fillings of a surface by round balls with bands along their axes and with coupons of the same
labels and shape are diffeomorphic.  For balls with one arc the width of the coupons does not
matter.

## Main results

* `FurtherNotions.SurfaceGluing.IsBallReading.isDiffeomorphic`: fillings with the same coupons.
* `FurtherNotions.SurfaceGluing.isDiffeomorphic_of_isOutwardArcBalls`: balls with one arc.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Manifold
open DefectTQFT.FRS DefectTQFT DefectTQFT.ArcBall DefectTQFT.RoundSphere
open FurtherTheory.FRSGluing
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {H : DecoratedSurface C} {ι : Type} {sphere : ι → S2 → H.surface.carrier} {U U' : ι → C}
  {label : ι → Arrow C} {shape : unitSquare → ℝ × ℝ × ℝ}
  {B B' : DecoratedCobordism DecoratedSurface.empty H}
  {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)} {Ψ' : B'.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)}

/-- The balls side by side over the line. -/
def sideBySide {X : Type} (e : ι → ℝ) (Ψ : X → ι × (ℝ × ℝ × ℝ)) (z : X) : ℝ × (ℝ × ℝ × ℝ) :=
  (e (Ψ z).1, (Ψ z).2)

namespace IsBallReading

theorem contMDiff_sideBySide (h : IsBallReading sphere U U' label shape B Ψ) (e : ι → ℝ) :
    ContMDiff (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ (sideBySide e Ψ) := by
  refine ContMDiff.prodMk (fun z => ?_) h.contMDiff
  refine (contMDiffAt_const (c := e (Ψ z).1)).congr_of_eventuallyEq ?_
  filter_upwards [(h.isOpen (Ψ z).1).mem_nhds rfl] with x hx
  rw [show (Ψ x).1 = (Ψ z).1 from hx]

theorem injective_sideBySide (h : IsBallReading sphere U U' label shape B Ψ) {e : ι → ℝ}
    (he : Function.Injective e) : Function.Injective (sideBySide e Ψ) := fun _ _ hxy =>
  h.injective (Prod.ext (he (congrArg Prod.fst hxy)) (congrArg Prod.snd hxy :))

theorem injective_mfderiv_sideBySide (h : IsBallReading sphere U U' label shape B Ψ) (e : ι → ℝ)
    (y : B.toBordismB.carrier) : Function.Injective
      (mfderiv (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (sideBySide e Ψ) y) := by
  intro v w hvw
  obtain ⟨A, hA, -⟩ := h.preserves y
  have hd := (h.contMDiff_sideBySide e).mdifferentiableAt (by simp) (x := y)
  refine A.injective ((hA v).trans (Eq.trans ?_ (hA w).symm))
  have hsnd : ∀ v, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) y v =
      (mfderiv (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (sideBySide e Ψ) y v :
        ℝ × (ℝ × ℝ × ℝ)).2 := fun v =>
    (congrArg (fun L => L v) ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (sideBySide e Ψ y)).comp y hd.hasMFDerivAt).mfderiv :)
  rw [hsnd, hsnd, hvw]

/-- There are finitely many balls. -/
theorem finite (h : IsBallReading sphere U U' label shape B Ψ) : Finite ι := by
  have hf := (IsLocallyConstant.iff_isOpen_fiber.2 h.isOpen).range_finite
  refine finite_univ_iff.1 (hf.subset fun i _ => ?_)
  obtain ⟨x, hx⟩ := h.range_eq.superset (show ((i, 0) : ι × (ℝ × ℝ × ℝ)) ∈ univ ×ˢ roundBall from
    ⟨trivial, by simp [roundBall]⟩)
  exact ⟨x, congrArg Prod.fst hx⟩

/-- Fillings by equally many balls are diffeomorphic through their coordinates. -/
theorem exists_diffeomorph {H' : DecoratedSurface C} {sphere' : ι → S2 → H'.surface.carrier}
    {V V' : ι → C} {label' : ι → Arrow C} {shape' : unitSquare → ℝ × ℝ × ℝ}
    {B' : DecoratedCobordism DecoratedSurface.empty H'}
    {Ψ' : B'.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)}
    (h : IsBallReading sphere U U' label shape B Ψ)
    (h' : IsBallReading sphere' V V' label' shape' B' Ψ') :
    ∃ ψ : B'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.toBordismB.carrier,
      B'.toBordismB.orientation.Preserves B.toBordismB.orientation ψ ∧ ∀ z, Ψ (ψ z) = Ψ' z := by
  have := h.finite
  obtain ⟨n, ⟨ν⟩⟩ := Finite.exists_equiv_fin ι
  let e : ι → ℝ := fun i => (ν i : ℕ)
  have he : Function.Injective e := fun i j hij => ν.injective (Fin.ext (Nat.cast_injective hij))
  obtain ⟨ψ, hψ⟩ := Manifold.exists_diffeomorph_comp_eq (h'.contMDiff_sideBySide e)
    (h'.injective_sideBySide he) (h'.injective_mfderiv_sideBySide e) (h.contMDiff_sideBySide e)
    (h.injective_sideBySide he) (h.injective_mfderiv_sideBySide e)
    (Diffeomorph.refl (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (ℝ × (ℝ × ℝ × ℝ)) ∞) (by
      have key : ∀ {X : Type} (Ω : X → ι × (ℝ × ℝ × ℝ)), range (sideBySide e Ω) =
          (fun q : ι × (ℝ × ℝ × ℝ) => (e q.1, q.2)) '' range Ω := fun Ω => by
        rw [← range_comp]
        rfl
      rw [key, key, h.range_eq, h'.range_eq]
      exact image_id _)
  have hψ1 : ∀ z, Ψ (ψ z) = Ψ' z := fun z =>
    Prod.ext (he (congrArg Prod.fst (hψ z) :)) (congrArg Prod.snd (hψ z) :)
  refine ⟨ψ, fun z => ?_, hψ1⟩
  refine (B'.toBordismB.orientation.preservesAt_or_neg B.toBordismB.orientation
    (ψ.mfderivToContinuousLinearEquiv (by simp) z).bijective).resolve_right fun hneg => ?_
  have hp : B'.toBordismB.orientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      ((fun x => (Ψ x).2) ∘ ψ) z := by
    rw [show (fun x => (Ψ x).2) ∘ ψ = fun x => (Ψ' x).2 from
      funext fun x => congrArg Prod.snd (hψ1 x)]
    exact h'.preserves z
  exact hp.not_neg ((Orientation.preservesAt_neg_neg_iff.2 (h.preserves (ψ z))).comp hneg
    (h.contMDiff.mdifferentiableAt (by simp)) (ψ.mdifferentiable (by simp) z))

/-- **Fillings by balls with the same coupons are diffeomorphic.** -/
theorem isDiffeomorphic (h : IsBallReading sphere U U' label shape B Ψ)
    (h' : IsBallReading sphere U U' label shape B' Ψ') (hs : ∀ y, ∃ i u, sphere i u = y)
    (hw : B.weight = B'.weight) : B'.IsDiffeomorphic B := by
  obtain ⟨ψ, hψor, hψ1⟩ := h.exists_diffeomorph h'
  have hψ2 : (fun x => (Ψ x).2) ∘ ψ = fun x => (Ψ' x).2 := funext fun x =>
    congrArg Prod.snd (hψ1 x)
  have hchain : ∀ z (v : TangentSpace (𝓡∂ (2 + 1)) z),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) (ψ z)
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z v) =
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ' x).2) z v := fun z v => by
    rw [← hψ2]
    exact (mfderiv_comp_apply z (h.contMDiff.mdifferentiableAt (by simp))
      (ψ.mdifferentiable (by simp) z) v).symm
  refine DefectTQFT.isDiffeomorphic_of_ends ψ hψor (fun x => isEmptyElim x) (fun s => ?_)
    (Prod.ext ?_ ?_) hw.symm
  · obtain ⟨i, u, rfl⟩ := hs s
    exact h.injective ((hψ1 _).trans ((h'.outEnd i u).trans (h.outEnd i u).symm))
  · rw [h.figure_fst]
    ext ⟨x, τ, ν, X⟩
    constructor
    · rintro ⟨z, hz, e⟩
      rw [h'.figure_fst] at hz
      obtain ⟨i, b, r, hr, a, ha, d, hd, c, hp, hX, hτ, hν⟩ := hz
      rw [← e]
      exact ⟨i, b, r, hr, a, ha, d, hd, c, (hψ1 _).trans hp, hX, (hchain _ _).trans hτ,
        (hchain _ _).trans hν⟩
    · rintro ⟨i, b, r, hr, a, ha, d, hd, c, hp, hX, hτ, hν⟩
      obtain ⟨z, rfl⟩ := ψ.surjective x
      obtain ⟨τ', rfl⟩ := (ψ.mfderivToContinuousLinearEquiv (by simp) z).surjective τ
      obtain ⟨ν', rfl⟩ := (ψ.mfderivToContinuousLinearEquiv (by simp) z).surjective ν
      refine ⟨⟨z, τ', ν', X⟩, ?_, rfl⟩
      rw [h'.figure_fst]
      exact ⟨i, b, r, hr, a, ha, d, hd, c, (hψ1 _).symm.trans hp, hX, (hchain _ _).symm.trans hτ,
        (hchain _ _).symm.trans hν⟩
  · rw [h.figure_snd]
    ext ⟨w, f⟩
    constructor
    · rintro ⟨⟨w', f'⟩, hw', e⟩
      rw [h'.figure_snd] at hw'
      obtain ⟨i, hf, ρ, hρ, hρ'⟩ := hw'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨i, hf, ρ, fun q => (hψ1 _).trans (hρ q), hρ'⟩
    · rintro ⟨i, hf, ρ, hρ, hρ'⟩
      refine ⟨(ψ.symm ∘ w, f), ?_, Prod.ext (funext fun q => ψ.apply_symm_apply _) rfl⟩
      rw [h'.figure_snd]
      refine ⟨i, hf, ρ, fun q => ?_, hρ'⟩
      refine ((hψ1 _).symm.trans ?_).trans (hρ q)
      exact congrArg Ψ (ψ.apply_symm_apply _)

end IsBallReading

/-- **Fillings by balls with one arc and the same coupons are diffeomorphic.** -/
theorem isDiffeomorphic_of_isOutwardArcBalls {coupon : ∀ i, (U' i)ᘁ ⟶ U i}
    (hs : ∀ y, ∃ i u, sphere i u = y)
    (h : FurtherTheory.FRSGluing.IsOutwardArcBalls sphere U U' coupon B)
    (h' : FurtherTheory.FRSGluing.IsOutwardArcBalls sphere U U' coupon B') :
    B'.IsDiffeomorphic B := by
  obtain ⟨hw, Ψ, δ, h⟩ := isOutwardArcBalls_iff.1 h
  obtain ⟨hw', Ψ', δ', h'⟩ := isOutwardArcBalls_iff.1 h'
  obtain ⟨Ψ', h'⟩ := FurtherNotions.FRSGluing.exists_isArcReading_width h' h.width
  exact (isArcReading_iff.1 h).2.isDiffeomorphic (isArcReading_iff.1 h').2 hs (hw.trans hw'.symm)

end FurtherNotions.SurfaceGluing

end
