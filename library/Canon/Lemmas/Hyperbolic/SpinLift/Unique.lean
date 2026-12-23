/-
Existence and uniqueness of the spin lift of the holonomy.
-/
import Canon.Hyperbolic.SpinLift
import Canon.Lemmas.Hyperbolic.SpinLift.Existence

/-!
# Existence and uniqueness of the spin lift

The signed ends of the lifts of the moved frames are the values of the one spin lift.

## Main results

* `Hyperbolic.DevelopingPair.IsSpinLift.apply_eq_signedEnd`: the values of a spin lift.
* `Hyperbolic.DevelopingPair.existsUnique_isSpinLift`: there is exactly one spin lift.
-/

open Filter Topology
open scoped Manifold MatrixGroups
open Module Manifold Matrix

noncomputable section

namespace Hyperbolic

open UpperHalfSpace OrientedFrameBundle

namespace DevelopingPair

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} {o : Manifold.Orientation I X}
  {P : DevelopingPair e} {q₀ : E} [ConnectedSpace X] {p₀ : OrientedFrameBundle o}

/-- The value of a spin lift is the signed end of every path of transporters to a matrix over the
holonomy, for every frame at the projection of `q₀`. -/
theorem IsSpinLift.apply_eq_signedEnd {σ : SpinStructureB o p₀} {ρ : Γ →* SL(2, ℂ)}
    (hρ : P.IsSpinLift σ q₀ ρ) (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) {γ : Γ} {x : transporters P q₀}
    (c : Path (baseTransporter P q₀) x) (hxq : x.1.1 = γ • q₀) (hxM : moebius x.1.2 = P.hol γ) :
    (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) =
      signedEnd hρ.1 σ p hp c (transportFrame_eq_self hρ.1 p hp x hxq hxM) := by
  obtain ⟨p', s, hp', hs, hd⟩ := exists_standardFrame hρ.1 o q₀
  rw [signedEnd_eq hρ.1 σ hp hp' c c hxq hxq hxM hxM]
  have hfst : Continuous fun t => (c t).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp c.continuous)
  have hsnd : Continuous fun t => (c t).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp c.continuous)
  let q : Path q₀ (γ • q₀) := ⟨⟨_, hfst⟩,
    by show (c 0).1.1 = q₀; rw [c.source]; rfl,
    by show (c 1).1.1 = γ • q₀; rw [c.target, hxq]⟩
  let A : Path 1 x.1.2 := ⟨⟨_, hsnd⟩,
    by show (c 0).1.2 = 1; rw [c.source]; rfl,
    by show (c 1).1.2 = x.1.2; rw [c.target]⟩
  have horth : ∀ t, IsHyperbolicOrthonormal (P.dev (q t))
      (P.developedFrame (q t) (transportFrame hρ.1 p' hp' (c t))) := fun t => by
    have h := isHyperbolicOrthonormal_fderiv_iso (moebius (c t).1.2)
      (isHyperbolicOrthonormal_standardTuple hρ.1 hs hd)
    rw [show moebius (c t).1.2 (P.dev q₀) = P.dev (c t).1.1 from (c t).2] at h
    show IsHyperbolicOrthonormal (P.dev (c t).1.1) (P.developedFrame (c t).1.1 _)
    rw [developedFrame_transportFrame]
    exact h
  rw [hρ.2 γ q p' (movedLoop hρ.1 p' hp' c (transportFrame_eq_self hρ.1 p' hp' x hxq hxM))
    x.1.2 A (fun t => rfl) horth
    (fun t => ⟨(c t).2, fun i => (congrFun (developedFrame_transportFrame hρ.1 p' hp' _) i).symm⟩)
    (OrientedFrameBundle.joined p' p₀).somePath]
  rfl

/-- **The spin lift exists and is unique**, for every developing pair with immersed developing
map on an oriented connected manifold. -/
theorem existsUnique_isSpinLift (hP : P.IsImmersion I) (σ : SpinStructureB o p₀) (q₀ : E) :
    ∃! ρ : Γ →* SL(2, ℂ), P.IsSpinLift σ q₀ ρ := by
  obtain ⟨p, -, hp, -⟩ := exists_standardFrame hP o q₀
  choose x hxq hxM hc using exists_holPath hP o q₀
  let c := fun γ => (hc γ).some
  let v : Γ → SL(2, ℂ) := fun γ =>
    if SpinStructureB.loopSign σ (movedLoop hP p hp (c γ)
      (transportFrame_eq_self hP p hp (x γ) (hxq γ) (hxM γ))) = 1 then (x γ).1.2 else -(x γ).1.2
  have hv : ∀ γ, (v γ : Matrix (Fin 2) (Fin 2) ℂ) =
      signedEnd hP σ p hp (c γ) (transportFrame_eq_self hP p hp (x γ) (hxq γ) (hxM γ)) := by
    intro γ
    rcases Int.units_eq_one_or (SpinStructureB.loopSign σ (movedLoop hP p hp (c γ)
      (transportFrame_eq_self hP p hp (x γ) (hxq γ) (hxM γ)))) with h | h <;>
      simp [v, signedEnd, h]
  have hmul : ∀ γ δ, v (γ * δ) = v γ * v δ := fun γ δ => by
    obtain ⟨z, f, hz, hMz, hzf⟩ :=
      signedEnd_mul hP σ p hp (c γ) (c δ) (hxq γ) (hxq δ) (hxM γ) (hxM δ)
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, hv, hv, hv, ← hzf]
    exact signedEnd_eq hP σ hp hp (c (γ * δ)) f (hxq _) hz (hxM _) hMz
  refine ⟨MonoidHom.mk' v hmul, ⟨hP, fun γ q p' F M A hproj horth hA h => ?_⟩, fun ρ hρ => ?_⟩
  · obtain ⟨hp', x', c', hx', hq', hM', hxM', rfl⟩ := eq_movedLoop hP q F A hproj hA
    show (v γ : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [hv, signedEnd_eq hP σ hp hp' (c γ) c' (hxq γ) hq' (hxM γ) hM', signedEnd, hxM',
      SpinStructureB.loopSign_eq σ _ h]
  · refine MonoidHom.ext fun γ => Subtype.ext ?_
    show (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) = v γ
    rw [hv, hρ.apply_eq_signedEnd p hp (c γ) (hxq γ) (hxM γ)]

end DevelopingPair

end Hyperbolic
