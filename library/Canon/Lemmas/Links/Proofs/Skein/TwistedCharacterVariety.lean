import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links.Proofs.AlgebraicTopology.FreeLoops
import Canon.Lemmas.Surface.SpinDoubleCover
import Canon.Lemmas.Surface.SpinFrameBundle
import Canon.Other.Proofs.Skein.TwistedCharacter
import Canon.Skein.TwistedCharacterVariety

/-!
# Twisted character varieties of surfaces

On a connected smooth surface, `Surface.SpinStructureB` and `Canon.SpinStructure` both describe a
spin structure by signs of the classes of loops of nonzero tangent vectors. The first asks for the
sign `-1` on the fibre circles through all nonzero tangent vectors, the second only on those through
the base vector. Two fibre circles are freely homotopic up to direction, so the two conditions
agree. The twisted character varieties are the quotients of the pairs of a character and a spin
structure by the same action, and a twisted character has the same trace on every closed curve.

`Canon.SpinStructure` is also defined for connected curves, which have no `Surface.SpinStructureB`.

## Main results

* `Published.Links.TwistedCharacterVariety.spinEquiv`: the two types of spin structures.
* `Published.Links.TwistedCharacterVariety.equiv`: the two twisted character varieties.
* `Published.Links.TwistedCharacterVariety.twistedTrace_equiv`: the traces agree.
-/

open scoped Manifold ContDiff
open Module Manifold Surface

noncomputable section

namespace Published.Links.TwistedCharacterVariety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

section FibreCircles

variable [IsManifold I 1 S]

/-- If two positive frames are joined by a path of frames, the loops in which their `i`-th vectors
turn towards the `k`-th ones are freely homotopic. -/
theorem frameVector_comp_rotationLoop_homotopic {o : Manifold.Orientation I S}
    {i k : Fin (finrank ℝ E)} (hik : i ≠ k) {p q : OrientedFrameBundle o} (h : Joined p q) :
    ((frameVector o i).comp (OrientedFrameBundle.rotationLoop p i k hik)).Homotopic
      ((frameVector o i).comp (OrientedFrameBundle.rotationLoop q i k hik)) := by
  obtain ⟨γ⟩ := h
  have hre : Continuous fun y : unitInterval × Circle => ((y.2 : Circle) : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
  have him : Continuous fun y : unitInterval × Circle => ((y.2 : Circle) : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
  have hvec : ∀ j, Continuous fun y : unitInterval × Circle =>
      (⟨(γ y.1).1.1, OrientedFrameBundle.vec (γ y.1) j⟩ : TangentBundle I S) := fun j => by
    have h1 : Continuous fun p : OrientedFrameBundle o => p.1.2 j :=
      (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)
    exact (h1.comp (γ.continuous.comp continuous_fst)).congr fun y =>
      (OrientedFrameBundle.totalSpaceMk_vec (γ y.1) j).symm
  have hbase : Continuous fun y : unitInterval × Circle => (γ y.1).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp (γ.continuous.comp continuous_fst))
  have hcont := Bundle.continuous_totalSpace_sum_smul_of_tsupport (F := E)
    (E := (TangentSpace I : S → Type _)) (Finset.univ : Finset Bool) hbase
    (c := fun b y => if b then ((y.2 : Circle) : ℂ).re else ((y.2 : Circle) : ℂ).im)
    (v := fun b y => if b then OrientedFrameBundle.vec (γ y.1) i
      else OrientedFrameBundle.vec (γ y.1) k)
    (fun b _ => by cases b; exacts [him, hre])
    (fun b _ y _ => by cases b; exacts [(hvec k).continuousAt, (hvec i).continuousAt])
  refine ⟨⟨⟨fun y => frameVector o i (OrientedFrameBundle.rotationLoop (γ y.1) i k hik y.2),
    Continuous.subtype_mk (hcont.congr fun y => ?_) _⟩, fun z => ?_, fun z => ?_⟩⟩
  · refine congrArg (fun w => (⟨(γ y.1).1.1, w⟩ : TangentBundle I S)) ?_
    show _ = OrientedFrameBundle.rotatedVec (γ y.1) i k y.2 i
    rw [OrientedFrameBundle.rotatedVec, if_pos rfl]
    simp
  · show frameVector o i (OrientedFrameBundle.rotationLoop (γ 0) i k hik z) = _
    rw [γ.source]
    rfl
  · show frameVector o i (OrientedFrameBundle.rotationLoop (γ 1) i k hik z) = _
    rw [γ.target]
    rfl

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-- On a connected orientable surface, a homomorphism to `{1, -1}` that is `-1` on the fibre circles
through the base vector is `-1` on the fibre circles through every nonzero tangent vector. -/
theorem apply_eq_neg_one_of_representsLoop_fibreCircle [hdim : Fact (finrank ℝ E = 2)]
    [ConnectedSpace S] (ho : Manifold.IsOrientableB I S) {v₀ : PuncturedTangentBundle I S}
    (χ : FundamentalGroup (PuncturedTangentBundle I S) v₀ →* ℤˣ)
    (hχ : ∀ (e : TangentSpace I v₀.1.1) (h : LinearIndependent ℝ ![v₀.1.2, e])
      (g : FundamentalGroup (PuncturedTangentBundle I S) v₀),
      FundamentalGroup.RepresentsLoop g (fibreCircle v₀ e h) → χ g = -1)
    (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e]) (g : FundamentalGroup (PuncturedTangentBundle I S) v₀)
    (hg : FundamentalGroup.RepresentsLoop g (fibreCircle v e h)) : χ g = -1 := by
  obtain ⟨o⟩ := ho
  have hd : finrank ℝ E = 2 := hdim.out
  let i : Fin (finrank ℝ E) := ⟨0, by omega⟩
  let k : Fin (finrank ℝ E) := ⟨1, by omega⟩
  have hik : i ≠ k := by simp [i, k, Fin.ext_iff]
  have hk : ∀ j, j ≠ i → j = k := fun j hj => by
    have h1 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    have h2 := j.isLt
    exact Fin.ext (by show (j : ℕ) = 1; omega)
  obtain ⟨e₀, h₀⟩ := exists_linearIndependent_tangent v₀
  obtain ⟨p₀, hp₀⟩ := exists_rotationLoop_frameVector_eq (o := o) hik hk v₀ e₀ h₀
  obtain ⟨p, hp⟩ := exists_rotationLoop_frameVector_eq (o := o) hik hk v e h
  have hinv : ∀ g', χ g'⁻¹ = -1 → χ g' = -1 := fun g' h' => by
    rwa [map_inv, inv_eq_iff_eq_inv, inv_neg, inv_one] at h'
  -- an element that represents the turning loop of `p` represents that of `p₀`
  have step : ∀ g' : FundamentalGroup (PuncturedTangentBundle I S) v₀,
      FundamentalGroup.RepresentsLoop g'
        ((frameVector o i).comp (OrientedFrameBundle.rotationLoop p i k hik)) → χ g' = -1 := by
    intro g' hg'
    have h1 := hg'.of_homotopic
      (frameVector_comp_rotationLoop_homotopic hik (OrientedFrameBundle.joined p p₀))
    rcases hp₀ with hp₀ | hp₀
    · exact hχ e₀ h₀ g' (ContinuousMap.ext hp₀ ▸ h1)
    · exact hinv g' (hχ e₀ h₀ g'⁻¹ (h1.inv fun z => by rw [hp₀, inv_inv]))
  rcases hp with hp | hp
  · exact step g (ContinuousMap.ext hp ▸ hg)
  · exact hinv g (step g⁻¹ (hg.inv fun z => hp z))

end FibreCircles

variable [IsManifold I ∞ S]

/-- The loops that turn once in the plane of two independent tangent vectors are represented by the
same elements of the fundamental group. -/
theorem loopRepresents_fibreLoop_iff {v₀ v : PuncturedTangentBundle I S} {e : TangentSpace I v.1.1}
    (h : LinearIndependent ℝ ![v.1.2, e])
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) :
    Canon.LoopRepresents (Canon.NonzeroTangent.fibreLoop v e h) g ↔
      FundamentalGroup.RepresentsLoop g (fibreCircle v e h) := by
  refine FreeLoops.loopRepresents_iff (fun t => Subtype.ext ?_) g
  refine congrArg (fun w => (⟨v.1.1, w⟩ : TangentBundle I S)) ?_
  show Real.cos (2 * Real.pi * t) • v.1.2 + Real.sin (2 * Real.pi * t) • e =
    (Circle.exp (2 * Real.pi * t) : ℂ).re • v.1.2 + (Circle.exp (2 * Real.pi * t) : ℂ).im • e
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

variable [FiniteDimensional ℝ E] [hdim : Fact (finrank ℝ E = 2)] [ConnectedSpace S]

/-- `Canon.SpinStructure` agrees with `Surface.SpinStructureB` on connected smooth surfaces: a spin
structure of one kind is one of the other kind with the same signs. -/
@[simps]
def spinEquiv (v₀ : PuncturedTangentBundle I S) :
    SpinStructureB I S v₀ ≃ Canon.SpinStructure (I := I) (F := S) v₀ where
  toFun ξ :=
    { finrank_le_two := hdim.out.le
      isSmoothlyOrientable := ξ.isOrientable.map Manifold.Orientation.toOther
      pathConnected := ChartedSpace.pathConnectedSpace_of_modelWithCorners I S
      sign := ξ.toMonoidHom
      sign_fibre := fun w hw g hg =>
        ξ.map_fibreCircle v₀ w hw g ((loopRepresents_fibreLoop_iff hw g).1 hg) }
  invFun σ :=
    { toMonoidHom := σ.sign
      map_fibreCircle := apply_eq_neg_one_of_representsLoop_fibreCircle
        (σ.isSmoothlyOrientable.map Manifold.Orientation.ofOther) σ.sign fun _ h g hg =>
          σ.sign_fibre _ h g ((loopRepresents_fibreLoop_iff h g).2 hg)
      isOrientable := σ.isSmoothlyOrientable.map Manifold.Orientation.ofOther }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection of spin structures respects the action of the homomorphisms from the fundamental
group of the surface to `{1, -1}`. -/
theorem spinEquiv_twist {v₀ : PuncturedTangentBundle I S}
    (α : FundamentalGroup S (PuncturedTangentBundle.proj v₀) →* ℤˣ) (ξ : SpinStructureB I S v₀) :
    spinEquiv v₀ (ξ.twist α) = (spinEquiv v₀ ξ).twist α :=
  rfl

/-- `Canon.TwistedCharacterVariety` agrees with `Skein.TwistedCharacterVariety` on connected smooth
surfaces: the class of a character and a spin structure goes to the class of the same pair. -/
def equiv (v₀ : PuncturedTangentBundle I S) :
    Skein.TwistedCharacterVariety I S v₀ ≃ Canon.TwistedCharacterVariety (I := I) (F := S) v₀ :=
  Quot.congr ((Equiv.refl _).prodCongr (spinEquiv v₀)) fun a b =>
    exists_congr fun α => and_comm.trans (and_congr Iff.rfl
      ((spinEquiv v₀).apply_eq_iff_eq (x := b.2) (y := a.2.twist α)).symm)

/-- The bijection sends the class of a character and a spin structure to the class of the character
and the corresponding spin structure. -/
theorem equiv_mk {v₀ : PuncturedTangentBundle I S}
    (χ : CharacterVariety.characterSet (FundamentalGroup S (PuncturedTangentBundle.proj v₀)))
    (ξ : SpinStructureB I S v₀) :
    equiv v₀ (Skein.TwistedCharacterVariety.mk χ ξ) =
      Canon.TwistedCharacterVariety.mk (I := I) (F := S) χ (spinEquiv v₀ ξ) :=
  rfl

/-- Corresponding points of the two varieties have the same trace on every closed curve. -/
theorem twistedTrace_equiv {v₀ : PuncturedTangentBundle I S}
    (r : Skein.TwistedCharacterVariety I S v₀)
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) :
    (equiv v₀ r).twistedTrace g = Skein.TwistedCharacter.trace r g := by
  induction r using Quotient.inductionOn
  rfl

end Published.Links.TwistedCharacterVariety
