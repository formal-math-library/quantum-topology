/-
The subspaces of a representation of a finite group, up to the group.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Frames in a representation of a finite group

A finite group `Γ` acts linearly on a complex vector space `W` of finite dimension.  The injective
linear maps from `ℂ^r` to `W`, up to `Γ` and the linear automorphisms of `ℂ^r`, are the subspaces of
dimension `r` up to `Γ`: the quotient of a Grassmannian by a finite group.  Together with a vector of
`ℂ^r` they are the vectors of the tautological bundle up to `Γ`.

## Main definitions

* `GromovWitten.Frame`, `GromovWitten.FrameVector`: an injective linear map, and one with a vector.
* `GromovWitten.FrameBase`: the subspaces of dimension `r` up to the group.
* `GromovWitten.FrameTotal`: a subspace and a vector in it, up to the group.
* `GromovWitten.frameProj`: the projection.
-/

open Set Topology Filter

noncomputable section

namespace GromovWitten

variable {W Γ : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [Group Γ]

/-- The linear automorphisms of `ℂ^r`. -/
abbrev FrameAut (r : ℕ) : Type := ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ

/-- The frames of `r` vectors in a representation: the injective linear maps. -/
@[nolint unusedArguments]
def Frame (_ : Γ →* (W →L[ℂ] W)) (r : ℕ) : Type :=
  {A : (Fin r → ℂ) →L[ℂ] W // Function.Injective A}

variable (ρ : Γ →* (W →L[ℂ] W)) (r : ℕ)

/-- A frame with a vector. -/
def FrameVector : Type := Frame ρ r × (Fin r → ℂ)

variable {ρ} {r}

namespace Frame

instance : TopologicalSpace (Frame ρ r) :=
  inferInstanceAs (TopologicalSpace {A : (Fin r → ℂ) →L[ℂ] W // Function.Injective A})

/-- Elements of the group are injective. -/
theorem injective_rep (γ : Γ) : Function.Injective (ρ γ) := by
  refine Function.LeftInverse.injective (g := ρ γ⁻¹) fun w => ?_
  refine (DFunLike.congr_fun (map_mul ρ γ⁻¹ γ) w).symm.trans ?_
  rw [inv_mul_cancel, map_one]
  rfl

/-- Automorphisms are injective. -/
theorem injective_aut (g : FrameAut r) : Function.Injective g.1 :=
  Function.LeftInverse.injective (g := g.2.1) fun y => DFunLike.congr_fun g.inv_mul y

instance : MulAction (Γ × FrameAut r) (Frame ρ r) where
  smul a A := ⟨(ρ a.1).comp (A.1.comp (a.2⁻¹).1),
    (injective_rep a.1).comp (A.2.comp (injective_aut _))⟩
  one_smul A := Subtype.ext (ContinuousLinearMap.ext fun y => DFunLike.congr_fun (map_one ρ) _)
  mul_smul a b A := Subtype.ext (ContinuousLinearMap.ext fun y => by
    change ρ (a.1 * b.1) (A.1 ((a.2 * b.2)⁻¹.1 y)) = ρ a.1 (ρ b.1 (A.1 (b.2⁻¹.1 (a.2⁻¹.1 y))))
    rw [map_mul, mul_inv_rev]
    rfl)

/-- The linear map of a frame is continuous in the frame. -/
theorem continuous_val : Continuous fun A : Frame ρ r => A.1 :=
  continuous_subtype_val

instance : ContinuousConstSMul (Γ × FrameAut r) (Frame ρ r) :=
  ⟨fun _ => (continuous_const.clm_comp (continuous_val.clm_comp continuous_const)).subtype_mk _⟩

/-- Frames in one orbit. -/
theorem smul_eq_iff {a : Γ × FrameAut r} {A B : Frame ρ r} :
    a • A = B ↔ ∀ y, ρ a.1 (A.1 y) = B.1 (a.2.1 y) := by
  refine Subtype.ext_iff.trans (ContinuousLinearMap.ext_iff.trans ⟨fun h y => ?_, fun h y => ?_⟩)
  · refine Eq.trans (congrArg (fun z => ρ a.1 (A.1 z)) ?_) (h (a.2.1 y))
    exact (DFunLike.congr_fun a.2.inv_mul y).symm
  · exact (h _).trans (congrArg B.1 (DFunLike.congr_fun a.2.mul_inv y))

/-- Frames of the same subspace differ by an automorphism. -/
theorem exists_aut {A B : (Fin r → ℂ) →L[ℂ] W} (hA : Function.Injective A)
    (hB : Function.Injective B) (h : ∀ y, A y ∈ range B) :
    ∃ g : FrameAut r, ∀ y, A y = B (g.1 y) := by
  choose g hg using h
  let G : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := g
      map_add' := fun y z => hB (by rw [map_add, hg, hg, hg, map_add])
      map_smul' := fun a y => hB (by rw [map_smul, hg, hg, map_smul, RingHom.id_apply]) }
  have hG : Function.Injective G := fun y z h => hA ((hg y).symm.trans ((congrArg B h).trans (hg z)))
  exact ⟨(ContinuousLinearEquiv.unitsEquiv ℂ _).symm
    (LinearEquiv.ofInjectiveEndo G hG).toContinuousLinearEquiv, fun y => (hg y).symm⟩

end Frame

namespace FrameVector

instance : TopologicalSpace (FrameVector ρ r) :=
  inferInstanceAs (TopologicalSpace (Frame ρ r × (Fin r → ℂ)))

instance : MulAction (Γ × FrameAut r) (FrameVector ρ r) where
  smul a q := (a • q.1, a.2.1 q.2)
  one_smul q := Prod.ext (one_smul _ q.1) rfl
  mul_smul a b q := Prod.ext (mul_smul a b q.1) rfl

instance : ContinuousConstSMul (Γ × FrameAut r) (FrameVector ρ r) :=
  ⟨fun a => (continuous_fst.const_smul a).prodMk (a.2.1.continuous.comp continuous_snd)⟩

end FrameVector

variable (ρ) (r)

/-- The subspaces of dimension `r` of a representation, up to the group. -/
def FrameBase : Type := MulAction.orbitRel.Quotient (Γ × FrameAut r) (Frame ρ r)

/-- A subspace of dimension `r` of a representation and a vector in it, up to the group. -/
def FrameTotal : Type := MulAction.orbitRel.Quotient (Γ × FrameAut r) (FrameVector ρ r)

instance : TopologicalSpace (FrameBase ρ r) :=
  inferInstanceAs (TopologicalSpace (Quotient _))

instance : TopologicalSpace (FrameTotal ρ r) :=
  inferInstanceAs (TopologicalSpace (Quotient _))

variable {ρ} {r}

namespace FrameBase

/-- The subspace spanned by a frame. -/
def mk (A : Frame ρ r) : FrameBase ρ r :=
  Quotient.mk _ A

/-- The map from the frames is an open quotient map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk : Frame ρ r → FrameBase ρ r) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- Frames of the same subspace up to the group. -/
theorem mk_eq_iff {A B : Frame ρ r} :
    mk A = mk B ↔ ∃ (γ : Γ) (g : FrameAut r), ∀ y, ρ γ (A.1 y) = B.1 (g.1 y) := by
  refine eq_comm.trans (Quotient.eq.trans ⟨fun ⟨a, h⟩ => ?_, fun ⟨γ, g, h⟩ => ?_⟩)
  · exact ⟨a.1, a.2, Frame.smul_eq_iff.1 h⟩
  · exact ⟨(γ, g), Frame.smul_eq_iff.2 h⟩

/-- Frames of the same subspace give the same point. -/
theorem mk_eq_mk_of_forall_mem {A B : Frame ρ r} (h : ∀ y, A.1 y ∈ range B.1) :
    mk A = mk B := by
  obtain ⟨g, hg⟩ := Frame.exists_aut A.2 B.2 h
  exact mk_eq_iff.2 ⟨1, g, fun y => (DFunLike.congr_fun (map_one ρ) _).trans (hg y)⟩

end FrameBase

namespace FrameTotal

/-- The vector of the subspace spanned by a frame. -/
def mk (A : Frame ρ r) (y : Fin r → ℂ) : FrameTotal ρ r :=
  Quotient.mk _ (show FrameVector ρ r from (A, y))

/-- The map from the frames with vectors is an open quotient map. -/
theorem isOpenQuotientMap_mk :
    IsOpenQuotientMap fun q : Frame ρ r × (Fin r → ℂ) => (mk q.1 q.2 : FrameTotal ρ r) :=
  MulAction.isOpenQuotientMap_quotientMk (T := FrameVector ρ r)

/-- Frames with the same vector up to the group. -/
theorem mk_eq_iff {A B : Frame ρ r} {y z : Fin r → ℂ} : mk A y = mk B z ↔
    ∃ (γ : Γ) (g : FrameAut r), (∀ x, ρ γ (A.1 x) = B.1 (g.1 x)) ∧ g.1 y = z := by
  refine eq_comm.trans (Quotient.eq.trans ⟨fun ⟨a, h⟩ => ?_, fun ⟨γ, g, h, h'⟩ => ?_⟩)
  · exact ⟨a.1, a.2, Frame.smul_eq_iff.1 (congrArg Prod.fst h), congrArg Prod.snd h⟩
  · exact ⟨(γ, g), Prod.ext (Frame.smul_eq_iff.2 h) h'⟩

end FrameTotal

/-- The subspace of a vector. -/
def frameProj : C(FrameTotal ρ r, FrameBase ρ r) where
  toFun := Quotient.lift (fun q : FrameVector ρ r => FrameBase.mk q.1) fun _ _ ⟨a, h⟩ =>
    Quotient.sound ⟨a, congrArg Prod.fst h⟩
  continuous_toFun := continuous_quot_lift _
    (FrameBase.isOpenQuotientMap_mk.continuous.comp continuous_fst)

end GromovWitten
