/-
Framed families of local systems and covers of the stack of local systems.
-/
import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Orbit
import Canon.Lemmas.RingTheory.Smooth.FiniteTypeDescent

/-!
# Covers of the stack of local systems

The isomorphisms between two families of local systems are an affine scheme over both parameters,
here given by its universal property. If one of the families is framed and equivariant, then the
group acts on this scheme.

* `ClassicalLanglands.BunG.TwoChartTorsor.IsUniversalPair`: the isomorphisms of two families.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsSmoothCover`: smooth covers.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsClosedFamily`: framed families that are closed, as seen
  on a cover.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsUniversalPair.exists_action`: the action of the group.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsClosedFamily.finiteType`: the base of a closed family is
  of finite type.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R P W : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing P] [Algebra k P] [CommRing W] [Algebra k W] {C : TwoChartCurve k}
  {F : C.CoordinateFields}

/-- The maps `u` and `v` from two families with connection to a third one are universal among pairs
of maps to one family. -/
structure IsUniversalPair {T : TwoChartTorsor H C R} {U : TwoChartTorsor H C P}
    {V : TwoChartTorsor H C W} {f : R →ₐ[k] W} {g : P →ₐ[k] W} (u : Hom f T V) (v : Hom g U V)
    (DT : T.Connection F) (DU : U.Connection F) (DV : V.Connection F) : Prop where
  carries_left : u.Carries DT DV
  carries_right : v.Carries DU DV
  existsUnique : ∀ {A : Type u} [CommRing A] [Algebra k A] {f' : R →ₐ[k] A} {g' : P →ₐ[k] A}
    {V' : TwoChartTorsor H C A} {D' : V'.Connection F} (u' : Hom f' T V') (v' : Hom g' U V'),
    u'.Carries DT D' → v'.Carries DU D' → ∃! χ : W →ₐ[k] A, χ.comp f = f' ∧ χ.comp g = g' ∧
      ∃ e : Hom χ V V', (e.comp u).maps = u'.maps ∧ (e.comp v).maps = v'.maps

/-- A family with connection is a smooth cover if its isomorphisms with every other one are a smooth
and faithfully flat affine scheme over the parameters of the other. -/
def IsSmoothCover {U : TwoChartTorsor H C P} (DU : U.Connection F) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] (T : TwoChartTorsor H C R) (DT : T.Connection F),
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra k W) (f : R →ₐ[k] W) (g : P →ₐ[k] W)
      (V : TwoChartTorsor H C W) (DV : V.Connection F) (u : Hom f T V) (v : Hom g U V),
      f.toRingHom.Smooth ∧ f.toRingHom.FaithfullyFlat ∧ IsUniversalPair u v DT DU DV

variable {w : C.A →ₐ[k] k} {U : TwoChartTorsor H C P} {DU : U.Connection F}
  {V : TwoChartTorsor H C W} {DV : V.Connection F} {g : P →ₐ[k] W} {v : Hom g U V}

/-- The functions on a cover with a frame and on the parameters, on the isomorphisms with a framed
family. -/
abbrev coverMap [Algebra R W] [IsScalarTower k R W] (v : Hom g U V) (φ : V.FrameAt w) :
    R ⊗[k] U.P.A →ₐ[R] W :=
  Algebra.TensorProduct.lift (Algebra.ofId R W) (φ.toAlgHom.comp v.map) fun _ _ ↦ Commute.all _ _

/-- A framed family over an `R`-algebra `B` is closed, as seen on the cover `U`, if its isomorphisms
with `U` are a closed subscheme of the frames of `U` with parameters in `R`. -/
def IsClosedFamily (R : Type u) {B : Type u} [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]
    [Algebra R B] {N : TwoChartTorsor H C B} (DN : N.Connection F) (φ : N.FrameAt w)
    (DU : U.Connection F) : Prop :=
  ∀ {W : Type u} [CommRing W] [Algebra k W] [Algebra R W] [IsScalarTower k R W] {β : B →ₐ[k] W}
    {g : P →ₐ[k] W} {V : TwoChartTorsor H C W} {DV : V.Connection F} {u : Hom β N V} {v : Hom g U V}
    {φV : V.FrameAt w}, (∀ r, β (algebraMap R B r) = algebraMap R W r) → β.toRingHom.Flat →
      IsUniversalPair u v DN DU DV → u.CarriesFrame φ φV →
        Function.Surjective (coverMap (R := R) v φV)

variable {T : TwoChartTorsor H C R} {DT : T.Connection F} {f : R →ₐ[k] W} {u : Hom f T V}
  {φ : T.FrameAt w} {φV : V.FrameAt w}

/-- **The group acts on the isomorphisms** of an equivariant family with another one. -/
theorem IsUniversalPair.exists_action (h : IsUniversalPair u v DT DU DV)
    (hφ : u.CarriesFrame φ φV) {ρ : R →ₐ[k] R ⊗[k] H} (hρ : IsEquivariant ρ DT φ) :
    ∃ σ : W →ₐ[k] W ⊗[k] H,
      σ.comp f = (Algebra.TensorProduct.map f (AlgHom.id k H)).comp ρ ∧
        σ.comp g = Algebra.TensorProduct.includeLeft.comp g ∧
          ∀ x, σ (φV.toAlgHom (v.map x)) =
            (φV.toAlgHom.comp v.map).toLinearMap.rTensor H (U.P.coaction.coact x) := by
  obtain ⟨T₂, D₂, φ₂, c, e, hc, he, hcφ, heφ⟩ := hρ
  obtain ⟨V₂, D₂', φ₂', m, hm, hmφ⟩ := exists_isTwist DV φV
  obtain ⟨a, ha⟩ := c.exists_factor (χ := Algebra.TensorProduct.map f (AlgHom.id k H))
    (AlgHom.ext fun x ↦ by simp) (m.comp u)
  have haD : a.Carries D₂ D₂' := hc.of_comp ha (hm.comp h.carries_left)
  obtain ⟨σ, ⟨hσf, hσg, r, hr, hr'⟩, -⟩ := h.existsUnique (a.comp e) (m.comp v) (haD.comp he)
    (hm.comp h.carries_right)
  have haφ : a.CarriesFrame φ₂ φ₂' := hφ.of_isTwist hcφ hmφ ha
  have hrφ : r.CarriesFrame φV φ₂' := u.carriesFrame_of_apply fun x ↦ by
    have hx : r.map (u.map x) = a.map (e.map x) := DFunLike.congr_fun (congrArg (·.2.2) hr) x
    rw [hx, haφ, heφ, hφ]
    exact (DFunLike.congr_fun hσf _).symm
  refine ⟨σ, hσf, hσg, fun x ↦ ?_⟩
  have hx : r.map (v.map x) = m.map (v.map x) := DFunLike.congr_fun (congrArg (·.2.2) hr') x
  exact (hrφ _).symm.trans ((congrArg φ₂'.toAlgHom hx).trans ((hmφ _).trans (v.rTensor_coact _ x)))

section FiniteType

variable [Algebra.FiniteType k H] [Algebra.FiniteType k P]

/-- The functions on a torsor over a finitely generated algebra are finitely generated. -/
instance finiteType_torsor (U : TwoChartTorsor H C P) : Algebra.FiniteType k U.P.A :=
  have := C.finiteType
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have := U.P.isTorsor.finitePresentation
  have : Algebra.FiniteType k (P ⊗[k] C.A) := .trans (S := P) inferInstance inferInstance
  .trans (S := P ⊗[k] C.A) inferInstance inferInstance

/-- **The base of a closed family is of finite type.** -/
theorem IsClosedFamily.finiteType {B : Type u} [CommRing B] [Algebra k B] [Algebra R B]
    [IsScalarTower k R B] {N : TwoChartTorsor H C B} {DN : N.Connection F} {φ : N.FrameAt w}
    (h : IsClosedFamily R DN φ DU) (hU : IsSmoothCover DU) : Algebra.FiniteType R B := by
  obtain ⟨W, _, _, f, g, V, DV, u, v, hs, hf, hW⟩ := hU B N DN
  obtain ⟨φV, hφ⟩ := u.exists_frame (w := w) (f.comp φ.toAlgHom) fun x ↦
    congrArg f (φ.apply_algebraMap x)
  let _ : Algebra B W := f.toRingHom.toAlgebra
  let _ : Algebra R W := (f.toRingHom.comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B W := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k R W := .of_algebraMap_eq fun x ↦ by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k R B]
    exact (f.commutes x).symm
  have : Algebra.Smooth B W := hs
  have : Module.FaithfullyFlat B W := hf
  have : Algebra.FiniteType R W := .of_surjective (coverMap v φV)
    (h (fun _ ↦ rfl) hf.flat hW hφ)
  exact .of_smooth_of_faithfullyFlat R B W

end FiniteType

end ClassicalLanglands.BunG.TwoChartTorsor
