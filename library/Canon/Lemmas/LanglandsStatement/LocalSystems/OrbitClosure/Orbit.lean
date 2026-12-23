/-
Changes of parameters of frames and the family of all frames of a framed family.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Framed

/-!
# The orbit of a framed family

All frames of a framed family of local systems form a family over the functions on the group, on
which the group acts.

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_frame`: frames extend along a change of
  parameters.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_isTwist`: the family of all frames.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsEquivariant`: equivariant framed families.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.IsTwist.isEquivariant`: the family of all frames is
  equivariant.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

open LanglandsStatement.OrbitClosure

variable {k H R R' R'' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] [CommRing R''] [Algebra k R''] {C : TwoChartCurve k}
  {F : C.CoordinateFields} {w : C.A →ₐ[k] k} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
  {T'' : TwoChartTorsor H C R''}

/-- **Frames extend** along a change of parameters. -/
theorem Hom.exists_frame {f : R →ₐ[k] R'} (h : Hom f T T') (θ : T.P.A →ₐ[k] R')
    (hθ : ∀ x, θ (algebraMap _ T.P.A x) = f (valueAt R w x)) :
    ∃ φ : T'.FrameAt w, ∀ x, φ.toAlgHom (h.map x) = θ x := by
  obtain ⟨φ, ⟨hφ, hφ'⟩, -⟩ := h.homOverlap.existsUnique_algHom θ ((valueAt R' w).restrictScalars k)
    fun b ↦ (hθ b).trans (valueAt_map w f b).symm
  exact ⟨⟨φ, DFunLike.congr_fun hφ'⟩, DFunLike.congr_fun hφ⟩

/-- A map carries frames if it does so on the image of a change of parameters. -/
theorem Hom.carriesFrame_of_apply {f : R →ₐ[k] R'} {g : R' →ₐ[k] R''} (h : Hom f T T')
    {h' : Hom g T' T''} {φ' : T'.FrameAt w} {φ'' : T''.FrameAt w}
    (e : ∀ x, φ''.toAlgHom (h'.map (h.map x)) = g (φ'.toAlgHom (h.map x))) :
    h'.CarriesFrame φ' φ'' :=
  DFunLike.congr_fun (h.homOverlap.algHom_ext (h := φ''.toAlgHom.comp h'.map)
    (h' := g.comp φ'.toAlgHom) e fun b ↦ (congrArg φ''.toAlgHom (h'.map_algebraMap b)).trans
      ((φ''.apply_algebraMap _).trans ((valueAt_map w g b).trans
        (congrArg g (φ'.apply_algebraMap b).symm))))

section Twist

variable {T₂ : TwoChartTorsor H C (R ⊗[k] H)} {T₂' : TwoChartTorsor H C (R' ⊗[k] H)}

/-- The frame `φ₂` over the functions on the group is the frame `φ` moved by the universal element
of the group. -/
def Hom.IsTwist (c : Hom Algebra.TensorProduct.includeLeft T T₂) (φ : T.FrameAt w)
    (φ₂ : T₂.FrameAt w) : Prop :=
  ∀ x, φ₂.toAlgHom (c.map x) = φ.toAlgHom.toLinearMap.rTensor H (T.P.coaction.coact x)

/-- **The family of all frames** of a framed family. -/
theorem exists_isTwist (D : T.Connection F) (φ : T.FrameAt w) :
    ∃ (T₂ : TwoChartTorsor H C (R ⊗[k] H)) (D₂ : T₂.Connection F) (φ₂ : T₂.FrameAt w)
      (c : Hom Algebra.TensorProduct.includeLeft T T₂), c.Carries D D₂ ∧ c.IsTwist φ φ₂ := by
  obtain ⟨T₂, ⟨c⟩⟩ := T.exists_hom (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] H)
  obtain ⟨D₂, hD⟩ := c.exists_carries D
  obtain ⟨φ₂, hφ⟩ := c.exists_frame (w := w) ((Algebra.TensorProduct.map φ.toAlgHom
    (AlgHom.id k H)).comp T.P.isAlgebraCoaction.algHom) fun x ↦ by
      rw [AlgHom.comp_apply, RightComodule.IsAlgebraCoaction.algHom_apply,
        RightComodule.mem_invariants.1 (T.P.isTorsor.isInvariantOver x),
        Algebra.TensorProduct.map_tmul, φ.apply_algebraMap, map_one]
      rfl
  exact ⟨T₂, D₂, φ₂, c, hD, hφ⟩

/-- Values of the coaction on the image of a map of families. -/
theorem Hom.rTensor_coact {N : Type*} [AddCommGroup N] [Module k N] {f : R →ₐ[k] R'}
    (h : Hom f T T') (φ : T'.P.A →ₗ[k] N) (x : T.P.A) :
    φ.rTensor H (T'.P.coaction.coact (h.map x)) =
      (φ ∘ₗ h.map.toLinearMap).rTensor H (T.P.coaction.coact x) :=
  h.homOverlap.rTensor_coact φ x

/-- Maps that carry frames carry the moved frames. -/
theorem Hom.CarriesFrame.of_isTwist {f : R →ₐ[k] R'} {a : Hom f T T'} {φ : T.FrameAt w}
    {φ' : T'.FrameAt w} (ha : a.CarriesFrame φ φ') {c : Hom Algebra.TensorProduct.includeLeft T T₂}
    {c' : Hom Algebra.TensorProduct.includeLeft T' T₂'} {φ₂ : T₂.FrameAt w} {φ₂' : T₂'.FrameAt w}
    (hc : c.IsTwist φ φ₂) (hc' : c'.IsTwist φ' φ₂')
    {a₂ : Hom (Algebra.TensorProduct.map f (AlgHom.id k H)) T₂ T₂'}
    (h : (a₂.comp c).maps = (c'.comp a).maps) : a₂.CarriesFrame φ₂ φ₂' :=
  c.carriesFrame_of_apply fun x ↦ by
    have h' : a₂.map (c.map x) = c'.map (a.map x) := DFunLike.congr_fun (congrArg (·.2.2) h) x
    have e : φ'.toAlgHom.toLinearMap ∘ₗ a.map.toLinearMap =
      f.toLinearMap ∘ₗ φ.toAlgHom.toLinearMap := LinearMap.ext ha
    rw [h', hc', a.rTensor_coact, e, LinearMap.rTensor_comp_apply, hc]
    rfl

/-- A framed family over an algebra with an action `ρ` of the group is equivariant if its change of
parameters along `ρ` is the same family with the frame moved by the universal element. -/
def IsEquivariant (ρ : R →ₐ[k] R ⊗[k] H) (D : T.Connection F) (φ : T.FrameAt w) : Prop :=
  ∃ (T₂ : TwoChartTorsor H C (R ⊗[k] H)) (D₂ : T₂.Connection F) (φ₂ : T₂.FrameAt w)
    (c : Hom Algebra.TensorProduct.includeLeft T T₂) (e : Hom ρ T T₂), c.Carries D D₂ ∧
      e.Carries D D₂ ∧ c.IsTwist φ φ₂ ∧ e.CarriesFrame φ φ₂

variable (H R) in
/-- The action of the group on the functions on itself, with parameters. -/
def orbitAction : R ⊗[k] H →ₐ[R] (R ⊗[k] H) ⊗[k] H :=
  (Algebra.TensorProduct.assoc k k R R H H).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R R) (Bialgebra.comulAlgHom k H))

variable (H R) in
/-- The value of a function on the group at the unit element. -/
def valueAtOne : R ⊗[k] H →ₐ[R] R :=
  (Algebra.TensorProduct.rid k R R).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R R) (Bialgebra.counitAlgHom k H))

/-- The value of the universal frame at the unit element. -/
theorem Hom.IsTwist.carriesFrame_valueAtOne {c : Hom Algebra.TensorProduct.includeLeft T T₂}
    {φ : T.FrameAt w} {φ₂ : T₂.FrameAt w} (hc : c.IsTwist φ φ₂)
    {r : Hom ((valueAtOne H R).restrictScalars k) T₂ T} (hr : (r.comp c).maps = (Hom.id T).maps) :
    r.CarriesFrame φ₂ φ :=
  c.carriesFrame_of_apply fun x ↦ by
    have h (z : T.P.A ⊗[k] H) : valueAtOne H R (φ.toAlgHom.toLinearMap.rTensor H z) =
        φ.toAlgHom (TensorProduct.rid k _ (Coalgebra.counit.lTensor _ z)) := by
      induction z with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul x y => simp [valueAtOne]
    have hx : r.map (c.map x) = x := DFunLike.congr_fun (congrArg (·.2.2) hr) x
    refine (congrArg φ.toAlgHom hx).trans (.trans ?_ (congrArg (valueAtOne H R) (hc x)).symm)
    exact (congrArg φ.toAlgHom (LinearMap.congr_fun T.P.coaction.coact_counit x)).symm.trans
      (h _).symm

/-- The action of the group on the functions on itself carries the universal frame along. -/
theorem Hom.IsTwist.carriesFrame_orbitAction {T₃ : TwoChartTorsor H C ((R ⊗[k] H) ⊗[k] H)}
    {c : Hom Algebra.TensorProduct.includeLeft T T₂} {φ : T.FrameAt w} {φ₂ : T₂.FrameAt w}
    (hc : c.IsTwist φ φ₂) {c' : Hom Algebra.TensorProduct.includeLeft T₂ T₃} {φ₃ : T₃.FrameAt w}
    (hc' : c'.IsTwist φ₂ φ₃) {e : Hom ((orbitAction (k := k) H R).restrictScalars k) T₂ T₃}
    (he : (e.comp c).maps = (c'.comp c).maps) : e.CarriesFrame φ₂ φ₃ :=
  c.carriesFrame_of_apply fun x ↦ by
    have he' : e.map (c.map x) = c'.map (c.map x) := DFunLike.congr_fun (congrArg (·.2.2) he) x
    have e' : φ₂.toAlgHom.toLinearMap ∘ₗ c.map.toLinearMap =
      φ.toAlgHom.toLinearMap.rTensor H ∘ₗ T.P.coaction.coact := LinearMap.ext hc
    have h (a : T.P.A) (y : H ⊗[k] H) : (φ.toAlgHom.toLinearMap.rTensor H).rTensor H
        ((TensorProduct.assoc k _ H H).symm (a ⊗ₜ y)) =
          (Algebra.TensorProduct.assoc k k R R H H).symm (φ.toAlgHom a ⊗ₜ y) := by
      induction y with
      | zero => simp
      | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
      | tmul y z => rfl
    have hx : T.P.coaction.coact.rTensor H (T.P.coaction.coact x) =
        (TensorProduct.assoc k _ H H).symm (Coalgebra.comul.lTensor _ (T.P.coaction.coact x)) :=
      (LinearEquiv.eq_symm_apply _).2 (LinearMap.congr_fun T.P.coaction.coassoc x)
    rw [he', hc', c.rTensor_coact, e', hc, LinearMap.rTensor_comp_apply, hx]
    generalize T.P.coaction.coact x = z
    induction z with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul a y => exact h a _

/-- **The family of all frames is equivariant.** -/
theorem Hom.IsTwist.isEquivariant {c : Hom Algebra.TensorProduct.includeLeft T T₂}
    {φ : T.FrameAt w} {φ₂ : T₂.FrameAt w} (hc : c.IsTwist φ φ₂) {D : T.Connection F}
    {D₂ : T₂.Connection F} (hD : c.Carries D D₂) :
    IsEquivariant ((orbitAction H R).restrictScalars k) D₂ φ₂ := by
  obtain ⟨T₃, D₃, φ₃, c', hD', hc'⟩ := exists_isTwist D₂ φ₂
  obtain ⟨e, he⟩ := c.exists_factor (χ := (orbitAction H R).restrictScalars k)
    (AlgHom.ext fun x ↦ show _ = (Algebra.TensorProduct.assoc k k R R H H).symm
      (x ⊗ₜ Bialgebra.comulAlgHom k H 1) by rw [map_one]; rfl) (c'.comp c)
  exact ⟨T₃, D₃, φ₃, c', e, hD', hD.of_comp he (hD'.comp hD), hc',
    hc.carriesFrame_orbitAction hc' he⟩

end Twist

end ClassicalLanglands.BunG.TwoChartTorsor
