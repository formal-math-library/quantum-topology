/-
Families of local systems with a frame at a point of the curve.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.Connection
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Lift
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Rigid

/-!
# Framed families of local systems

A frame of a family of torsors on two charts of a curve at a point of the overlap is a point of the
torsor over it. Families with connection and frame are rigid: maps between them are determined by
the map of parameters, and they lift along injective maps of parameters.

* `ClassicalLanglands.BunG.TwoChartTorsor.FrameAt`
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.maps_eq_of_frame`
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_lift_of_frame`
-/

noncomputable section

open TensorProduct Polynomial
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

open LanglandsStatement.OrbitClosure

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k}

/-- A frame of a family at a constant point of the overlap. -/
structure FrameAt (w : C.A →ₐ[k] k) (T : TwoChartTorsor H C R) where
  /-- The point of the torsor. -/
  toAlgHom : T.P.A →ₐ[k] R
  apply_algebraMap : ∀ x, toAlgHom (algebraMap (R ⊗[k] C.A) T.P.A x) = valueAt R w x

variable {F : C.CoordinateFields} {w : C.A →ₐ[k] k} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'}

/-- The value of a function from a chart at a point of the overlap. -/
theorem valueAt_res {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
    (i : A →ₐ[k] A') (w : A' →ₐ[k] k) (x : R ⊗[k] A) :
    valueAt R w (Algebra.TensorProduct.map (AlgHom.id R R) i x) = valueAt R (w.comp i) x := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => simp

/-- Values at a constant point after a change of the parameters. -/
theorem valueAt_map {A : Type u} [CommRing A] [Algebra k A] (w : A →ₐ[k] k) (f : R →ₐ[k] R')
    (x : R ⊗[k] A) :
    valueAt R' w (Algebra.TensorProduct.map f (AlgHom.id k A) x) = f (valueAt R w x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => simp

/-- The point of a frame on the first chart. -/
theorem FrameAt.apply_ι₀ (φ : T.FrameAt w) (x : R ⊗[k] C.A₀) :
    φ.toAlgHom (T.ι₀.toAlgHom (algebraMap _ T.P₀.A x)) = valueAt R (w.comp C.i₀) x :=
  ((congrArg φ.toAlgHom (T.ι₀.map_algebraMap x)).trans (φ.apply_algebraMap _)).trans
    (valueAt_res C.i₀ w x)

/-- The point of a frame on the second chart. -/
theorem FrameAt.apply_ι₁ (φ : T.FrameAt w) (x : R ⊗[k] C.A₁) :
    φ.toAlgHom (T.ι₁.toAlgHom (algebraMap _ T.P₁.A x)) = valueAt R (w.comp C.i₁) x :=
  ((congrArg φ.toAlgHom (T.ι₁.map_algebraMap x)).trans (φ.apply_algebraMap _)).trans
    (valueAt_res C.i₁ w x)

/-- A map of families carries one frame to another. -/
def Hom.CarriesFrame {f : R →ₐ[k] R'} (h : Hom f T T') (φ : T.FrameAt w) (φ' : T'.FrameAt w) :
    Prop :=
  ∀ x, φ'.toAlgHom (h.map x) = f (φ.toAlgHom x)

/-- Frames that are carried along on the first chart. -/
theorem Hom.CarriesFrame.apply_map₀ {f : R →ₐ[k] R'} {h : Hom f T T'} {φ : T.FrameAt w}
    {φ' : T'.FrameAt w} (hφ : h.CarriesFrame φ φ') (x : T.P₀.A) :
    φ'.toAlgHom (T'.ι₀.toAlgHom (h.map₀ x)) = f (φ.toAlgHom (T.ι₀.toAlgHom x)) :=
  (congrArg φ'.toAlgHom (DFunLike.congr_fun h.comm₀ x)).symm.trans (hφ _)

/-- Frames that are carried along on the second chart. -/
theorem Hom.CarriesFrame.apply_map₁ {f : R →ₐ[k] R'} {h : Hom f T T'} {φ : T.FrameAt w}
    {φ' : T'.FrameAt w} (hφ : h.CarriesFrame φ φ') (x : T.P₁.A) :
    φ'.toAlgHom (T'.ι₁.toAlgHom (h.map₁ x)) = f (φ.toAlgHom (T.ι₁.toAlgHom x)) :=
  (congrArg φ'.toAlgHom (DFunLike.congr_fun h.comm₁ x)).symm.trans (hφ _)

/-- A map that carries one connection to another does so on the overlap. -/
theorem Hom.Carries.isRestriction {f : R →ₐ[k] R'} {h : Hom f T T'} {D : T.Connection F}
    {D' : T'.Connection F} (hD : h.Carries D D') : h.homOverlap.IsRestriction 1 D.conn D'.conn :=
  AdjustedConnections.isRestriction_of_square h.hom₁ h.homOverlap T.ι₁ T'.ι₁
    (fun x ↦ (DFunLike.congr_fun h.comm₁ x).symm) (map_one _)
    (AdjustedConnections.baseDerivation_map F.D f) hD.isRestriction₁ D.isConnection.apply_algebraMap
    D'.isConnection.apply_algebraMap D.isRestriction₁ D'.isRestriction₁

/-- The overlap of the charts has a coordinate dual to its field. -/
theorem _root_.ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields.IsDual.exists_overlap
    (hF : F.IsDual) : ∃ φ : k[X] →ₐ[k] C.A, φ.toRingHom.Etale ∧ F.D (φ X) = 1 := by
  obtain ⟨φ, hφ, h⟩ := hF.exists₁
  refine ⟨C.i₁.comp φ, ?_, by rw [AlgHom.comp_apply, F.map₁, h, map_one]⟩
  let _ : Algebra C.A₁ C.A := C.i₁.toRingHom.toAlgebra
  have := TwoChartCurve.isLocalization_away (t := C.s) C.injective₁
    (.of_mul_eq_one_right _ C.mul_eq_one) C.exists_pow₁
  exact RingHom.Etale.stableUnderComposition _ _ hφ
    (RingHom.etale_algebraMap.2 (.of_isLocalizationAway C.s))

variable {R'' : Type u} [CommRing R''] [Algebra k R''] {T'' : TwoChartTorsor H C R''}

/-- **Maps of families lift** along one over an injective map of parameters if their values lie in
its image. -/
theorem Hom.exists_lift_of_injective {f : R →ₐ[k] R'} {g : R' →ₐ[k] R''} {χ : R →ₐ[k] R''}
    (h : Hom g T' T'') (hg : Function.Injective g) (hχ : χ = g.comp f) (c : Hom χ T T'')
    (h₀ : ∀ x, c.map₀ x ∈ h.map₀.range) (h₁ : ∀ x, c.map₁ x ∈ h.map₁.range)
    (h₂ : ∀ x, c.map x ∈ h.map.range) : ∃ e : Hom f T T', (h.comp e).maps = c.maps := by
  subst hχ
  have hinj (A : Type u) [CommRing A] [Algebra k A] :
      Function.Injective (Algebra.TensorProduct.map g (AlgHom.id k A)) :=
    Module.Flat.rTensor_preserves_injective_linearMap g.toLinearMap hg
  have hcomp {A : Type u} [CommRing A] [Algebra k A] (x : R ⊗[k] A) :
      Algebra.TensorProduct.map (g.comp f) (AlgHom.id k A) x = Algebra.TensorProduct.map g
        (AlgHom.id k A) (Algebra.TensorProduct.map f (AlgHom.id k A) x) := by
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
  have hi := h.homOverlap.injective (hinj C.A)
  obtain ⟨e₀, he₀⟩ := h.hom₀.exists_lift_of_injective (h.hom₀.injective (hinj C.A₀)) hcomp c.hom₀ h₀
  obtain ⟨e₁, he₁⟩ := h.hom₁.exists_lift_of_injective (h.hom₁.injective (hinj C.A₁)) hcomp c.hom₁ h₁
  obtain ⟨e, he⟩ := h.homOverlap.exists_lift_of_injective hi hcomp c.homOverlap h₂
  refine ⟨⟨e₀.toAlgHom, e₁.toAlgHom, e.toAlgHom, e₀.map_algebraMap, e₁.map_algebraMap,
    e.map_algebraMap, e₀.isEquivariant, e₁.isEquivariant, e.isEquivariant, AlgHom.ext fun x ↦ hi ?_,
    AlgHom.ext fun x ↦ hi ?_⟩,
    Prod.ext (AlgHom.ext he₀) (Prod.ext (AlgHom.ext he₁) (AlgHom.ext he))⟩
  · exact (he _).trans ((DFunLike.congr_fun c.comm₀ x).trans ((congrArg T''.ι₀.toAlgHom
      (he₀ x)).symm.trans (DFunLike.congr_fun h.comm₀ _).symm))
  · exact (he _).trans ((DFunLike.congr_fun c.comm₁ x).trans ((congrArg T''.ι₁.toAlgHom
      (he₁ x)).symm.trans (DFunLike.congr_fun h.comm₁ _).symm))

section

variable {f : R →ₐ[k] R'} {g : R' →ₐ[k] R''} {χ : R →ₐ[k] R''} {h : Hom g T' T''} {e : Hom f T T'}
  {c : Hom χ T T''}

/-- A lift of a map that carries connections along one over an injective map carries them. -/
theorem Hom.Carries.of_injective (hg : Function.Injective g) (he : (h.comp e).maps = c.maps)
    {D : T.Connection F} {D' : T'.Connection F} {D'' : T''.Connection F} (hD : h.Carries D' D'')
    (hc : c.Carries D D'') : e.Carries D D' := by
  have hinj (A : Type u) [CommRing A] [Algebra k A] :
      Function.Injective (Algebra.TensorProduct.map g (AlgHom.id k A)) :=
    Module.Flat.rTensor_preserves_injective_linearMap g.toLinearMap hg
  have he₀ (x : T.P₀.A) : h.map₀ (e.map₀ x) = c.map₀ x :=
    DFunLike.congr_fun (congrArg Prod.fst he) x
  have he₁ (x : T.P₁.A) : h.map₁ (e.map₁ x) = c.map₁ x :=
    DFunLike.congr_fun (congrArg (·.2.1) he) x
  refine ⟨AffineTorsor.Hom.isRestriction_one.2 fun x ↦ h.hom₀.injective (hinj C.A₀) ?_,
    AffineTorsor.Hom.isRestriction_one.2 fun x ↦ h.hom₁.injective (hinj C.A₁) ?_⟩
  · exact (AffineTorsor.Hom.isRestriction_one.1 hD.isRestriction₀ _).symm.trans
      ((congrArg D''.conn₀ (he₀ x)).trans
        ((AffineTorsor.Hom.isRestriction_one.1 hc.isRestriction₀ x).trans (he₀ _).symm))
  · exact (AffineTorsor.Hom.isRestriction_one.1 hD.isRestriction₁ _).symm.trans
      ((congrArg D''.conn₁ (he₁ x)).trans
        ((AffineTorsor.Hom.isRestriction_one.1 hc.isRestriction₁ x).trans (he₁ _).symm))

/-- A lift of a map that carries frames along one over an injective map carries them. -/
theorem Hom.CarriesFrame.of_injective (hg : Function.Injective g) (hχ : χ = g.comp f)
    (he : (h.comp e).maps = c.maps) {φ : T.FrameAt w} {φ' : T'.FrameAt w} {φ'' : T''.FrameAt w}
    (hφ : h.CarriesFrame φ' φ'') (hc : c.CarriesFrame φ φ'') : e.CarriesFrame φ φ' := fun x ↦ hg (by
  have he' : h.map (e.map x) = c.map x := DFunLike.congr_fun (congrArg (·.2.2) he) x
  rw [← hφ, he', hc, hχ]
  rfl)

/-- Composites of maps that carry frames. -/
theorem Hom.CarriesFrame.comp {φ : T.FrameAt w} {φ' : T'.FrameAt w} {φ'' : T''.FrameAt w}
    (hh : h.CarriesFrame φ' φ'') (he : e.CarriesFrame φ φ') : (h.comp e).CarriesFrame φ φ'' :=
  fun x ↦ (hh _).trans (congrArg g (he x))

/-- Composites of maps that carry connections. -/
theorem Hom.Carries.comp {D : T.Connection F} {D' : T'.Connection F} {D'' : T''.Connection F}
    (hh : h.Carries D' D'') (he : e.Carries D D') : (h.comp e).Carries D D'' where
  isRestriction₀ := AffineTorsor.Hom.isRestriction_one.2 fun x ↦
    (AffineTorsor.Hom.isRestriction_one.1 hh.isRestriction₀ _).trans
      (congrArg h.map₀ (AffineTorsor.Hom.isRestriction_one.1 he.isRestriction₀ x))
  isRestriction₁ := AffineTorsor.Hom.isRestriction_one.2 fun x ↦
    (AffineTorsor.Hom.isRestriction_one.1 hh.isRestriction₁ _).trans
      (congrArg h.map₁ (AffineTorsor.Hom.isRestriction_one.1 he.isRestriction₁ x))

end

section Rigid

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [IsNoetherianRing R] {μ : H →ₗ[k] k}

/-- **Maps of framed families** with connection are determined by the map of parameters. -/
theorem Hom.maps_eq_of_frame (hF : F.IsDual) (hμ : RightComodule.IsNormalizedIntegral μ)
    {f : R →ₐ[k] R'} {c c' : Hom f T T'} {D : T.Connection F} {D' : T'.Connection F}
    {φ : T.FrameAt w} {φ' : T'.FrameAt w} (hD : c.Carries D D') (hD' : c'.Carries D D')
    (hφ : c.CarriesFrame φ φ') (hφ' : c'.CarriesFrame φ φ') : c.maps = c'.maps := by
  have := C.finiteType₀
  have := C.finiteType₁
  have := C.finiteType
  let _ : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  obtain ⟨η₀, hη₀, e₀⟩ := hF.exists₀
  obtain ⟨η₁, hη₁, e₁⟩ := hF.exists₁
  obtain ⟨η, hη, e⟩ := hF.exists_overlap
  exact Prod.ext (hom_ext hμ hη₀ e₀ D.isConnection₀ D'.isConnection₀ (c := c.hom₀) (c' := c'.hom₀)
      hD.isRestriction₀ hD'.isRestriction₀ (φV := φ'.toAlgHom.comp T'.ι₀.toAlgHom) φ'.apply_ι₀
      fun x ↦ (hφ.apply_map₀ x).trans (hφ'.apply_map₀ x).symm) <|
    Prod.ext (hom_ext hμ hη₁ e₁ D.isConnection₁ D'.isConnection₁ (c := c.hom₁) (c' := c'.hom₁)
      hD.isRestriction₁ hD'.isRestriction₁ (φV := φ'.toAlgHom.comp T'.ι₁.toAlgHom) φ'.apply_ι₁
      fun x ↦ (hφ.apply_map₁ x).trans (hφ'.apply_map₁ x).symm) <|
    hom_ext hμ hη e D.isConnection D'.isConnection (c := c.homOverlap) (c' := c'.homOverlap)
      hD.isRestriction hD'.isRestriction φ'.apply_algebraMap fun x ↦ (hφ x).trans (hφ' x).symm

/-- **Maps of framed families** with connection lift along one over an injective map of parameters
if the map of parameters does. -/
theorem Hom.exists_lift_of_frame (hF : F.IsDual) (hμ : RightComodule.IsNormalizedIntegral μ)
    {f : R →ₐ[k] R'} {g : R' →ₐ[k] R''} {χ : R →ₐ[k] R''} {h : Hom g T' T''} {c : Hom χ T T''}
    (hg : Function.Injective g) (hχ : χ = g.comp f) {D : T.Connection F} {D' : T'.Connection F}
    {D'' : T''.Connection F} {φ : T.FrameAt w} {φ' : T'.FrameAt w} {φ'' : T''.FrameAt w}
    (hD : h.Carries D' D'') (hφ : h.CarriesFrame φ' φ'') (hcD : c.Carries D D'')
    (hcφ : c.CarriesFrame φ φ'') :
    ∃ e : Hom f T T', (h.comp e).maps = c.maps ∧ e.Carries D D' ∧ e.CarriesFrame φ φ' := by
  suffices ∃ e : Hom f T T', (h.comp e).maps = c.maps by
    obtain ⟨e, he⟩ := this
    exact ⟨e, he, hD.of_injective hg he hcD, hφ.of_injective hg hχ he hcφ⟩
  have := C.finiteType₀
  have := C.finiteType₁
  have := C.finiteType
  let _ : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  let _ : Algebra R R'' := χ.toRingHom.toAlgebra
  have : IsScalarTower k R R'' := .of_algebraMap_eq fun x ↦ (χ.commutes x).symm
  let s : R' →ₐ[R] R'' := { g with commutes' := fun x ↦ (DFunLike.congr_fun hχ x).symm }
  obtain ⟨η₀, hη₀, e₀⟩ := hF.exists₀
  obtain ⟨η₁, hη₁, e₁⟩ := hF.exists₁
  obtain ⟨η, hη, e⟩ := hF.exists_overlap
  refine h.exists_lift_of_injective hg hχ c (fun x ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_
  · exact mem_range_of_frame hμ hη₀ e₀ D.isConnection₀ D''.isConnection₀ (s := s) (b := h.hom₀)
      (c := c.hom₀) hD.isRestriction₀ hcD.isRestriction₀ (φU := φ'.toAlgHom.comp T'.ι₀.toAlgHom)
      (φV := φ''.toAlgHom.comp T''.ι₀.toAlgHom) φ'.apply_ι₀ φ''.apply_ι₀ hφ.apply_map₀
      (φE := f.toLinearMap ∘ₗ φ.toAlgHom.toLinearMap ∘ₗ T.ι₀.toAlgHom.toLinearMap)
      (fun x ↦ (hcφ.apply_map₀ x).trans (DFunLike.congr_fun hχ _)) x
  · exact mem_range_of_frame hμ hη₁ e₁ D.isConnection₁ D''.isConnection₁ (s := s) (b := h.hom₁)
      (c := c.hom₁) hD.isRestriction₁ hcD.isRestriction₁ (φU := φ'.toAlgHom.comp T'.ι₁.toAlgHom)
      (φV := φ''.toAlgHom.comp T''.ι₁.toAlgHom) φ'.apply_ι₁ φ''.apply_ι₁ hφ.apply_map₁
      (φE := f.toLinearMap ∘ₗ φ.toAlgHom.toLinearMap ∘ₗ T.ι₁.toAlgHom.toLinearMap)
      (fun x ↦ (hcφ.apply_map₁ x).trans (DFunLike.congr_fun hχ _)) x
  · exact mem_range_of_frame hμ hη e D.isConnection D''.isConnection (s := s) (b := h.homOverlap)
      (c := c.homOverlap) hD.isRestriction hcD.isRestriction φ'.apply_algebraMap
      φ''.apply_algebraMap hφ (φE := f.toLinearMap ∘ₗ φ.toAlgHom.toLinearMap)
      (fun x ↦ (hcφ x).trans (DFunLike.congr_fun hχ _)) x

end Rigid

end ClassicalLanglands.BunG.TwoChartTorsor
