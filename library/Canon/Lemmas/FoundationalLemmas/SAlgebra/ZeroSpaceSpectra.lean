import Canon.AlgebraicTopology.Spectrum.SModule.LinearIsometries

/-!
# Spectra and linear isometries monads over the zero space

Over `ℝ⁰` a spectrum is a based topological space, the monad `𝕃` is isomorphic to the identity, a
spectrum has one `𝕃`-structure and a based bilinear map gives maps of a smash product.

## Main definitions

* `FoundationalLemmas.ZeroSpace.mkSpectrum`: the spectrum of a based space.
* `FoundationalLemmas.ZeroSpace.algebra`: the `𝕃`-structure on a spectrum over `ℝ⁰`.
* `FoundationalLemmas.ZeroSpace.smashHom`: the maps given by a based bilinear map.
-/

open CategoryTheory

noncomputable section

namespace FoundationalLemmas.ZeroSpace

open CoordinateFree

/-- The zero space `ℝ⁰`. -/
abbrev R0 : Type := EuclideanSpace ℝ (Fin 0)

/-- The finite dimensional subspaces of `ℝ⁰`. -/
abbrev univR0 : IndexingSet R0 := IndexingSet.univ

/-- The only level over `ℝ⁰`. -/
def V0 : univR0 := ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ R0) from inferInstance⟩

/-- `ℝ⁰` has one level. -/
instance subsingleton_levels : Subsingleton univR0 :=
  ⟨fun V W => Subtype.ext ((Submodule.eq_bot_of_subsingleton (p := V.1)).trans
    (Submodule.eq_bot_of_subsingleton (p := W.1)).symm)⟩

/-- A sphere between two levels over `ℝ⁰` has one finite point. -/
instance subsingleton_complement (V W : univR0) : Subsingleton ↥(W.1 ⊓ V.1ᗮ) :=
  ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

/-- Such a sphere is discrete. -/
instance discreteTopology_sphere (V W : univR0) :
    DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- Over `ℝ⁰` every prespectrum is a spectrum: a based map out of the two point sphere is its
value at the finite point. -/
theorem isSpectrum_zeroSpace (X : Prespectrum.{0, 0} univR0) : Prespectrum.IsSpectrum X := by
  intro V W h
  obtain rfl : W = V := Subsingleton.elim _ _
  have hadj : Continuous (X.adjointStructureMap W W h) :=
    (X.structureMap W W h).curry.continuous.subtype_mk _
  have hval : ∀ x, (X.adjointStructureMap W W h x).1 (OnePoint.some 0) = x := X.structureMap_self W
  refine isHomeomorph_iff_exists_inverse.2 ⟨hadj, fun φ => φ.1 (OnePoint.some 0), hval, ?_,
    (continuous_eval_const _).comp continuous_subtype_val⟩
  refine fun φ => Subtype.ext (ContinuousMap.ext fun a => ?_)
  induction a using OnePoint.rec with
  | infty => exact (X.structureMap_infty W W h _).trans φ.2.symm
  | coe a =>
    obtain rfl : a = 0 := Subsingleton.elim _ _
    exact hval _

/-- Maps of spectra over `ℝ⁰` are equal when their values are. -/
theorem specHom_ext {X Y : Spectrum.{0, 0} univR0} {f g : X ⟶ Y}
    (h : ∀ V x, f.hom.map V x = g.hom.map V x) : f = g :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext (h V)))

/-! ### Spectra over `ℝ⁰` are based spaces -/

variable {X Y : Spectrum.{0, 0} univR0}

/-- The identification of two levels of a spectrum over `ℝ⁰`. -/
def transport (X : Spectrum.{0, 0} univR0) (V W : univR0) : C(X.obj.space V, X.obj.space W) :=
  Subsingleton.elim V W ▸ ContinuousMap.id _

/-- The identification of a level with itself is the identity. -/
theorem transport_self (V : univR0) (x : X.obj.space V) : transport X V V x = x := rfl

/-- The identification of two levels does not move points. -/
theorem heq_transport (V W : univR0) (x : X.obj.space V) : HEq (transport X V W x) x := by
  obtain rfl : V = W := Subsingleton.elim _ _
  rfl

/-- The identifications of levels compose. -/
theorem transport_transport (V₁ V₂ V₃ : univR0) (x : X.obj.space V₁) :
    transport X V₂ V₃ (transport X V₁ V₂ x) = transport X V₁ V₃ x :=
  eq_of_heq (((heq_transport V₂ V₃ _).trans (heq_transport V₁ V₂ x)).trans
    (heq_transport V₁ V₃ x).symm)

/-- The identifications of levels keep the base points. -/
theorem transport_base (V W : univR0) : transport X V W (X.obj.base V) = X.obj.base W := by
  obtain rfl : V = W := Subsingleton.elim _ _
  rfl

/-- Over `ℝ⁰` the structure maps are the identifications of the levels. -/
theorem structureMap_some (V W : univR0) (h : V.1 ≤ W.1) (x : X.obj.space V)
    (a : ↥(W.1 ⊓ V.1ᗮ)) :
    X.obj.structureMap V W h (x, OnePoint.some a) = transport X V W x := by
  obtain rfl : V = W := Subsingleton.elim _ _
  rw [Subsingleton.elim a 0]
  exact X.obj.structureMap_self V x

/-- The spectrum of a based space. -/
def mkSpectrum (Z : Type) [TopologicalSpace Z] (z : Z) : Spectrum.{0, 0} univR0 :=
  ⟨{ space := fun _ => Z
     base := fun _ => z
     structureMap := fun _ _ _ =>
      ⟨fun p => p.2.elim z fun _ => p.1, continuous_prod_of_discrete_right.2 fun a => by
        induction a using OnePoint.rec
        · exact continuous_const
        · exact continuous_id⟩
     structureMap_base := fun _ _ _ a => by induction a using OnePoint.rec <;> rfl
     structureMap_infty := fun _ _ _ _ => rfl
     structureMap_self := fun _ _ => rfl
     structureMap_trans := fun _ _ _ _ _ _ _ _ => rfl }, isSpectrum_zeroSpace _⟩

/-- Maps of spectra over `ℝ⁰` are equal when they agree at one level. -/
theorem hom_ext {f g : X ⟶ Y} (h : ∀ x, f.hom.map V0 x = g.hom.map V0 x) : f = g :=
  specHom_ext fun V x => by
    obtain rfl : V = V0 := Subsingleton.elim _ _
    exact h x

/-- Equal points at levels that coincide go to equal points. -/
theorem map_heq {X Y : Prespectrum.{0, 0} univR0} (f : X ⟶ Y) {V W : univR0} {x : X.space V}
    {y : X.space W} (h : HEq x y) : HEq (f.map V x) (f.map W y) := by
  obtain rfl : V = W := Subsingleton.elim _ _
  rw [eq_of_heq h]

/-! ### The monad is the identity -/

/-- There is at most one isometry into `ℝ⁰`. -/
local instance subsingleton_linearIsometrySpace {U' : Type} [NormedAddCommGroup U']
    [InnerProductSpace ℝ U'] : Subsingleton (LinearIsometrySpace U' R0) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => congrArg _ (LinearIsometry.ext fun _ => Subsingleton.elim _ _)⟩

/-- The one point compactification of a space with at most one point is discrete. -/
local instance discreteTopology_onePoint {α : Type} [TopologicalSpace α] [Subsingleton α] :
    DiscreteTopology (OnePoint α) := by
  have : Finite (OnePoint α) := inferInstanceAs (Finite (Option α))
  infer_instance

/-- The twisted map `ℒ(1) ⋉ X → X` of the identity. -/
def idTwistedHom (X : Spectrum.{0, 0} univR0) :
    TwistedHom (ContinuousMap.id (LinearIsometrySpace R0 R0)) X.obj X.obj where
  hom t :=
    { map := fun V => transport X V _
      map_base := fun V => transport_base _ _
      map_structureMap := fun V W h p => by
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec with
        | infty =>
          change transport X _ _ (X.obj.structureMap V W h (x, OnePoint.infty)) =
            X.obj.structureMap _ _ _ (_, OnePoint.infty)
          rw [X.obj.structureMap_infty, X.obj.structureMap_infty, transport_base]
        | coe a =>
          refine Eq.trans (congrArg _ (structureMap_some V W h x a)) ?_
          refine Eq.trans ?_ (structureMap_some _ _ _ _ _).symm
          exact (transport_transport _ _ _ _).trans (transport_transport _ _ _ _).symm }
  continuous_thom K hK V W hKW := continuous_prod_of_discrete_left.2 fun a => by
    induction a using OnePoint.rec with
    | infty => exact continuous_const
    | coe p =>
      exact (X.obj.structureMap _ _ _).continuous.comp
        (((transport X V _).continuous).prodMk continuous_const)

variable {𝕃 : LinearIsometriesMonad.{0, 0} R0}

/-- Every universal map `ι_t` is the unit. -/
theorem heq_ι (t : LinearIsometrySpace R0 R0) (V : univR0) (x : X.obj.space V) :
    HEq (((𝕃.ι X).hom t).map V x) ((𝕃.toMonad.η.app X).hom.map V x) := by
  obtain rfl : t = ⟨LinearIsometry.id⟩ := Subsingleton.elim _ _
  exact (𝕃.η_eq X V x).symm

/-- Over `ℝ⁰` the unit of every linear isometries monad is an isomorphism. -/
instance isIso_η (X : Spectrum.{0, 0} univR0) : IsIso (𝕃.toMonad.η.app X) := by
  obtain ⟨ψ, hψ, -⟩ := 𝕃.universal X X (idTwistedHom X)
  have h₁ : 𝕃.toMonad.η.app X ≫ ψ = 𝟙 X := specHom_ext fun V x => by
    have := congrArg (fun f => f x) (hψ ⟨LinearIsometry.id⟩ V)
    exact eq_of_heq (((map_heq ψ.hom (heq_ι ⟨LinearIsometry.id⟩ V x).symm).trans
      (heq_of_eq this)).trans
      (heq_transport _ _ x))
  obtain ⟨φ, -, hu⟩ := 𝕃.universal X (𝕃.toMonad.obj X) (𝕃.ι X)
  refine ⟨ψ, h₁, ?_⟩
  refine (hu _ fun t V => ?_).trans (hu _ fun _ _ => rfl).symm
  ext x
  have hx : HEq (ψ.hom.map _ (((𝕃.ι X).hom t).map V x)) x :=
    (heq_of_eq (congrArg (fun f => f x) (hψ t V))).trans (heq_transport _ _ x)
  exact eq_of_heq ((map_heq (𝕃.toMonad.η.app X).hom hx).trans (heq_ι t V x).symm)

variable (𝕃) in
/-- The only `𝕃`-structure on a spectrum over `ℝ⁰`. -/
def algebra (X : Spectrum.{0, 0} univR0) : LSpectrum 𝕃 where
  A := X
  a := inv (𝕃.toMonad.η.app X)
  unit := IsIso.hom_inv_id _
  assoc := by
    have h : (𝕃.toMonad : Spectrum univR0 ⥤ Spectrum univR0).map (inv (𝕃.toMonad.η.app X)) =
        𝕃.toMonad.μ.app X := by
      rw [Functor.map_inv]
      exact IsIso.inv_eq_of_hom_inv_id (𝕃.toMonad.right_unit X)
    rw [h]

/-- The action of `ℒ(1)` is the identification of the levels. -/
theorem act_eq (M : LSpectrum 𝕃) (k : LinearIsometrySpace R0 R0) (V : univR0)
    (x : M.A.obj.space V) : LSpectrum.act M k V x = transport M.A V _ x := by
  refine eq_of_heq (((map_heq M.a.hom (heq_ι k V x)).trans ?_).trans (heq_transport _ _ x).symm)
  exact heq_of_eq (congrArg (fun f : M.A ⟶ M.A => f.hom.map V x) M.unit)

/-- The map `g ⋉ (M ∧ N) → Y` of a based continuous multimap at the zero level. -/
def smashHom (E : Fin 2 → LSpectrum 𝕃) (Y : Spectrum.{0, 0} univR0)
    (b : C(∀ i, (E i).A.obj.space V0, Y.obj.space V0))
    (hb : ∀ x i, x i = (E i).A.obj.base V0 → b x = Y.obj.base V0)
    (g : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => R0) R0) :
    InternalSmashHom g (fun i => (E i).A.obj) Y.obj where
  map V W _ := (transport Y V0 W).comp (b.comp ⟨fun x i => transport _ (V i) V0 (x i),
    continuous_pi fun i => (transport _ _ _).continuous.comp (continuous_apply i)⟩)
  map_base V W _ x i hx :=
    (congrArg (transport Y V0 W)
      (hb _ i (show transport _ (V i) V0 (x i) = _ by rw [hx, transport_base]))).trans
        (transport_base _ _)
  map_structureMap V V' hV W W' _ _ hW x a c _ := by
    rw [structureMap_some]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, transport_transport,
      structureMap_some]

/-- An isometry `ℝ⁰ ⊕ ℝ⁰ → ℝ⁰`. -/
def twoToOne : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => R0) R0 :=
  ⟨{ toLinearMap := 0
     norm_map' := fun x => by
      have : x = 0 := PiLp.ext fun _ => Subsingleton.elim _ _
      simp [this] }⟩

end FoundationalLemmas.ZeroSpace
