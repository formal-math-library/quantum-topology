import Canon.Lemmas.FoundationalLemmas.SAlgebra.ZeroSpaceSpectra
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bilinear operations on based spaces as operadic pairings over the zero space

Over `ℝ⁰` an `𝕃`-spectrum is a based space and the only point of `ℒ(2)` is an isometry of zero
spaces. A continuous operation on the based space gives a pairing `g ⋉ (M ∧ M) → M` and a point
gives a map out of the sphere, with the laws of both read off on the based space.

* `FoundationalLemmas.ZeroSpace.pairing`, `FoundationalLemmas.ZeroSpace.pointHom`: the two maps.
* `FoundationalLemmas.ZeroSpace.existsUnique_factor`: every family on a based space factors
  uniquely through the action.
-/

noncomputable section

namespace FoundationalLemmas.ZeroSpace

open CategoryTheory CoordinateFree

variable {𝕃 : LinearIsometriesMonad.{0, 0} R0}

/-- There is one isometry `ℝ⁰ ⊕ ℝ⁰ → ℝ⁰`. -/
instance subsingleton_two : Subsingleton (LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => R0) R0) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => congrArg _ (LinearIsometry.ext fun _ => Subsingleton.elim _ _)⟩

/-- The based space of a based set with the discrete topology, as an `𝕃`-spectrum. -/
abbrev discrete (Z : Type) (z : Z) : LSpectrum 𝕃 :=
  letI : TopologicalSpace Z := ⊥
  algebra 𝕃 (mkSpectrum Z z)

/-- A based continuous operation on the zero level as the pairings `g ⋉ (M ∧ M) → M`. -/
def pairing (M : LSpectrum 𝕃) (b : C((Fin 2 → M.A.obj.space V0), M.A.obj.space V0))
    (hb : ∀ x i, x i = M.A.obj.base V0 → b x = M.A.obj.base V0)
    (g : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => R0) R0) :
    InternalSmashHom g (fun _ : Fin 2 => M.A.obj) M.A.obj :=
  smashHom (fun _ => M) M.A b hb g

/-- The pairing of an operation applies it to the points of the zero level. -/
theorem pairing_map (M : LSpectrum 𝕃) (b : C((Fin 2 → M.A.obj.space V0), M.A.obj.space V0))
    (hb : ∀ x i, x i = M.A.obj.base V0 → b x = M.A.obj.base V0) (g) (V : Fin 2 → univR0) (W hW)
    (x : ∀ i, M.A.obj.space (V i)) :
    (pairing M b hb g).map V W hW x =
      transport M.A V0 W (b fun i => transport M.A (V i) V0 (x i)) := rfl

/-- The pairing of an operation commutes with the action. -/
theorem pairing_act (M : LSpectrum 𝕃) (b : C((Fin 2 → M.A.obj.space V0), M.A.obj.space V0))
    (hb : ∀ x i, x i = M.A.obj.base V0 → b x = M.A.obj.base V0)
    (k : LinearIsometrySpace R0 R0) (g g') (V : Fin 2 → univR0) (W W' : univR0) (hW hW')
    (x : ∀ i, M.A.obj.space (V i)) :
    transport M.A (IndexingSet.mapIsometry k.toLinearIsometry W) W'
        (LSpectrum.act M k W ((pairing M b hb g).map V W hW x)) =
      (pairing M b hb g').map V W' hW' x := by
  rw [act_eq, pairing_map, pairing_map, transport_transport, transport_transport]

/-- The pairing of an operation is continuous on a Thom space times any space over two levels. -/
theorem continuous_pairing (M : LSpectrum 𝕃) (b : C((Fin 2 → M.A.obj.space V0), M.A.obj.space V0))
    (hb : ∀ x i, x i = M.A.obj.base V0 → b x = M.A.obj.base V0)
    (K : Set (LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => R0) R0)) (V : Fin 2 → univR0)
    (W : univR0) (hK : ∀ g ∈ K, (IndexingSet.imageLevel g V).1 ≤ W.1) {C : Type}
    [TopologicalSpace C] (x : C(C, ∀ i, M.A.obj.space (V i))) :
    Continuous fun q : OnePoint {p : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => R0) R0 × W.1 //
        p.1 ∈ K ∧ (p.2 : R0) ∈ (IndexingSet.imageLevel p.1 V).1ᗮ} × C =>
      q.1.elim (M.A.obj.base W) fun p => M.A.obj.structureMap (IndexingSet.imageLevel p.1.1 V) W
        (hK _ p.2.1) ((pairing M b hb p.1.1).map V _ rfl (x q.2),
          OnePoint.some ⟨p.1.2, p.1.2.2, p.2.2⟩) := by
  have : Subsingleton {p : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => R0) R0 × W.1 //
      p.1 ∈ K ∧ (p.2 : R0) ∈ (IndexingSet.imageLevel p.1 V).1ᗮ} :=
    ⟨fun a c => Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
  have : Finite (OnePoint {p : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => R0) R0 × W.1 //
      p.1 ∈ K ∧ (p.2 : R0) ∈ (IndexingSet.imageLevel p.1 V).1ᗮ}) :=
    inferInstanceAs (Finite (Option _))
  refine continuous_prod_of_discrete_left.2 fun a => ?_
  induction a using OnePoint.rec with
  | infty => exact continuous_const
  | coe p =>
    exact (M.A.obj.structureMap _ _ _).continuous.comp
      (((((pairing M b hb p.1.1).map V _ rfl).continuous.comp x.continuous)).prodMk
        continuous_const)

/-- A point of the zero level as a map out of the sphere `S⁰`. -/
def pointHom (M : LSpectrum 𝕃) (e : M.A.obj.space V0) :
    SuspensionHom (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin 0))) M.A.obj where
  map V := ⟨fun p => p.1.elim (M.A.obj.base V) fun _ =>
    p.2.elim (M.A.obj.base V) fun _ => transport M.A V0 V e, by
      have : Subsingleton ↥V.1 := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
      have : Finite (OnePoint ↥V.1) := inferInstanceAs (Finite (Option _))
      have : Finite (OnePoint (EuclideanSpace ℝ (Fin 0))) := inferInstanceAs (Finite (Option _))
      exact continuous_of_discreteTopology⟩
  map_infty _ _ := rfl
  map_base V v := by induction v using OnePoint.rec <;> rfl
  map_structureMap V W h v a x := by
    induction x using OnePoint.rec with
    | infty => exact (M.A.obj.structureMap_base _ _ _ _).symm
    | coe s => exact ((structureMap_some _ _ _ _ _).trans (transport_transport _ _ _ _)).symm

/-- The value of the map out of the sphere at a finite point. -/
theorem pointHom_some (M : LSpectrum 𝕃) (e : M.A.obj.space V0) (V : univR0) (v : V.1) :
    (pointHom M e).map V (OnePoint.some v, OnePoint.some 0) = transport M.A V0 V e := rfl

/-- The action carries the map out of the sphere to itself. -/
theorem act_pointHom (M : LSpectrum 𝕃) (e : M.A.obj.space V0) (k : LinearIsometrySpace R0 R0)
    (V : univR0) (v : V.1) (v' : (IndexingSet.mapIsometry k.toLinearIsometry V).1) :
    LSpectrum.act M k V ((pointHom M e).map V (OnePoint.some v, OnePoint.some 0)) =
      (pointHom M e).map _ (OnePoint.some v', OnePoint.some 0) := by
  rw [act_eq, pointHom_some, pointHom_some, transport_transport]

/-- On a based space every family indexed by `ℒ(2)` factors through the action by one map. -/
theorem existsUnique_factor (M : LSpectrum 𝕃) (Y : Spectrum.{0, 0} univR0)
    (ξ : C(LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => R0) R0, LinearIsometrySpace R0 R0))
    (k : TwistedHom ξ M.A.obj Y.obj) :
    ∃! φ : M.A ⟶ Y, ∀ g V m,
      φ.hom.map _ (LSpectrum.act M (ξ g) V m) = (k.hom g).map V m := by
  let t : Y.obj.pullback (ξ twoToOne).toLinearIsometry ⟶ Y.obj :=
    { map := fun V => transport Y _ V
      map_base := fun V => transport_base _ _
      map_structureMap := fun V W h p => by
        obtain ⟨y, a⟩ := p
        induction a using OnePoint.rec with
        | infty =>
          exact ((congrArg _ (Y.obj.structureMap_infty _ _ _ y)).trans (transport_base _ _)).trans
            (Y.obj.structureMap_infty _ _ _ _).symm
        | coe a =>
          refine Eq.trans (congrArg _ (structureMap_some _ _ _ y _)) ?_
          exact (transport_transport _ _ _ _).trans
            ((structureMap_some _ _ _ _ _).trans (transport_transport _ _ _ _)).symm }
  refine ⟨ObjectProperty.homMk (k.hom twoToOne ≫ t), fun g V m => ?_, fun φ hφ => hom_ext fun x => ?_⟩
  · obtain rfl : g = twoToOne := Subsingleton.elim _ _
    rw [act_eq]
    exact eq_of_heq ((heq_transport _ _ _).trans
      (map_heq (k.hom twoToOne) (heq_transport _ _ m)))
  · refine eq_of_heq (HEq.trans ?_ (heq_transport _ _ _).symm)
    refine HEq.trans ?_ (heq_of_eq (hφ twoToOne V0 x))
    rw [act_eq]
    exact (map_heq φ.hom (heq_transport _ _ x)).symm

end FoundationalLemmas.ZeroSpace
