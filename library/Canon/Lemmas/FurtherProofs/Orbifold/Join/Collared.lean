/-
Closed three-orbifolds with collars of two copies of a two-orbifold, and their slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.AreaForm
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Join.HalfNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerOver
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartForms

/-!
# Slices with collars

A closed three-orbifold with collars of two copies of `S` consists of slices.  On them act the
automorphisms which are inner off the copies of `S`.  A two-form which is the area form of `S` along
the collars gives the signs.

## Main definitions

* `FurtherProofs.Orbifold.Join.IsCollared G F u SN y m α`: the slices of `Y` with their groups and
  a two-form.
* `FurtherProofs.Orbifold.Join.IsRingSymmetry G SK k n`: the same for the product of `S` and the
  circle, if there is one generator and one solution on annuli.
-/

open scoped Manifold Quaternion Topology
open Set Real Function

noncomputable section

namespace FurtherProofs.Orbifold.Join

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {S Y : Type}
  [TopologicalSpace S] [OrbifoldSpace J S] [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
  {T : MetricFrame (𝓡 3) Y 3} {TS : MetricFrame J S 2}

/-- The closed three-orbifold `Y` consists of the slices `N` and has the collars `u` of two copies
of `S`.  The groups of the slices are the automorphisms which are inner off the middles of the
collars.  The two-form `α` on the cylinder is the area form of `S` along the collars, and it gives
the one-forms of the slices. -/
structure IsCollared (G : QuaternionBundle TS) (F : QuaternionBundle T)
    (u : Bool → OpenPartialHomeomorph (ℝ × S) Y) {ι : Type} {N : ι → FloerSlice}
    (SN : ∀ j, (N j).Symmetry) (y : ∀ j, (N j).Space → Y)
    (m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (α : ℝ × Y → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  isPair : IsPair u
  agreesAlong (o : Bool) : G.cylinder.AgreesAlong F.toMetricBundle (u o)
  isDivision : IsDivision N F y m
  group_eq (j : ι) : (SN j).group = (N j).bundle.innerOver {x | ∀ o s, u o (0, s) ≠ y j x}
  isOrientingForm : T.cylinder.IsOrientingForm α
  isPulledBackAt (o : Bool) (p : ℝ × ℝ × S) : IsPulledBackAt TS.cylinder.cylinder T.cylinder
    (tube (u o)) α p areaForm
  isFormNear (j : ι) (p : ℝ × (N j).Space) :
    (SN j).IsFormNear T.cylinder (Prod.map id (y j)) α p

/-- The slices of the empty family. -/
abbrev noSymmetry (i : Empty) : (noSlice i : FloerSlice).Symmetry := i.elim

/-- The slices `K` are the product of `S` and the circle.  Their groups are the automorphisms which
are inner off the imaginary points of the circle.  There are generators; they are all equivalent and
have degree zero.  The area form of `S` gives the one-forms.  Then there is one solution on
annuli. -/
structure IsRingSymmetry (G : QuaternionBundle TS) {η : Type} [Fintype η] [DecidableEq η]
    {K : η → FloerSlice} (SK : ∀ j, (K j).Symmetry) (k : ∀ j, (K j).Space → S × Circle)
    (n : ∀ j, (K j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  isRing : IsRing K G k n
  group_eq (j : η) : (SK j).group = (K j).bundle.innerOver {x | ((k j x).2 : ℂ).re ≠ 0}
  nonempty (j : η) : Nonempty (SK j).Orbit
  subsingleton (j : η) : Subsingleton (SK j).Orbit
  degree_eq (j : η) : (SK j).degree = 0
  isFormNear (j : η) (p : ℝ × (K j).Space) :
    (SK j).IsFormNear TS.cylinder.cylinder (ring (k j)) (fun _ => areaForm) p
  annulus {A : Bordism (Sum.elim noSlice (Sum.elim K K))
      (Sum.elim noSlice noSlice : Empty ⊕ Empty → FloerSlice)} {a V}
    (hA : A.IsPart G.cylinder.cylinder {p | exp (-π) < ‖toPlane p‖ ∧ ‖toPlane p‖ < exp π}
      (Sum.rec (fun i => i.elim)
        (Sum.rec (fun j p => halfPolar true (k j) ((1 - p.1)⁻¹, p.2))
          fun j p => halfPolar false (k j) ((1 - p.1)⁻¹, p.2)))
      (Sum.rec (fun i => i.elim) fun i => i.elim)
      (Sum.rec (fun i => i.elim) (Sum.rec (fun j p => n j p.2) fun j p => n j p.2))
      (Sum.rec (fun i => i.elim) fun i => i.elim) a V)
    {w : A.OrientingForm (Sum.rec noSymmetry (Sum.rec SK SK)) (Sum.rec noSymmetry noSymmetry)}
    (hw : w.IsFrom TS.cylinder.cylinder a fun _ => areaForm) {r r' c}
    (hc : A.IsOrbitCount r r' w c) (κ : ∀ j, (SK j).Orbit) :
    c (Sum.rec isEmptyElim (Sum.rec κ κ)) isEmptyElim = 1

end FurtherProofs.Orbifold.Join
