/-
Numbers of solutions on bordisms over orbifolds modulo automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OrientingForms
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits

/-!
# Numbers of solutions modulo automorphisms

Groups of automorphisms act on the generators of the slices at the ends of a bordism.  The solutions
on the bordism are counted modulo the automorphisms of its bundle whose slices far out are in these
groups.  A two-form on the bordism gives the signs, so that these numbers are determined up to
homotopy.

## Main definitions

* `FurtherProofs.Orbifold.FloerSlice.Symmetry N`: groups which act on the slice `N`.
* `FurtherProofs.Orbifold.OrbitEntries S S'`: matrices of maps between chains of orbits.
* `FurtherProofs.Orbifold.Bordism.OrientingForm X S S'`: two-forms which are given at the ends.
* `FurtherProofs.Orbifold.Bordism.symmetries X S S'`: the automorphisms of a bordism.
* `FurtherProofs.Orbifold.Bordism.IsOrbitCount X r r' a c`: **the entries of `c` are the numbers
  of solutions** on the bordism `X` modulo automorphisms.
-/

open scoped Manifold Quaternion
open Set Function Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace selfDual)
open FurtherProofs.InstantonKnot (ImaginaryForm IsMultiple hull)

noncomputable section

namespace FurtherProofs.Orbifold

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J}

open SliceDatum (Label)

/-- The limits `s` and `t` are critical connections, and the automorphism `u` carries the first one
to the second one, or both are complex linear. -/
def SliceDatum.CarriesLabel {v : N.UnitForm} (u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    Label v → Label v → Prop
  | .inl A, .inl B => ∃ c, ∃ h : N.bundle.IsTurn N.bundle u c, h.carry A.1 = B.1
  | .inr _, .inr _ => True
  | _, _ => False

/-- The automorphism `u` keeps the signs `D` of all limits. -/
def SliceDatum.NormalSigns.IsKeptBy (D : N.NormalSigns) (u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop :=
  ∀ (a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets)
    (b : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume),
    (∀ f, ∀ᵐ p ∂N.frame.cylinder.volume, ∀ i,
      InstantonKnot.toForm (b f p) i = (u p.2).symm (InstantonKnot.toForm (f p) i)) →
    (∀ K, N.bundle.cylinder.imaginaryForms.jetValue (a K) =
      b (N.bundle.cylinder.imaginaryForms.jetValue K)) →
    ∀ s t s' t' : Label D.unitForm, N.CarriesLabel u s s' → N.CarriesLabel u t t' →
      N.line (.const ℝ s'.term) ∘L a.toContinuousLinearMap =
        b.toContinuousLinearMap ∘L N.line (.const ℝ s.term) →
      N.line (.const ℝ t'.term) ∘L a.toContinuousLinearMap =
        b.toContinuousLinearMap ∘L N.line (.const ℝ t.term) →
      IsMultiple 1 (N.lines (-1) s.term t.term) (D.signs s t)
        ((D.signs s' t').carried a.symm b.symm)

end Slices

open OrbifoldSpace

/-- A group of automorphisms of the bundle of the slice `N`, modulo which the generators are
counted, and signs of all limits which the group keeps. -/
structure FloerSlice.Symmetry (N : FloerSlice) where
  /-- The group. -/
  group : Subgroup (N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
  isSymmetryGroup : N.datum.IsSymmetryGroup group
  isSlight_compl_regular : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N.Space))ᶜ
  /-- The signs. -/
  signs : N.datum.NormalSigns
  degree_inl (B : {B // N.datum.term.IsCritical B}) : signs.degree (.inl B) = N.degree ⟦B⟧
  isGivenBy (x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N.datum)
      (fun _ : Fin 1 => N.datum) j).term.IsCritical B}) :
    ((N.datum.cylinder.nearSigns N.signs univ x).comap (continuous_subtype_val
      (p := fun y => N.bundle.cylinder.theory.IsField y.1.2))).IsGivenBy
        (fun _ => hull (N.datum.lines 1 (N.datum.term.limitTerm (x (.inl 0)).2.1)
          (N.datum.term.limitTerm (x (.inr 0)).2.1)))
        fun _ => signs.signs (.inl (x (.inr 0))) (.inl (x (.inl 0)))
  isKeptBy {u : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} : u ∈ group → signs.IsKeptBy u

namespace FloerSlice.Symmetry

variable {N : FloerSlice} (S : N.Symmetry)

/-- The generators modulo the group. -/
abbrev Orbit : Type := N.datum.Orbit S.group

instance : Finite S.Orbit := Quot.finite _

instance : Fintype S.Orbit := .ofFinite _

instance : DecidableEq S.Orbit := Classical.decEq _

/-- The degrees of the orbits. -/
def degree (s : S.Orbit) : ZMod 2 := N.degree s.out

/-- The numbers of trajectories between the orbits. -/
def differential : Matrix S.Orbit S.Orbit ℤ := fun s t =>
  ∑ y with SliceDatum.orbit S.group y = t, N.differential s.out y

/-- At the point `p` of the cylinder the pull-back of the two-form `a` along `j` is the dual of the
one-form of the slice, up to a positive factor. -/
def IsFormAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] (T : MetricFrame I M 4) (j : OpenPartialHomeomorph (ℝ × N.Space) M)
    (a : M → Matrix (Fin 4) (Fin 4) ℝ) (p : ℝ × N.Space) : Prop :=
  ∃ b, IsPulledBackAt N.frame.cylinder T j a p b ∧ (∀ i, b 0 i = 0) ∧
    ∀ i, selfDual b i = S.signs.unitForm.toFun p.2 i

end FloerSlice.Symmetry

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

/-- The matrices of the maps from the tensor product of the chains of orbits of `N` to that of
`N'`. -/
abbrev OrbitEntries (S : ∀ i, (N i).Symmetry) (S' : ∀ k, (N' k).Symmetry) : Type :=
  (∀ i, (S i).Orbit) → (∀ k, (S' k).Orbit) → ℤ

namespace OrbitEntries

variable {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (r : ι → ℕ) (r' : κ → ℕ)

/-- The map after the differential. -/
def differentialRight (c : OrbitEntries S S') : OrbitEntries S S' := fun s t =>
  signedSum (fun i => (S i).differential) (fun s => c s t) s r fun i => (S i).degree

/-- The differential after the map. -/
def differentialLeft (c : OrbitEntries S S') : OrbitEntries S S' := fun s t =>
  signedSum (fun k => (S' k).differential.transpose) (c s) t r' fun k => (S' k).degree

/-- The matrix `d h + h d` of a map `h`. -/
def boundary : OrbitEntries S S' →+ OrbitEntries S S' where
  toFun h := h.differentialRight r + h.differentialLeft r'
  map_zero' := by
    funext s t
    simp [differentialRight, differentialLeft, signedSum]
  map_add' h h' := by
    funext s t
    simp only [differentialRight, differentialLeft, signedSum, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring

end OrbitEntries

namespace Bordism

variable (X : Bordism N N') (S : ∀ i, (N i).Symmetry) (S' : ∀ k, (N' k).Symmetry)

/-- The automorphisms of the bundle whose slices far out are in the groups at the ends. -/
def symmetries : Subgroup (X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) where
  carrier := {U | U ∈ X.bundle.automorphisms ∧
    (∀ i, ∃ r, ∀ t < -r, (fun y => U (X.incoming i (t, y))) ∈ (S i).group) ∧
    ∀ k, ∃ r, ∀ t > r, (fun y => U (X.outgoing k (t, y))) ∈ (S' k).group}
  one_mem' := ⟨one_mem _, fun i => ⟨0, fun _ _ => one_mem (S i).group⟩,
    fun k => ⟨0, fun _ _ => one_mem (S' k).group⟩⟩
  mul_mem' := fun ⟨hU, h1, h2⟩ ⟨hV, h3, h4⟩ => ⟨mul_mem hU hV, fun i =>
    have ⟨r, hr⟩ := h1 i
    have ⟨q, hq⟩ := h3 i
    ⟨max r q, fun t ht => mul_mem (hr t (ht.trans_le (neg_le_neg (le_max_left r q))))
      (hq t (ht.trans_le (neg_le_neg (le_max_right r q))))⟩, fun k =>
    have ⟨r, hr⟩ := h2 k
    have ⟨q, hq⟩ := h4 k
    ⟨max r q, fun t ht => mul_mem (hr t ((le_max_left r q).trans_lt ht))
      (hq t ((le_max_right r q).trans_lt ht))⟩⟩
  inv_mem' := fun ⟨hU, h1, h2⟩ => ⟨inv_mem hU,
    fun i => (h1 i).imp fun _ h t ht => inv_mem (h t ht),
    fun k => (h2 k).imp fun _ h t ht => inv_mem (h t ht)⟩

/-- Orienting two-forms on a bordism which far out are those of the slices. -/
structure OrientingForm where
  /-- The components. -/
  toFun : X.Space → Matrix (Fin 4) (Fin 4) ℝ
  isOrientingForm : X.frame.IsOrientingForm toFun
  exists_incoming (i : ι) :
    ∃ r, ∀ p : ℝ × (N i).Space, p.1 < -r → (S i).IsFormAt X.frame (X.incoming i) toFun p
  exists_outgoing (k : κ) :
    ∃ r, ∀ p : ℝ × (N' k).Space, r < p.1 → (S' k).IsFormAt X.frame (X.outgoing k) toFun p

/-- The groups at the ends. -/
def groups : ∀ e, Subgroup ((slice N N' e).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
  | .inl i => (S i).group
  | .inr k => (S' k).group

/-- The signs of the limits at the ends. -/
def normalSigns : ∀ e, (slice N N' e).NormalSigns
  | .inl i => (S i).signs
  | .inr k => (S' k).signs

variable {X S S'}

/-- The two-form `a` is the pull-back of `a'` along `j`, up to positive factors. -/
def OrientingForm.IsPullback {ι' κ' : Type} {M : ι' → FloerSlice} {M' : κ' → FloerSlice}
    {X' : Bordism M M'} {G : ∀ i, (M i).Symmetry} {G' : ∀ k, (M' k).Symmetry}
    (a : X.OrientingForm S S') (a' : X'.OrientingForm G G')
    (j : OpenPartialHomeomorph X.Space X'.Space) : Prop :=
  ∀ x ∈ j.source, IsPulledBackAt X.frame X'.frame j a'.toFun x (a.toFun x)

/-- The orbits `s` and `t` at the ends. -/
def orbits (s : ∀ i, (S i).Orbit) (t : ∀ k, (S' k).Orbit) :
    ∀ e, (slice N N' e).Orbit (groups S S' e)
  | .inl i => s i
  | .inr k => t k

open Classical in
/-- The sign of a solution with any limits. -/
def solutionSign {m : X.Model} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P : Family m.bundle Λ} (o : ∀ x, P.Signs (m.ends.withLimits x))
    (z : Λ × (X.Space → FormSpace)) : ℤ :=
  if h : ∃ x, z.2 ∈ m.ends.withLimits x then
    (o h.choose).sgn z ((P.problem fun _ _ => ()).linearization z) else 0

/-- The entries of `c` are the numbers of solutions on the bordism `X` modulo the automorphisms
whose slices far out are in the groups at the ends, with the signs which belong to the two-form
`a`. -/
def IsOrbitCount [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (X : Bordism N N')
    (r : ι → ℕ) (r' : κ → ℕ) (a : X.OrientingForm S S') (c : OrbitEntries S S') : Prop :=
  Injective r ∧ Injective r' ∧ ∃ (m : X.Model) (w : m.bundle.TwoForm) (P : Family m.bundle Unit)
    (o : ∀ x, P.Signs (m.ends.withLimits x)), P.metric () = 1 ∧
      (∃ R > 0, P.IsSlicedAfter m.ends 0 R) ∧ P.IsRegularOver m.ends (fun _ _ => ()) univ 0 ∧
      (1, P.term ()) ∈ m.bundle.commutingData (m.ends.symmetries (groups S S')) ∧
      w.IsPartOf X.frame (.refl X.Space) a.toFun ∧ IsCoherent r r' P o ∧
      m.ends.IsOrientedBy (normalSigns S S') (Sum.elim r r') w o ∧
      c = fun s t => QuaternionBundle.orbitNumber (m.ends.symmetries (groups S S'))
        (P.problem fun _ _ => ()) {z | z.2 ∈ m.ends.withOrbits (groups S S') (orbits s t)}
          (solutionSign o)

end Bordism

end FurtherProofs.Orbifold
