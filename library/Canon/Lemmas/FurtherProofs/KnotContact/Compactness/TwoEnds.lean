/-
Targets with two ends, and those of cobordisms.
-/
import Canon.KnotContact.LinkChord
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Chords
import Canon.Lemmas.FurtherProofs.KnotContact.Data

/-!
# Targets with two ends

A target that is invariant under the scalings where the covectors are small and, with another
invariant target, where they are large, gives together with its scalings and these two ends a
family.  The cylinders of its setting are those of the ends.  For a cobordism the upper end is
pulled back by a diffeomorphism of space, and its weight is multiplied by a number that makes up
for the part between the ends, where only `dp ∧ dq` is known to be positive.

## Main definitions

* `KnotContact.Compactness.Target.pullBack`, `KnotContact.Compactness.Cylinders.pullBack`: the action
  of diffeomorphisms of space.
* `KnotContact.Compactness.Target.IsTwoEnded`, `KnotContact.Compactness.Target.family`: targets with
  two ends, and their families.
* `KnotContact.Compactness.cobordismTargets`, `KnotContact.Compactness.cobordismCylinders`: the
  family and the cylinders of a cobordism.
* `KnotContact.Compactness.Chord.ofReebChord`, `KnotContact.Compactness.Chord.ofLinkChord`: the chords
  of a knot, and of a knot and a point, as chords of the cones over them.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {ι ι' : Type*}

namespace Target

/-- The targets agree on the covectors that are not zero. -/
def IsSame (S T : Target) : Prop :=
  EqOn S.acs T.acs punctured ∧ EqOn S.weight T.weight punctured

/-- The target pulled back by the cotangent lift of `φ`, with its weight multiplied by `κ`. -/
def pullBack (T : Target) (φ : Space → Space) (κ : ℝ) : Target where
  acs := KnotContact.pullBack (cotangentLift φ) T.acs
  weight x := κ * T.weight (cotangentLift φ x)

/-- The target `T` at all scales, and the targets `T₀` and `T₁`. -/
def family (T T₀ T₁ : Target) : Set Target :=
  {S | S.IsSame T₀ ∨ S.IsSame T₁ ∨ ∃ c : ℝ, 0 < c ∧ S.IsSame (T.scale c)}

/-- The target `T` agrees with `T₀` where the covectors are small and with `T₁` where they are large;
between the two ends, the open sets `A₀` and `A₁`, only zero vectors have no area. -/
structure IsTwoEnded (T T₀ T₁ : Target) (A₀ A₁ : Set Phase) : Prop where
  contDiffOn_acs : ContDiffOn ℝ ∞ T.acs punctured
  contDiffOn_weight : ContDiffOn ℝ ∞ T.weight punctured
  apply_apply : ∀ x ∈ punctured, ∀ v, T.acs x (T.acs x v) = -v
  liouvillePairing_pos : ∀ x ∈ punctured, ∀ v ≠ 0, 0 < liouvillePairing v (T.acs x v)
  area_nonneg : ∀ x ∈ punctured, ∀ v, 0 ≤ T.area x v (T.acs x v)
  isOpen : IsOpen A₀ ∧ IsOpen A₁
  disjoint : ∀ x ∈ punctured, x ∈ closure A₀ → x ∉ closure A₁
  lower : EqOn T.acs T₀.acs A₀ ∧ EqOn T.weight T₀.weight A₀
  upper : EqOn T.acs T₁.acs A₁ ∧ EqOn T.weight T₁.weight A₁
  exists_size : ∃ r r' : ℝ, 0 < r ∧ ∀ x ∈ punctured, (‖x.2‖ ≤ r → x ∈ A₀) ∧ (r' ≤ ‖x.2‖ → x ∈ A₁)
  area_pos : ∀ x ∈ punctured, x ∉ closure A₀ → x ∉ closure A₁ → ∀ v ≠ 0,
    0 < T.area x v (T.acs x v)

end Target

/-- The cylinders moved by the cotangent lift of `ψ`, with their actions multiplied by `κ`. -/
def Cylinders.pullBack (V : Cylinders ι) (ψ : Space → Space) (κ : ℝ) : Cylinders ι where
  map i z := cotangentLift ψ (V.map i z)
  action i := κ * V.action i

/-- The cylinders of two families together. -/
def Cylinders.sum (V : Cylinders ι) (V' : Cylinders ι') : Cylinders (ι ⊕ ι') where
  map := Sum.elim V.map V'.map
  action := Sum.elim V.action V'.action

variable {K K₀ K₁ : SpaceKnot} {p p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}

/-- The targets of a cobordism with the weight `f`, which is `‖p‖⁻¹` at the lower end and `κ` times the
pull-back of `‖p‖⁻¹` at the upper one. -/
def cobordismTargets (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (f : Phase → ℝ) (κ : ℝ) : Set Target :=
  Target.family ⟨C.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
    (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ)

/-- The cylinders over the chords at the two ends of a cobordism. -/
def cobordismCylinders (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (κ : ℝ) :
    Cylinders (Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
      Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool) :=
  (chordCylinders _).sum ((chordCylinders _).pullBack C.map.symm κ)

theorem unitConormal_subset {x : Phase} (hx : x ∈ unitConormal K) : x ∈ conormalCone K := by
  obtain ⟨s, h, h1, h2⟩ := hx
  exact ⟨fun e => by simp [e] at h1, s, h, h2⟩

theorem unitFibre_subset {x : Phase} (hx : x ∈ unitFibre p) : x ∈ fibreCone p :=
  ⟨hx.1, fun e => by simpa [e] using hx.2⟩

theorem union_subset_union {x : Phase} (hx : x ∈ unitConormal K ∪ unitFibre p) :
    x ∈ conormalCone K ∪ fibreCone p :=
  hx.imp unitConormal_subset unitFibre_subset

/-- A chord of a knot as a chord of the cone over its conormal. -/
def Chord.ofReebChord (c : ReebChord K) : Chord (conormalCone K) where
  start := c.start
  length := c.length
  length_pos := c.length_pos
  norm_start := c.start_mem.elim fun _ h => h.2.1
  start_mem := unitConormal_subset c.start_mem
  finish_mem := unitConormal_subset c.finish_mem

/-- A chord of a knot and a point as a chord of the cone over them. -/
def Chord.ofLinkChord (c : LinkChord K p) : Chord (conormalCone K ∪ fibreCone p) where
  start := c.start
  length := c.length
  length_pos := c.length_pos
  norm_start := c.start_mem.elim (fun h => h.elim fun _ h => h.2.1) fun h => h.2
  start_mem := union_subset_union c.start_mem
  finish_mem := union_subset_union c.finish_mem

end KnotContact.Compactness
