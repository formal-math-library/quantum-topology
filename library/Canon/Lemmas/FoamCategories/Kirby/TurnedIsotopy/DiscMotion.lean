/-
Motions of disc coordinate and time, turned around the components of a tubed link.
-/
import Canon.Lemmas.FoamCategories.Kirby.TurnedIsotopy.TubeSpread
import Canon.Lemmas.Knot.Cobordism.SweptIsotopy

/-!
# Turning motions of disc and time

A smooth motion of the pairs (disc coordinate, time), still outside a compact set of times in
`(0, 1)`, becomes, turned around the components of a tubed link, a motion of space-time that is
still at the times outside `(0, 1)`.  So two link cobordisms swept out by turning curves are
isotopic as soon as such motions carry the curves of the one onto those of the other.  The third
coordinate leaves room for curves to pass one another.

## Main definitions

* `FoamCat.KirbyColour.DiscMotion`: motions of disc coordinate and time.
* `FoamCat.KirbyColour.DiscMotion.turn`: the motion of space-time.
* `FoamCat.KirbyColour.turnedSet`: a family of sets turned around the components.

## Main results

* `FoamCat.KirbyColour.DiscMotion.image_turn`: turning commutes with the motion.
* `FoamCat.KirbyColour.DiscMotion.isotopicB`: isotopy of turned cobordisms.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A smooth motion of disc coordinate and time that is still outside a compact set of times
strictly between `0` and `1`. -/
structure DiscMotion where
  /-- The maps of the motion. -/
  toFun : ℝ → ℂ × ℝ → ℂ × ℝ
  /-- Their inverses. -/
  invFun : ℝ → ℂ × ℝ → ℂ × ℝ
  /-- The motion is smooth. -/
  contDiff_toFun : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => toFun q.1 q.2
  /-- The inverse motion is smooth. -/
  contDiff_invFun : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => invFun q.1 q.2
  /-- The inverses undo the maps. -/
  left_inv : ∀ u p, invFun u (toFun u p) = p
  /-- The maps undo the inverses. -/
  right_inv : ∀ u p, toFun u (invFun u p) = p
  /-- The motion starts at the identity. -/
  map_zero : ∀ p, toFun 0 p = p
  /-- Where the motion may move points. -/
  support : Set (ℂ × ℝ)
  /-- The support is compact. -/
  isCompact_support : IsCompact support
  /-- The support is at the times between `0` and `1`. -/
  support_time : ∀ p ∈ support, 0 < p.2 ∧ p.2 < 1
  /-- Outside the support nothing moves. -/
  fix : ∀ u, ∀ p ∉ support, toFun u p = p

namespace DiscMotion

variable (φ χ : DiscMotion)

/-- Outside the support the inverses move nothing either. -/
theorem invFun_fix (u : ℝ) {p : ℂ × ℝ} (h : p ∉ φ.support) : φ.invFun u p = p := by
  conv_lhs => rw [← φ.fix u p h]
  rw [φ.left_inv]

/-- A motion run backwards. -/
def symm : DiscMotion where
  toFun := φ.invFun
  invFun := φ.toFun
  contDiff_toFun := φ.contDiff_invFun
  contDiff_invFun := φ.contDiff_toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_zero p := by conv_lhs => rw [← φ.map_zero p, φ.left_inv]
  support := φ.support
  isCompact_support := φ.isCompact_support
  support_time := φ.support_time
  fix u _ h := φ.invFun_fix u h

/-- One motion followed by another, parameter by parameter. -/
def trans : DiscMotion where
  toFun u p := χ.toFun u (φ.toFun u p)
  invFun u p := φ.invFun u (χ.invFun u p)
  contDiff_toFun := χ.contDiff_toFun.comp (contDiff_fst.prodMk φ.contDiff_toFun)
  contDiff_invFun := φ.contDiff_invFun.comp (contDiff_fst.prodMk χ.contDiff_invFun)
  left_inv u p := by rw [χ.left_inv, φ.left_inv]
  right_inv u p := by rw [φ.right_inv, χ.right_inv]
  map_zero p := by rw [φ.map_zero, χ.map_zero]
  support := φ.support ∪ χ.support
  isCompact_support := φ.isCompact_support.union χ.isCompact_support
  support_time p h := h.elim (φ.support_time p) (χ.support_time p)
  fix u p h := by rw [φ.fix u p fun h' => h (Or.inl h'), χ.fix u p fun h' => h (Or.inr h')]

variable (T : Knot.Tube L) (ψ : Fin n → DiscMotion)

/-- The motion of space-time made by turning one motion around each component. -/
def turn : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  fun u => T.spreadDiffeo (f := fun i => (ψ i).toFun) (g := fun i => (ψ i).invFun)
    (fun i => (ψ i).contDiff_toFun) (fun i => (ψ i).contDiff_invFun)
    (isCompact_iUnion fun i => (ψ i).isCompact_support)
    (fun i u _ hp => (ψ i).fix u _ fun h => hp (mem_iUnion.2 ⟨i, h⟩))
    (fun i u _ hp => (ψ i).invFun_fix u fun h => hp (mem_iUnion.2 ⟨i, h⟩))
    (fun i => (ψ i).right_inv) (fun i => (ψ i).left_inv) u

/-- The turned motion at a point of a tube. -/
theorem turn_apply (u : ℝ) (i : Fin n) (t : ℝ) (w : ℂ) (τ : ℝ) :
    turn T ψ u (T i (t, w), τ) =
      (T i (t, ((ψ i).toFun u (w, τ)).1), ((ψ i).toFun u (w, τ)).2) :=
  T.spread_apply (f := fun i => (ψ i).toFun) u i t w τ

/-- The turned motion is smooth. -/
theorem contDiff_turn :
    ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => turn T ψ q.1 q.2 :=
  T.contDiff_spread (fun i => (ψ i).contDiff_toFun)
    (isCompact_iUnion fun i => (ψ i).isCompact_support)
    fun i u _ hp => (ψ i).fix u _ fun h => hp (mem_iUnion.2 ⟨i, h⟩)

/-- The turned motion starts at the identity. -/
theorem turn_zero (z : EuclideanSpace ℝ (Fin 3) × ℝ) : turn T ψ 0 z = z := by
  by_cases hz : ∃ a : Fin n × ℝ × ℂ, T a.1 a.2 = z.1
  · obtain ⟨⟨i, t, w⟩, ha⟩ := hz
    obtain ⟨x, τ⟩ := z
    dsimp only at ha
    subst ha
    rw [turn_apply, (ψ i).map_zero]
  · exact T.spread_of_not_mem (f := fun i => (ψ i).toFun) 0 hz

/-- Outside the times between `0` and `1` the turned motion is still. -/
theorem turn_outside (u : ℝ) (z : EuclideanSpace ℝ (Fin 3) × ℝ) (h : z.2 ≤ 0 ∨ 1 ≤ z.2) :
    turn T ψ u z = z := by
  by_cases hz : ∃ a : Fin n × ℝ × ℂ, T a.1 a.2 = z.1
  · obtain ⟨⟨i, t, w⟩, ha⟩ := hz
    obtain ⟨x, τ⟩ := z
    dsimp only at ha h
    subst ha
    have hfix : (ψ i).toFun u (w, τ) = (w, τ) := by
      refine (ψ i).fix u _ fun hm => ?_
      have := (ψ i).support_time _ hm
      rcases h with h | h
      · exact absurd this.1 (not_lt.2 h)
      · exact absurd this.2 (not_lt.2 h)
    rw [turn_apply, hfix]
  · exact T.spread_of_not_mem (f := fun i => (ψ i).toFun) u hz

end DiscMotion

/-- A family of sets of disc coordinates and times, one for each component, turned around the
components of a tubed link. -/
def turnedSet (T : Knot.Tube L) (P : Fin n → Set (ℂ × ℝ)) :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {z | ∃ (i : Fin n) (t : ℝ) (w : ℂ), (w, z.2) ∈ P i ∧ z.1 = T i (t, w)}

namespace RotatedCurves

variable {T : Knot.Tube L} {X : Type} (C : RotatedCurves T X)

/-- A point of a curve in disc coordinate and time. -/
def point (x : X) (u : ℝ) : ℂ × ℝ := ((C.place x u : ℂ), C.time x u)

/-- The points of the curves over one component. -/
def points (k : Fin n) : Set (ℂ × ℝ) := {p | ∃ x u, C.comp x = k ∧ C.point x u = p}

/-- The surface of rotated curves is the turned set of their points. -/
theorem carrier_eq_turnedSet : C.carrier = turnedSet T C.points := by
  ext ⟨z, τ⟩
  constructor
  · rintro ⟨x, q, hq⟩
    refine ⟨C.comp x, C.dir x * q.1, C.place x q.2, ⟨x, q.2, rfl, ?_⟩, ?_⟩
    · exact Prod.ext rfl (congrArg Prod.snd hq :)
    · exact (congrArg Prod.fst hq).symm
  · rintro ⟨i, t, w, ⟨x, u, rfl, hp⟩, hz⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    refine ⟨x, (C.dir x * t, u), Prod.ext ?_ rfl⟩
    rw [RotatedCurves.map, ← mul_assoc, C.dir_sq, one_mul]
    exact hz.symm

end RotatedCurves

namespace DiscMotion

variable (T : Knot.Tube L) (ψ : Fin n → DiscMotion)

/-- The turned motion carries turned sets to the turned sets of the moved sets. -/
theorem image_turn (P : Fin n → Set (ℂ × ℝ)) :
    turn T ψ 1 '' turnedSet T P = turnedSet T fun i => (ψ i).toFun 1 '' P i := by
  ext z
  constructor
  · rintro ⟨⟨x, τ⟩, ⟨i, t, w, hP, hx⟩, rfl⟩
    dsimp only at hx
    subst hx
    rw [turn_apply]
    exact ⟨i, t, _, ⟨(w, τ), hP, rfl⟩, rfl⟩
  · rintro ⟨i, t, w, ⟨⟨w₀, τ₀⟩, hP, he⟩, hz⟩
    refine ⟨(T i (t, w₀), τ₀), ⟨i, t, w₀, hP, rfl⟩, ?_⟩
    rw [turn_apply, he]
    exact Prod.ext hz.symm rfl

/-- **Turned isotopy.**  If motions carry the curves of a family, one of which reaches every point
of `S`, onto the points of `S'`, then the two cobordisms are isotopic. -/
theorem isotopicB {m m' : ℕ} {A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {B : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} (S S' : Knot.LinkCobordism A B)
    {X : Type} (C : RotatedCurves T X) (hS : S.carrier = C.carrier)
    (hS' : S'.carrier = turnedSet T fun i => (ψ i).toFun 1 '' C.points i) :
    S.IsotopicB S' := by
  refine S.isotopicB_of_image_eq S' (turn T ψ) (contDiff_turn T ψ) (turn_zero T ψ)
    (turn_outside T ψ) ?_ fun p hp => ?_
  · rw [hS, C.carrier_eq_turnedSet, image_turn, hS']
  · rw [hS] at hp
    obtain ⟨x, q, rfl⟩ := hp
    refine ⟨C.map x, C.contDiff_map x, fun q => hS ▸ ⟨x, q, rfl⟩, fun q => ?_, ⟨q, rfl⟩, ?_⟩
    · rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hab
      obtain ⟨rfl, rfl⟩ := C.velocities_independent x q a b (by
        rw [← map_smul, ← map_smul, ← map_add]
        simpa using hab)
      rfl
    · obtain ⟨v, hv⟩ := ((C.proper x).eventually (Filter.eventually_gt_atTop 1)).exists
      refine ⟨(0, v), ?_⟩
      show C.time x v < 0 ∨ 1 < C.time x v
      rcases lt_abs.1 hv with h | h
      · exact Or.inr h
      · exact Or.inl (by linarith)

end DiscMotion

end FoamCat.KirbyColour

end
