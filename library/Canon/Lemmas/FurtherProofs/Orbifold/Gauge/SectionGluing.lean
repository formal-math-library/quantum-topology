/-
Bundles over orbifolds which are glued from parts of one bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SectionGluing
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap

/-!
# Gluing parts of a bundle over an orbifold

Let open sets cover an orbifold with a bundle of quaternion algebras.  Sections of norm one on the
overlaps glue the parts of the bundle over the sets to another bundle, and the frames of the
orbifold stay the same.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.refine`: the same frames with gauges over smaller sets.
* `FurtherProofs.Orbifold.QuaternionBundle.glue`: the new bundle.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isBundleMap_glue`: it is the old one over each of the
  sets.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot.Official (conjugation)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {ι : Type} [Countable ι] {s : ι → Set X}
  (hs : ∀ a, IsOpen (s a)) (hx : ∀ x, ∃ a, x ∈ s a)

/-- The same frames with gauges over smaller sets. -/
def MetricFrame.refine (T : MetricFrame I X n) (hs : ∀ a, IsOpen (s a)) (hx : ∀ x, ∃ a, x ∈ s a) :
    MetricFrame I X n where
  cover := T.cover.refine (s := fun a => proj ⁻¹' s a) (fun a => (hs a).preimage continuous_proj)
    fun y => hx (proj y)
  carry m k := (T.carry m k.1, k.2)
  mem_source_carry {m k y} hm hk := ⟨T.mem_source_carry hm hk.1, by
    show proj (move m y) ∈ s k.2
    rw [proj_move m hm]
    exact hk.2⟩
  mfderiv_gauge i hm hk := T.mfderiv_gauge i hm hk.1
  turn_carry hm hk := T.turn_carry hm hk.1

/-- The identity keeps the frames. -/
theorem MetricFrame.isIdentification_refine : (T.refine hs hx).IsIdentification T (.refl X) :=
  fun x _ => ⟨_, (isLift_ofSet isOpen_univ (mem_univ x)).of_eqOnSource ⟨rfl, fun _ _ => rfl⟩,
    fun i {z} _ _ => by
      show mfderiv I I id z (T.cover.frame i z) = T.cover.frame i z
      rw [mfderiv_id]
      rfl⟩

namespace QuaternionBundle

variable {F : QuaternionBundle T} {u : ι → X → ℍ[ℝ]} {c : ι → X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **The bundle which is glued from parts** of the bundle `F`. -/
def glue (F : QuaternionBundle T) (h : F.onCover.IsGluing (fun a => proj ⁻¹' s a)
      (fun a => u a ∘ proj) fun a => c a ∘ proj) (hs : ∀ a, IsOpen (s a))
    (hx : ∀ x, ∃ a, x ∈ s a) : QuaternionBundle (T.refine hs hx) where
  cover := (F.onCover.glue h (fun a => (hs a).preimage continuous_proj)
    fun y => hx (proj y)).toMetricBundle
  turn_carry {m k y} hm hk := by
    refine LinearIsometryEquiv.ext fun p => ?_
    show F.cover.turn (T.carry m k.1) (move m y) (u k.2 (proj (move m y)) * p *
        star (u k.2 (proj (move m y)))) =
      F.cover.turn k.1 y (u k.2 (proj y) * p * star (u k.2 (proj y)))
    rw [F.turn_carry hm hk.1, proj_move m hm.1]
  form_carry {m k y} i hm hk := by
    show F.cover.form (T.carry m k.1) i (move m y) + (LinearMap.mulLeft ℝ (F.cover.turn
        (T.carry m k.1) (move m y) (c k.2 (proj (move m y)) i)) - LinearMap.mulRight ℝ
          (F.cover.turn (T.carry m k.1) (move m y) (c k.2 (proj (move m y)) i))) = _
    rw [F.form_carry i hm hk.1, F.turn_carry hm hk.1, proj_move m hm.1]
    rfl
  turn_mul := (F.onCover.glue h (fun a => (hs a).preimage continuous_proj)
    fun y => hx (proj y)).turn_mul
  form_mul := (F.onCover.glue h (fun a => (hs a).preimage continuous_proj)
    fun y => hx (proj y)).form_mul

/-- **The glued bundle over each of the sets** is the old one. -/
theorem isBundleMap_glue (h : F.onCover.IsGluing (fun a => proj ⁻¹' s a) (fun a => u a ∘ proj)
      fun a => c a ∘ proj) (a : ι) {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ x p, U x p = u a x * p * star (u a x)) :
    (F.glue h hs hx).IsBundleMap F (.ofSet (s a) (hs a)) U (fun _ => 1)
      fun x => WithLp.toLp 2 fun i => -(U x).symm (c a x i) := by
  have h1 := InstantonKnot.QuaternionBundle.isBundleMap_glue h
    (fun a => (hs a).preimage continuous_proj) (fun y => hx (proj y)) a (U := U ∘ proj)
    fun y => hU (proj y)
  exact
  { exists_lift := fun hxa => ⟨_, _, _, _, isLift_ofSet (hs a) hxa, h1, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    map_mul := fun x p q => by
      obtain ⟨y, rfl⟩ : ∃ y : Cover I X, proj y = x := ⟨lift x, proj_lift x⟩
      exact h1.map_mul y p q
    re_eq_zero := fun x i => by
      obtain ⟨y, rfl⟩ : ∃ y : Cover I X, proj y = x := ⟨lift x, proj_lift x⟩
      exact h1.re_eq_zero y i }

end QuaternionBundle

end FurtherProofs.Orbifold

end
