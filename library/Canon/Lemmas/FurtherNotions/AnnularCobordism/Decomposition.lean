/-
Every curve of the annulus is a sum of concentric circles.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.CircleRemoval
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Degree
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Pictures
import Canon.Lemmas.FurtherNotions.AnnularCobordism.RoundCurve
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Trace

/-!
# Curves of the annulus as sums of concentric circles

In the Bar-Natan category of the annulus every curve is a finite direct sum of families of
concentric circles around the origin, with grading shifts: circles that bound discs are removed one
by one, and the other ones are made round by an isotopy.

## Main definitions

* `FurtherNotions.AnnularCobordism.IsDirectSum`: direct sums with grading shifts.

## Main results

* `FurtherNotions.AnnularCobordism.exists_isDirectSum_roundCurve`: the decomposition of a curve.
-/

open Set TopologicalSpace Function Manifold AlgebraicTopology
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

variable {M : Opens ℂ} {C D : Curve M} {k : Type*} [CommRing k]

variable (k) in
/-- The curve `D` is the direct sum of the shifted curves `q^(s a) C a`: the inclusions and the
projections are classes of dotted surfaces of the degrees `s a` and `-s a`. -/
def IsDirectSum {J : Type*} [Fintype J] (C : J → Curve M) (s : J → ℤ) (D : Curve M) : Prop :=
  ∃ (W : ∀ a, DottedSurface (C a) D) (V : ∀ a, DottedSurface D (C a)),
    (∀ a, cls k ((W a).stack (V a)) = cls k (cylinder (C a))) ∧
    (∀ a b, a ≠ b → cls k ((W a).stack (V b)) = 0) ∧
    ∑ a, cls k ((V a).stack (W a)) = cls k (cylinder D) ∧
    ∀ a, (W a).degree = s a ∧ (V a).degree = -s a

/-- Every curve is the direct sum of itself alone, without a shift. -/
theorem IsDirectSum.refl (C : Curve M) : IsDirectSum k (fun _ : Unit => C) 0 C :=
  ⟨fun _ => cylinder C, fun _ => cylinder C, fun _ => cls_cylinder_stack _,
    fun a b h => (h (Subsingleton.elim a b)).elim, by simp [cls_cylinder_stack], fun _ => by simp⟩

/-- A direct sum of direct sums is a direct sum. -/
theorem IsDirectSum.trans {J : Type*} [Fintype J] {L : J → Type*} [∀ a, Fintype (L a)]
    {C : ∀ a, L a → Curve M} {s : ∀ a, L a → ℤ} {D : J → Curve M} {t : J → ℤ} {E : Curve M}
    (h : ∀ a, IsDirectSum k (C a) (s a) (D a)) (hE : IsDirectSum k D t E) :
    IsDirectSum k (fun i : Σ a, L a => C i.1 i.2) (fun i => s i.1 i.2 + t i.1) E := by
  choose W V h1 h2 h3 h4 using h
  obtain ⟨W', V', h1', h2', h3', h4'⟩ := hE
  have key : ∀ (i j : Σ a, L a),
      cls k (((W i.1 i.2).stack (W' i.1)).stack ((V' j.1).stack (V j.1 j.2))) =
        comp _ _ _ (cls k (W i.1 i.2))
          (comp _ _ _ (cls k ((W' i.1).stack (V' j.1))) (cls k (V j.1 j.2))) :=
    fun i j => by
      rw [← comp_cls, ← comp_cls, ← comp_cls, ← comp_cls, comp_assoc, comp_assoc]
  refine ⟨fun i => (W i.1 i.2).stack (W' i.1), fun i => (V' i.1).stack (V i.1 i.2), fun i => ?_,
    fun i j hij => ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [key, h1', comp_cls, cls_cylinder_stack, comp_cls, h1]
  · rw [key]
    obtain ⟨a, l⟩ := i
    obtain ⟨b, m⟩ := j
    by_cases hab : a = b
    · subst hab
      rw [h1', comp_cls, cls_cylinder_stack, comp_cls, h2 a l m fun h => hij (h ▸ rfl)]
    · rw [h2' a b hab, map_zero, LinearMap.zero_apply, map_zero]
  · have h5 : ∀ a l, cls k (((V' a).stack (V a l)).stack ((W a l).stack (W' a))) =
        comp _ _ _ (cls k (V' a)) (comp _ _ _ (cls k ((V a l).stack (W a l))) (cls k (W' a))) :=
      fun a l => by rw [← comp_cls, ← comp_cls, ← comp_cls, ← comp_cls, comp_assoc, comp_assoc]
    simp only [Fintype.sum_sigma, h5]
    rw [← h3']
    refine Finset.sum_congr rfl fun a _ => ?_
    have h6 := map_sum (comp E (D a) E (cls k (V' a)) ∘ₗ (comp (D a) (D a) E).flip (cls k (W' a)))
      (fun l => cls k ((V a l).stack (W a l))) Finset.univ
    rw [h3] at h6
    refine h6.symm.trans ?_
    rw [LinearMap.comp_apply, LinearMap.flip_apply, comp_cls, cls_cylinder_stack, comp_cls]
  · rw [degree_stack, (h4 _ _).1, (h4' _).1]
  · rw [degree_stack, (h4 _ _).2, (h4' _).2, neg_add, add_comm]

/-- Two dotted surfaces whose difference is one of the relations have the same class. -/
theorem cls_eq_of_relation {W V : DottedSurface C D} (h : Relation k (.single W 1 - .single V 1)) :
    cls k W = cls k V := by
  simpa [sub_eq_zero] using linearCombination_cls_eq_zero (k := k) h

/-- Isotopic curves are isomorphic. -/
theorem isDirectSum_of_isotopy [Nontrivial k] {Θ : ℝ → ℂ → ℂ} (hΘ : IsSupportedFamily M Θ)
    (h : Θ 1 '' D.carrier = C.carrier) : ∃ s, IsDirectSum k (fun _ : Unit => D) s C := by
  obtain ⟨W, V, -, -, -, -, h1, h2⟩ := exists_trace (k := k) hΘ h
  refine ⟨fun _ => V.degree, fun _ => V, fun _ => W, fun _ => cls_eq_of_relation h2,
    fun a b h => (h (Subsingleton.elim a b)).elim, by simp [cls_eq_of_relation h1],
    fun _ => ⟨rfl, ?_⟩⟩
  have := degree_eq_of_relation h1
  rw [degree_stack, degree_cylinder] at this
  linarith

/-- **Circle removal.**  A curve with a circle that bounds a disc away from the rest `C` is the
direct sum of `q^(-1) C` and `q C`. -/
theorem isDirectSum_of_circle [Nontrivial k] {p : ℂ} {r : ℝ} (hr : 0 < r)
    (hM : Metric.closedBall p (2 * r) ⊆ M) (hC : Disjoint (Metric.closedBall p (2 * r)) C.carrier)
    (hD : D.carrier = C.carrier ∪ Metric.sphere p r) :
    IsDirectSum k (fun _ : Bool => C) (fun i => if i then 1 else -1) D := by
  obtain ⟨d, b, h1, h2, h3⟩ := exists_birth_death (k := k) hr hM hC hD
  have h4 : ∀ i, Relation k (.single ((b i).stack (d !i)) 1 - .single (cylinder C) 1) := fun i => by
    simpa using h2 i (!i)
  have hχ : ∀ i j, eulerCharacteristic (b i).carrier = eulerCharacteristic (d j).carrier :=
    fun i j => eulerCharacteristic_eq_of_homeomorph (h3 i j).1.some
  have h5 := degree_eq_of_relation (h4 true)
  rw [degree_stack, degree_cylinder, degree, degree, (h3 true true).2.1, (h3 true !true).2.2,
    ← hχ true] at h5
  refine ⟨b, fun i => d !i, fun i => cls_eq_of_relation (h4 i), fun i j hij => ?_, ?_,
    fun i => ⟨?_, ?_⟩⟩
  · have h6 := linearCombination_cls_eq_zero (h2 i !j)
    have : i = !j := by
      revert hij
      cases i <;> cases j <;> simp
    simpa [this] using h6
  · simpa [add_comm] using h1
  · rw [degree, (h3 i true).2.1, hχ i true, ← hχ true]
    cases i <;> simp at h5 ⊢ <;> linarith
  · rw [degree, (h3 true !i).2.2, ← hχ true]
    cases i <;> simp at h5 ⊢ <;> linarith

/-- The curve moved by an isotopy. -/
def Curve.move (C : Curve M) {Θ : ℝ → ℂ → ℂ} (hΘ : IsSupportedFamily M Θ) : Curve M where
  carrier := Θ 1 '' C.carrier
  isCompact := C.isCompact.image (hΘ.contDiff 1).continuous
  subset := image_subset_iff.2 fun z hz => hΘ.mapsTo 1 (C.subset hz)
  isCurveAt := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e, he, h1, h2⟩ := exists_homeomorph hΘ 1
    exact he ▸ FurtherTheory.CurveFloer.isCurveAt_image (C.isCurveAt p hp) e
      (.of_forall fun x => ⟨h1.contDiffAt, h2.contDiffAt⟩)

/-- **Every curve of the annulus is a finite direct sum of concentric circles.** -/
theorem exists_isDirectSum_roundCurve [Nontrivial k] (D : Curve annulus) :
    ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (s : J → ℤ),
      IsDirectSum k (fun a => roundCurve (n a)) s D := by
  refine curve_induction (P := fun X => ∀ D : Curve annulus, D.carrier = X →
    ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (s : J → ℤ),
      IsDirectSum k (fun a => roundCurve (n a)) s D)
    (fun n D hD => ?_) (fun X p r hX hXs hr h0 ih D hD => ?_) (fun X Θ hΘ ih D hD => ?_)
    D.isCompact D.isCurveAt (fun h => D.subset h rfl) D rfl
  · obtain rfl : D = roundCurve n := Curve.ext hD
    exact ⟨Unit, inferInstance, fun _ => n, 0, .refl _⟩
  · rw [disjoint_insert_right] at h0
    let C : Curve annulus := ⟨X, hX, (subset_union_left.trans hD.superset).trans D.subset, hXs⟩
    obtain ⟨J, _, n, s, h⟩ := ih C rfl
    exact ⟨Σ _ : Bool, J, inferInstance, fun i => n i.2, _, .trans (fun _ => h)
      (isDirectSum_of_circle hr (fun z hz h => h0.1 (h ▸ hz)) h0.2 hD)⟩
  · obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    have hΘM : IsSupportedFamily (annulus : Set ℂ) Θ := hΘ
    let C : Curve annulus := D.move (M := annulus) hΘ'
    have hC : C.carrier = X := by
      show Θ' 1 '' D.carrier = X
      rw [hD, ← image_comp, show Θ' 1 ∘ Θ 1 = id from funext fun z => (hinv 1 z).1, image_id]
    obtain ⟨J, _, n, s, h⟩ := ih C hC
    obtain ⟨t, ht⟩ := isDirectSum_of_isotopy (k := k) (C := D) (D := C) hΘM (by rw [hC, hD])
    exact ⟨Σ _ : Unit, J, inferInstance, fun i => n i.2, _, .trans (fun _ => h) ht⟩

end FurtherNotions.AnnularCobordism
