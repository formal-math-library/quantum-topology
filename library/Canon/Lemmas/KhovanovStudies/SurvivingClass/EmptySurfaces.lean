/-
The part of a lasagna algebra that lives on empty links and surfaces without points.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.KhovanovStudies.SurvivingClass.ProductTheory
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The part on empty surfaces

Every lasagna algebra has a part on the empty link: its modules there, zero on every other link,
with the maps of the diagrams whose surface has no points and zero for the other diagrams.  It is
a lasagna algebra, since an insertion has a surface without points exactly if both diagrams do.

## Main definitions and results

* `KhovanovStudies.EmptySurfaces.part A K p`: the submodule in bidegree `p` on the link `K`.
* `KhovanovStudies.EmptySurfaces.restrict A`: the lasagna algebra.
* `KhovanovStudies.EmptySurfaces.coe_evaluate`: the value of a diagram.
-/

open scoped Manifold ContDiff DirectSum
open Lasagna

noncomputable section

namespace KhovanovStudies.EmptySurfaces

attribute [local instance] sumOrder optionOrder

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) {ι : Type} [Fintype ι]
  {L : ι → SphereLink} {T : SphereLink}

open Classical in
/-- All classes on links without points, and zero on the others. -/
def part (K : SphereLink) (p : ℤ × ℤ) : Submodule R (A.space K p) :=
  if K.carrier = ∅ then ⊤ else ⊥

/-- On links with points the part is zero. -/
theorem eq_zero_of_nonempty {K : SphereLink} {p : ℤ × ℤ} (hK : K.carrier ≠ ∅)
    (x : part A K p) : x = 0 :=
  Subtype.ext (by simpa [part, hK] using x.2)

/-- The links of a diagram whose surface has no points have none. -/
theorem carrier_eq_empty (D : Diagram L T) (h : D.surface.carrier = ∅) :
    T.carrier = ∅ ∧ ∀ i, (L i).carrier = ∅ := by
  refine ⟨?_, fun i => ?_⟩
  · have h1 := D.crosses_standard'.1
    rw [h, Set.empty_inter] at h1
    exact Set.image_eq_empty.1 h1.symm
  · have h1 := D.inter_image' i
    rw [h, Set.empty_inter] at h1
    exact Set.image_eq_empty.1 h1.symm

open Classical in
/-- The map of a diagram: that of the algebra if the surface has no points, and zero otherwise. -/
def value [LinearOrder ι] (D : Diagram L T) (d : ι → ℤ × ℤ) :
    MultilinearMap R (fun i => part A (L i) (d i)) (part A T (D.surface.degree N d)) :=
  if h : D.surface.carrier = ∅ then
    ((A.evaluate D d).compLinearMap fun i => (part A (L i) (d i)).subtype).codRestrict
      (part A T (D.surface.degree N d)) fun _ => by simp [part, (carrier_eq_empty D h).1]
  else 0

/-- The map on a surface without points. -/
theorem value_of_empty [LinearOrder ι] (D : Diagram L T) (h : D.surface.carrier = ∅)
    (d : ι → ℤ × ℤ) (v : ∀ i, part A (L i) (d i)) :
    (value A D d v : A.space T (D.surface.degree N d)) = A.evaluate D d fun i => v i := by
  rw [value, dif_pos h]
  rfl

/-- The map on a surface with points. -/
theorem value_of_nonempty [LinearOrder ι] (D : Diagram L T) (h : D.surface.carrier ≠ ∅)
    (d : ι → ℤ × ℤ) (v : ∀ i, part A (L i) (d i)) : value A D d v = 0 := by
  rw [value, dif_neg h]
  rfl

/-- Elements are equal in the sum of the part if they are in that of the algebra. -/
theorem of_eq_of_coe {K : SphereLink} {a b : ℤ × ℤ} {x : part A K a} {y : part A K b}
    (h : DirectSum.of (fun p => A.space K p) a x = DirectSum.of (fun p => A.space K p) b y) :
    DirectSum.of (fun p => part A K p) a x = DirectSum.of (fun p => part A K p) b y := by
  rcases eq_or_ne a b with rfl | hab
  · rw [Subtype.ext (DirectSum.of_injective (β := fun p => A.space K p) a h)]
  · obtain ⟨hx, hy⟩ := ProductTheory.eq_zero_of_of_eq (P := fun p => A.space K p) hab h
    rw [show x = 0 from Subtype.ext hx, show y = 0 from Subtype.ext hy, map_zero, map_zero]

/-- Elements equal in the sum of the part are equal in that of the algebra. -/
theorem coe_of_eq {K : SphereLink} {a b : ℤ × ℤ} {x : part A K a} {y : part A K b}
    (h : DirectSum.of (fun p => part A K p) a x = DirectSum.of (fun p => part A K p) b y) :
    DirectSum.of (fun p => A.space K p) a x = DirectSum.of (fun p => A.space K p) b y := by
  rcases eq_or_ne a b with rfl | hab
  · rw [DirectSum.of_injective (β := fun p => part A K p) a h]
  · obtain ⟨hx, hy⟩ := ProductTheory.eq_zero_of_of_eq (P := fun p => part A K p) hab h
    simp [hx, hy]

/-- A diffeomorphism that carries a link to another carries the part to the part. -/
theorem map_part {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {K K' : SphereLink} (hK : K.IsMappedTo g K') (p : ℤ × ℤ) :
    (part A K p).map (A.transport g hg K K' hK p : A.space K p →ₗ[R] A.space K' p) =
      part A K' p := by
  have e : K'.carrier = g '' K.carrier := by
    rw [OrientedFramedLink.carrier, OrientedFramedLink.carrier, ← hK.1, Set.image_image,
      Set.image_image]
    rfl
  by_cases h : K.carrier = ∅ <;> simp [part, e, h, Submodule.map_top]

/-- The part of a lasagna algebra on empty links and surfaces without points. -/
def restrict : Theory.{v} R N where
  space K p := ModuleCat.of R (part A K p)
  transport g hg K K' hK p :=
    (A.transport g hg K K' hK p).ofSubmodules _ _ (map_part A hg hK p)
  transport_refl' h K hK p x := Subtype.ext (A.transport_refl' h K hK p x)
  transport_trans' g g' hg hg' hgg' K K' K'' hK hK' hK'' p x :=
    Subtype.ext (A.transport_trans' g g' hg hg' hgg' K K' K'' hK hK' hK'' p x)
  evaluate D d := value A D d
  evaluate_isotopic' := by
    intro ι _ _ L T D D' h d v
    refine of_eq_of_coe A ?_
    have hc : D'.surface.carrier = ∅ ↔ D.surface.carrier = ∅ := by
      obtain ⟨-, F, H, -, -, -, hc, -⟩ := h
      rw [← hc, Set.image_eq_empty]
    by_cases hD : D.surface.carrier = ∅
    · rw [value_of_empty A D hD, value_of_empty A D' (hc.2 hD)]
      exact A.evaluate_isotopic' D D' h d _
    · rw [value_of_nonempty A D hD, value_of_nonempty A D' (mt hc.1 hD)]
      simp
  evaluate_natural' := by
    intro ι ι' _ _ _ _ L L' T T' D D' f e g g₀ hG hf hball hfg hg₀ hT d d' v v' h
    refine Eq.trans ?_ (map_zsmul _ _ _)
    refine of_eq_of_coe A ?_
    by_cases hD : D.surface.carrier = ∅
    · have hD' : D'.surface.carrier = ∅ := by rw [← hG.1, hD, Set.image_empty]
      rw [value_of_empty A D' hD']
      refine (A.evaluate_natural' D D' f e g g₀ hG hf hball hfg hg₀ hT d d' (fun i => (v i).1)
        (fun i => (v' i).1) fun i => coe_of_eq A (h i)).trans ?_
      rw [← map_zsmul, Submodule.coe_smul_of_tower]
      refine congrArg _ (congrArg _ ?_)
      exact congrArg (A.transport g₀ hg₀ T T' hT _) (value_of_empty A D hD d v).symm
    · have hD' : D'.surface.carrier ≠ ∅ := by rw [← hG.1]; simpa using hD
      rw [value_of_nonempty A D' hD', value_of_nonempty A D hD]
      simp
  evaluate_radial' := by
    intro K D hD p x
    refine of_eq_of_coe A ?_
    by_cases hK : K.carrier = ∅
    · have hc : D.surface.carrier = ∅ := by
        obtain ⟨r, -, -, -, hc, -⟩ := hD
        simp [hc, hK]
      rw [value_of_empty A D hc]
      exact A.evaluate_radial' D hD p x
    · obtain rfl := eq_zero_of_nonempty A hK x
      rw [value_of_nonempty A D fun h => hK (carrier_eq_empty D h).1]
      simp
  evaluate_comp' := by
    intro ι₁ ι₂ _ _ _ _ L₁ L₂ K T D₁ D₂ D hI d₁ d₂ v₁ v₂
    refine of_eq_of_coe A ?_
    by_cases hD : D.surface.carrier = ∅
    · have h2 : D₂.surface.carrier = ∅ ∧ (D₂.ball none).toFun '' D₁.surface.carrier = ∅ := by
        simpa [hI.2.2.1] using hD
      rw [value_of_empty A D hD, value_of_empty A D₂ h2.1]
      refine Eq.trans ?_ ((A.evaluate_comp' D₁ D₂ D hI d₁ d₂ (fun i => (v₁ i).1)
        fun i => (v₂ i).1).trans ?_)
      · refine congrArg _ (congrArg (A.evaluate D _) (funext fun i => ?_))
        rcases i with i | i <;> rfl
      · refine congrArg _ (congrArg (A.evaluate D₂ _) (funext fun i => ?_))
        rcases i with _ | i
        · exact (value_of_empty A D₁ (Set.image_eq_empty.1 h2.2) d₁ v₁).symm
        · rfl
    · rw [value_of_nonempty A D hD]
      by_cases h2 : D₂.surface.carrier = ∅
      · have h1 : D₁.surface.carrier ≠ ∅ := fun h1 => hD (by simp [hI.2.2.1, h1, h2])
        rw [(value A D₂ _).map_coord_zero none (value_of_nonempty A D₁ h1 d₁ v₁)]
        simp
      · rw [value_of_nonempty A D₂ h2]
        simp

/-- The value of a diagram without surface is that in the algebra. -/
theorem coe_evaluate [LinearOrder ι] (D : Diagram L T) (h : D.surface.carrier = ∅)
    (d : ι → ℤ × ℤ) (v : ∀ i, part A (L i) (d i)) :
    (show part A T (D.surface.degree N d) from (restrict A).evaluate D d v).1 =
      A.evaluate D d fun i => v i :=
  value_of_empty A D h d v

end KhovanovStudies.EmptySurfaces

end
