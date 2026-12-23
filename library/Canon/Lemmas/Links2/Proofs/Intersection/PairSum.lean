/-
Signed numbers of pairs over parts of two surfaces are intersection numbers.
-/
import Canon.Lemmas.DiscEmbedding.Dual.PairSum
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Signed numbers of pairs over parts

The proofs about embedded discs count, with signs, the pairs of points over a part of each source.
Over open parts this is the intersection number of the restrictions.  When only finitely many pairs
have a sign, every two parts lie in open sets over which the same pairs are counted.

## Main results

* `Published2.Links.Intersection.pairSum_eq_intersectionNumber`: open parts.
* `Published2.Links.Intersection.exists_pairSum_eq_intersectionNumber`: all parts.
-/

open Set Function Module Manifold TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Intersection

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- The restriction of a map to an open subset has the same differential, whether it exists or
not. -/
theorem mfderiv_comp_opens_val (f : A → N) (X : Opens A) (a : X) :
    mfderiv IA IN (f ∘ Subtype.val) a = mfderiv IA IN f a := by
  by_cases hf : MDifferentiableAt IA IN f a
  · rw [mfderiv_comp a hf ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.comp_id _
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf]
    exact mfderiv_zero_of_not_mdifferentiableAt fun h => hf
      ((differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val f a).2 h)

variable [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] [IsManifold IA 1 A] [IsManifold IB 1 B]
  [IsManifold IN 1 N] (oA : Manifold.Orientation IA A) (oB : Manifold.Orientation IB B)
  (oN : Manifold.Orientation IN N) (f : A → N) (g : B → N)

/-- The signs of the pairs over open parts are those of the restricted maps. -/
theorem intersectionSign_opens (X : Opens A) (Y : Opens B) (a : X) (b : Y) :
    intersectionSign (oA.restrictOpens X) (oB.restrictOpens Y) oN (f ∘ Subtype.val)
      (g ∘ Subtype.val) a b = intersectionSign oA oB oN f g a b := by
  have h : sumDeriv IA IB IN (f ∘ Subtype.val) (g ∘ Subtype.val) a b =
      sumDeriv IA IB IN f g a b := by
    rw [sumDeriv, mfderiv_comp_opens_val, mfderiv_comp_opens_val]
    rfl
  classical
  by_cases h' : f a = g b ∧ Bijective (sumDeriv IA IB IN f g a b)
  · have h'' : (f ∘ Subtype.val) a = (g ∘ Subtype.val) b ∧
        Bijective (sumDeriv IA IB IN (f ∘ Subtype.val) (g ∘ Subtype.val) a b) :=
      ⟨h'.1, by rw [h]; exact h'.2⟩
    have he : LinearEquiv.ofBijective _ h''.2 = LinearEquiv.ofBijective _ h'.2 :=
      LinearEquiv.toLinearMap_injective h
    rw [intersectionSign, intersectionSign, dif_pos h', dif_pos h'']
    exact congrArg (fun e : (EA × EB) ≃ₗ[ℝ] EN => if _root_.Orientation.congr e
      (_root_.Orientation.prod (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)
        (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b)) =
      (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f a))
        then (1 : ℤ) else -1) he
  · rw [intersectionSign, intersectionSign, dif_neg h', dif_neg fun h'' => h' ⟨h''.1, h ▸ h''.2⟩]

/-- **Open parts.**  The signed number of the pairs over open parts of the sources is the
intersection number of the two restrictions. -/
theorem pairSum_eq_intersectionNumber (X : Opens A) (Y : Opens B) :
    DiscEmbedding.pairSum oA oB oN f g X Y = intersectionNumber (oA.restrictOpens X)
      (oB.restrictOpens Y) oN (f ∘ Subtype.val) (g ∘ Subtype.val) := by
  rw [intersectionNumber, ← finsum_mem_univ]
  have hbij : BijOn (fun p : X × Y => ((p.1 : A), (p.2 : B))) univ ((X : Set A) ×ˢ (Y : Set B)) :=
    ⟨fun p _ => ⟨p.1.2, p.2.2⟩, fun p _ q _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg (fun z : A × B => z.2) h)),
      fun p hp => ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩), trivial, rfl⟩⟩
  exact (finsum_mem_eq_of_bijOn _ hbij
    fun p _ => intersectionSign_opens oA oB oN f g X Y p.1 p.2).symm

/-- **All parts.**  When finitely many pairs have a sign, the signed number of the pairs over any
two parts of the sources is the intersection number of the restrictions to open sets about them. -/
theorem exists_pairSum_eq_intersectionNumber [T1Space A] [T1Space B]
    (hfin : {p : A × B | intersectionSign oA oB oN f g p.1 p.2 ≠ 0}.Finite) (X : Set A)
    (Y : Set B) : ∃ (U : Opens A) (V : Opens B), X ⊆ U ∧ Y ⊆ V ∧
      DiscEmbedding.pairSum oA oB oN f g X Y = intersectionNumber (oA.restrictOpens U)
        (oB.restrictOpens V) oN (f ∘ Subtype.val) (g ∘ Subtype.val) := by
  set P := {p : A × B | intersectionSign oA oB oN f g p.1 p.2 ≠ 0}
  refine ⟨⟨(Prod.fst '' P \ X)ᶜ, ((hfin.image _).sdiff.isClosed).isOpen_compl⟩,
    ⟨(Prod.snd '' P \ Y)ᶜ, ((hfin.image _).sdiff.isClosed).isOpen_compl⟩,
    fun a ha h => h.2 ha, fun b hb h => h.2 hb, ?_⟩
  rw [← pairSum_eq_intersectionNumber]
  refine finsum_mem_inter_support_eq' _ _ _ fun p hp => ?_
  have h1 : p.1 ∈ Prod.fst '' P := mem_image_of_mem _ hp
  have h2 : p.2 ∈ Prod.snd '' P := mem_image_of_mem _ hp
  simp [mem_prod, h1, h2]

end Published2.Links.Intersection
