/-
The annular Bar-Natan category and the dotted Temperley–Lieb category.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Decomposition
import Canon.Lemmas.FurtherNotions.AnnularCobordism.GenFunctor
import Canon.Lemmas.FurtherNotions.AnnularCobordism.MatEquivalence

/-!
# The annular Bar-Natan category is the Bar-Natan category of the annulus

`AnnularBarNatan k` consists of formal sums of tensor powers of one object of the dotted
Temperley–Lieb category.  It is equivalent to the category of formal sums of shifted curves in the
annulus, whose morphisms are the linear combinations of dotted surfaces in the thickened annulus
modulo the relations of Bar-Natan.

## Main results

* `FurtherNotions.AnnularCobordism.nonempty_iso_biprod_of_circle`: the removal of a circle.
* `FurtherNotions.AnnularCobordism.exists_equivalence`: the equivalence.
-/

open Set TopologicalSpace CategoryTheory Limits FoamCat

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

section DirectSum

variable {M : Opens ℂ} {k : Type*} [CommRing k] {C D : Curve M}

/-- A direct sum of curves is one of curves with shifts. -/
theorem exists_of_isDirectSum {J : Type*} [Fintype J] {C : J → Curve M} {s : J → ℤ}
    (h : IsDirectSum k C s D) (t : ℤ) :
    ∃ (i : ∀ a, (⟨C a, t + s a⟩ : ShiftedCurve k M) ⟶ ⟨D, t⟩)
      (p : ∀ a, (⟨D, t⟩ : ShiftedCurve k M) ⟶ ⟨C a, t + s a⟩),
      (∀ a, i a ≫ p a = 𝟙 _) ∧ (∀ a b, a ≠ b → i a ≫ p b = 0) ∧ ∑ a, p a ≫ i a = 𝟙 _ := by
  obtain ⟨W, V, h1, h2, h3, h4⟩ := h
  refine ⟨fun a => ShiftedCurve.ofSurface (W a) (by simp [h4]),
    fun a => ShiftedCurve.ofSurface (V a) (by simp [h4]), fun a => Subtype.ext ?_,
    fun a b hab => Subtype.ext ?_, Subtype.ext ?_⟩
  · exact (comp_cls _ _).trans (h1 a)
  · exact (comp_cls _ _).trans (h2 a b hab)
  · refine (AddSubmonoidClass.coe_finsetSum _ _).trans (Eq.trans ?_ h3)
    exact Finset.sum_congr rfl fun a _ => comp_cls _ _

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- **Circle removal.**  A curve `D` with a circle that bounds a disc away from the rest `C` is
isomorphic to the direct sum of two copies of `C`, shifted by `1` and by `-1`. -/
theorem nonempty_iso_biprod_of_circle [Nontrivial k] {p : ℂ} {r : ℝ} (hr : 0 < r)
    (hM : Metric.closedBall p (2 * r) ⊆ M) (hC : Disjoint (Metric.closedBall p (2 * r)) C.carrier)
    (hD : D.carrier = C.carrier ∪ Metric.sphere p r) (t : ℤ) :
    Nonempty ((Mat_.embedding (ShiftedCurve k M)).obj ⟨D, t⟩ ≅
      (Mat_.embedding _).obj ⟨C, t + 1⟩ ⊞ (Mat_.embedding _).obj ⟨C, t - 1⟩) := by
  obtain ⟨i, p, h1, h2, h3⟩ := exists_of_isDirectSum (isDirectSum_of_circle (k := k) hr hM hC hD) t
  let E := Mat_.embedding (ShiftedCurve k M)
  let b : BinaryBicone (E.obj ⟨C, t + 1⟩) (E.obj ⟨C, t - 1⟩) :=
    { pt := E.obj ⟨D, t⟩
      fst := E.map (p true)
      snd := E.map (p false)
      inl := E.map (i true)
      inr := E.map (i false)
      inl_fst := (E.map_comp _ _).symm.trans ((congrArg E.map (h1 true)).trans (E.map_id _))
      inl_snd := (E.map_comp _ _).symm.trans (congrArg E.map (h2 true false (by simp)))
      inr_fst := (E.map_comp _ _).symm.trans (congrArg E.map (h2 false true (by simp)))
      inr_snd := (E.map_comp _ _).symm.trans ((congrArg E.map (h1 false)).trans (E.map_id _)) }
  refine ⟨biprod.uniqueUpToIso _ _ (b := b) (isBinaryBilimitOfTotal b ?_)⟩
  rw [Fintype.sum_bool] at h3
  have h4 := congrArg E.map h3
  rw [E.map_add, E.map_comp, E.map_comp, E.map_id] at h4
  exact h4

end DirectSum

/-- A fully faithful functor that takes tensor powers to concentric circles is an equivalence on
formal sums, as every curve is a direct sum of concentric circles. -/
theorem isEquivalence_of_obj {k : Type} [CommRing k] [Nontrivial k]
    (T : ShiftedDottedTL k ⥤ ShiftedCurve k annulus) [T.Additive] [T.Full] [T.Faithful]
    (hT : ∀ t n, T.obj (ShiftedDottedTL.obj k t n) = ⟨roundCurve n, t⟩) :
    T.mapMat_.IsEquivalence := by
  refine isEquivalence_mapMat T fun Y => ?_
  obtain ⟨J, _, n, s, h⟩ := exists_isDirectSum_roundCurve (k := k) Y.curve
  obtain ⟨i, p, h1, h2, h3⟩ := exists_of_isDirectSum h Y.shift
  refine ⟨⟨J, fun a => ShiftedDottedTL.obj k (Y.shift + s a) (n a)⟩,
    fun a => eqToHom (hT _ _) ≫ i a,
    fun a => p a ≫ eqToHom (hT _ _).symm, fun a => ?_, fun a b hab => ?_, ?_⟩
  · simp [reassoc_of% (h1 a)]
  · simp [reassoc_of% (h2 a b hab)]
  · simpa using h3

attribute [local instance] Mat_.entrywiseLinear

/-- **The annular Bar-Natan category is the Bar-Natan category of the annulus.**  Over a field of
characteristic zero, `AnnularBarNatan k` is equivalent, as a linear category with shifts, to the
category of formal sums of shifted curves in the annulus and dotted surfaces modulo the relations of
Bar-Natan.  The equivalence rotates diagrams around the hole: the object `q^t cⁿ` goes to `n`
concentric circles with the shift `t`, and the dot, the cup and the cap go to their surfaces of
revolution. -/
theorem exists_equivalence (k : Type) [Field k] [CharZero k] :
    ∃ (E : AnnularBarNatan k ≌ Mat_ (ShiftedCurve k annulus))
      (i : ∀ (t : ℤ) (n : ℕ), E.functor.obj ((Mat_.embedding _).obj (ShiftedDottedTL.obj k t n)) ≅
        (Mat_.embedding _).obj ⟨roundCurve n, t⟩),
      E.functor.Additive ∧ E.functor.Linear k ∧
        (∀ s : ℤ, Nonempty ((AnnularBarNatan k).str.2.2.2 s ⋙ E.functor ≅
          E.functor ⋙ (ShiftedCurve.translation s).mapMat_)) ∧
        ∀ {n m : ℕ} {t s : ℤ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
          (hm : a + g.cod + b = m) (hd : g.degree = t - s),
          E.functor.map ((Mat_.embedding _).map (ShiftedDottedTL.gen g a b hn hm hd)) ≫
              (i s m).hom =
            (i t n).hom ≫ (Mat_.embedding _).map (ShiftedCurve.ofSurface
              (genSurface g a b hn hm) ((degree_genSurface g a b hn hm).trans hd)) := by
  obtain ⟨F, hid, hcomp, hgen, hbij, hdeg⟩ := exists_homs k
  have := faithful_functorOfHoms (hid := hid) (hcomp := hcomp) fun n m => (hbij n m).1
  have := full_functorOfHoms (hid := hid) (hcomp := hcomp) fun n m => (hbij n m).2
  let T : ShiftedDottedTL k ⥤ ShiftedCurve k annulus :=
    ShiftedCurve.ofGraded (functorOfHoms F hid hcomp) (functorOfHoms_mem_degreePart_iff hdeg).2
  have : T.Additive := inferInstanceAs (ShiftedCurve.ofGraded _ _).Additive
  have : T.Faithful := inferInstanceAs (ShiftedCurve.ofGraded _ _).Faithful
  have : T.Full := ShiftedCurve.full_ofGraded
    (hΦ := (functorOfHoms_mem_degreePart_iff hdeg).2) (functorOfHoms_mem_degreePart_iff hdeg).1
  have hT : ∀ t n, T.obj (ShiftedDottedTL.obj k t n) = ⟨roundCurve n, t⟩ := fun t n =>
    congrArg (fun n => (⟨roundCurve n, t⟩ : ShiftedCurve k annulus)) List.length_replicate
  have := isEquivalence_of_obj T hT
  refine ⟨T.mapMat_.asEquivalence, fun t n => (Mat_.embedding _).mapIso (eqToIso (hT t n)),
    inferInstanceAs T.mapMat_.Additive,
    ⟨fun f c => Mat_.hom_ext _ _ fun i j => Subtype.ext ((functorOfHoms F hid hcomp).map_smul c _)⟩,
    fun s => ⟨ShiftedCurve.translationIso s⟩, fun {n m t s} g a b hn hm hd => ?_⟩
  have h1 : T.map (ShiftedDottedTL.gen g a b hn hm hd) ≫ eqToHom (hT s m) =
      eqToHom (hT t n) ≫ ShiftedCurve.ofSurface (genSurface g a b hn hm)
        ((degree_genSurface g a b hn hm).trans hd) := by
    refine (mk_comp_eqToHom (F := F) List.length_replicate List.length_replicate
      (DottedTL.gen g a b hn hm) _ (hdeg.2 (hd ▸ DottedTL.gen_mem_deg k g a b hn hm))).trans ?_
    exact congrArg _ (Subtype.ext (hgen g a b hn hm))
  have h2 := congrArg (Mat_.embedding (ShiftedCurve k annulus)).map h1
  rw [Functor.map_comp, Functor.map_comp] at h2
  exact h2

end FurtherNotions.AnnularCobordism
