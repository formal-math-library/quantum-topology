import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.DisjointUnion
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.RationalPoints
import Canon.MainEquivalence.AddedAutomorphisms

/-!
# Restrictions of crystals to unions, complements and sections of gerbes

The smooth charts of a sub-prestack are those of the prestack whose point lies in it.  So a crystal
on a union of sub-prestacks, as an ind-scheme is one of schemes and a variety one of its components,
is coconnective for the perverse t-structure exactly when its restrictions to the members are; and a
crystal is supported in a set exactly when its restriction to the complement is supported nowhere.

## Main results

* `LanglandsStatement.mem_perverseCoconnective_iff_of_union`: coconnective crystals on unions;
* `LanglandsStatement.isSupportedIn_iff_restrict`: supports;
* `LanglandsStatement.surjective_toWithAutomorphisms`: the dg points of a gerbe with a section.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry Prestack
open ClassicalPrestack (classicalPointAt deRhamMap dmodPullback toWithAutomorphisms
  withAutomorphisms)

variable {k : Type u} [Field k]

/-- The dg points of a prestack with added automorphisms are those of the prestack. -/
theorem surjective_toWithAutomorphisms {X : ClassicalPrestack k} (N : X.obj ⥤ GrpCat.{u}) :
    Function.Surjective ((dgPointsMap (deRhamMap (toWithAutomorphisms N))).app (op ⦋0⦌)) :=
  fun z =>
  let ⟨y, _, hy⟩ := Types.exists_of_isPullback
    ((ClassicalPrestack.isPullback_dgPointsMap_classicalPoints (toWithAutomorphisms N)).map
      ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))
    (ComposableArrows.mk₀ (classicalPointAt z).point) z (ComposableArrows.ext₀ rfl)
  ⟨y, hy⟩

/-- The value of a pullback of crystals is a line where the value at the image is one. -/
theorem valueIsLine_dmodPullback_iff [CharZero k] {X Y : ClassicalPrestack k}
    (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (F : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) :
    ValueIsLine X ((dmodPullback f).app _ F) y ↔
      ValueIsLine Y F ((dgPointsMap (deRhamMap f)).app _ y) := by
  have h := valueTuple_pullback (deRhamMap f) F y
  unfold ValueIsLine ValueVanishes
  rw [tupleOf_sectionValue_eq, tupleOf_sectionValue_eq, ← h]
  rfl

variable {X : ClassicalPrestack k}

/-- The points that avoid a set of rational points pass to targets. -/
theorem AvoidsPoints.of_hom {Z : Set X.obj} {a b : X.obj} (φ : a ⟶ b) (h : AvoidsPoints X a Z) :
    AvoidsPoints X b Z := fun c hc hk => ⟨fun ψ => (h c hc hk).false (φ ≫ ψ)⟩

variable [IsAlgClosed k]

section Charts

variable {P : ObjectProperty X.obj} {hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b} {d : ℕ}

/-- The smooth charts of a sub-prestack. -/
theorem isSmoothQuasiFiniteChart_restrictPointsι_iff
    (y : (dgPoints (X.restrictPoints P hP).deRham : SSet.{u + 1}) _⦋0⦌) :
    IsSmoothQuasiFiniteChart X d
        ((dgPointsMap (deRhamMap (X.restrictPointsι P hP))).app _ y) ↔
      IsSmoothQuasiFiniteChart (X.restrictPoints P hP) d y := by
  let a : P.FullSubcategory := deRhamPointObject (X.restrictPoints P hP) y
  let e (b : P.FullSubcategory) : {f : X.p.obj a.obj ⟶ X.p.obj b.obj //
      ∃ φ : a.obj ⟶ b.obj, X.p.map φ = f} ≃
        {f : X.p.obj a.obj ⟶ X.p.obj b.obj // ∃ φ : a ⟶ b, X.p.map φ.hom = f} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun ⟨φ, h⟩ => ⟨P.homMk φ, h⟩, fun ⟨φ, h⟩ => ⟨φ.hom, h⟩⟩
  refine and_congr_right fun _ => ⟨fun h b hb => (e b).finite_iff.1 (h b.obj hb),
    fun h b hb => ?_⟩
  by_cases hb' : P b
  · exact (e ⟨b, hb'⟩).finite_iff.2 (h ⟨b, hb'⟩ hb)
  · exact @Finite.of_subsingleton _ ⟨fun ⟨_, φ, _⟩ => (hb' (hP φ a.property)).elim⟩

/-- A chart whose point lies in a sub-prestack is a chart of it. -/
theorem exists_chart_restrictPoints {z : (dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : IsSmoothQuasiFiniteChart X d z) (h : P (deRhamPointObject X z)) :
    ∃ y, IsSmoothQuasiFiniteChart (X.restrictPoints P hP) d y ∧
      (dgPointsMap (deRhamMap (X.restrictPointsι P hP))).app _ y = z := by
  obtain ⟨y, rfl⟩ := (ClassicalPrestack.range_dgPointsMap_restrictPointsι P hP).ge _
    ((vertex_mem_fullSubcomplex_iff (P := {x | P (classicalPointAt x)}) z).2 h)
  exact ⟨y, (isSmoothQuasiFiniteChart_restrictPointsι_iff y).1 hz, rfl⟩

end Charts

variable [CharZero k] {F : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}

/-- **A crystal on a union is coconnective** exactly when its restrictions to the members are. -/
theorem mem_perverseCoconnective_iff_of_union {ι : Type*} {P : ι → ObjectProperty X.obj}
    (hP : ∀ i {a b : X.obj}, (a ⟶ b) → P i a → P i b)
    (h : ∀ a, IsDomain (X.p.obj a) → ∃ i, P i a) :
    F ∈ perverseCoconnective X ↔
      ∀ i, (dmodPullback (X.restrictPointsι (P i) (hP i))).app _ F ∈
        perverseCoconnective (X.restrictPoints (P i) (hP i)) := by
  refine ⟨fun hF i d y hy n hn => (valueVanishes_dmodPullback_iff _ F y n).2
    (hF d _ ((isSmoothQuasiFiniteChart_restrictPointsι_iff y).2 hy) n hn),
    fun hF d z hz n hn => ?_⟩
  have := hz.1.isDomain
  have := hz.1.smooth
  obtain ⟨i, hi⟩ := h _ (pointAlgebraEquiv X z).symm.toMulEquiv.isDomain
  obtain ⟨y, hy, rfl⟩ := exists_chart_restrictPoints (hP := hP i) hz hi
  exact (valueVanishes_dmodPullback_iff _ F y n).1 (hF i d y hy n hn)

/-- **A crystal is supported in a set** exactly when its restriction to the complement is supported
nowhere. -/
theorem isSupportedIn_iff_restrict {Z : Set X.obj} : IsSupportedIn X F Z ↔
    IsSupportedIn (X.restrictPoints (fun a => AvoidsPoints X a Z) .of_hom)
      ((dmodPullback (X.restrictPointsι _ _)).app _ F) ∅ := by
  refine ⟨fun h d y hy _ n => (valueVanishes_dmodPullback_iff _ F y n).2
    (h d _ ((isSmoothQuasiFiniteChart_restrictPointsι_iff y).2 hy)
      (deRhamPointObject (X.restrictPoints _ _) y).property n),
    fun h d z hz ha n => ?_⟩
  obtain ⟨y, hy, rfl⟩ := exists_chart_restrictPoints
    (P := fun a => AvoidsPoints X a Z) (hP := .of_hom) hz ha
  exact (valueVanishes_dmodPullback_iff _ F y n).1 (h d y hy (fun _ hb => hb.elim) n)

end LanglandsStatement

end
