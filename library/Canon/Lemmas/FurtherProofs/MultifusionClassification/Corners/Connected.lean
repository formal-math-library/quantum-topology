/-
The units generate the diagonal corners of a multifusion 2-category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.LinearSection
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.MonoidalLift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Scalars
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Split
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.EndUnit
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Even

/-!
# The units generate the diagonal corners

An idempotent `e i` of the identity of the unit of a multifusion 2-category acts from the left and
from the right on the identity of an object `x`, and `x` lies in the corner `i i` if both actions
agree.  Every central endomorphism is a sum of the unit and of odd lines if the centre is that of
super vector spaces, so 2-morphisms from it to the identity act alike from both sides of `x`, up to
`e i`.  Hence the component of the unit contains `x`, up to `e i`.

* `FurtherProofs.MultifusionClassification.Framed.IsSplit.detectedByUnit`: 1-morphisms to objects
  of the corner `i i` are detected by the unit.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat TensorCat

namespace FurtherProofs.MultifusionClassification

section

variable {k : Type u} [Field k] {D : LinearGrayCat.{u, u} k (Fin 1)}
  {e : 𝟙 (D.unit 0) ⟶ 𝟙 (D.unit 0)} {x : D.hom 0 0}

variable (e x) in
/-- A 2-morphism from a central endomorphism to the identity acts alike from both sides of `x`, up
to `e`. -/
def ActsAlike (z : D.CentralEnd) : Prop :=
  ∀ f : z.app 0 ⟶ 𝟙 (D.unit 0), value z f x ≫ scalar D e x =
    (D.actRight x).map f ≫ eqToHom (actRight_obj_id x) ≫ scalar D e x

/-- Summands that act alike add up to a central endomorphism that acts alike. -/
theorem ActsAlike.of_sum {m : ℕ} {z : D.CentralEnd} {z' : Fin m → D.CentralEnd}
    (p : ∀ t, z ⟶ z' t) (q : ∀ t, z' t ⟶ z) (h : ∑ t, (p t).app 0 ≫ (q t).app 0 = 𝟙 _)
    (hz : ∀ t, ActsAlike e x (z' t)) : ActsAlike e x z := fun f => by
  have h1 : ∑ t, (D.actRight x).map ((p t).app 0) ≫ (D.actRight x).map ((q t).app 0) = 𝟙 _ := by
    rw [← (D.actRight x).map_id, ← h, Functor.map_sum]
    simp
  rw [← Category.id_comp (value z f x ≫ _), ← Category.id_comp ((D.actRight x).map f ≫ _), ← h1,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h2 := hz t ((q t).app 0 ≫ f)
  rw [← map_value, Functor.map_comp, Category.assoc, Category.assoc] at h2
  rw [Category.assoc, Category.assoc, h2]

/-- A central endomorphism without 2-morphisms to the identity acts alike. -/
theorem ActsAlike.of_eq_zero {z : D.CentralEnd} (h : ∀ f : z.app 0 ⟶ 𝟙 (D.unit 0), f = 0) :
    ActsAlike e x z := fun f => by
  rw [h f]
  simp [value]

/-- Acting alike is invariant under isomorphisms. -/
theorem ActsAlike.of_iso {z z' : D.CentralEnd} (h : ActsAlike e x z) (g : z ≅ z') :
    ActsAlike e x z' :=
  .of_sum (m := 1) (fun _ => g.inv) (fun _ => g.hom) ((Fin.sum_univ_one _).trans
    (congrArg (LinearGrayCat.CentralEnd.Hom.app · 0) g.inv_hom_id)) fun _ => h

/-- The identity central endomorphism acts alike on an object where `e` does, if `e` is minimal. -/
theorem actsAlike_unit (he : ∀ a, ∃ c : k, e ≫ a = c • e) (hx : scalar D e x = coscalar D e x) :
    ActsAlike e x (CentralEnd.unit D) := by
  intro (a : 𝟙 (D.unit 0) ⟶ 𝟙 (D.unit 0))
  obtain ⟨c, hc⟩ := he a
  have h : e ≫ a = a ≫ e := TensorCat.unit_end_comm (C := D.EndUnit 0) e a
  have h1 : coscalar D a x ≫ scalar D e x = scalar D a x ≫ scalar D e x := by
    rw [hx, ← coscalar_comp, ← h, hc, coscalar_smul, ← hx, ← scalar_smul, ← hc, h, scalar_comp]
  have h2 : value (CentralEnd.unit D) a x = eqToHom (actRight_obj_id x) ≫ coscalar D a x := by
    simp [value, coscalar, CentralEnd.unit]
  have h3 : (eqToHom (actRight_obj_id x) ≫ coscalar D a x) ≫ scalar D e x =
      (D.actRight x).map a ≫ eqToHom (actRight_obj_id x) ≫ scalar D e x := by
    rw [Category.assoc, h1, scalar]
    simp
  exact (congrArg (· ≫ scalar D e x) h2).trans h3

open MonoidalCategory in
/-- **Values of 2-morphisms to the identity**, on an object where `e` acts alike from both sides. -/
theorem actsAlike_obj [IsAlgClosed k] [CharZero k] (J : D.CentralFunctor (SuperVec k).1)
    [IsMultifusion k (D.EndUnit 0)] (he : ∀ a, ∃ c : k, e ≫ a = c • e)
    (hx : scalar D e x = coscalar D e x) (V : (SuperVec k).1) : ActsAlike e x (J.obj V) := by
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have := (J.linear 0).1
  have : Limits.HasKernels (SuperVec k).1 := IsLocallyFinite.hasKernels k _
  obtain ⟨m, s, i, p, hsum⟩ := exists_simpleClass_decomposition k V
  refine .of_sum (fun t => J.lift.map (p t)) (fun t => J.lift.map (i t)) ?_ fun t => ?_
  · change ∑ t, (J.fn 0).map (p t) ≫ (J.fn 0).map (i t) = 𝟙 _
    simp only [← Functor.map_comp, ← Functor.map_sum, hsum]
    exact (J.fn 0).map_id V
  · have : Simple (s t).out := inferInstance
    obtain ⟨⟨φ⟩⟩ | hβ := braiding_of_simple k (s t).out
    · exact (actsAlike_unit he hx).of_iso
        (Functor.Monoidal.εIso J.lift ≪≫ J.lift.mapIso φ.symm)
    · refine .of_eq_zero fun f => eq_zero_of_braiding k (D := D.EndUnit 0) two_ne_zero ?_ f
      have h : (β_ ((J.fn 0).obj (s t).out) ((J.fn 0).obj (s t).out)).hom = -𝟙 _ := by
        rw [← cancel_mono (Functor.LaxMonoidal.μ (J.fn 0) _ _), ← Functor.LaxBraided.braided, hβ,
          (J.fn 0).map_neg, (J.fn 0).map_id]
        simp
      exact h

/-- **The component of the unit contains the objects on which `e` acts alike from both sides.** -/
theorem component_comp_scalar [IsAlgClosed k] [CharZero k] (hD : D.IsMultifusion)
    {J : D.CentralFunctor (SuperVec k).1} (hJ : J.lift.IsEquivalence)
    (he : ∀ a, ∃ c : k, e ≫ a = c • e) (hx : scalar D e x = coscalar D e x) :
    (exists_component hD.isFiniteSemisimpleTwoCategory (D.unit 0) x).choose ≫ scalar D e x =
      scalar D e x := by
  have := isMultifusion_endUnit hD
  obtain ⟨A, c, -, hu⟩ := exists_cofree (D := D) (𝟙 (D.unit 0))
    (fun i j => by
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      exact hD.isFiniteSemisimpleTwoCategory) hD.hasDuals
  obtain ⟨s, hsc, hs⟩ := exists_section (hu 0) hD.isFiniteSemisimpleTwoCategory
  have h := (actsAlike_obj J he hx (J.lift.objPreimage A)).of_iso (J.lift.objObjPreimageIso A) c
  have h1 := congrArg ((D.actRight x).map s ≫ ·) h
  rw [← Category.assoc, hs, ← Functor.map_comp_assoc, hsc] at h1
  exact (cancel_epi _).1 (by simpa using h1)

/-- **The unit detects 1-morphisms to the objects on which `e` acts alike from both sides**, up to
`e`. -/
theorem scaled_eq_zero_of_unit [IsAlgClosed k] [CharZero k] (hD : D.IsMultifusion)
    {J : D.CentralFunctor (SuperVec k).1} (hJ : J.lift.IsEquivalence) (he' : e ≫ e = e)
    (he : ∀ a, ∃ c : k, e ≫ a = c • e) (hx : scalar D e x = coscalar D e x) {y : D.hom 0 0}
    {h : y ⟶ x} (hh : ∀ f : x ⟶ D.unit 0, scaled D e (h ≫ f) = 0) : scaled D e h = 0 := by
  obtain ⟨-, -, -, h1⟩ :=
    (exists_component hD.isFiniteSemisimpleTwoCategory (D.unit 0) x).choose_spec
  have h2 := congrArg (· ≫ h ◁ scalar D e x) (h1 (scaled D e h) fun f => by
    rw [← scaled_whiskerRight, hh])
  rw [Category.assoc, ← whiskerLeft_comp, component_comp_scalar hD hJ he hx, Limits.zero_comp] at h2
  rw [← scaled_comp_self D he']
  conv_lhs => rhs; rw [scaled_eq]
  rw [rightUnitor_inv_naturality_assoc, reassoc_of% h2, Limits.zero_comp, Limits.comp_zero]

end

section

variable {k : Type w} [Field k] {ι : Type} {C : LinearGrayCat.{w, u} k (Fin 1)}
  {e : ι → (𝟙 (C.unit 0) ⟶ 𝟙 (C.unit 0))} {i j : ι}

/-- A 1-morphism of a corner is zero if the endomorphism kills it. -/
theorem isZero_corner_iff {x y : (cornerPart C e).hom i j} (f : x.1 ⟶ y.1) :
    Limits.IsZero (((cornerPart C e).ideal i j).of (x := x) (y := y) f) ↔ scaled C (e i) f = 0 := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  refine (mem_killed C (e i)).trans ?_
  rw [Category.comp_id]

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
  {X : Framed.{u, u} k (Fin (n + 1)) (SuperVec k).1} (hX : X.IsSplit)

include hX in
/-- **The units generate the diagonal corners.** -/
theorem Framed.IsSplit.detectedByUnit (i : Fin (n + 1)) :
    ((Framed.corners.obj X).toGrayCat.hom i i).DetectedBy
      fun _ : PUnit.{1} => (Framed.corners.obj X).toGrayCat.unit i := fun y' y h hh =>
  (isZero_corner_iff (x := y') (y := y) h).2 (scaled_eq_zero_of_unit hX.isMultifusion
    hX.isEquivalence_lift (hX.idempotent i) (hX.minimal i) (cornerPart_obj_iff.1 y.2) fun f =>
      (isZero_corner_iff (x := y') (y := (Framed.corners.obj X).toGrayCat.unit i) _).1 (hh ⟨⟩ f))

end FurtherProofs.MultifusionClassification
