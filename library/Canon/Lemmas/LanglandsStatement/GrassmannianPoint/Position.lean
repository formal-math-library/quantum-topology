import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.Cocharacter
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.FieldDisc
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.FieldSection
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.Sections

/-!
# The relative position is that of a loop

A point of the Grassmannian of one point over an algebraically closed field is the trivial bundle
with the trivialisation moved by a loop `c`, and it has position `l` exactly when `c⁻¹` lies in the
double coset of `t^l` by arcs.  So exactly one dominant cocharacter is the position, and it does not
change when the field is extended.

## Main results

* `LanglandsStatement.GrassmannianPoint.exists_loop`: every bundle is the trivial one.
* `LanglandsStatement.GrassmannianPoint.hasPosition_iff_doubleCoset`: the position of a loop.
* `LanglandsStatement.GrassmannianPoint.existsUnique_hasPosition`: one dominant position.
* `LanglandsStatement.GrassmannianPoint.HasPosition.extension`: extension of the field.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open LanglandsTheory (testPointsEquiv loopTranslation cocharacterUnitPoint variableUnit)
open scoped PowerSeries LaurentSeries MonObj

namespace LanglandsStatement.GrassmannianPoint

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {I : Type} {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : HopfAlgebra.BorelTorus k H Λ)

/-- The value of a cocharacter at a unit, read in an isomorphic algebra. -/
theorem testPointsEquiv_cocharacterPoint {R : CommAlgCat.{u} k} {L : Type u} [CommRing L]
    [Algebra k L] (φ : R ≃ₐ[k] L) (l : Λ →+ ℤ) (v : (R : Type u)ˣ) :
    testPointsEquiv φ (cocharacterPoint P l v) =
      cocharacterUnitPoint P l (Units.map (φ : R →* L) v) :=
  testPointsEquiv_cocharacter P φ l v

/-- The value of a cocharacter at the image of a unit. -/
theorem testHom_cocharacterPoint {R S : CommAlgCat.{u} k} (f : R ⟶ S) (l : Λ →+ ℤ)
    (v : (R : Type u)ˣ) : testHom f ≫ cocharacterPoint P l v =
      cocharacterPoint P l (Units.map (f.hom : (R : Type u) →* S) v) := by
  refine (testPointsEquiv (AlgEquiv.refl : S ≃ₐ[k] S)).injective ?_
  rw [LanglandsTheory.testPointsEquiv_comp (φ := (AlgEquiv.refl : R ≃ₐ[k] R)) (g := f.hom)
    (fun _ => rfl), testPointsEquiv_cocharacterPoint, testPointsEquiv_cocharacterPoint,
    LanglandsTheory.pointsMap_cocharacterUnitPoint]
  rfl

variable [Unique I] {K : Type u} [Field K] [Algebra k K]

/-- The position of a trivial bundle with the trivialisation `c`. -/
theorem hasPosition_iff_of_eq [IsProper X.hom] [Algebra.FinitePresentation k H] [IsAlgClosed K]
    {R : CommAlgCat.{u} k} {A : GrassmannianPoint X (hopfGroup k H) I R} {f : R ⟶ CommAlgCat.of k K}
    {B : GrassmannianPoint X (hopfGroup k H) I (CommAlgCat.of k K)} (hB : A.map f = B)
    {c : tupleDiscScheme B.points Set.univ ⟶ hopfGroup k H}
    (hc : B.bundle = (TrivialisedTorsor.ofSection (tuplePuncture B.points) c).toClass)
    (l : Λ →+ ℤ) :
    A.HasPosition f P l ↔
      ∃ (ϖ : PuncturedDiscData.functionsFunctor.obj (tupleDisc B.points ∅))
        (v : (PuncturedDiscData.functionsFunctor.obj (tupleDisc B.points Set.univ) : Type u)ˣ),
        (Ideal.span {ϖ}).IsMaximal ∧ v.val = (tupleRestriction B.points).hom ϖ ∧
          ∃ a b : tupleDiscScheme B.points ∅ ⟶ hopfGroup k H,
            c⁻¹ = (tuplePuncture B.points ≫ a) * cocharacterPoint P l v *
              (tuplePuncture B.points ≫ b) := by
  subst hB
  constructor
  · rintro ⟨E, s, a, ϖ, v, hE, hs, hϖ, hv, he⟩
    exact ⟨ϖ, v, hϖ, hv, (exists_section_iff _).1 ⟨E, s, a, hE.trans hc, hs, he⟩⟩
  · rintro ⟨ϖ, v, hϖ, hv, hab⟩
    obtain ⟨E, s, a, hE, hs, he⟩ := (exists_section_iff _).2 hab
    exact ⟨E, s, a, ϖ, v, hE.trans hc.symm, hs, hϖ, hv, he⟩

omit [IsAlgClosed k] in
/-- The inverse image of the trivial bundle with the trivialisation `c`. -/
theorem map_ofSection [IsProper X.hom] [Algebra.FinitePresentation k H] {R S : CommAlgCat.{u} k}
    (x : I → (testScheme R ⟶ X)) (c : tupleDiscScheme x Set.univ ⟶ hopfGroup k H) (f : R ⟶ S) :
    map f (⟨x, (TrivialisedTorsor.ofSection (tuplePuncture x) c).toClass⟩ :
        GrassmannianPoint X (hopfGroup k H) I R) =
      ⟨fun i => testHom f ≫ x i,
        (TrivialisedTorsor.ofSection (tuplePuncture fun i => testHom f ≫ x i)
          (tupleDiscMap f (fun _ => rfl) Set.univ ≫ c)).toClass⟩ :=
  congrArg (GrassmannianPoint.mk _) (TrivialisedTorsor.pullback_toClass_ofSection _ _ _ _)

/-- The position of an inverse image of a trivial bundle. -/
theorem hasPosition_ofSection_iff [IsProper X.hom] [Algebra.FinitePresentation k H] [IsAlgClosed K]
    {R : CommAlgCat.{u} k} {x : I → (testScheme R ⟶ X)}
    {c : tupleDiscScheme x Set.univ ⟶ hopfGroup k H} {f : R ⟶ CommAlgCat.of k K} {l : Λ →+ ℤ}
    {y : I → (testScheme (CommAlgCat.of k K) ⟶ X)} (hy : ∀ i, y i = testHom f ≫ x i) :
    HasPosition (⟨x, (TrivialisedTorsor.ofSection (tuplePuncture x) c).toClass⟩ :
        GrassmannianPoint X (hopfGroup k H) I R) f P l ↔
      ∃ (ϖ : PuncturedDiscData.functionsFunctor.obj (tupleDisc y ∅))
        (v : (PuncturedDiscData.functionsFunctor.obj (tupleDisc y Set.univ) : Type u)ˣ),
        (Ideal.span {ϖ}).IsMaximal ∧ v.val = (tupleRestriction y).hom ϖ ∧
          ∃ a b : tupleDiscScheme y ∅ ⟶ hopfGroup k H, (tupleDiscMap f hy Set.univ ≫ c)⁻¹ =
            (tuplePuncture y ≫ a) * cocharacterPoint P l v * (tuplePuncture y ≫ b) := by
  obtain rfl : y = fun i => testHom f ≫ x i := funext hy
  exact hasPosition_iff_of_eq P (map_ofSection x c f) rfl l

/-- **Positions are orbits**: moving the trivialisation by a point of the group on the disc does not
change them. -/
theorem hasPosition_mul [IsProper X.hom] [Algebra.FinitePresentation k H] [IsAlgClosed K]
    {R : CommAlgCat.{u} k} {x : I → (testScheme R ⟶ X)}
    {c : tupleDiscScheme x Set.univ ⟶ hopfGroup k H} (a : tupleDiscScheme x ∅ ⟶ hopfGroup k H)
    {f : R ⟶ CommAlgCat.of k K} {l : Λ →+ ℤ}
    (h : HasPosition (⟨x, (TrivialisedTorsor.ofSection (tuplePuncture x) c).toClass⟩ :
      GrassmannianPoint X (hopfGroup k H) I R) f P l) :
    HasPosition (⟨x, (TrivialisedTorsor.ofSection (tuplePuncture x)
      (c * (tuplePuncture x ≫ a))).toClass⟩ : GrassmannianPoint X (hopfGroup k H) I R) f P l := by
  have hy (i : I) : testHom f ≫ x i = testHom f ≫ x i := rfl
  obtain ⟨ϖ, v, hϖ, hv, b, b', hb⟩ := (hasPosition_ofSection_iff P hy).1 h
  refine (hasPosition_ofSection_iff P hy).2
    ⟨ϖ, v, hϖ, hv, (tupleDiscMap f hy ∅ ≫ a)⁻¹ * b, b', ?_⟩
  rw [MonObj.comp_mul, mul_inv_rev, hb, MonObj.comp_mul, GrpObj.comp_inv,
    reassoc_of% tupleDiscMap_puncture, mul_assoc, mul_assoc, mul_assoc]

variable [IsSmoothProjectiveCurve X.hom] [Algebra.FinitePresentation k H] [IsAlgClosed K]
  {R : CommAlgCat.{u} k}

/-- **The relative position is that of a loop**: the trivial bundle with the trivialisation moved by
the loop `c` has position `l` if `c⁻¹` lies in the double coset of `t^l` by arcs. -/
theorem hasPosition_iff_doubleCoset {A : GrassmannianPoint X (hopfGroup k H) I R}
    {f : R ⟶ CommAlgCat.of k K} {B : GrassmannianPoint X (hopfGroup k H) I (CommAlgCat.of k K)}
    (hB : A.map f = B)
    {φ : (PuncturedDiscData.functionsFunctor.obj (tupleDisc B.points ∅) : Type u) ≃ₐ[k] K⟦X⟧}
    {ψ : (PuncturedDiscData.functionsFunctor.obj (tupleDisc B.points Set.univ) : Type u)
      ≃ₐ[k] K⸨X⸩}
    (h : ∀ r, ψ ((tupleRestriction B.points).hom r) = LaurentSeries.ofPowerSeriesAlgHom k K (φ r))
    {c : tupleDiscScheme B.points Set.univ ⟶ hopfGroup k H}
    (hc : B.bundle = (TrivialisedTorsor.ofSection (tuplePuncture B.points) c).toClass)
    (l : Λ →+ ℤ) :
    A.HasPosition f P l ↔ ∃ a b : ArcGroup k H K, (testPointsEquiv ψ c)⁻¹ =
      ArcGroup.toLoopGroup k H K a * loopTranslation P l K * ArcGroup.toLoopGroup k H K b := by
  subst hB
  have arc : ∀ a : tupleDiscScheme (A.map f).points ∅ ⟶ hopfGroup k H,
      testPointsEquiv ψ (tuplePuncture (A.map f).points ≫ a) =
        ArcGroup.toLoopGroup k H K (testPointsEquiv φ a) := LanglandsTheory.testPointsEquiv_comp h
  have hX : LaurentSeries.ofPowerSeriesAlgHom k K PowerSeries.X = (variableUnit K : K⸨X⸩) :=
    HahnSeries.ofPowerSeries_X
  rw [hasPosition_iff_of_eq P rfl hc]
  constructor
  · rintro ⟨ϖ, v, hϖ, hv, a, b, hab⟩
    obtain ⟨w, hw⟩ : ∃ w : K⟦X⟧ˣ, φ ϖ = PowerSeries.X * (w : K⟦X⟧) := by
      refine isMaximal_span_iff.1 ?_
      have := Ideal.map_isMaximal_of_equiv φ (p := Ideal.span {ϖ})
      rwa [Ideal.map_span, Set.image_singleton] at this
    have hvw : Units.map (ψ : _ →* K⸨X⸩) v = variableUnit K *
        Units.map (LaurentSeries.ofPowerSeriesAlgHom k K : K⟦X⟧ →* K⸨X⸩) w :=
      Units.ext ((congrArg ψ hv).trans ((h ϖ).trans (by rw [hw, map_mul, hX]; rfl)))
    refine ⟨testPointsEquiv φ a, cocharacterUnitPoint P l w * testPointsEquiv φ b, ?_⟩
    rw [← map_inv, hab, map_mul, map_mul, arc, arc, testPointsEquiv_cocharacterPoint, hvw,
      cocharacterUnitPoint_mul, map_mul, ArcGroup.toLoopGroup,
      LanglandsTheory.pointsMap_cocharacterUnitPoint, mul_assoc, mul_assoc, mul_assoc]
  · rintro ⟨a, b, hab⟩
    let v : (PuncturedDiscData.functionsFunctor.obj
        (tupleDisc (A.map f).points Set.univ) : Type u)ˣ :=
      Units.map (ψ.symm : K⸨X⸩ →* _) (variableUnit K)
    have hv : v.val = (tupleRestriction (A.map f).points).hom (φ.symm PowerSeries.X) :=
      ψ.injective ((ψ.apply_symm_apply _).trans
        (((h _).trans (congrArg _ (φ.apply_symm_apply _))).trans hX).symm)
    refine ⟨_, v, isMaximal_span_symm_X φ, hv,
      (testPointsEquiv φ).symm a, (testPointsEquiv φ).symm b, (testPointsEquiv ψ).injective ?_⟩
    rw [map_inv, map_mul, map_mul, arc, arc, testPointsEquiv_cocharacterPoint,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hab]
    refine congrArg (_ * cocharacterUnitPoint P l · * _) (Units.ext ?_)
    exact (ψ.apply_symm_apply _).symm

omit [IsSmoothProjectiveCurve X.hom] [Algebra.FinitePresentation k H] in
/-- The position of an inverse image. -/
theorem hasPosition_map [IsProper X.hom] {S : CommAlgCat.{u} k}
    (A : GrassmannianPoint X (hopfGroup k H) I R) (g : R ⟶ S) (f : S ⟶ CommAlgCat.of k K)
    (l : Λ →+ ℤ) : (A.map g).HasPosition f P l ↔ A.HasPosition (g ≫ f) P l := by
  rw [HasPosition, HasPosition, map_map]

/-- **The position does not change when the field is extended.** -/
theorem HasPosition.extension {A : GrassmannianPoint X (hopfGroup k H) I R}
    {f : R ⟶ CommAlgCat.of k K} {l : Λ →+ ℤ} (h : A.HasPosition f P l) {K' : Type u} [Field K']
    [IsAlgClosed K'] [Algebra k K'] (j : CommAlgCat.of k K ⟶ CommAlgCat.of k K') :
    A.HasPosition (f ≫ j) P l := by
  rw [← hasPosition_map]
  obtain ⟨E, s, a₀, ϖ, v, hE, hs, hϖ, hv, he⟩ := h
  obtain ⟨c, hc₀⟩ := exists_toClass_eq_ofSection E hs
  obtain ⟨a, b, hab⟩ := (exists_section_iff _).1 ⟨E, s, a₀, hc₀, hs, he⟩
  have hc := hE.symm.trans hc₀
  have hc' : ((A.map f).map j).bundle = (TrivialisedTorsor.ofSection
      (tuplePuncture ((A.map f).map j).points)
        (tupleDiscMap j (fun _ => rfl) Set.univ ≫ c)).toClass :=
    (congrArg (fun e => TrivialisedTorsor.Class.pullback e (tupleDiscMap j (fun _ => rfl) ∅)
      (tupleDiscMap j (fun _ => rfl) Set.univ) (tupleDiscMap_puncture j fun _ => rfl))
        hc).trans (TrivialisedTorsor.pullback_toClass_ofSection _ _ _ _)
  let m (s : Set I) : PuncturedDiscData.functionsFunctor.obj (tupleDisc (A.map f).points s) ⟶
      PuncturedDiscData.functionsFunctor.obj (tupleDisc ((A.map f).map j).points s) :=
    PuncturedDiscData.functionsFunctor.map (tupleDiscHom j (fun _ => rfl) subset_rfl)
  have hm : tupleRestriction (A.map f).points ≫ m Set.univ =
      m ∅ ≫ tupleRestriction ((A.map f).map j).points := by
    refine (Functor.map_comp _ _ _).symm.trans (Eq.trans ?_ (Functor.map_comp _ _ _))
    exact congrArg _
      (PuncturedDiscData.Hom.ext ((Category.id_comp j).trans (Category.comp_id j).symm))
  refine (hasPosition_iff_of_eq P rfl hc' l).2 ⟨(m ∅).hom ϖ,
    Units.map ((m Set.univ).hom : _ →* _) v, isMaximal_span_map _ hϖ, ?_,
    tupleDiscMap j (fun _ => rfl) ∅ ≫ a, tupleDiscMap j (fun _ => rfl) ∅ ≫ b, ?_⟩
  · exact (congrArg (m Set.univ).hom hv).trans (congrArg (fun q => q.hom ϖ) hm)
  · exact (inv_comp_eq (tupleDiscMap_puncture (x := (A.map f).points) j fun _ => rfl) hab).trans
      (congrArg (_ * · * _) (testHom_cocharacterPoint P (m Set.univ) l v))

variable [CharZero k]

/-- **Over an algebraically closed field every bundle on the disc is trivial.** -/
theorem exists_loop (B : GrassmannianPoint X (hopfGroup k H) I (CommAlgCat.of k K)) :
    ∃ c : tupleDiscScheme B.points Set.univ ⟶ hopfGroup k H,
      B.bundle = (TrivialisedTorsor.ofSection (tuplePuncture B.points) c).toClass := by
  obtain ⟨E, hE⟩ := TrivialisedTorsor.exists_toClass_eq B.bundle
  obtain ⟨φ, -, -⟩ := exists_series B.points
  obtain ⟨s, hs⟩ := exists_torsor_section_field (S := PuncturedDiscData.functionsFunctor.obj
    (tupleDisc B.points ∅)) φ E.torsor
  obtain ⟨c, hc⟩ := exists_toClass_eq_ofSection E hs
  exact ⟨c, hE.symm.trans hc⟩

omit [CharZero k] in
/-- The trivial bundle with its own trivialisation has position zero. -/
theorem hasPosition_zero {A : GrassmannianPoint X (hopfGroup k H) I R} {f : R ⟶ CommAlgCat.of k K}
    (hA : A.bundle = TrivialisedTorsor.Class.unit _ _) : A.HasPosition f P 0 := by
  obtain ⟨φ, ψ, h⟩ := exists_series (A.map f).points
  have hc : (A.map f).bundle =
      (TrivialisedTorsor.ofSection (tuplePuncture (A.map f).points) 1).toClass := by
    refine (congrArg (fun e => TrivialisedTorsor.Class.pullback e (tupleDiscMap f (fun _ => rfl) ∅)
      (tupleDiscMap f (fun _ => rfl) Set.univ) (tupleDiscMap_puncture f fun _ => rfl)) hA).trans ?_
    exact TrivialisedTorsor.Class.pullback_trivial _ _ _
  refine (hasPosition_iff_doubleCoset P rfl (h _ rfl) hc 0).2 ⟨1, 1, ?_⟩
  rw [map_one, map_one, one_mul, mul_one, inv_one, loopTranslation, cocharacterUnitPoint_zero]

omit [CharZero k] in
/-- **Every cocharacter is a position**, at every point of the curve. -/
theorem exists_hasPosition (x : I → (testScheme (CommAlgCat.of k K) ⟶ X)) (l : Λ →+ ℤ) :
    ∃ A : GrassmannianPoint X (hopfGroup k H) I (CommAlgCat.of k K),
      A.points = x ∧ A.HasPosition (𝟙 _) P l := by
  obtain ⟨φ, ψ, h⟩ := exists_series x
  let A : GrassmannianPoint X (hopfGroup k H) I (CommAlgCat.of k K) :=
    ⟨x, (TrivialisedTorsor.ofSection (tuplePuncture x)
      ((testPointsEquiv ψ).symm (loopTranslation P l K)⁻¹)).toClass⟩
  refine ⟨A, rfl, (hasPosition_iff_doubleCoset P A.map_id (h _ rfl) rfl l).2 ⟨1, 1, ?_⟩⟩
  rw [MulEquiv.apply_symm_apply, inv_inv, map_one, one_mul, mul_one]

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **Exactly one dominant cocharacter is the relative position** at a geometric point. -/
theorem existsUnique_hasPosition (hH : IsReductive k H)
    (A : GrassmannianPoint X (hopfGroup k H) I R) (f : R ⟶ CommAlgCat.of k K) :
    ∃! l : Λ →+ ℤ, P.IsDominant l ∧ A.HasPosition f P l := by
  obtain ⟨φ, ψ, h⟩ := exists_series (A.map f).points
  obtain ⟨c, hc⟩ := exists_loop (A.map f)
  obtain ⟨l, hl, a, b, hab⟩ :=
    LanglandsTheory.exists_cartan_extension P K hH (testPointsEquiv ψ c)⁻¹
  refine ⟨l, ⟨hl, (hasPosition_iff_doubleCoset P rfl (h _ rfl) hc l).2 ⟨a, b, hab⟩⟩,
    fun m ⟨hm, hm'⟩ => ?_⟩
  obtain ⟨a', b', hab'⟩ := (hasPosition_iff_doubleCoset P rfl (h _ rfl) hc m).1 hm'
  refine LanglandsTheory.eq_of_doubleCoset_extension P K hH hl hm (a := a'⁻¹ * a) (b := b * b'⁻¹) ?_
  rw [map_mul, map_mul, map_inv, map_inv]
  rw [hab] at hab'
  calc loopTranslation P m K = (ArcGroup.toLoopGroup k H K a')⁻¹ *
        (ArcGroup.toLoopGroup k H K a' * loopTranslation P m K * ArcGroup.toLoopGroup k H K b') *
          (ArcGroup.toLoopGroup k H K b')⁻¹ := by group
    _ = _ := by rw [← hab']; group

end LanglandsStatement.GrassmannianPoint
