import Canon.Lemmas.LanglandsTheory.FibreDimensionCurve
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PointsInject
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.StageBound

/-!
# Sections inject in the top degree of a push to a curve

Let finitely many sections of a map `U ⟶ Y_dR` to a curve have their images in disjoint cut-out
loci, and let proper stages exhaust `U`.  If on an open part of each irreducible closed subset of a
stage, off the sections, the values of a crystal vanish above `m - 2 r`, with `r` bounding the
dimension of the part's fibres over closed points, then in degree `m` the restrictions to the
sections inject into the push at every field point.  If the values off the sections vanish, the
restrictions give the whole push in all degrees.

## Main results

* `LanglandsTheory.injective_top_of_strata`: injectivity in the top degree;
* `LanglandsTheory.bijective_sum_of_zero_off_sections`: the crystals concentrated on the sections.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations

noncomputable section

namespace LanglandsTheory

open DerivedGeometry.Prestack Kashiwara

/-- The maps to a universal target in a degree are those to the value of a left adjoint followed
by an isomorphism. -/
theorem exists_iso_sum_map_eq {C D : Type*} [Category* C] [Category* D] [HasShift D ℤ]
    {L : C ⥤ D} {Q : D ⥤ C} (adj : L ⊣ Q) {ι : Type} [Fintype ι] {P : ι → C ⥤ D}
    (e : ∀ i, Q ⋙ P i = 𝟭 D) {M : C} {N : D} {η : M ⟶ Q.obj N} (hη : Q.IsUniversalArrowTo η)
    (F : D ⥤ AddCommGrpCat.{v}) (n : ℤ) :
    ∃ θ : F.obj ((L.obj M)⟦n⟧) ≅ F.obj (N⟦n⟧), ∀ x : ∀ i, F.obj (((P i).obj M)⟦n⟧),
      θ.hom (∑ i, F.map (((P i).map (adj.unit.app M) ≫
          eqToHom (CategoryTheory.Functor.congr_obj (e i) (L.obj M)))⟦n⟧' ) (x i)) =
        ∑ i, F.map (((P i).map η ≫
          eqToHom (CategoryTheory.Functor.congr_obj (e i) N))⟦n⟧' ) (x i) := by
  obtain ⟨j, hj⟩ := (hη (L.obj M)).2 (adj.unit.app M)
  let a := (adj.homEquiv M N).symm η
  have ha : adj.unit.app M ≫ Q.map a = η :=
    (adj.homEquiv_unit M N _).symm.trans ((adj.homEquiv M N).apply_symm_apply η)
  simp only at hj
  let θ : L.obj M ≅ N := ⟨a, j, (adj.homEquiv _ _).injective (by
      rw [adj.homEquiv_unit, adj.homEquiv_unit, Q.map_comp, reassoc_of% ha, hj, Q.map_id]
      exact (Category.comp_id _).symm), (hη N).1 (by
      simp only
      rw [Q.map_comp, reassoc_of% hj, ha, Q.map_id, Category.comp_id])⟩
  refine ⟨F.mapIso ((shiftFunctor _ n).mapIso θ), fun x => ?_⟩
  refine (map_sum (ConcreteCategory.hom (F.map (θ.hom⟦n⟧' ))) _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  have he := CategoryTheory.Functor.congr_hom (e i) a
  simp only [Functor.comp_map, Functor.id_map] at he
  rw [show (P i).map η ≫ eqToHom (CategoryTheory.Functor.congr_obj (e i) N) =
      ((P i).map (adj.unit.app M) ≫
        eqToHom (CategoryTheory.Functor.congr_obj (e i) (L.obj M))) ≫ a by
    rw [← ha, (P i).map_comp, he]; simp]
  simp only [θ, Functor.map_comp, ConcreteCategory.comp_apply]

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {U : Prestack k}
  {Y : Over (Spec (CommRingCat.of k))}
  [HasShift (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ℤ]
  (φ : SuspensionIso (QCoh U : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) (1 : ℤ)))
  [HasZeroObject (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})),
    T ∈ distTriang (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ↔ IsCofiberTriangle φ T)
  [HasShift (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1})) ℤ]
  [HasZeroObject (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor
    (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1}))]
  {ι : Type} [Fintype ι] {s : ι → ((schemeDeRham k).obj Y ⟶ U)}
  {Q : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1}) ⥤
    SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})}
  [Q.CommShift ℤ] [Q.IsTriangulated]
  {P : ι → (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤
    SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1}))}
  [∀ i, (P i).CommShift ℤ] [∀ i, (P i).IsTriangulated]

variable (e : ∀ i, Q ⋙ P i = 𝟭 _) (hP : ∀ i, P i = sheafPullback (s i))
  {S O : ι → Set W.obj} (h : ∀ i, CutOut W (S i) (O i)) (t : U ⟶ ClassicalPrestack.deRham W)
  (hS : ∀ i j, i ≠ j → S i ⊆ O j)
  (hmem : ∀ i (q : (dgPoints ((schemeDeRham k).obj Y) : SSet.{u + 1}) _⦋0⦌),
    (dgPointsMap (s i)).app _ q ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S i)))
  (hbij : ∀ i, ∀ N : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}),
    (∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O i)), ∀ (d : ℤ) a,
      ((valueTuple U N.as.as y).obj a).toDGModule.HomologyVanishes d) →
    ∀ X, Function.Bijective fun f : N ⟶ X => (P i).map f)
  (π : U ⟶ (schemeDeRham k).obj Y) (hQ : Q = sheafPullback π)
  (hπ : ∀ M : qcohHo.obj (op U), ∃ (N : qcohHo.obj (op ((schemeDeRham k).obj Y)))
    (η : M ⟶ (sheafPullback π).obj N), (sheafPullback π).IsUniversalArrowTo η)
  (hdetect : ∀ M : qcohHo.obj (op U), (∀ m, fieldBound U m M) → IsZero M)
  {M : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})}
  {N : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1})} {η : M ⟶ Q.obj N}
  (hη : Q.IsUniversalArrowTo η)

include φ hdist hP h hS hmem hbij hQ hπ hdetect hη in
/-- **A crystal without values off the sections is pushed to the sum of its restrictions.** -/
theorem bijective_sum_of_zero_off_sections
    (hoff : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (y : (dgPoints U : SSet.{u + 1}) _⦋0⦌), (dgPoints.algebra U).app _ y = algebraVertex R →
        IsFieldAlgebra R →
          (∀ i, y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O i))) →
            ∀ (d : ℤ) a, ((valueTuple U M.as.as y).obj a).toDGModule.HomologyVanishes d)
    (F : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1}) ⥤ AddCommGrpCat.{v})
    [F.IsHomological]
    (n : ℤ) :
    Function.Bijective fun x : ∀ i, F.obj (((P i).obj M)⟦n⟧) => ∑ i, F.map
      (((P i).map η ≫ eqToHom (CategoryTheory.Functor.congr_obj (e i) N))⟦n⟧' ) (x i) := by
  have : Q.IsRightAdjoint :=
    hQ.symm ▸ CategoryTheory.Functor.IsUniversalArrowTo.isRightAdjoint hπ
  let adj : Functor.leftAdjoint Q ⊣ Q := Adjunction.ofIsRightAdjoint _
  obtain ⟨C, hC₁, hC₂, hinj, hsurj⟩ := injective_sum_of_sections φ hdist adj e hP h t hS hmem hbij
    M F n
  have hC : IsZero C := hdetect C fun m R p hp hR d _ a => by
    by_cases hp' : ∃ i, p ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S i))
    · obtain ⟨i, hi⟩ := hp'
      exact hC₁ i p hi d a
    · have hO := fun i => ((h i).mem_or_mem_of_isField t hp hR.1).resolve_left fun hi => hp' ⟨i, hi⟩
      exact (hC₂ p hO d).2 (hoff R p hp hR hO d) a
  let _ := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have hz : ∀ j : ℤ, IsZero (F.obj (((Functor.leftAdjoint Q).obj C)⟦j⟧)) := fun j =>
    F.map_isZero ((shiftFunctor _ j).map_isZero (Functor.map_isZero _ hC))
  obtain ⟨θ, hθ⟩ := exists_iso_sum_map_eq adj e hη F n
  simp only [← hθ]
  exact θ.addCommGroupIsoToAddEquiv.bijective.comp ⟨hinj (hz _), hsurj (hz _)⟩

include φ hdist hP h hS hmem hbij hQ hπ hdetect hη in
/-- **The restrictions to the sections inject in the top degree** of the push, when on strata of
proper stages off the sections the values vanish above `m - 2 r`, with `r` a bound on the
dimension of the fibres of the stratum over closed points. -/
theorem injective_top_of_strata [IsAlgClosed k] (hY : IsSeparatedFiniteType Y)
    [IsIntegral Y.left] (hY₁ : topologicalKrullDim Y.left ≤ 1)
    {S' O' : ℕ → Set W.obj} (h' : ∀ j, CutOut W (S' j) (O' j)) (hS' : ∀ j, S' j ⊆ S' (j + 1))
    (hO' : ∀ j, O' (j + 1) ⊆ O' j)
    (hcover : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (p : (dgPoints U : SSet.{u + 1}) _⦋0⦌), (dgPoints.algebra U).app _ p = algebraVertex R →
        IsFieldAlgebra R → ∃ j, p ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S' j)))
    (X : ℕ → Over (Spec (CommRingCat.of k))) (f : ∀ j, X j ⟶ Y) [∀ j, IsProper (f j).left]
    (g : ∀ j, (schemeDeRham k).obj (X j) ⟶ U) (hg : ∀ j, g j ≫ π = (schemeDeRham k).map (f j))
    (hpush : ∀ (j : ℕ) (M' : qcohHo.obj (op U)),
      (∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O' j)), ∀ n a,
        ((valueTuple U M'.as.as y).obj a).toDGModule.HomologyVanishes n) →
      (sheafPullback (g j)).IsUniversalArrowTo (𝟙 ((sheafPullback (g j)).obj M')))
    (hbound : ∀ (j : ℕ) (Z : Set (X j).left), IsLocallyClosed Z → ∀ r : ℕ,
      (∀ y, topologicalKrullDim ↥(Z ∩ (f j).left ⁻¹' {y}) ≤ r) → ∀ l : ℤ,
        pushBound (f j) Z l (l + 2 * (r : ℤ)))
    {m : ℤ}
    (hM : ∀ (j : ℕ) (Z : Set (X j).left), IsClosed Z → IsIrreducible Z →
      ∃ (V : Set (X j).left) (r : ℕ), IsOpen V ∧ (Z ∩ V).Nonempty ∧
        (∀ y, IsClosed {y} → topologicalKrullDim ↥(Z ∩ V ∩ (f j).left ⁻¹' {y}) ≤ r) ∧
        ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
          (p : (dgPoints ((schemeDeRham k).obj (X j)) : SSet.{u + 1}) _⦋0⦌),
          (dgPoints.algebra ((schemeDeRham k).obj (X j))).app _ p = algebraVertex R →
            IsFieldAlgebra R →
              ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt p) ⊆ Z ∩ V →
                (∀ i, (dgPointsMap (g j)).app _ p ∈
                  dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O i))) →
                  ∀ n, m - 2 * (r : ℤ) < n → ∀ a, ((valueTuple U M.as.as
                    ((dgPointsMap (g j)).app _ p)).obj a).toDGModule.HomologyVanishes n)
    (φY : SuspensionIso (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1}) (shiftFunctor
      (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1})) (1 : ℤ)))
    (hdistY : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1})),
      T ∈ distTriang (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1})) ↔
        IsCofiberTriangle φY T)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {q : (dgPoints ((schemeDeRham k).obj Y) : SSet.{u + 1}) _⦋0⦌}
    (hq : (dgPoints.algebra ((schemeDeRham k).obj Y)).app _ q = algebraVertex R)
    (hR : IsFieldAlgebra R) :
    Function.Injective fun x : ∀ i, (valueHomologyGroup hq).obj (((P i).obj M)⟦-m⟧) =>
      ∑ i, (valueHomologyGroup hq).map
        (((P i).map η ≫ eqToHom (CategoryTheory.Functor.congr_obj (e i) N))⟦-m⟧' ) (x i) := by
  have : Q.IsRightAdjoint :=
    hQ.symm ▸ CategoryTheory.Functor.IsUniversalArrowTo.isRightAdjoint hπ
  let adj : Functor.leftAdjoint Q ⊣ Q := Adjunction.ofIsRightAdjoint _
  have := isHomological_valueHomology hq φY (isStableCategory_qcoh _) hdistY
  obtain ⟨C, hC₁, hC₂, hinj, -⟩ := injective_sum_of_sections φ hdist adj e hP h t hS hmem hbij
    M (valueHomologyGroup hq) (-m)
  obtain ⟨N', η', hη'⟩ := hπ C
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh U : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) = C :=
    SSet.Truncated.HomotopyCategory.mk_surjective C
  have hb : fieldBound ((schemeDeRham k).obj Y) m N' := by
    refine fieldBound_push_of_properStages t hY π hπ hdetect h' hS' hO' hcover X f g hg hpush
      hbound (fun j Z hZ hZi => ?_) η' hη'
    obtain ⟨V, r, hV, hne, hdim, hval⟩ := hM j Z hZ hZi
    obtain ⟨-, hftY, -⟩ := id hY
    obtain ⟨-, hftX, -⟩ := IsSeparatedFiniteType.of_isProper (f j) hY
    refine ⟨V, r, hV, hne, topologicalKrullDim_inter_preimage_le_of_isClosed (f j) hZ hZi hV hY₁
      hdim, fun R' p hp hR' hpV n hn => forall_homologyVanishes_pullback (g j) F p n ?_⟩
    have hp' : (dgPoints.algebra U).app _ ((dgPointsMap (g j)).app _ p) = algebraVertex R' :=
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (dgPointsMap_algebra (g j)) (op ⦋0⦌)) p).trans hp
    by_cases hi : ∃ i, (dgPointsMap (g j)).app _ p ∈
        dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S i))
    · obtain ⟨i, hi⟩ := hi
      exact hC₁ i _ hi n
    · have hO := fun i => ((h i).mem_or_mem_of_isField t hp' hR'.1).resolve_left
        fun hi' => hi ⟨i, hi'⟩
      exact (hC₂ _ hO n).2 (hval R' p hp hR' hpV hO n hn)
  obtain ⟨η'', hη''⟩ : ∃ η'' : SSet.hoObj F ⟶ Q.obj N', Q.IsUniversalArrowTo η'' := by
    subst hQ
    exact ⟨η', hη'⟩
  obtain ⟨i'⟩ := nonempty_iso_of_isUniversalArrowTo adj hη''
  have hz := ((fieldBound_iff_isZero φY).1 ((fieldBound _ m).prop_of_iso i'.symm hb) R q hq hR
    (-m - 1) (by omega))
  obtain ⟨θ, hθ⟩ := exists_iso_sum_map_eq adj e hη (valueHomologyGroup hq) (-m)
  simp only [← hθ]
  exact θ.addCommGroupIsoToAddEquiv.injective.comp (hinj hz)

end LanglandsTheory


end
