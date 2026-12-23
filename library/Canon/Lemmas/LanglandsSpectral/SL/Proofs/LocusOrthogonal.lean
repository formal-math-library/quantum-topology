import Canon.Bridge.Proofs.DerivedGeometry.IndProper.LocusKoszulDescent
import Canon.Lemmas.DerivedGeometry.IndProper.ValueTransport
import Canon.Lemmas.LanglandsSpectral.SL.OddCellHomology
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveOrthogonal
import Canon.Lemmas.LanglandsSpectral.SL.TelescopeOrthogonal

/-!
# Pullback to the locus of one cycle keeps orthogonality to connective sheaves

Let `w` be a strongly initial dg point of `W` with algebra `T`, `f` a cycle of degree zero of `T`
and `S` the points where its class is nilpotent.  If `φ : W ⟶ U` sends the end of every edge out
of `w` over `T ⟶ T[e]/(de = f)` to a strongly initial dg point, pullback from `U` to `S` carries
sheaves orthogonal to connective sheaves to such sheaves.  Indeed the universal arrows from the
slice at `T[e]` start at sheaves connective after one suspension, as base change to `T[e]` raises
degrees of homology by at most one, so connective sheaves on `S` are resolved by them.

## Main results

* `LanglandsSpectral.isOrthogonalToConnective_sheafPullback_koszulLocus`
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat
    InfinityCat.MarkedPair
  MonoidalCategory CartesianMonoidalCategory CommDGAlgCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

/-- A universal arrow to a composite gives one to the second functor when the first is bijective
on morphisms out of its object and reaches all objects. -/
theorem isUniversalArrowTo_of_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {G : D ⥤ E} {b : E} {N : C} {η : b ⟶ (F ⋙ G).obj N}
    (hη : (F ⋙ G).IsUniversalArrowTo η)
    (hF : ∀ N', Function.Bijective fun ψ : N ⟶ N' => F.map ψ)
    (hsurj : ∀ M : D, ∃ N', Nonempty (F.obj N' ≅ M)) : G.IsUniversalArrowTo (N := F.obj N) η := by
  intro M
  obtain ⟨N', ⟨i⟩⟩ := hsurj M
  have h : Function.Bijective fun χ : F.obj N ⟶ F.obj N' => η ≫ G.map χ :=
    (Function.Bijective.of_comp_iff _ (hF N')).1 (hη N')
  refine ((Function.Bijective.of_comp_iff _ ((Iso.refl (F.obj N)).homCongr i).bijective).1 ?_)
  have e : (fun χ : F.obj N ⟶ M => η ≫ G.map χ) ∘ ((Iso.refl (F.obj N)).homCongr i) =
      ((Iso.refl b).homCongr (G.mapIso i)) ∘ fun χ => η ≫ G.map χ := funext fun χ => by
    simp [Iso.homCongr]
  exact e ▸ (Equiv.bijective _).comp h

variable {k : Type u} [Field k] [CharZero k] {W U U' : Prestack k}
  {T : {R : CommDGAlgCat.{u} k // IsSemifree R}} {f : zeroCycles T.1}
  {w v' : (dgPoints W : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w) (α : SSet.Edge w v')
  (hα : (dgPoints.algebra W).app _ α.edge =
    (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f])).edge)

include hα in
/-- At the end of an edge to the Koszul algebra of one cycle homology vanishes in a degree when
it does at the source in that degree and the one below. -/
theorem homologyVanishes_valueTuple_koszul_one (F : (QCoh W : SSet.{u + 1}) _⦋0⦌) {n : ℤ}
    (h : ∀ a, ((valueTuple W F w).obj a).toDGModule.HomologyVanishes n)
    (h' : ∀ a, ((valueTuple W F w).obj a).toDGModule.HomologyVanishes (n - 1)) :
    ∀ a, ((valueTuple W F v').obj a).toDGModule.HomologyVanishes n := by
  have hwT : (dgPoints.algebra W).app _ w = algebraVertex T :=
    ((α.map (dgPoints.algebra W)).src_eq.symm.trans (congrArg _ hα)).trans
      (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f])).src_eq
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F hwT
  rw [hM] at h h'
  have := (forall_homologyVanishes_valueTuple_iff F (R := T) (S := koszulSemifree ![f])
    (koszulIncl ![f]) hα (M := M) (by rw [α.src_eq]; exact hM) n).2
    (homologyVanishes_baseChange_koszulIncl_one ![f] (h 0) (h' 0))
  rwa [α.tgt_eq] at this

variable (φ : W ⟶ U) {O S : Set (W.points _⦋0⦌)} (hS : ∀ a b, SSet.Edge a b → a ∈ S → b ∈ S)
  (hSeq : ∀ (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge w y)
    (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : T.1 ⟶ S'.1),
      (dgPoints.algebra W).app _ g.edge = (algebraEdge χ).edge →
        (y ∈ dgPointsIn S ↔ ∀ a : Fin 1,
          IsNilpotent (CommDGAlgCat.toZeroHomology S'.1 (zeroCyclesMap χ (![f] a)))))
  (hO : ∀ (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge w y)
    (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : T.1 ⟶ S'.1),
      (dgPoints.algebra W).app _ g.edge = (algebraEdge χ).edge →
        (y ∈ dgPointsIn O ↔ Ideal.span (Set.range fun a : Fin 1 =>
          CommDGAlgCat.toZeroHomology S'.1 (zeroCyclesMap χ (![f] a))) = ⊤))
  (j' : U' ⟶ subprestack _ hS) {o : (dgPoints U' : SSet.{u + 1}) _⦋0⦌} (ho : IsStronglyInitial o)
  (hoj : (dgPointsMap (j' ≫ subprestackMap _ hS)).app _ o = v')
  (hφ : IsStronglyInitial ((dgPointsMap φ).app _ v'))

include hw hα hSeq hO ho hoj hφ

/-- **Pullback to the locus of one cycle keeps orthogonality to connective sheaves.** -/
theorem isOrthogonalToConnective_sheafPullback_koszulLocus {M : qcohHo.obj (op U)}
    (hM : IsOrthogonalToConnective M) :
    IsOrthogonalToConnective ((sheafPullback (subprestackMap _ hS ≫ φ)).obj M) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hshift, _, _, _, _, _, _, htri, hcop, hpres, hψ⟩ := exists_triangulated_qcohHo (k := k)
  have hC := isCoCartesianFibration_moduleFamilyProj k
  have hwT : (dgPoints.algebra W).app _ w = algebraVertex T :=
    ((α.map (dgPoints.algebra W)).src_eq.symm.trans (congrArg _ hα)).trans
      (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f])).src_eq
  obtain ⟨L, hL, hff, himg⟩ := exists_isLeftAdjoint_restriction_koszulLocus hw hwT hS hSeq hO
  let ι := subprestackMap _ hS
  let j := j' ≫ ι
  let G := sheafPullback j'
  let P := connectiveHo U'
  have hext : ∀ N', ∃ N, ZeroValuesOn hC O (𝟙 W) N ∧ Nonempty ((sheafPullback ι).obj N ≅ N') :=
    exists_zeroValuesOn_pullback_iso hS hC O (𝟙 W) hL hff himg
  have hjι : sheafPullback ι ⋙ G = sheafPullback j := (sheafPullback_comp j' ι).symm
  have hcons : ∀ N', IsZero (G.obj N') → IsZero N' := fun N' h => by
    obtain ⟨N, hN, ⟨i⟩⟩ := hext N'
    have h₀ : IsZero ((sheafPullback j).obj N) :=
      h.of_iso (eqToIso (Functor.congr_obj hjι N).symm ≪≫ G.mapIso i)
    exact ((sheafPullback ι).map_isZero
      (isZero_of_isZero_sheafPullback_koszul hw α hα hO j ho hoj hN h₀)).of_iso i.symm
  have horth : ∀ {X : Prestack k} {N : qcohHo.obj (op X)},
      IsOrthogonalToConnective N → (connectiveHo X).rightOrthogonal N := fun h N' g hN' =>
    have := h N' hN'
    Subsingleton.elim _ _
  have huniv : ∀ b, P b → ∃ (N : qcohHo.obj (op (subprestack _ hS))) (η : b ⟶ G.obj N),
      G.IsUniversalArrowTo η ∧ P ((G.obj N)⟦(1 : ℤ)⟧) := fun b hb => by
    obtain ⟨N, η, hN, hη⟩ := exists_universalArrow_zeroValuesOn_koszul hw α hα hO j ho hoj b
    have hN₁ : connectiveHo W (N⟦(1 : ℤ)⟧) := by
      refine connectiveHo_of_forall_orthogonal hw fun M' hM' => ?_
      have h' : IsOrthogonalToConnective ((sheafPullback j).obj (M'⟦(-1 : ℤ)⟧)) := by
        refine (isOrthogonalToConnective_iff_value ho).2 fun a n hn => ?_
        revert a
        refine (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
          ((valueTuple_pullback j (M'⟦(-1 : ℤ)⟧).as.as o).trans (congrArg _ hoj))).mpr ?_
        let : HasShift (hoFunctor.obj (QCoh W : SSet.{u + 1})) ℤ := hshift W
        obtain ⟨ψ, -⟩ := hψ W
        have key : ∀ m : ℤ, -1 ≤ m → ∀ a,
            ((valueTuple W (M'⟦(-1 : ℤ)⟧).as.as w).obj a).toDGModule.HomologyVanishes m :=
          fun m hm => (homologyVanishes_valueTuple_shift_iff ψ M' w (-1) m).2 fun a =>
            (isOrthogonalToConnective_iff_value hw).1 hM' a _ (by omega)
        exact homologyVanishes_valueTuple_koszul_one α hα _ (key n (by omega)) (key _ (by omega))
      have : Subsingleton (b ⟶ (sheafPullback j).obj
          ((shiftEquiv (qcohHo.obj (op W)) (1 : ℤ)).inverse.obj M')) := h' b hb
      refine ⟨fun g g' => ?_⟩
      have e := ((shiftEquiv (qcohHo.obj (op W)) (1 : ℤ)).toAdjunction.homEquiv N M')
      exact e.injective ((hη _).1 (Subsingleton.elim _ _))
    have hη' := isUniversalArrowTo_of_comp (F := sheafPullback ι) (G := G)
      (η := η ≫ eqToHom (Functor.congr_obj hjι N).symm) ?_
      (bijective_map_of_zeroValuesOn hS hC O (𝟙 W) hL hff himg N hN)
      fun N' => (hext N').imp fun _ h => h.2
    · refine ⟨_, _, hη', (connectiveHo U').prop_of_iso ?_
        (connectiveHo_pullback j' (connectiveHo_pullback ι hN₁))⟩
      exact G.mapIso (((sheafPullback ι).commShiftIso (1 : ℤ)).app N) ≪≫
        (G.commShiftIso (1 : ℤ)).app _
    · intro N'
      have e : (fun ψ : N ⟶ N' => (η ≫ eqToHom (Functor.congr_obj hjι N).symm) ≫
          (sheafPullback ι ⋙ G).map ψ) = ((Iso.refl b).homCongr
            (eqToIso (Functor.congr_obj hjι N').symm)) ∘ fun ψ => η ≫ (sheafPullback j).map ψ :=
        funext fun ψ => by
          have hc := Functor.congr_hom hjι ψ
          simp only [Functor.comp_map] at hc
          simp [Iso.homCongr, hc]
      rw [e]
      exact (Equiv.bijective _).comp (hη N')
  have hGM : IsOrthogonalToConnective (G.obj ((sheafPullback (ι ≫ φ)).obj M)) := by
    refine (isOrthogonalToConnective_iff_value ho).2 fun a n hn => ?_
    revert a
    refine (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
      ((valueTuple_pullback j' ((underlyingPullback (ι ≫ φ)).app _ M.as.as) o).trans
        ((valueTuple_pullback (ι ≫ φ) M.as.as _).trans (congrArg _ ?_)))).mpr
        fun a => (isOrthogonalToConnective_iff_value hφ).1 hM a n hn
    rw [← hoj, dgPointsMap_comp, dgPointsMap_comp]
    rfl
  intro N hN
  have key := rightOrthogonal_inverseImage_of_universalArrows.{u} G P hcons huniv (horth hGM)
  exact ⟨fun g g' => (key g (connectiveHo_pullback j' hN)).trans
    (key g' (connectiveHo_pullback j' hN)).symm⟩

end LanglandsSpectral

end
