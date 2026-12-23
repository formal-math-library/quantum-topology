import Canon.Lemmas.InfinityCat.DerivedCategory.GeneratorCompact.Separator
import Canon.Lemmas.InfinityCat.DerivedCategory.HomotopyCategory
import Canon.Lemmas.InfinityCat.DerivedCategory.Quasicategory
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# A generator detects invertible edges of the derived infinity-category

Fibrant replacements of a separator placed in every degree detect invertible edges in the derived
infinity-category: an edge along which their mapping spaces correspond is a quasi-isomorphism of
fibrant complexes.  Those in the degrees from `m` on detect the invertible edges between objects
without homology below `m`.

## Main results

* `InfinityCat.DerivedHo.exists_vertex_replacement`: replacements exist.
* `InfinityCat.detectsInvertible_derived`, `InfinityCat.detectsInvertible_derivedGE`: the
  detection.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

open EnrichedDGCategory DerivedHo

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Every cochain complex has a quasi-isomorphism to the complex of an object. -/
theorem DerivedHo.exists_vertex_replacement [IsGrothendieckAbelian.{w} A]
    (K : CochainComplex A ℤ) :
    ∃ (x : (derivedInfinityCategory A) _⦋0⦌) (i : K ⟶ complexOf x), QuasiIso i := by
  let e := ChainComplex.cochainComplexEquivalence A
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
  have : QuasiIso (e.functor.map (η.app (e.inverse.obj K))) :=
    (quasiIso_cochainComplexEquivalence_functor_map_iff _).2 (hη _).2
  exact ⟨(derivedOfFibrant A).app (op ⦋0⦌) (ComposableArrows.mk₀ (R.obj (e.inverse.obj K))),
    e.counitIso.inv.app K ≫ e.functor.map (η.app (e.inverse.obj K)),
    quasiIso_comp (e.counitIso.inv.app K) (e.functor.map (η.app (e.inverse.obj K)))⟩

/-- An edge whose chain map is a quasi-isomorphism is invertible. -/
theorem DerivedHo.isInvertibleEdge_of_quasiIso [Quasicategory (derivedInfinityCategory A)]
    {x y : (derivedInfinityCategory A) _⦋0⦌} (e : Edge x y) {φ : complexOf x ⟶ complexOf y}
    (hq : QuasiIso φ) (h : e.edge.1 = DGNerve.chainEdge φ) : IsInvertibleEdge e := by
  refine (isInvertibleEdge_iff_edge e).2 ?_
  have hmem : DGNerve.chainEdge φ ∈ (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ))
      {x | IsFibrantComplex A (x.obj 0)}).obj (op ⦋1⦌) := h ▸ e.edge.2
  have he : e.edge = ⟨DGNerve.chainEdge φ, hmem⟩ := Subtype.ext h
  rw [he]
  exact @DerivedRectification.isInvertibleEdge_of_value _ _ _ _ ⟨DGNerve.chainEdge φ, hmem⟩ φ
    hq (DGNerve.chainEdge_f φ)

/-- An edge is invertible if, in every degree, either both ends have no cohomology or composition
with it is bijective on the maps out of a replacement of a separator in this degree. -/
theorem DerivedHo.isInvertibleEdge_of_bijective_comp [Quasicategory (derivedInfinityCategory A)]
    {G : A} (hG : IsSeparator G) {a b : (derivedInfinityCategory A) _⦋0⦌} (e : Edge a b)
    (h : ∀ n, (IsZero ((complexOf a).homology n) ∧ IsZero ((complexOf b).homology n)) ∨
      ∃ (s : (derivedInfinityCategory A) _⦋0⦌)
        (i : (CochainComplex.singleFunctor A n).obj G ⟶ complexOf s), QuasiIso i ∧
          Function.Bijective fun g : Truncated.HomotopyCategory.mk
              (V := (truncation 2).obj (derivedInfinityCategory A)) s ⟶
            Truncated.HomotopyCategory.mk a => g ≫ edgeClass e) : IsInvertibleEdge e := by
  obtain ⟨φ, hφ⟩ := exists_eq_chainEdge e
  have := isKInjective_derivedUnderlying a
  have := isKInjective_derivedUnderlying b
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let mk := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (derivedInfinityCategory A))
  have hmap : (toHomotopy A).map (edgeClass e) = q.map φ := toHomotopy_map e hφ
  refine isInvertibleEdge_of_quasiIso e ((quasiIso_iff φ).2 fun n =>
    (quasiIsoAt_iff_isIso_homologyMap φ n).2 ?_) hφ
  rcases h n with ⟨ha, hb⟩ | ⟨s, i, hi, hs⟩
  · exact isIso_of_source_target_iso_zero _ ha.isoZero hb.isoZero
  refine CochainComplex.isIso_homologyMap_of_bijective_comp φ hG i
    ⟨fun g g' h => ?_, fun f => ?_⟩
  · obtain ⟨g, rfl⟩ := (toHomotopy A).map_surjective (X := mk s) (Y := mk a) g
    obtain ⟨g', rfl⟩ := (toHomotopy A).map_surjective (X := mk s) (Y := mk a) g'
    refine congrArg (toHomotopy A).map (hs.1 ((toHomotopy A).map_injective ?_))
    rw [Functor.map_comp, Functor.map_comp, hmap]
    exact h
  · obtain ⟨f, rfl⟩ := (toHomotopy A).map_surjective (X := mk s) (Y := mk b) f
    obtain ⟨r, hr⟩ := hs.2 f
    refine ⟨(toHomotopy A).map r, ?_⟩
    show _ ≫ q.map φ = _
    rw [← hmap]
    exact ((toHomotopy A).map_comp _ _).symm.trans (congrArg (toHomotopy A).map hr)

/-- **Replacements of a separator in every degree detect invertible edges** of the derived
infinity-category. -/
theorem detectsInvertible_derived [Quasicategory (derivedInfinityCategory A)] {G : A}
    (hG : IsSeparator G) (s : ℤ → (derivedInfinityCategory A) _⦋0⦌)
    (i : ∀ n, (CochainComplex.singleFunctor A n).obj G ⟶ complexOf (s n))
    [∀ n, QuasiIso (i n)] : DetectsInvertible (Set.range s) := by
  intro a b e he
  refine isInvertibleEdge_of_bijective_comp hG e fun n =>
    Or.inr ⟨s n, i n, inferInstance, ⟨fun g g' h => ?_, fun f => ?_⟩⟩
  · obtain ⟨p, rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨p', rfl⟩ := TwoCells.exists_homMk_eq g'
    exact edgeClass_eq_of_solvesBoxes e (he _ ⟨n, rfl⟩) p p' h
  · obtain ⟨p, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨r, hr⟩ := exists_lift_of_solvesBoxes e (he _ ⟨n, rfl⟩) p
    exact ⟨_, hr⟩

/-- **Replacements of a separator in the cohomological degrees up to `-m` detect invertible edges**
between the objects without homology below `m`. -/
theorem detectsInvertible_derivedGE [Quasicategory (derivedInfinityCategory A)] {G : A}
    (hG : IsSeparator G) (m : ℤ)
    (s : {n : ℤ // n ≤ -m} → (fullSubcomplex (derivedInfinityCategory A) (derivedGE A m) :
      SSet.{max u v}) _⦋0⦌)
    (i : ∀ n : {n : ℤ // n ≤ -m},
      (CochainComplex.singleFunctor A n.1).obj G ⟶ complexOf (s n).1)
    [∀ n, QuasiIso (i n)] : DetectsInvertible (Set.range s) := by
  intro a b e he
  let ι := (fullSubcomplex (derivedInfinityCategory A) (derivedGE A m)).ι
  let J := Truncated.mapHomotopyCategory ((truncation 2).map ι)
  have key : ∀ {x y z : (fullSubcomplex (derivedInfinityCategory A) (derivedGE A m) :
      SSet.{max u v}) _⦋0⦌} (p : Edge x y) (r : Edge y z),
      J.map (edgeClass p ≫ edgeClass r) = edgeClass (p.map ι) ≫ edgeClass (r.map ι) :=
    fun p r => J.map_comp _ _
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl (isInvertibleEdge_fullSubcomplex e.edge
    (isInvertibleEdge_of_edge_eq (f := e.map ι) rfl
      (isInvertibleEdge_of_bijective_comp hG (e.map ι) fun n => ?_)))
  by_cases hn : n ≤ -m
  · refine Or.inr ⟨(s ⟨n, hn⟩).1, i ⟨n, hn⟩, inferInstance, ⟨fun g g' h => ?_, fun f => ?_⟩⟩
    · obtain ⟨p, rfl⟩ := TwoCells.exists_homMk_eq g
      obtain ⟨p', rfl⟩ := TwoCells.exists_homMk_eq g'
      obtain ⟨p, rfl⟩ := exists_map_ι_eq p
      obtain ⟨p', rfl⟩ := exists_map_ι_eq p'
      refine congrArg J.map (edgeClass_eq_of_solvesBoxes e (he _ ⟨⟨n, hn⟩, rfl⟩) p p' ?_)
      exact (faithful_mapHomotopyCategory_ι (derivedGE A m)).map_injective
        ((key p e).trans (h.trans (key p' e).symm))
    · obtain ⟨p, rfl⟩ := TwoCells.exists_homMk_eq f
      obtain ⟨p, rfl⟩ := exists_map_ι_eq p
      obtain ⟨r, hr⟩ := exists_lift_of_solvesBoxes e (he _ ⟨⟨n, hn⟩, rfl⟩) p
      exact ⟨J.map (edgeClass r), (key r e).symm.trans (congrArg J.map hr)⟩
  · exact Or.inl ⟨((vertex_mem_fullSubcomplex_iff _).1 a.2 (-n) (by omega)).of_iso
        (homologyReindexIso _ n (-n) rfl),
      ((vertex_mem_fullSubcomplex_iff _).1 b.2 (-n) (by omega)).of_iso
        (homologyReindexIso _ n (-n) rfl)⟩

end InfinityCat

end
