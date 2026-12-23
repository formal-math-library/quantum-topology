import Canon.DerivedGeometry.QuotientPrestack
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LocallyTrivial
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZariskiCover
import Canon.Lemmas.LanglandsSpectral.ICN.FamilyVertices
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ChartPoints

/-!
# The chart of the quotient of a unit locus

Let a group act on the points of an algebra at which finitely many functions generate the unit
ideal.  The point over the product of the localisations at these functions reaches, after an
étale covering, every point of a stack universal under the points of the quotient.

## Main results

* `LanglandsSpectral.exists_covering_edge_of_locally`: covering a universal map from its values.
* `LanglandsSpectral.exists_etale_hom_unitLocusChart`: maps of points to targets of maps from it.
* `LanglandsSpectral.exists_covering_edge_unitLocusChart`: the covering of the quotient.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

section Universal

variable [Algebra ℚ k]

/-- A point covers the target of a universal map étale locally as soon as it covers its values
étale locally. -/
theorem exists_covering_edge_of_locally (hT : InfinityCat.IsEquivalence (toAnimated k))
    {T W : Over (animatedAlgebras k : SSet.{u + 1})} {η : T ⟶ W}
    (hη : IsUniversalMapTo IsDerivedStack η) (w₀ : W.left _⦋0⦌)
    (h₀ : ∀ t : T.left _⦋0⦌, η.left.app _ t ∈
      locallyIn (etaleCoverings k) W {y | Nonempty (Edge w₀ y)}) (x : W.left _⦋0⦌) :
    x ∈ locallyIn (etaleCoverings k) W {y | Nonempty (Edge w₀ y)} := by
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations W.hom := hη.1
  have : Quasicategory W.left := quasicategory_of_leftFibrations hW
  let P : Set (W.left _⦋0⦌) := {y | Nonempty (Edge w₀ y)}
  let P' := locallyIn (etaleCoverings k) W P
  have hP : ∀ x y : W.left _⦋0⦌, Edge x y → x ∈ P → y ∈ P :=
    fun _ _ e ⟨a⟩ => ⟨(InfinityCat.exists_compStruct a e).choose⟩
  have hP' := fun x y => locallyIn_forward (cov := etaleCoverings k) hW hP
    (fun f g hf => exists_baseChange_etaleCoverings hT f g hf) x y
  -- covers of points locally in `P` make points locally in `P`
  have hcol : ∀ {x y : W.left _⦋0⦌} (e : Edge x y), W.hom.app _ e.edge ∈ etaleCoverings k →
      y ∈ P' → x ∈ P' := fun e he hy => locallyIn_of_cover (cov := etaleCoverings k) hW
    (fun {_ _ _} {f g fg} s hf hg =>
      ⟨animatedAlgebras.IsEtale.comp s hf.1 hg.1,
        animatedAlgebras.IsFaithfullyFlat.comp s hf.2 hg.2⟩) e he hy
  refine (fun ⟨y, e, he, hy⟩ => hcol e he hy) (mem_locallyIn_etaleCoverings hη P' hP' h₀
    (fun f g hf => exists_baseChange_etaleCoverings hT f g hf)
    (fun f hf X hX => augmentationEdge_mem_etaleCoverings f hf X hX) (fun n F hF b hb hi => ?_) x)
  subst hb
  -- a product of coverings covers a product
  have hi' : ∀ i : ULift.{u + 1} (Fin n), b.app (op ⦋0⦌) (nerveEquiv.symm
      (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n))) ∈ P' := fun i => by
    have e : (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op).app (op ⦋0⦌)
        (nerveEquiv.symm (op (Discrete.mk i))) = nerveEquiv.symm
          (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)) :=
      nerveEquiv.injective rfl
    obtain ⟨y, g, hg, hy⟩ := (congrArg (fun z => b.app (op ⦋0⦌) z ∈
      locallyIn (etaleCoverings k) W P') e).mp (hi _)
    exact hcol g hg hy
  choose y e he hy using hi'
  choose G hG using fun i => InfinityCat.exists_compStruct (productLeg b i) (e i)
  obtain ⟨v, π, g, hπ, hg, hgπ⟩ :=
    exists_product_etaleCoverings hT hF (fun i => (e i).map W.hom) he
  obtain ⟨y', e', hy', he'⟩ := hW.exists_edge_lift
    (b.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n)))) g
  have hs : ∀ i, Nonempty (Edge.CompStruct g (π i) ((G i).map W.hom)) := fun i =>
    (TwoCells.nonempty_compStruct_iff _ _ _).2 ((hgπ i).trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨(hG i).some.map W.hom⟩))
  choose p hp using fun i => hW.exists_edge_over_compStruct e' (G i) (hs i).some he' rfl
  obtain ⟨m, hm⟩ := (hπ (W.hom.app _ w₀)).2 fun i =>
    SSet.Truncated.HomotopyCategory.homMk ((hy i).some.map W.hom).toTruncated
  obtain ⟨φ, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨w', d, hw', hd⟩ := hW.exists_edge_lift w₀ φ
  choose p' hp' using fun i => hW.exists_edge_over_compStruct d (hy i).some
    ((TwoCells.nonempty_compStruct_iff φ (π i) ((hy i).some.map W.hom)).2 (congrFun hm i)).some
    hd rfl
  obtain ⟨l⟩ := IsLocalAlong.nonempty_edge_of_legs hW π
    (hη.2.1.2.1 n _ (isProductDiagram_starDiagram π hπ)) hw' hy' p' p hp' hp
  exact subset_locallyIn (cov := etaleCoverings k) id_mem_etaleCoverings
    (⟨y', e', he'.symm ▸ hg, hP _ _ l ⟨d⟩⟩ : _ ∈ P')

end Universal

section Chart

variable {A₀ : CommAlgCat.{u} k} {ι : Type u} [Finite ι] (f : ι → A₀)

/-- The product of the localisations at finitely many functions. -/
abbrev unitLocusProduct : CommAlgCat.{u} k :=
  .of k (∀ i, Localization.Away (f i))

/-- The universal map to the product of the localisations. -/
abbrev unitLocusMap : A₀ ⟶ unitLocusProduct f :=
  CommAlgCat.ofHom (AlgHom.pi fun i => IsScalarTower.toAlgHom k A₀ (Localization.Away (f i)))

/-- The functions generate the unit ideal of the product of the localisations. -/
theorem span_unitLocusMap :
    Ideal.span (Set.range fun i => (unitLocusMap f).hom (f i)) = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  choose u hu using fun i =>
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f i)) (f i)).exists_right_inv
  refine (Ideal.eq_top_iff_one _).2 ?_
  rw [show (1 : unitLocusProduct f) =
      ∑ i, (Pi.single i (u i)) * (unitLocusMap f).hom (f i) from ?_]
  · exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · exact (hu j).symm.trans ((mul_comm _ _).trans (by simp))
    · intro i _ hij
      simp [Pi.single_eq_of_ne' hij]
    · simp

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {A : ActedFunctor (affineGroupFunctor k H)}
  (e : ∀ R : CommAlgCat.{u} k,
    A.space.obj R ≃ {x : A₀ ⟶ R // Ideal.span (Set.range fun i => x.hom (f i)) = ⊤})

/-- The chart: the universal point over the product of the localisations. -/
abbrev unitLocusChart : (ClassicalPrestack.quotient A).obj :=
  (⟨unitLocusProduct f, (e _).symm ⟨unitLocusMap f, span_unitLocusMap f⟩⟩ : A.QuotientPoint)

variable [Algebra ℚ k]
  (he : ∀ {R S : CommAlgCat.{u} k} (g : R ⟶ S) (x : A.space.obj R),
    (e S (A.space.map g x)).1 = (e R x).1 ≫ g)

include he in
omit [Algebra ℚ k] in
/-- Every point of the quotient has a faithfully flat étale map to a target of a map from the
chart. -/
theorem exists_etale_hom_unitLocusChart (b : A.QuotientPoint) :
    ∃ (c : A.QuotientPoint) (m : b ⟶ c) (_ : (unitLocusChart f e : A.QuotientPoint) ⟶ c),
      m.base.hom.toRingHom.Etale ∧ m.base.hom.toRingHom.FaithfullyFlat := by
  let x := (e b.base b.point).1
  have hx : Ideal.span (Set.range fun i => x.hom (f i)) = ⊤ := (e b.base b.point).2
  let T : CommAlgCat.{u} k := .of k (∀ i, Localization.Away (x.hom (f i)))
  let σ : b.base ⟶ T := CommAlgCat.ofHom (IsScalarTower.toAlgHom k b.base T)
  have hff : σ.hom.toRingHom.FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.2 (Module.FaithfullyFlat.pi_away _ hx)
  have het : σ.hom.toRingHom.Etale := RingHom.etale_algebraMap.2 inferInstance
  have hL : ∀ i, ∃ L : Localization.Away (f i) →ₐ[k] Localization.Away (x.hom (f i)),
        ∀ a : A₀, L (algebraMap A₀ _ a) = algebraMap b.base _ (x.hom a) := fun i => by
    have hu : ∀ y : Submonoid.powers (f i), IsUnit
        (((IsScalarTower.toAlgHom k b.base (Localization.Away (x.hom (f i)))).comp x.hom)
          y) := by
      rintro ⟨_, m, rfl⟩
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (x.hom (f i))).pow m
    exact ⟨IsLocalization.liftAlgHom (S := Localization.Away (f i)) hu,
      fun a => IsLocalization.lift_eq (S := Localization.Away (f i)) hu a⟩
  choose L hL using hL
  let ψ : unitLocusProduct f ⟶ T :=
    CommAlgCat.ofHom <| AlgHom.pi fun i => (L i).comp (Pi.evalAlgHom k _ i)
  have hψ : unitLocusMap f ≫ ψ = x ≫ σ :=
    CommAlgCat.hom_ext <| AlgHom.ext fun a => funext fun i => hL i a
  let c : A.QuotientPoint := ⟨T, A.space.map σ b.point⟩
  let m : b ⟶ c := ⟨σ, 1, by rw [map_one]; rfl⟩
  let j : (unitLocusChart f e : A.QuotientPoint) ⟶ c := ⟨ψ, 1, by
    rw [map_one]
    change A.space.map ψ ((e _).symm ⟨unitLocusMap f, span_unitLocusMap f⟩) = A.space.map σ b.point
    refine (e T).injective (Subtype.ext ?_)
    rw [he, he, Equiv.apply_symm_apply]
    exact hψ⟩
  exact ⟨c, m, j, het, hff⟩

include he in
/-- **The chart reaches every point étale locally.** -/
theorem exists_covering_edge_unitLocusChart (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k : SSet.{u + 1})}
    {η : (ClassicalPrestack.quotient A).animatedPoints ⟶ W}
    (hη : IsUniversalMapTo IsDerivedStack η) (s : W.left _⦋0⦌) :
    ∃ (y : W.left _⦋0⦌) (c : Edge s y), W.hom.app _ c.edge ∈ etaleCoverings k ∧
      Nonempty (Edge (imagePoint η (unitLocusChart f e)) y) := by
  refine exists_covering_edge_of_locally hT hη _ (fun t => ?_) s
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective t
  let b' : A.QuotientPoint := b
  obtain ⟨c, m, j, het, hff⟩ := exists_etale_hom_unitLocusChart f e he b'
  refine ⟨imagePoint (P := ClassicalPrestack.quotient A) η c,
    imageEdge (P := ClassicalPrestack.quotient A) η m, ?_,
    ⟨imageEdge (P := ClassicalPrestack.quotient A) η j⟩⟩
  rw [hom_app_imageEdge (P := ClassicalPrestack.quotient A) η m]
  have hflat : animatedAlgebras.IsFlat (discreteEdge m.base).edge :=
    ⟨(DiscreteValues.ringHom_discreteEdge_iff m.base RingHom.Flat.respectsIso).2 hff.flat,
      DiscreteValues.isSemilinearBaseChange_discreteEdge m.base⟩
  exact ⟨⟨hflat, (DiscreteValues.ringHom_discreteEdge_iff m.base RingHom.Etale.respectsIso).2 het⟩,
    hflat, (DiscreteValues.ringHom_discreteEdge_iff m.base
      RingHom.FaithfullyFlat.respectsIso).2 hff⟩

end Chart

end LanglandsSpectral

end
