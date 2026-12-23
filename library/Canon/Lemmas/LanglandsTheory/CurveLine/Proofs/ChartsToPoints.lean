import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.LanglandsTheory.CurveLine.PointArrows
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.SchemeTrivial
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.OpenPoints

/-!
# Lines on a scheme are seen at formally smooth charts

A point of a scheme in the reduction of an algebra of finite type lies, near each prime, in a
chart with formally smooth algebra, and then it is the target of an arrow out of the chart: the map
of reductions lifts.  So a crystal that is a line at charts covering the scheme is one at all
points of finite type, and if it is its own square it is the structure crystal.

## Main results

* `LanglandsTheory.CrystalPoint.isLineAt_of_charts`.
* `LanglandsTheory.CrystalPoint.sheafClass_eq_one_of_idempotent_charts`.
* `LanglandsTheory.CrystalPoint.sheafClass_eq_one_of_idempotent_smooth`: the same on a smooth scheme.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack TopologicalSpace

noncomputable section

namespace LanglandsTheory.CrystalPoint

open DeRhamLine (finiteTypeAlgebras)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- A point with algebra of finite type is one in the reduction of that algebra. -/
theorem exists_ofReductionPoint_eq (z : CrystalPoint (schemePrestack X))
    (h : Algebra.FiniteType k z.alg) :
    ∃ z' : ReductionPoint X, (ofReductionPoint X).obj z' = z := by
  obtain ⟨R, ⟨P, q⟩, hp⟩ := z
  change P = _ at hp
  subst hp
  let S := (Scheme.schemePoints (CommRingCat.of k)).obj X
  refine ⟨⟨⟨R, h⟩, S.map ((resolvedReductionIso k).hom.app R) q⟩, ?_⟩
  have hq : S.map ((resolvedReductionIso k).inv.app R)
      (S.map ((resolvedReductionIso k).hom.app R) q) = q := by
    rw [← Functor.map_comp_apply, Iso.hom_inv_id_app, Functor.map_id_apply]
  change (⟨R, ⟨_, S.map ((resolvedReductionIso k).inv.app R)
    (S.map ((resolvedReductionIso k).hom.app R) q)⟩, _⟩ : CrystalPoint (schemePrestack X)) = _
  congr 1
  exact congrArg (fun q => (⟨(resolvedReduction k).obj R, q⟩ : S.Elements)) hq

omit [CharZero k] in
/-- Near each prime a point is the target of an arrow out of a formally smooth chart through it. -/
theorem exists_localisation_chart
    {P : ReductionPoint X → Prop}
    (hcharts : ∀ x : X.left, ∃ c : ReductionPoint X, Algebra.FormallySmooth k c.1.obj ∧
      IsOpenImmersion c.2.left ∧ x ∈ Set.range c.2.left ∧ P c)
    (z : ReductionPoint X) (p : PrimeSpectrum z.1.obj) :
    ∃ (g : z.1.obj) (w c : ReductionPoint X) (f : z ⟶ w),
      g ∉ p.asIdeal ∧
      (letI := f.1.hom.hom.toRingHom.toAlgebra; IsLocalization.Away g w.1.obj) ∧
      P c ∧ Nonempty (c ⟶ w) := by
  have : Algebra.FiniteType k z.1.obj := z.1.property
  let π := Ideal.Quotient.mk (nilradical z.1.obj)
  have hker : RingHom.ker π ≤ p.asIdeal :=
    Ideal.mk_ker.le.trans (nilradical_le_prime p.asIdeal)
  let p' : PrimeSpectrum (z.1.obj ⧸ nilradical z.1.obj) :=
    ⟨p.asIdeal.map π, Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker⟩
  obtain ⟨c, hsm, hopen, hc, hPc⟩ := hcharts (z.2.left p')
  obtain ⟨_, ⟨g', rfl⟩, hg', hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show p' ∈ z.2.left ⁻¹' Set.range c.2.left from hc)
      ((c.2.left.isOpenEmbedding.isOpen_range).preimage z.2.left.continuous)
  obtain ⟨(g : z.1.obj), rfl⟩ := Ideal.Quotient.mk_surjective g'
  let L : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away g)
  let ι : z.1.obj ⟶ L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k z.1.obj (Localization.Away g))
  have hL : Algebra.FiniteType k L :=
    Algebra.FiniteType.trans (S := z.1.obj) ‹_›
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g) (Localization.Away g))
  let S := (Scheme.schemePoints (CommRingCat.of k)).obj X
  let x := S.map ((CommAlgCat.nilradicalReduction k).map ι) z.2
  let w : ReductionPoint X := ⟨⟨L, hL⟩, x⟩
  let f : z ⟶ w := CategoryOfElements.homMk z w (ObjectProperty.homMk ι) rfl
  refine ⟨g, w, c, f, fun h => hg' (Ideal.mem_map_of_mem π h), ?_, hPc, ?_⟩
  · exact (show (IsScalarTower.toAlgHom k z.1.obj (Localization.Away g)).toRingHom.toAlgebra =
      (inferInstance : Algebra z.1.obj (Localization.Away g)) from
        Algebra.algebra_ext _ _ fun _ => rfl) ▸
      (inferInstance : IsLocalization.Away g (Localization.Away g))
  have hrange : Set.range x.left ⊆ Set.range c.2.left := by
    rintro _ ⟨q, rfl⟩
    refine hsub ?_
    change Ideal.Quotient.mk _ g ∉
      (PrimeSpectrum.comap ((CommAlgCat.nilradicalReduction k).map ι).hom.toRingHom q).asIdeal
    exact fun h => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
      ((IsLocalization.Away.algebraMap_isUnit g).map (Ideal.Quotient.mk (nilradical L))))
  obtain ⟨h, hh, -⟩ := Scheme.existsUnique_algSpec_lift c.2 x hrange
  have : IsNoetherianRing L := Algebra.FiniteType.isNoetherianRing k L
  let l := Algebra.FormallySmooth.lift (nilradical L)
    (IsNoetherianRing.isNilpotent_nilradical L)
    (h.hom.comp (Ideal.Quotient.mkₐ k (nilradical c.1.obj)))
  refine ⟨CategoryOfElements.homMk c w (ObjectProperty.homMk (CommAlgCat.ofHom l)) ?_⟩
  have hl : (CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom l) = h := by
    ext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Algebra.FormallySmooth.mk_lift _ _ _ a
  change S.map ((CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom l)) c.2 = x
  rw [hl]
  exact hh

variable {F : (Prestack.QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **A crystal that is a line at formally smooth charts covering the scheme is one at all points
of finite type.** -/
theorem isLineAt_of_charts
    (hcharts : ∀ x : X.left, ∃ c : ReductionPoint X, Algebra.FormallySmooth k c.1.obj ∧
      IsOpenImmersion c.2.left ∧ x ∈ Set.range c.2.left ∧
        IsLineAt F ((ofReductionPoint X).obj c))
    (z : CrystalPoint (schemePrestack X)) (hz : Algebra.FiniteType k z.alg) : IsLineAt F z := by
  obtain ⟨z, rfl⟩ := exists_ofReductionPoint_eq z hz
  refine IsLineAt.of_localisations fun p => ?_
  obtain ⟨g, w, c, f, hg, hloc, hc, ⟨φ⟩⟩ := exists_localisation_chart hcharts z p
  exact ⟨g, (ofReductionPoint X).obj w, (ofReductionPoint X).map f, hg, hloc,
    hc.of_arrow ((ofReductionPoint X).map φ)⟩

/-- **An idempotent crystal on a scheme that is a line at formally smooth charts covering it is
the structure crystal.** -/
theorem sheafClass_eq_one_of_idempotent_charts (hT : InfinityCat.IsEquivalence (toAnimated k))
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] (h : sheafClass F * sheafClass F = sheafClass F)
    (hcharts : ∀ x : X.left, ∃ c : ReductionPoint X, Algebra.FormallySmooth k c.1.obj ∧
      IsOpenImmersion c.2.left ∧ x ∈ Set.range c.2.left ∧
        IsLineAt F ((ofReductionPoint X).obj c)) :
    sheafClass F = 1 :=
  sheafClass_eq_one_of_idempotent_lines hT h
    (fun z hz => (isLineAt_of_charts hcharts z hz).homologyVanishes)
    fun z hz => (isLineAt_of_charts hcharts z hz).invertible

omit [CharZero k] in
/-- An affine open of a smooth scheme is the range of a chart with smooth algebra. -/
theorem exists_smooth_chart_range_eq [Smooth X.hom] {U : X.left.Opens} (hU : IsAffineOpen U) :
    ∃ c : ReductionPoint X, Algebra.Smooth k c.1.obj ∧ IsOpenImmersion c.2.left ∧
      Set.range c.2.left = (U : Set X.left) := by
  obtain ⟨B, j, hj, hrange⟩ := Scheme.exists_algSpec_range_eq hU
  have hB : Algebra.Smooth k B := by
    have hs : Smooth ((algSpec (CommRingCat.of k)).obj (op B)).hom := by
      rw [← Over.w j]
      infer_instance
    exact RingHom.smooth_algebraMap.1 (HasRingHomProperty.Spec_iff.1 hs)
  have : IsReduced B := Algebra.Smooth.isReduced_of_field k
  let S := (Scheme.schemePoints (CommRingCat.of k)).obj X
  let π : B ⟶ (CommAlgCat.nilradicalReduction k).obj B := (CommAlgCat.toReduction k).app B
  have hπ : Function.Bijective π.hom :=
    ⟨(RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk (nilradical B))).2
      (Ideal.mk_ker.trans (nilradical_eq_zero B)), Ideal.Quotient.mk_surjective⟩
  have : IsIso π := (ConcreteCategory.isIso_iff_bijective π).2 hπ
  have : IsIso ((algSpec (CommRingCat.of k)).map π.op).left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((algSpec (CommRingCat.of k)).map π.op)))
  refine ⟨⟨⟨B, inferInstanceAs (Algebra.FiniteType k B)⟩, S.map π j⟩, hB, ?_, ?_⟩
  · change IsOpenImmersion (((algSpec (CommRingCat.of k)).map π.op).left ≫ j.left)
    infer_instance
  · change Set.range (((algSpec (CommRingCat.of k)).map π.op).left ≫ j.left) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.2 (Surjective.surj (f := ((algSpec (CommRingCat.of k)).map π.op).left)),
      Set.image_univ, hrange]

omit [CharZero k] in
/-- A smooth scheme is covered by charts with smooth algebras. -/
theorem exists_smooth_chart [Smooth X.hom] (x : X.left) :
    ∃ c : ReductionPoint X, Algebra.Smooth k c.1.obj ∧ IsOpenImmersion c.2.left ∧
      x ∈ Set.range c.2.left := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  obtain ⟨c, hs, ho, hrange⟩ := exists_smooth_chart_range_eq hU
  exact ⟨c, hs, ho, hrange.ge hx⟩

/-- **An idempotent crystal on a smooth scheme that is a line at the smooth charts is the structure
crystal.** -/
theorem sheafClass_eq_one_of_idempotent_smooth (hT : InfinityCat.IsEquivalence (toAnimated k))
    [Smooth X.hom] [IsSeparated X.hom] (h : sheafClass F * sheafClass F = sheafClass F)
    (hline : ∀ c : ReductionPoint X, Algebra.Smooth k c.1.obj → IsOpenImmersion c.2.left →
      IsLineAt F ((ofReductionPoint X).obj c)) :
    sheafClass F = 1 :=
  sheafClass_eq_one_of_idempotent_charts hT h fun x =>
    let ⟨c, hs, ho, hx⟩ := exists_smooth_chart x
    ⟨c, hs.formallySmooth, ho, hx, hline c hs ho⟩

end LanglandsTheory.CrystalPoint

end
