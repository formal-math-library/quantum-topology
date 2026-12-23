import Canon.Lemmas.OblomkovRozansky.QuotientScheme
import Canon.Lemmas.FurtherNotions.FreeHilbertScheme.GluePoints
import Canon.Lemmas.FurtherNotions.FreeHilbertScheme.Slice
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The free flag Hilbert scheme is a quotient

The free flag Hilbert scheme, glued from the spectra of the rings of the functions on the charts
that `B` fixes, is the quotient of the open subscheme of the stable triples by `B`.

## Main result

* `OblomkovRozansky.FreeHilbertQuotient.exists_quotient`: the quotient map, its fibres and its
  universal property.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits FurtherTheory MatrixFactorization

namespace OblomkovRozansky.FreeHilbertQuotient

open FreeTriple

variable {n : ℕ}

/-- The inclusion of a chart of the quotient. -/
def quotientIncl (J : ChartSet n) : Spec (.of (quotientFunctions J.1)) ⟶ freeHilbertScheme n :=
  GluedSpectra.incl (quotientRings n) J

instance (J : ChartSet n) : IsOpenImmersion (quotientIncl J) :=
  inferInstanceAs (IsOpenImmersion (GluedSpectra.incl (quotientRings n) J))

theorem map_quotientIncl {J K : ChartSet n} (h : J ≤ K) :
    Spec.map (CommRingCat.ofHom (quotientRestrict h).toRingHom) ≫ quotientIncl J = quotientIncl K :=
  GluedSpectra.incl_naturality (quotientRings n) (homOfLE h)

/-- The image of a point of an intersection of charts in the quotient. -/
def quotientPoint (J : ChartSet n) (p : LocusPoint J.1) : Spec (.of ℂ) ⟶ freeHilbertScheme n :=
  Spec.map (CommRingCat.ofHom (quotientEval p).toRingHom) ≫ quotientIncl J

theorem quotientPoint_restrict {J K : ChartSet n} (h : J ≤ K) (p : LocusPoint K.1) :
    quotientPoint J (p.restrict h) = quotientPoint K p := by
  rw [quotientPoint, quotientPoint, ← map_quotientIncl h, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem coverFunction_union (J K : Finset (ChartIndex n)) (p : FreeTriple n) :
    evalAt p (coverFunction (J ∪ K)) ≠ 0 ↔
      evalAt p (coverFunction J) ≠ 0 ∧ evalAt p (coverFunction K) ≠ 0 := by
  simp only [coverFunction, map_prod, Finset.prod_ne_zero_iff, Finset.mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩, fun h i hi =>
    hi.elim (h.1 i) (h.2 i)⟩

theorem evalAt_ne_zero_of_map_eq {J L : (ChartSet n)ᵒᵖ} (h : L ⟶ J) (p : LocusPoint J.unop.1)
    {z : Spec (.of (quotientFunctions L.unop.1))}
    (hz : (GluedSpectra.spectra (quotientRings n)).map h z =
      Spec.map (CommRingCat.ofHom (quotientEval p).toRingHom) default) :
    evalAt p.1 (coverFunction L.unop.1) ≠ 0 := fun h0 =>
  (GluedSpectra.mem_range_spectra (quotientRings n) h _).1 ⟨z, hz⟩ <| by
    have e : quotientEval p (overlap J.unop.1 L.unop.1) = 0 :=
      overlap_apply_eq_zero J.unop.2 h0
    show quotientEval p (overlap J.unop.1 L.unop.1) ∈ PrimeSpectrum.asIdeal (default : Spec (.of ℂ))
    rw [e]
    exact zero_mem _

theorem quotientPoint_eq_iff {J K : ChartSet n} (p : LocusPoint J.1) (q : LocusPoint K.1) :
    quotientPoint J p = quotientPoint K q ↔ ∃ b : borelSubgroup n, borelElement b • p.1 = q.1 := by
  constructor
  · intro h
    obtain ⟨L, fi, fj, z, hp, hq⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
      (GluedSpectra.spectra (quotientRings n))).1 congr($h default)
    let p' : LocusPoint L.unop.1 := ⟨p.1, evalAt_ne_zero_of_map_eq fi p hp⟩
    let q' : LocusPoint L.unop.1 := ⟨q.1, evalAt_ne_zero_of_map_eq fj q hq⟩
    have e : quotientPoint L.unop p' = quotientPoint L.unop q' :=
      (quotientPoint_restrict (leOfHom fi.unop) p').symm.trans
        (h.trans (quotientPoint_restrict (leOfHom fj.unop) q'))
    have e' : quotientEval p' = quotientEval q' := AlgHom.ext fun a =>
      congr(($(Spec.map_injective ((cancel_mono (quotientIncl L.unop)).1 e))).hom a)
    obtain ⟨b, hb⟩ := (quotientEval_eq_iff L.unop.2).1 e'
    exact ⟨b, congrArg Subtype.val hb⟩
  · rintro ⟨b, h⟩
    have hq : evalAt q.1 (coverFunction J.1) ≠ 0 := h ▸ (borelElement b • p).2
    have hp : evalAt p.1 (coverFunction K.1) ≠ 0 := by
      rw [← inv_smul_smul (borelElement b) p.1, h]
      exact ((borelElement b)⁻¹ • q).2
    let p' : LocusPoint (J ⊔ K).1 := ⟨p.1, (coverFunction_union _ _ _).2 ⟨p.2, hp⟩⟩
    let q' : LocusPoint (J ⊔ K).1 := ⟨q.1, (coverFunction_union _ _ _).2 ⟨hq, q.2⟩⟩
    have e : quotientEval p' = quotientEval q' :=
      (quotientEval_eq_iff (J ⊔ K).2).2 ⟨b, Subtype.ext h⟩
    refine (quotientPoint_restrict (le_sup_left : J ≤ J ⊔ K) p').trans
      (Eq.trans ?_ (quotientPoint_restrict (le_sup_right : K ≤ J ⊔ K) q').symm)
    rw [quotientPoint, e]
    rfl

theorem exists_quotientIncl_eq (x : freeHilbertScheme n) : ∃ J y, quotientIncl J y = x := by
  obtain ⟨J, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective _ x
  exact ⟨J.unop, y, hy⟩

variable (n) in
/-- The charts of the quotient as an open cover. -/
def chartCover : (freeHilbertScheme n).OpenCover :=
  Scheme.Cover.mkOfCovers (ChartSet n) _ quotientIncl exists_quotientIncl_eq

instance : IsReduced (freeHilbertScheme n) := by
  have (J : (chartCover n).I₀) : IsReduced ((chartCover n).X J) := by
    have : _root_.IsReduced (quotientFunctions (Subtype.val J)) :=
      isReduced_of_injective (quotientFunctions _).val Subtype.val_injective
    exact inferInstanceAs (IsReduced (Spec (.of (quotientFunctions (Subtype.val J)))))
  exact IsReduced.of_openCover _ (chartCover n)

instance (J : Finset (ChartIndex n)) : Algebra.FiniteType ℂ (locusFunctions J) :=
  have : Algebra.FiniteType ℂ (functions n) :=
    (functions n).fg_iff_finiteType.1 isCoordinateRing_functions.1
  .trans ‹_› (IsLocalization.finiteType_of_monoid_fg (.powers (coverFunction J)) _)

instance (J : ChartSet n) : Algebra.FiniteType ℂ (quotientFunctions J.1) :=
  .of_surjective (sliceHom J.2.choose_spec) fun a => ⟨_, sliceHom_algebraMap J.2.choose_spec a⟩

theorem exists_structureMap :
    ∃ s : freeHilbertScheme n ⟶ Spec (.of ℂ), LocallyOfFiniteType s ∧ ∀ J, quotientIncl J ≫ s =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (quotientFunctions J.1))) := by
  let s : freeHilbertScheme n ⟶ Spec (.of ℂ) :=
    colimit.desc (GluedSpectra.spectra (quotientRings n))
      ⟨_, { app := fun J => Spec.map (CommRingCat.ofHom (algebraMap ℂ (quotientFunctions J.unop.1)))
            naturality := fun J K h => (Spec.map_comp _ _).symm.trans (Category.comp_id _).symm }⟩
  have hs (J : ChartSet n) : quotientIncl J ≫ s =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (quotientFunctions J.1))) :=
    colimit.ι_desc _ _
  have hf (J : ChartSet n) : LocallyOfFiniteType (quotientIncl J ≫ s) := by
    rw [hs, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (RingHom.finiteType_algebraMap).2 inferInstance
  have (J : (chartCover n).I₀) : IsAffine ((chartCover n).X J) :=
    inferInstanceAs (IsAffine (Spec _))
  exact ⟨s, (HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFiniteType)
    (chartCover n)).2 fun J => (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).1
      (hf J), hs⟩

/-! ### The scheme of the stable triples -/

/-- The inclusion of an intersection of charts in the space of all triples. -/
def locusIncl (J : ChartSet n) : Spec (.of (locusFunctions J.1)) ⟶ Spec (.of (functions n)) :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

instance (J : ChartSet n) : IsOpenImmersion (locusIncl J) :=
  have : IsLocalization.Away (coverFunction J.1) (locusFunctions J.1) :=
    inferInstanceAs (IsLocalization (.powers _) _)
  IsOpenImmersion.of_isLocalization (coverFunction J.1)

variable (n) in
/-- The open subscheme of the stable triples. -/
def stableOpen : (Spec (.of (functions n))).Opens :=
  ⨆ J : ChartSet n, (locusIncl J).opensRange

/-- The inclusion of an intersection of charts in the scheme of the stable triples. -/
def stableIncl (J : ChartSet n) : Spec (.of (locusFunctions J.1)) ⟶ (stableOpen n).toScheme :=
  IsOpenImmersion.lift (stableOpen n).ι (locusIncl J) (by
    rw [Scheme.Opens.range_ι]
    exact le_iSup (fun J : ChartSet n => (locusIncl J).opensRange) J)

theorem stableIncl_ι (J : ChartSet n) : stableIncl J ≫ (stableOpen n).ι = locusIncl J :=
  IsOpenImmersion.lift_fac _ _ _

instance (J : ChartSet n) : IsOpenImmersion (stableIncl J) :=
  have : IsOpenImmersion (stableIncl J ≫ (stableOpen n).ι) :=
    stableIncl_ι J ▸ inferInstance
  .of_comp _ (stableOpen n).ι

theorem exists_stableIncl_eq (x : (stableOpen n).toScheme) : ∃ J y, stableIncl J y = x := by
  obtain ⟨J, y, hy⟩ := TopologicalSpace.Opens.mem_iSup.1 x.2
  exact ⟨J, y, Subtype.ext ((congr($(stableIncl_ι J) y)).trans hy)⟩

/-- A triple as a point of the space of all triples. -/
def triplePoint (p : FreeTriple n) : Spec (.of ℂ) ⟶ Spec (.of (functions n)) :=
  Spec.map (CommRingCat.ofHom (evalAt p).toRingHom)

/-- A point of an intersection of charts as a point of the scheme of the stable triples. -/
def stablePoint (J : ChartSet n) (p : LocusPoint J.1) : Spec (.of ℂ) ⟶ (stableOpen n).toScheme :=
  Spec.map (CommRingCat.ofHom (locusEval p).toRingHom) ≫ stableIncl J

theorem stablePoint_ι (J : ChartSet n) (p : LocusPoint J.1) :
    stablePoint J p ≫ (stableOpen n).ι = triplePoint p.1 := by
  rw [stablePoint, Category.assoc, stableIncl_ι]
  exact (Spec.map_comp _ _).symm

/-- A point of the spectrum of an algebra is a character. -/
theorem exists_eq_map {A : Type} [CommRing A] [Algebra ℂ A] {x : Spec (.of ℂ) ⟶ Spec (.of A)}
    (hx : x ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) = 𝟙 _) :
    ∃ χ : A →ₐ[ℂ] ℂ, x = Spec.map (CommRingCat.ofHom χ.toRingHom) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective x
  have h : CommRingCat.ofHom (algebraMap ℂ A) ≫ φ = 𝟙 _ :=
    Spec.map_injective ((Spec.map_comp _ _).trans (hx.trans (Spec.map_id _).symm))
  exact ⟨{ φ.hom with commutes' := fun c => congr(($h).hom c) }, rfl⟩

theorem exists_eq_stablePoint {J : ChartSet n} {x : Spec (.of ℂ) ⟶ Spec (.of (locusFunctions J.1))}
    (hx : x ≫ stableIncl J ≫ (stableOpen n).ι ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (functions n))) = 𝟙 _) :
    ∃ p, x = Spec.map (CommRingCat.ofHom (locusEval p).toRingHom) := by
  rw [← Category.assoc (stableIncl J), stableIncl_ι, locusIncl, ← Spec.map_comp] at hx
  obtain ⟨χ, rfl⟩ := exists_eq_map hx
  obtain ⟨p, rfl⟩ := exists_eq_locusEval χ
  exact ⟨p, rfl⟩

instance : IsReduced (stableOpen n).toScheme := by
  have : _root_.IsReduced (functions n) :=
    isReduced_of_injective (functions n).val Subtype.val_injective
  exact isReduced_of_isOpenImmersion (stableOpen n).ι

instance : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ (functions n)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact (RingHom.finiteType_algebraMap).2
    ((functions n).fg_iff_finiteType.1 isCoordinateRing_functions.1)

theorem triplePoint_injective : Function.Injective (triplePoint (n := n)) := fun _ _ h =>
  isCoordinateRing_functions.2.1 (AlgHom.ext fun f => congr(($(Spec.map_injective h)).hom f))

/-- The quotient map on an intersection of charts. -/
def quotientChart (J : ChartSet n) : Spec (.of (locusFunctions J.1)) ⟶ freeHilbertScheme n :=
  Spec.map (CommRingCat.ofHom (algebraMap (quotientFunctions J.1) (locusFunctions J.1))) ≫
    quotientIncl J

theorem map_locusEval_quotientChart (J : ChartSet n) (p : LocusPoint J.1) :
    Spec.map (CommRingCat.ofHom (locusEval p).toRingHom) ≫ quotientChart J = quotientPoint J p := by
  rw [quotientChart, ← Category.assoc, ← Spec.map_comp]
  rfl

/-- Maps on the charts that agree on the stable triples glue. -/
theorem existsUnique_glue_stable {Y : Scheme}
    (f : ∀ J : ChartSet n, Spec (.of (locusFunctions J.1)) ⟶ Y)
    (h : ∀ (J K : ChartSet n) (p : LocusPoint J.1) (q : LocusPoint K.1), p.1 = q.1 →
      Spec.map (CommRingCat.ofHom (locusEval p).toRingHom) ≫ f J =
        Spec.map (CommRingCat.ofHom (locusEval q).toRingHom) ≫ f K) :
    ∃! g : (stableOpen n).toScheme ⟶ Y, ∀ J, stableIncl J ≫ g = f J := by
  refine existsUnique_glue_of_points ((stableOpen n).ι ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (functions n)))) stableIncl exists_stableIncl_eq f
    fun J K x y hxy hx => ?_
  have hy : y ≫ stableIncl K ≫ (stableOpen n).ι ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (functions n))) = 𝟙 _ := by
    rw [← Category.assoc] at hx ⊢
    rw [← hxy, hx]
  obtain ⟨p, rfl⟩ := exists_eq_stablePoint hx
  obtain ⟨q, rfl⟩ := exists_eq_stablePoint hy
  exact h J K p q (triplePoint_injective ((stablePoint_ι J p).symm.trans
    ((congrArg (· ≫ (stableOpen n).ι) hxy).trans (stablePoint_ι K q))))

variable (n) in
/-- The quotient map on the charts glues. -/
theorem exists_quotientMap : ∃ π : (stableOpen n).toScheme ⟶ freeHilbertScheme n,
    ∀ J, stableIncl J ≫ π = quotientChart J :=
  (existsUnique_glue_stable quotientChart fun J K p q h => by
    rw [map_locusEval_quotientChart, map_locusEval_quotientChart]
    exact (quotientPoint_eq_iff p q).2 ⟨1, by rw [map_one, one_smul, h]⟩).exists

/-- Maps on the charts of the quotient that agree on its points glue. -/
theorem existsUnique_glue_quotient {Y : Scheme}
    (f : ∀ J : ChartSet n, Spec (.of (quotientFunctions J.1)) ⟶ Y)
    (h : ∀ (J K : ChartSet n) (p : LocusPoint J.1) (q : LocusPoint K.1) (b : borelSubgroup n),
      borelElement b • p.1 = q.1 → Spec.map (CommRingCat.ofHom (quotientEval p).toRingHom) ≫ f J =
        Spec.map (CommRingCat.ofHom (quotientEval q).toRingHom) ≫ f K) :
    ∃! g : freeHilbertScheme n ⟶ Y, ∀ J, quotientIncl J ≫ g = f J := by
  obtain ⟨s, hs, hs'⟩ := exists_structureMap (n := n)
  refine existsUnique_glue_of_points s quotientIncl exists_quotientIncl_eq f
    fun J K x y hxy hx => ?_
  have hy : y ≫ quotientIncl K ≫ s = 𝟙 _ := by
    rw [← Category.assoc] at hx ⊢
    rw [← hxy, hx]
  rw [hs'] at hx hy
  obtain ⟨χ, rfl⟩ := exists_eq_map hx
  obtain ⟨ψ, rfl⟩ := exists_eq_map hy
  obtain ⟨p, rfl⟩ := exists_eq_quotientEval J.2 χ
  obtain ⟨q, rfl⟩ := exists_eq_quotientEval K.2 ψ
  obtain ⟨b, hb⟩ := (quotientPoint_eq_iff p q).1 hxy
  exact h J K p q b hb

theorem exists_stablePoint_eq {p : FreeTriple n} {x : Spec (.of ℂ) ⟶ (stableOpen n).toScheme}
    (hx : x ≫ (stableOpen n).ι = triplePoint p) :
    ∃ (J : ChartSet n) (h : evalAt p (coverFunction J.1) ≠ 0), stablePoint J ⟨p, h⟩ = x := by
  obtain ⟨J, y, hy⟩ := TopologicalSpace.Opens.mem_iSup.1 (x default).2
  have hy' : locusIncl J y = triplePoint p default := hy.trans congr($hx default)
  have h : evalAt p (coverFunction J.1) ≠ 0 := fun h0 => by
    have h1 : coverFunction J.1 ∈ PrimeSpectrum.asIdeal (triplePoint p default) := by
      show evalAt p (coverFunction J.1) ∈ PrimeSpectrum.asIdeal (default : Spec (.of ℂ))
      rw [h0]
      exact zero_mem _
    rw [← hy'] at h1
    exact (PrimeSpectrum.isPrime y).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_algebraMap_coverFunction)
  exact ⟨J, h, (cancel_mono (stableOpen n).ι).1 ((stablePoint_ι J _).trans hx.symm)⟩

theorem exists_point_iff (p : FreeTriple n) :
    p ∈ stableLocus n ↔ ∃ x, x ≫ (stableOpen n).ι = triplePoint p := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (mem_stableLocus_iff_exists_chart p).1 h
    exact ⟨_, stablePoint_ι ⟨{w}, Finset.singleton_nonempty w⟩ ⟨p, by
      simpa [coverFunction] using hw⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨J, h, -⟩ := exists_stablePoint_eq hx
    obtain ⟨w, hw⟩ := J.2
    refine (mem_stableLocus_iff_exists_chart p).2 ⟨w, ?_⟩
    rw [coverFunction, map_prod, Finset.prod_ne_zero_iff] at h
    exact h w hw

theorem stable_hom_ext {Y : Scheme} {f g : (stableOpen n).toScheme ⟶ Y}
    (h : ∀ J p, stablePoint J p ≫ f = stablePoint J p ≫ g) : f = g := by
  refine ext_of_point_comp_eq ((stableOpen n).ι ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (functions n)))) fun x hx => ?_
  rw [← Category.assoc] at hx
  obtain ⟨χ, hχ⟩ := exists_eq_map hx
  obtain ⟨p, rfl⟩ := isCoordinateRing_functions.2.2 χ
  obtain ⟨J, hp, rfl⟩ := exists_stablePoint_eq (p := p) hχ
  exact h J _

/-- The slice of an intersection of charts, as a section of the quotient map. -/
def slice (J : ChartSet n) : Spec (.of (quotientFunctions J.1)) ⟶ Spec (.of (locusFunctions J.1)) :=
  Spec.map (CommRingCat.ofHom (sliceHom J.2.choose_spec).toRingHom)

theorem slice_quotientChart (J : ChartSet n) : slice J ≫ quotientChart J = quotientIncl J := by
  have h : CommRingCat.ofHom (algebraMap (quotientFunctions J.1) (locusFunctions J.1)) ≫
      CommRingCat.ofHom (sliceHom J.2.choose_spec).toRingHom = 𝟙 _ :=
    CommRingCat.hom_ext (RingHom.ext (sliceHom_algebraMap _))
  rw [slice, quotientChart, ← Category.assoc, ← Spec.map_comp, h, Spec.map_id, Category.id_comp]

theorem map_quotientEval_slice (J : ChartSet n) (p : LocusPoint J.1) {Y : Scheme}
    (f : (stableOpen n).toScheme ⟶ Y) :
    Spec.map (CommRingCat.ofHom (quotientEval p).toRingHom) ≫ slice J ≫ stableIncl J ≫ f =
      stablePoint J (slicePoint J.2.choose_spec p) ≫ f := by
  rw [stablePoint, slice, ← Category.assoc, ← Spec.map_comp, Category.assoc]
  rfl

theorem quotientPoint_slicePoint (J : ChartSet n) (p : LocusPoint J.1) :
    quotientPoint J (slicePoint J.2.choose_spec p) = quotientPoint J p :=
  (quotientPoint_eq_iff _ _).2 ⟨borelPart J.2.choose_spec p,
    congrArg Subtype.val (smul_inv_smul (borelElement (borelPart J.2.choose_spec p)) p)⟩

/-- **The free flag Hilbert scheme is the quotient of the stable triples by `B`.**  The stable
triples are the points of an open subscheme `U` of the space of all triples.  There is a map `π`
from `U` to the free flag Hilbert scheme whose fibres are the orbits of `B`, and each map from `U`
that is constant on these factors through `π` in exactly one way. -/
theorem exists_quotient (n : ℕ) :
    ∃ (U : (Spec (.of (functions n))).Opens) (π : U.toScheme ⟶ freeHilbertScheme n),
      (∀ p, p ∈ stableLocus n ↔ ∃ x, x ≫ U.ι = triplePoint p) ∧
      (∀ p q x y, x ≫ U.ι = triplePoint p → y ≫ U.ι = triplePoint q →
        (x ≫ π = y ≫ π ↔ ∃ b : borelSubgroup n, borelElement b • p = q)) ∧
      ∀ {Y : Scheme} (f : U.toScheme ⟶ Y),
        (∀ x y : Spec (.of ℂ) ⟶ U.toScheme, x ≫ π = y ≫ π → x ≫ f = y ≫ f) → ∃! g, π ≫ g = f := by
  obtain ⟨π, hπ⟩ := exists_quotientMap n
  have hp (J : ChartSet n) (p : LocusPoint J.1) : stablePoint J p ≫ π = quotientPoint J p := by
    rw [stablePoint, Category.assoc, hπ, map_locusEval_quotientChart]
  refine ⟨stableOpen n, π, exists_point_iff, fun p q x y hx hy => ?_, fun {Y} f hf => ?_⟩
  · obtain ⟨J, hJ, rfl⟩ := exists_stablePoint_eq hx
    obtain ⟨K, hK, rfl⟩ := exists_stablePoint_eq hy
    rw [hp, hp]
    exact quotientPoint_eq_iff _ _
  · obtain ⟨g, hg, hu⟩ := existsUnique_glue_quotient (fun J => slice J ≫ stableIncl J ≫ f)
      fun J K p q b hb => by
        rw [map_quotientEval_slice, map_quotientEval_slice]
        refine hf _ _ ?_
        rw [hp, hp, quotientPoint_slicePoint, quotientPoint_slicePoint]
        exact (quotientPoint_eq_iff p q).2 ⟨b, hb⟩
    refine ⟨g, stable_hom_ext fun J p => ?_, fun g' hg' => hu g' fun J => ?_⟩
    · rw [← Category.assoc, hp, quotientPoint, Category.assoc, hg, map_quotientEval_slice]
      exact hf _ _ (by rw [hp, hp, quotientPoint_slicePoint])
    · rw [← slice_quotientChart, Category.assoc, ← hπ, Category.assoc, hg']

end OblomkovRozansky.FreeHilbertQuotient
