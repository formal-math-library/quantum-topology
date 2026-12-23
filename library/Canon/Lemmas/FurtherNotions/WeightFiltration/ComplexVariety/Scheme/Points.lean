/-
The scheme of a complex variety and its complex points.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.Gluing
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.SpecPoints

/-!
# The scheme of a complex variety

The spectra of the rings of regular functions of the affine parts of a complex variety glue to a
scheme over `ℂ`.  The points of the variety are the complex points of the scheme, with the same
classical topology and the same regular functions.

## Main definitions

* `FurtherNotions.ComplexVariety.toScheme X`: the scheme.
* `FurtherNotions.ComplexVariety.pointsHomeomorph X`: the points of the variety as complex points.

## Main results

* `FurtherNotions.ComplexVariety.isSectionAt_toPoint_iff`: the regular functions agree.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Set Topology
open StatementNotions.SchemePoints
open FurtherTheory.AnalyticPoints (map isOpenEmbedding_map range_map_eq_pointsIn)

noncomputable section

namespace FurtherNotions.ComplexVariety

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M}

/-- The values of regular functions at a point. -/
def evalAt {U : Set M} (x : U) : X.functions U →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) x).comp (X.functions U).val

section Chart

variable {U : Set M} {n : ℕ} {f : M → Fin n → ℂ} (hf : IsRegularChart X.IsRegularAt U f)

/-- The polynomials in the coordinates of a chart as regular functions. -/
def polynomialHom : MvPolynomial (Fin n) ℂ →ₐ[ℂ] X.functions U where
  toFun P := X.toFunctions (fun x => eval (f x) P) fun _ hx => hf.isRegularAt_eval hx P
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' P Q := Subtype.ext (funext fun x => map_mul (eval (f x)) P Q)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' P Q := Subtype.ext (funext fun x => map_add (eval (f x)) P Q)
  commutes' c := Subtype.ext (funext fun _ => eval_C c)

theorem polynomialHom_surjective : Function.Surjective (polynomialHom hf) := by
  rintro ⟨z, w, hw, hz⟩
  obtain ⟨P, hP⟩ := hf.exists_eq_eval hw
  exact ⟨P, Subtype.ext (funext fun x => (hP x x.2).symm.trans (hz x).symm)⟩

include hf in
/-- **The characters of the ring of regular functions** are the points. -/
theorem evalAt_bijective : Function.Bijective (evalAt (X := X) (U := U)) := by
  constructor
  · intro x y hxy
    refine Subtype.ext (hf.injOn x.2 y.2 (funext fun i => ?_))
    have h := DFunLike.congr_fun hxy (polynomialHom hf (MvPolynomial.X i))
    exact (eval_X i).symm.trans (h.trans (eval_X i))
  · intro φ
    have h (P : MvPolynomial (Fin n) ℂ) :
        φ (polynomialHom hf P) = eval (fun i => φ (polynomialHom hf (MvPolynomial.X i))) P := by
      rw [← aeval_eq_eval]
      exact DFunLike.congr_fun (f := φ.comp (polynomialHom hf)) (g := aeval _)
        (algHom_ext fun i =>
          (aeval_X (fun i => φ (polynomialHom hf (MvPolynomial.X i))) i).symm) P
    obtain ⟨x, hx, hxφ⟩ : (fun i => φ (polynomialHom hf (MvPolynomial.X i))) ∈ f '' U := by
      by_contra hv
      obtain ⟨P, hP, hPU⟩ := exists_eval_ne_zero_of_notMem hf.2.2.1 hv
      rw [← h] at hP
      refine hP ((congrArg φ ?_).trans (map_zero φ))
      exact Subtype.ext (funext fun x => hPU _ ⟨x, x.2, rfl⟩)
    refine ⟨⟨x, hx⟩, AlgHom.ext fun a => ?_⟩
    obtain ⟨P, rfl⟩ := polynomialHom_surjective hf a
    rw [h, ← hxφ]
    rfl

/-- The points of the spectrum of the ring of regular functions. -/
def chartPoint (x : U) : analyticPoints (specAlgebra (X.functions U)) := specPoint (evalAt x)

include hf in
theorem chartPoint_bijective : Function.Bijective (chartPoint (X := X) (U := U)) :=
  Function.Bijective.comp ⟨specPoint_injective, specPoint_surjective⟩ (evalAt_bijective hf)

include hf in
/-- The chart of the spectrum. -/
theorem exists_isRegularChart_chartPoint :
    ∃ f' : analyticPoints (specAlgebra (X.functions U)) → Fin n → ℂ,
      IsRegularChart IsSectionAt univ f' ∧ ∀ x : U, f' (chartPoint x) = f x := by
  let π : MvPolynomial (Fin n) ℂ →+* Γ((specAlgebra (X.functions U)).left, ⊤) :=
    (Scheme.ΓSpecIso (.of (X.functions U))).inv.hom.comp (polynomialHom hf).toRingHom
  have hπ : Function.Surjective π :=
    (Scheme.ΓSpecIso (.of (X.functions U))).commRingCatIsoToRingEquiv.symm.surjective.comp
      (polynomialHom_surjective hf)
  have hC : π.comp C = constHom (X := specAlgebra (X.functions U)) ⊤ := by
    rw [constHom_specAlgebra, RingHom.comp_assoc]
    exact congrArg _ (RingHom.ext (polynomialHom hf).commutes)
  let f' (p : analyticPoints (specAlgebra (X.functions U))) : Fin n → ℂ :=
    coordinates π ⟨p, FurtherTheory.AnalyticPoints.le_preimage_top_of p⟩
  have h1 : IsRegularChart IsSectionAt (pointsIn ⊤) f' := isAffineChart_pointsIn
    (isAffineOpen_top _) hπ hC fun _ => rfl
  rw [pointsIn_top] at h1
  refine ⟨f', h1, fun x => funext fun i => ?_⟩
  refine (evalHom_specPoint (evalAt x) _ (polynomialHom hf (MvPolynomial.X i))).trans ?_
  exact eval_X i

end Chart

variable (X) in
/-- The **scheme of a complex variety**, glued from the spectra of the rings of regular functions on
its affine parts. -/
def toScheme : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (colimit.desc (specDiagram X)
    { pt := Spec (.of ℂ)
      ι :=
        { app := fun U => (specAlgebra (X.functions U.1)).hom
          naturality := fun U V f => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            exact (Spec.map_comp _ _).symm } })

/-- The inclusion of an affine part. -/
def partHom (U : X.AffinePart) : specAlgebra (X.functions U.1) ⟶ toScheme X :=
  Over.homMk (colimit.ι (specDiagram X) U) (colimit.ι_desc _ _)

instance (U : X.AffinePart) : IsOpenImmersion (partHom U).left :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (specDiagram X) U))

/-- Affine parts contain, around every common point, a common part where a function is not zero. -/
theorem AffinePart.exists_le_le {U V : X.AffinePart} {x : M} (hU : x ∈ U.1) (hV : x ∈ V.1) :
    ∃ W : X.AffinePart, x ∈ W.1 ∧ W ≤ U ∧ W ≤ V := by
  have key (U V : X.AffinePart) (hU : x ∈ U.1) (hV : x ∈ V.1) :
      ∃ (g : M → ℂ) (hg : ∀ x ∈ U.1, X.IsRegularAt g x), g x ≠ 0 ∧ (U.sep hg).1 ⊆ V.1 := by
    obtain ⟨n, f, hf⟩ := U.2
    obtain ⟨m, f', hf'⟩ := V.2
    obtain ⟨_, Q, hQ, h⟩ := hf.exists_fraction hU (hf'.isRegularAt_indicator hV (subset_refl _)) hV
      (hf'.isRegularAt_indicator hV (subset_refl _))
    exact ⟨_, fun y hy => hf.isRegularAt_eval hy Q, hQ, fun y hy =>
      by_contra fun hyV => hy.2 ((h y hy.1).2 hyV)⟩
  obtain ⟨g, hg, hgx, hgV⟩ := key U V hU hV
  obtain ⟨k, hk, hkx, hkU⟩ := key V (U.sep hg) hV ⟨hU, hgx⟩
  refine ⟨V.sep hk, ⟨hV, hkx⟩, le_trans (b := U.sep hg) ?_ ⟨g, hg, rfl⟩, ⟨k, hk, rfl⟩⟩
  refine ⟨k, fun y hy => hk y (hgV hy), Set.ext fun y => ⟨fun hy => ⟨hkU hy, hy.2⟩, fun hy => ?_⟩⟩
  exact ⟨hgV hy.1, hy.2⟩

/-- Every point lies in an affine part. -/
theorem exists_affinePart (x : M) : ∃ U : X.AffinePart, x ∈ U.1 := by
  obtain ⟨U, n, f, hx, h⟩ := X.exists_isRegularChart x
  exact ⟨⟨U, n, f, h⟩, hx⟩

variable (X) in
/-- A point of a variety as a point of its scheme. -/
def toPoint (x : M) : analyticPoints (toScheme X) :=
  map (partHom (exists_affinePart x).choose) (chartPoint ⟨x, (exists_affinePart x).choose_spec⟩)

theorem map_chartPoint_eq_of_le {U V : X.AffinePart} (h : U ≤ V) (x : U.1) :
    map (partHom U) (chartPoint x) =
      map (partHom V) (chartPoint ⟨x, AffinePart.subset h x.2⟩) := by
  refine toHom_injective ?_
  show Spec.map (CommRingCat.ofHom (evalAt x).toRingHom) ≫ colimit.ι (specDiagram X) U =
    Spec.map (CommRingCat.ofHom (evalAt ⟨x.1, AffinePart.subset h x.2⟩).toRingHom) ≫
      colimit.ι (specDiagram X) V
  rw [← colimit.w (specDiagram X) (homOfLE h)]
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ colimit.ι (specDiagram X) V) (Spec.map_comp _ _).symm

theorem toPoint_eq (U : X.AffinePart) (x : U.1) :
    X.toPoint x.1 = map (partHom U) (chartPoint x) := by
  obtain ⟨W, hx, h, h'⟩ := AffinePart.exists_le_le (exists_affinePart x.1).choose_spec x.2
  exact (map_chartPoint_eq_of_le h ⟨x, hx⟩).symm.trans (map_chartPoint_eq_of_le h' ⟨x, hx⟩)

/-- The point of a variety lies in the open subscheme of an affine part when it does so in the
variety. -/
theorem toPoint_mem_pointsIn {U : X.AffinePart} {x : M} :
    X.toPoint x ∈ pointsIn (partHom U).left.opensRange ↔ x ∈ U.1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨V, hV⟩ := X.exists_affinePart x
    rw [toPoint_eq V ⟨x, hV⟩] at h
    obtain ⟨y, hy⟩ := mem_pointsIn_iff.1 h
    obtain ⟨W, i, j, w, -, hw⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (specDiagram X)).1 hy
    obtain ⟨g, hg, hW⟩ := leOfHom j
    refine AffinePart.subset (leOfHom i) (hW.ge ⟨hV, fun hgx => ?_⟩)
    have h1 : X.toFunctions g hg ∈
        ((specDiagram X).map j w : PrimeSpectrum (X.functions V.1)).asIdeal := by
      rw [hw]
      show evalAt ⟨x, hV⟩ (X.toFunctions g hg) ∈
        ((default : Spec (.of ℂ)) : PrimeSpectrum ℂ).asIdeal
      rw [show evalAt ⟨x, hV⟩ (X.toFunctions g hg) = 0 from hgx]
      exact zero_mem _
    obtain ⟨n, f, hf⟩ := V.2
    have := isLocalization_restrict hf hg hW
    let := (X.restrict (AffinePart.subset (leOfHom j))).toRingHom.toAlgebra
    exact (w : PrimeSpectrum (X.functions W.1)).2.ne_top (Ideal.eq_top_of_isUnit_mem _ h1
      (IsLocalization.Away.algebraMap_isUnit (S := X.functions W.1) (X.toFunctions g hg)))
  · rw [toPoint_eq U ⟨x, h⟩, ← range_map_eq_pointsIn]
    exact mem_range_self _

theorem toPoint_bijective : Function.Bijective X.toPoint := by
  constructor
  · intro x y hxy
    obtain ⟨U, hU⟩ := X.exists_affinePart x
    have hy : y ∈ U.1 := toPoint_mem_pointsIn.1 (hxy ▸ toPoint_mem_pointsIn.2 hU)
    rw [toPoint_eq U ⟨x, hU⟩, toPoint_eq U ⟨y, hy⟩] at hxy
    obtain ⟨n, f, hf⟩ := U.2
    exact congrArg Subtype.val ((chartPoint_bijective hf).1
      (FurtherTheory.AnalyticPoints.injective_map (partHom U) hxy))
  · intro q
    obtain ⟨U, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (specDiagram X) (basePoint q)
    have h1 : q ∈ pointsIn (partHom U).left.opensRange := mem_pointsIn_iff.2 ⟨y, hy⟩
    rw [← range_map_eq_pointsIn] at h1
    obtain ⟨p, rfl⟩ := h1
    obtain ⟨n, f, hf⟩ := U.2
    obtain ⟨x, rfl⟩ := (chartPoint_bijective hf).2 p
    exact ⟨x, toPoint_eq U x⟩

/-- The regular functions of a variety are those of its scheme. -/
theorem isSectionAt_toPoint_iff {z : analyticPoints (toScheme X) → ℂ} {x : M} :
    IsSectionAt z (X.toPoint x) ↔ X.IsRegularAt (z ∘ X.toPoint) x := by
  obtain ⟨U, hx⟩ := X.exists_affinePart x
  obtain ⟨n, f, hf⟩ := U.2
  obtain ⟨f', hf', h⟩ := exists_isRegularChart_chartPoint hf
  rw [toPoint_eq U ⟨x, hx⟩, isSectionAt_map_iff, hf'.2.2.2 _ (mem_univ _), hf.2.2.2 x hx, h]
  refine exists_congr fun P => exists_congr fun Q => and_congr_right fun _ => ?_
  simp only [mem_univ, true_imp_iff, (chartPoint_bijective hf).2.forall, h, Subtype.forall]
  refine forall₂_congr fun y hy => ?_
  rw [Function.comp_apply, Function.comp_apply, toPoint_eq U ⟨y, hy⟩]

/-- The points of a variety, with the classical topology, are those of its scheme. -/
theorem isOpenEmbedding_chartPoint {U : Set M} {n : ℕ} {f : M → Fin n → ℂ}
    (hf : IsRegularChart X.IsRegularAt U f) : IsOpenEmbedding (chartPoint (X := X) (U := U)) := by
  obtain ⟨f', hf', h⟩ := exists_isRegularChart_chartPoint hf
  have h1 : IsEmbedding f' := hf'.2.1.comp (Homeomorph.Set.univ _).symm.isEmbedding
  have h2 : IsEmbedding (f' ∘ chartPoint (X := X) (U := U)) := by
    rw [show f' ∘ chartPoint = U.domRestrict f from funext h]
    exact hf.2.1
  have h3 : Continuous (chartPoint (X := X) (U := U)) :=
    h1.isInducing.continuous_iff.2 h2.continuous
  refine ⟨IsEmbedding.of_comp h3 h1.continuous h2, ?_⟩
  rw [(chartPoint_bijective hf).2.range_eq]
  exact isOpen_univ

variable (X) in
/-- **The points of a variety are the complex points of its scheme**, with the classical topology. -/
def pointsHomeomorph : M ≃ₜ analyticPoints (toScheme X) := by
  have h (x : M) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ IsOpenEmbedding (U.domRestrict X.toPoint) := by
    obtain ⟨U, hx⟩ := X.exists_affinePart x
    obtain ⟨n, f, hf⟩ := U.2
    refine ⟨U.1, hf.1, hx, ?_⟩
    rw [show U.1.domRestrict X.toPoint = map (partHom U) ∘ chartPoint from funext (toPoint_eq U)]
    exact (isOpenEmbedding_map (partHom U)).comp (isOpenEmbedding_chartPoint hf)
  refine (Equiv.ofBijective X.toPoint toPoint_bijective).toHomeomorphOfContinuousOpen
    (continuous_iff_continuousAt.2 fun x => ?_) fun O hO => isOpen_iff_mem_nhds.2 ?_
  · obtain ⟨U, hU, hx, h⟩ := h x
    exact (continuousOn_iff_continuous_domRestrict.2 h.continuous).continuousAt (hU.mem_nhds hx)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨U, hU, hxU, h⟩ := h x
    refine Filter.mem_of_superset ((h.isOpenMap _ (hO.preimage continuous_subtype_val)).mem_nhds
      ⟨⟨x, hxU⟩, hx, rfl⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

end FurtherNotions.ComplexVariety
