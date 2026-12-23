import Canon.Lemmas.FurtherNotions.EllipticCurve.FieldPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ProjectiveLineCharts
import Mathlib.Algebra.Field.ULift
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.FieldTheory.Finite.Extension

/-!
# The projective line is not a group scheme

The projective line is smooth and proper, its fibres are geometrically connected and it has
sections. Over a finite field with `q` elements it has `q + 1` points, and `q² + 1` points over the
quadratic extension. So it has no group law, since `q + 1` does not divide `q² + 1`.

## Main definitions

* `FurtherNotions.ProjectiveLine.pointEquiv`: the points of the projective line with values in a field.
* `FurtherNotions.ProjectiveLine.zeroSection`: a section of the projective line.

## Main results

* `FurtherNotions.ProjectiveLine.geometricallyConnected_hom`: the fibres are geometrically connected.
* `FurtherNotions.ProjectiveLine.isEmpty_grpObj`: over a finite field there is no group law.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MvPolynomial
open FurtherNotions.WeierstrassScheme SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine

universe u

noncomputable section

namespace FurtherNotions.ProjectiveLine

variable {R : Type u} [CommRing R]

section Points

variable {B : Type u} [CommRing B] [Algebra R B]

/-- The point of the affine line with a given coordinate. -/
def linePoint (b : B) : specOver R B ⟶ chartLine R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (aeval (R := R) fun _ : Fin 1 => b).toRingHom))
    ((Spec.map_comp _ _).symm.trans (congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (aeval (R := R) fun _ : Fin 1 => b).comp_algebraMap))

theorem linePoint_injective : Function.Injective (linePoint (R := R) (B := B)) := fun b c h => by
  have := congrArg CommRingCat.Hom.hom (Spec.map_injective (congrArg (fun f => f.left) h))
  have := congrArg (fun f => f (X 0)) this
  simpa using this

theorem exists_linePoint_eq (p : specOver R B ⟶ chartLine R) : ∃ b, linePoint b = p := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective p.left
  have hφR : CommRingCat.ofHom (algebraMap R _) ≫ φ = CommRingCat.ofHom (algebraMap R B) :=
    Spec.map_injective (by
      rw [Spec.map_comp, hφ]
      exact Over.w p)
  refine ⟨φ.hom (X 0), Over.OverMorphism.ext (hφ ▸ congrArg Spec.map (CommRingCat.hom_ext
    (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_)))⟩
  · exact (aeval_C _ r).trans (congrArg (fun f => f.hom r) hφR).symm
  · rw [Subsingleton.elim i 0]
    exact aeval_X _ _

end Points

variable (R) in
/-- The section of the projective line given by the origin of the first chart. -/
def zeroSection : 𝟙_ (Over (Spec (.of R))) ⟶ projectiveLine R :=
  have h : 𝟙 (Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (.of R)) :=
    (Category.id_comp _).trans (Spec.map_id _)
  (Over.homMk (𝟙 (Spec (.of R))) h : _ ⟶ specOver R R) ≫ linePoint 0 ≫ chartIncl R 0

section Field

variable (K : Type u) [Field K] [Algebra R K]

variable (R) in
/-- The point of the spectrum of a field. -/
def specPoint : (specOver R K).left := IsLocalRing.closedPoint K

theorem mem_opensRange_chart_one_iff (b : K) : (linePoint b ≫ chartIncl R 0).left (specPoint R K) ∈
    (projectiveLine.chart R 1).opensRange ↔ b ≠ 0 := by
  refine (chart_zero_mem_opensRange_one_iff R ((linePoint b).left (specPoint R K))).trans
    (not_congr ?_)
  change aeval _ (X 0) ∈ IsLocalRing.maximalIdeal K ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot, aeval_X, Ideal.mem_bot]

theorem linePoint_zero_ne (b : K) :
    linePoint (0 : K) ≫ chartIncl R 0 ≠ linePoint b ≫ chartIncl R 1 := fun h => by
  have hb : (linePoint b ≫ chartIncl R 1).left (specPoint R K) ∈
      (projectiveLine.chart R 1).opensRange := ⟨_, rfl⟩
  rw [← h] at hb
  exact (mem_opensRange_chart_one_iff K 0).1 hb rfl

variable {K} in
theorem exists_linePoint_comp_eq {i : Fin 2} (p : specOver R K ⟶ projectiveLine R)
    (h : p.left (specPoint R K) ∈ (projectiveLine.chart R i).opensRange) :
    ∃ b, linePoint b ≫ chartIncl R i = p := by
  have : Subsingleton (specOver R K).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hr : Set.range p.left ⊆ Set.range (chartIncl R i).left := by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (specPoint R K)]
  let q : specOver R K ⟶ chartLine R :=
    Over.homMk (IsOpenImmersion.lift (chartIncl R i).left p.left hr) (by
      rw [← Over.w (chartIncl R i), IsOpenImmersion.lift_fac_assoc]
      exact Over.w p)
  obtain ⟨b, hb⟩ := exists_linePoint_eq q
  refine ⟨b, Over.OverMorphism.ext ?_⟩
  rw [hb]
  exact IsOpenImmersion.lift_fac _ _ _

/-- The points of the projective line with values in a field: the line and one more point. -/
def pointEquiv : Option K ≃ (specOver R K ⟶ projectiveLine R) :=
  .ofBijective (fun o => o.elim (linePoint 0 ≫ chartIncl R 0) fun b => linePoint b ≫ chartIncl R 1)
    (by
      have : Mono (chartIncl R 1) := Over.mono_of_mono_left _
      constructor
      · rintro (_ | b) (_ | c) h
        · rfl
        · exact (linePoint_zero_ne K c h).elim
        · exact (linePoint_zero_ne K b h.symm).elim
        · exact congrArg some (linePoint_injective ((cancel_mono (chartIncl R 1)).1 h))
      · intro p
        by_cases h1 : p.left (specPoint R K) ∈ (projectiveLine.chart R 1).opensRange
        · obtain ⟨b, hb⟩ := exists_linePoint_comp_eq p h1
          exact ⟨some b, hb⟩
        · obtain ⟨b, rfl⟩ := exists_linePoint_comp_eq (i := 0) p
            (((range_chartIncl_union R).ge (Set.mem_univ _)).resolve_right h1)
          rw [mem_opensRange_chart_one_iff, not_not] at h1
          exact ⟨none, by rw [h1]; rfl⟩)

theorem natCard_points [Finite K] :
    Nat.card (specOver R K ⟶ projectiveLine R) = Nat.card K + 1 := by
  rw [← Nat.card_congr (pointEquiv K), Finite.card_option]

end Field

section Connected

variable (R)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem irreducibleSpace_pullback_chartLine (K : Type u) [Field K] [Algebra R K] :
    IrreducibleSpace ↥(pullback (chartLine R).hom (specOver R K).hom) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout R
    (MvPolynomial (Fin 1) R) K (MvPolynomial (Fin 1) K))).isoPullback.hom.homeomorph
      |>.irreducibleSpace_iff.1 inferInstance

/-- The projective line has geometrically connected fibres. -/
theorem geometricallyConnected_hom : GeometricallyConnected (projectiveLine R).hom := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun K _ _ => ?_⟩
  let q := pullback.fst (projectiveLine R).hom (specOver R K).hom
  have hc (i : Fin 2) : _root_.IsPreconnected (q ⁻¹' Set.range (chartIncl R i).left) := by
    let φ : pullback (chartLine R).hom (specOver R K).hom ⟶
        pullback (projectiveLine R).hom (specOver R K).hom :=
      pullback.map _ _ _ _ (chartIncl R i).left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Over.w _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    have := irreducibleSpace_pullback_chartLine R K
    have hφ : Set.range φ = q ⁻¹' Set.range (chartIncl R i).left := by
      rw [Scheme.Pullback.range_map]
      simp [q]
    rw [← hφ]
    exact isPreconnected_range φ.continuous
  let s : (specOver R K).left ⟶ pullback (projectiveLine R).hom (specOver R K).hom :=
    pullback.lift (linePoint 1 ≫ chartIncl R 0).left (𝟙 _)
      ((Over.w _).trans (Category.id_comp _).symm)
  have hs : q (s (specPoint R K)) = (linePoint 1 ≫ chartIncl R 0).left (specPoint R K) :=
    congrArg (fun f : (specOver R K).left ⟶ _ => f (specPoint R K)) (pullback.lift_fst _ _ _)
  have h0 : s (specPoint R K) ∈ q ⁻¹' Set.range (chartIncl R 0).left := by
    rw [Set.mem_preimage, hs]
    exact ⟨_, rfl⟩
  have h1 : s (specPoint R K) ∈ q ⁻¹' Set.range (chartIncl R 1).left := by
    rw [Set.mem_preimage, hs]
    exact (mem_opensRange_chart_one_iff K 1).2 one_ne_zero
  have h := (hc 0).union _ h0 h1 (hc 1)
  rw [← Set.preimage_union, range_chartIncl_union, Set.preimage_univ] at h
  exact connectedSpace_iff_univ.2 ⟨⟨s (specPoint R K), trivial⟩, h⟩

end Connected

section Group

open scoped MonObj

variable {F : Type u} [Field F] [Finite F]

theorem natCard_add_one_dvd [GrpObj (projectiveLine F)] (K : Type u) [Field K] [Finite K]
    [Algebra F K] : Nat.card F + 1 ∣ Nat.card K + 1 := by
  let r : specOver F K ⟶ specOver F F :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap F K))) (Spec.map_comp _ _).symm
  let f : (specOver F F ⟶ projectiveLine F) →* (specOver F K ⟶ projectiveLine F) :=
    { toFun a := r ≫ a
      map_one' := MonObj.comp_one _
      map_mul' a b := MonObj.comp_mul _ _ _ }
  rw [← natCard_points (R := F), ← natCard_points (R := F)]
  refine Subgroup.card_dvd_of_injective f fun a b h => ?_
  have : Surjective r.left :=
    ⟨fun _ => ⟨specPoint F K, Subsingleton.elim (α := PrimeSpectrum F) _ _⟩⟩
  have : IsReduced (specOver F F).left := inferInstanceAs (IsReduced (Spec (.of F)))
  ext1
  exact ext_of_isDominant_of_isSeparated (projectiveLine F).hom ((Over.w a).trans (Over.w b).symm)
    r.left (congrArg (fun f => f.left) h)

variable (F) in
/-- The projective line over a finite field is not a group scheme. -/
theorem isEmpty_grpObj : IsEmpty (GrpObj (projectiveLine F)) := by
  refine ⟨fun _ => ?_⟩
  obtain ⟨p, _⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have h := natCard_add_one_dvd (F := F) (ULift.{u} (FiniteField.Extension F p 2))
  rw [Nat.card_congr Equiv.ulift, FiniteField.natCard_extension] at h
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have h' : Nat.card F + 1 ∣ Nat.card F - 1 := by
    have := Nat.dvd_sub (dvd_mul_left (Nat.card F + 1) (Nat.card F)) h
    rwa [show Nat.card F * (Nat.card F + 1) - (Nat.card F ^ 2 + 1) = Nat.card F - 1 by
      rw [mul_add_one, sq, Nat.add_sub_add_left]] at this
  have := Nat.le_of_dvd (by omega) h'
  omega

end Group

end FurtherNotions.ProjectiveLine
