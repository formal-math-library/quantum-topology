/-
An evaluation of disoriented surfaces before genus three is set to zero.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientationChange
import Canon.Lemmas.ClarkMorrisonWalker.DotReplacement

/-!
# Surfaces before genus three is evaluated

Without the relation of two dots a dot squares to a free scalar, which is a closed surface of genus
three with halved handles.  The twisted colour sum, taken in every degree, respects all the other
relations at `ω = i`: it is the evaluation at which that scalar is one.  It is twice a weight on a
connected coloured closed surface whose degree is a multiple of four, so no such surface, and no
connected coloured surface with boundary, is killed by a scalar other than zero.

## Main definitions and results

* `FurtherTheory.UnevaluatedGenusThree.relations`: the local relations but that of two dots.
* `FurtherTheory.UnevaluatedGenusThree.smul_single_closed_mem_iff`: closed surfaces.
* `FurtherTheory.UnevaluatedGenusThree.smul_single_mem_iff`: surfaces with boundary.
-/

noncomputable section

open scoped Classical

namespace FurtherTheory.UnevaluatedGenusThree

open CategoryTheory Sum ClarkMorrisonWalker ClarkMorrisonWalker.DisorientedSurface
  ClarkMorrisonWalker.Twist ClarkMorrisonWalker.LocalPicture

variable {R : Type} [CommRing R]

variable (R) in
/-- The local relations but that of two dots: those that hold before genus three is evaluated. -/
abbrev relations (ω : Rˣ) : Set (LocalCombination R) :=
  localRelations R ω \ {DotReplacement.dots 2}

local instance (C : Type) [Finite C] : IsEmpty (DisorientedSmoothing.ofCircles C).Mark :=
  inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))

local instance : IsEmpty DisorientedSmoothing.empty.Mark :=
  inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))

local instance : IsEmpty DisorientedSmoothing.empty.Circle := inferInstanceAs (IsEmpty PEmpty)

variable {K : Type} [CommRing K] [Algebra R K] {μ I : Kˣ} {ω : Rˣ}

/-- A relation whose picture sums vanish is respected in every degree. -/
theorem linearCombination_of_picture {U M : DisorientedSmoothing} [IsEmpty M.Mark]
    (q : DisorientedSurface M DisorientedSmoothing.empty →₀ R)
    (hp : ∀ β, Finsupp.linearCombination R
      (fun P : DisorientedSurface M DisorientedSmoothing.empty => P.pictureTwist μ I β) q = 0)
    (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion M))
    (b : DisorientedSurface U DisorientedSmoothing.empty) :
    Finsupp.linearCombination R (fun P => (a.plug b P).twistSum μ I) q = 0 := by
  let _ : Fintype (a.OutsideColouring b) := Fintype.ofFinite _
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have key : ∀ P ∈ q.support, q P • (a.plug b P).twistSum μ I =
      ∑ o : a.OutsideColouring b, ((a.outsideRegions b μ I o * a.outsideSeams b o : Kˣ) : K) *
        (q P • P.pictureTwist μ I (a.outsideColour b o)) := fun P _ => by
    rw [twistSum_plug_of_isEmpty, Finset.smul_sum]
    exact Finset.sum_congr rfl fun o _ => (mul_smul_comm _ _ _).symm
  rw [Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_eq_zero fun o _ => ?_
  rw [← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  exact (Finsupp.linearCombination_apply _ _).symm.trans (hp _)

/-- The twisted sums of the pictures of every relation but that of two dots, plugged anywhere, add
up to zero. -/
theorem linearCombination_twistSum (hI : I * I = -1) (hμ : 2 * ((μ : K) * μ) = 1)
    (hω : algebraMap R K ω = I) {r : LocalCombination R} (hr : r ∈ relations R ω)
    {U : DisorientedSmoothing}
    (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion r.1))
    (b : DisorientedSurface U DisorientedSmoothing.empty) :
    Finsupp.linearCombination R (fun P => (a.plug b P).twistSum μ I) r.2 = 0 := by
  have hI' : (I : K) * I = -1 := by rw [← Units.val_mul, hI]; simp
  have hω' : algebraMap R K ((ω⁻¹ : Rˣ) : R) = -(I : K) := by
    calc algebraMap R K ((ω⁻¹ : Rˣ) : R)
        = -((I : K) * I) * algebraMap R K ((ω⁻¹ : Rˣ) : R) := by rw [hI', neg_neg, one_mul]
      _ = -(I : K) * algebraMap R K ((ω : R) * (ω⁻¹ : Rˣ)) := by rw [map_mul, hω]; ring
      _ = _ := by simp
  have hs0 : ∀ i, seamDisc i = (seamDisc i).withDots fun _ => 0 := fun _ => rfl
  have hd0 : disc = (discs Unit).withDots fun _ => 0 := rfl
  obtain ⟨hr, hne⟩ := hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine linearCombination_of_picture _ (fun β => ?_) a b
    rw [Finsupp.linearCombination_single, one_smul,
      show sphere.pictureTwist μ I β = _ from pictureTwist_sphere 0 β]
    simp [weight, discUnit]
    linear_combination ((μ : K) * μ) * hI'
  · refine linearCombination_of_picture _ (fun β => ?_) a b
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, pictureTwist_sphere,
      pictureTwist_product]
    simp [weight, discUnit, dotUnit]
    linear_combination hμ - ((μ : K) * μ) * hI'
  · exact absurd rfl hne
  · refine linearCombination_of_picture _ (fun β => ?_) a b
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, discPair,
      pictureTwist_tube]
    erw [pictureTwist_discs Bool, pictureTwist_discs Bool]
    simp only [Fintype.prod_bool]
    cases β.1 true <;> cases β.1 false <;> simp [weight, discUnit, dotUnit]
    · linear_combination -hμ + (2 * (μ : K) * μ) * hI'
    · linear_combination -hμ
  · refine linearCombination_of_picture _ (fun β => ?_) a b
    simp only [map_sub, Finsupp.linearCombination_single, Algebra.smul_def, map_one, one_mul, hω]
    erw [hs0, hd0, pictureTwist_seamDisc, pictureTwist_discs Unit]
    rcases hc : β.1 () <;> simp [hc, weight, discUnit, dotUnit, seamSign]
    linear_combination (-(μ : K)) * hI'
  · refine linearCombination_of_picture _ (fun β => ?_) a b
    simp only [map_sub, Finsupp.linearCombination_single, Algebra.smul_def, map_one, one_mul, hω']
    erw [hs0, hd0, pictureTwist_seamDisc, pictureTwist_discs Unit]
    rcases hc : β.1 () <;> simp [hc, weight, discUnit, dotUnit, seamSign]
    linear_combination (μ : K) * hI'
  · simp only [map_sub, Finsupp.linearCombination_single, Algebra.smul_def, map_one, one_mul, hω',
      sub_eq_zero]
    rw [twistSum_plug_facingSeams hI]
  · refine linearCombination_of_picture _ (fun β => ?_) a b
    simp only [map_sub, Finsupp.linearCombination_single, Algebra.smul_def, map_one, one_mul,
      map_pow, hω',
      pictureTwist_seamDisc]
    rw [show (-(I : K)) ^ 2 = -1 by linear_combination hI']
    rcases hc : β.1 () <;> simp [weight, discUnit, dotUnit, seamSign]
  · refine linearCombination_of_picture _ (fun β => ?_) a b
    simp only [map_sub, Finsupp.linearCombination_single, Algebra.smul_def, map_one, one_mul,
      map_pow, hω',
      pictureTwist_seamDisc]
    rw [show (-(I : K)) ^ 2 = -1 by linear_combination hI']
    rcases hc : β.1 () <;> simp [weight, discUnit, dotUnit, seamSign]

/-- The twisted sum of a closed cobordism. -/
def cobordismValue (μ I : Kˣ) :
    DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty → K :=
  Quotient.lift (fun Y => Y.twistSum μ I) fun _ _ h => h.twistSum_eq μ I

/-- The twisted sum of a combination of closed cobordisms. -/
def combinationValue (μ I : Kˣ) :
    (Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty) →ₗ[R] K :=
  Finsupp.linearCombination R (cobordismValue μ I)

/-- The twisted sum vanishes on what vanishes before genus three is evaluated. -/
theorem combinationValue_eq_zero (hI : I * I = -1)
    (hμ : 2 * ((μ : K) * μ) = 1) (hω : algebraMap R K ω = I)
    {z : Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty}
    (hz : z ∈ relationSpan (relations R ω) _ _) :
    combinationValue μ I z = 0 := by
  induction hz using Submodule.span_induction with
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]
  | mem z hz =>
    obtain ⟨⟨M, q⟩, hr, U, f, g, rfl⟩ := hz
    induction f using Finsupp.induction_linear with
    | zero => rw [Limits.zero_comp, map_zero]
    | add f f' hf hf' => rw [Preadditive.add_comp, map_add, hf, hf', add_zero]
    | single A c =>
      induction g using Finsupp.induction_linear with
      | zero => rw [Limits.comp_zero, Limits.comp_zero, map_zero]
      | add g g' hg hg' => rw [Preadditive.comp_add, Preadditive.comp_add, map_add, hg, hg',
          add_zero]
      | single B d =>
        induction A using Quotient.ind with | _ A => ?_
        induction B using Quotient.ind with | _ B => ?_
        have key := linearCombination_twistSum hI hμ hω hr A B
        refine Eq.trans ?_ ((congrArg ((c * d) • ·) key).trans (smul_zero _))
        clear key hr
        show combinationValue μ I (_ ≫ glueRelation U ⟨M, q⟩ ≫ _) = (c * d) • _
        unfold glueRelation
        induction q using Finsupp.induction_linear with
        | zero => simp
        | add q q' hq hq' =>
          rw [Finsupp.mapDomain_add]
          erw [Preadditive.add_comp, Preadditive.comp_add]
          rw [map_add, hq, hq', map_add, smul_add]
        | single P e =>
          rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single]
          refine (congrArg (combinationValue μ I)
            (ClosedValue.single_comp_single₃ _ _ _ c e d)).trans ?_
          refine (Finsupp.linearCombination_single _ _ _).trans ?_
          rw [mul_comm e d, ← mul_assoc c, mul_smul]
          rfl

/-- A multiple of a closed surface that vanishes before genus three is evaluated has twisted sum
zero. -/
theorem map_mul_twistSum_eq_zero (hI : I * I = -1) (hμ : 2 * ((μ : K) * μ) = 1)
    (hω : algebraMap R K ω = I)
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) {c : R}
    (h : c • (DotReplacement.single Y :
        Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty) ∈
      relationSpan (relations R ω) _ _) :
    algebraMap R K c * Y.twistSum μ I = 0 := by
  have h₀ := combinationValue_eq_zero (K := K) hI hμ hω h
  rw [map_smul] at h₀
  rw [← Algebra.smul_def]
  refine Eq.trans (congrArg (c • ·) ?_) h₀
  exact ((Finsupp.linearCombination_single R (v := cobordismValue μ I) (1 : R)
    (DisorientedCobordism.mk Y)).trans (one_smul R _)).symm

/-- A closed surface has even degree. -/
theorem exists_degree_eq_two_mul
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [Subsingleton Y.Component] [Nonempty Y.Component] : ∃ j : ℤ, Y.degree = 2 * j := by
  let k : Y.Component := Classical.arbitrary _
  let _ : Unique Y.Component := uniqueOfSubsingleton k
  obtain ⟨g, hg⟩ := Y.exists_euler_component k
  have h1 := finsum_fiberSum Y.euler Y.compOf
  rw [finsum_unique] at h1
  refine ⟨1 - g - ∑ᶠ r, (Y.dots r : ℤ), ?_⟩
  rw [DisorientedSurface.degree, eulerChar, natCard_entry,
    show Nat.card DisorientedSmoothing.empty.Sink = 0 from Nat.card_of_isEmpty (α := PEmpty),
    show Nat.card DisorientedSmoothing.empty.Source = 0 from Nat.card_of_isEmpty (α := PEmpty),
    ← h1]
  change fiberSum Y.euler Y.compOf k - _ - _ = _
  rw [hg]
  push_cast
  ring

/-- On a connected coloured closed surface whose degree is a multiple of four the twisted sum is
twice the weight of a colouring. -/
theorem twistSum_of_connected (hI : I * I = -1)
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [Subsingleton Y.Component] [Nonempty Y.Component] {m : ℤ} (hdeg : Y.degree = 4 * m)
    (col : Y.Colouring) :
    Y.twistSum μ I = 2 * ((Y.regionsWeight μ I col.1 * Y.seamsWeight col.1 : Kˣ) : K) := by
  let k : Y.Component := Classical.arbitrary _
  let _ : Unique Y.Component := uniqueOfSubsingleton k
  let col' := Y.reverseAt k col
  have hrev : ∀ r, col'.1 r = !col.1 r := fun r => if_pos (Subsingleton.elim _ _)
  have hne : col ≠ col' := fun h => by
    obtain ⟨r, -⟩ := Quot.exists_rep k
    have := congrFun (congrArg Subtype.val h) r
    rw [hrev] at this
    cases hc : col.1 r <;> rw [hc] at this <;> cases this
  have hall : ∀ p : Y.Colouring, p = col ∨ p = col' := fun p => by
    let F : Y.Component → Bool := Quot.lift (fun r => p.1 r == col.1 r) (by
      rintro _ _ ⟨z, rfl, rfl⟩
      show (p.1 _ == col.1 _) = (p.1 _ == col.1 _)
      rw [p.2 z, col.2 z]
      cases p.1 (Y.regionOf (inr (inr (z, true)))) <;>
        cases col.1 (Y.regionOf (inr (inr (z, true)))) <;> rfl)
    have hF : ∀ r, (p.1 r == col.1 r) = F k :=
      fun r => congrArg F (Subsingleton.elim (Y.compOf r) k)
    cases hk : F k
    · refine .inr (Subtype.ext (funext fun r => ?_))
      have := (hF r).trans hk
      rw [hrev]
      revert this
      cases p.1 r <;> cases col.1 r <;> simp
    · exact .inl (Subtype.ext (funext fun r => beq_iff_eq.1 ((hF r).trans hk)))
  have hχ : fiberSum Y.euler Y.compOf k =
      4 * m + 2 * ((fiberSum Y.dots Y.compOf k : ℕ) : ℤ) := by
    have h1 := finsum_fiberSum Y.euler Y.compOf
    have h2 := finsum_fiberSum (fun r => (Y.dots r : ℤ)) Y.compOf
    rw [finsum_unique] at h1 h2
    have h3 : fiberSum (fun r => (Y.dots r : ℤ)) Y.compOf k =
        ((fiberSum Y.dots Y.compOf k : ℕ) : ℤ) := by
      have := Fintype.ofFinite Y.Region
      simp [fiberSum, finsum_eq_sum_of_fintype, Nat.cast_sum, Nat.cast_ite]
    rw [DisorientedSurface.degree, eulerChar, natCard_entry,
      show Nat.card DisorientedSmoothing.empty.Sink = 0 from Nat.card_of_isEmpty (α := PEmpty),
      show Nat.card DisorientedSmoothing.empty.Source = 0 from Nat.card_of_isEmpty (α := PEmpty),
      ← h1, ← h2] at hdeg
    simp only [Nat.cast_zero, add_zero, sub_zero] at hdeg
    rw [← h3]
    exact eq_add_of_sub_eq hdeg
  have hI2 : I ^ (2 : ℤ) = -1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two, hI]
  have hI4 : I ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = 2 * 2 from rfl, zpow_mul, hI2]
    simp
  let _ : Fintype Y.Colouring := Fintype.ofFinite _
  rw [twistSum, finsum_eq_sum_of_fintype,
    show (Finset.univ : Finset Y.Colouring) = {col, col'} from
      Finset.eq_univ_iff_forall.2 (fun p => by simpa using hall p) |>.symm,
    Finset.sum_pair hne, Y.weight_reverseAt hI k col, hχ, zpow_add, zpow_mul, zpow_mul, hI4,
    one_zpow, one_mul, hI2, zpow_natCast, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one,
    two_mul]

/-- **Before genus three is evaluated, a connected coloured closed surface whose degree is a
multiple of four is free** over the Gaussian integers at `ω = i`. -/
theorem smul_single_closed_mem_iff
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [Subsingleton Y.Component] [Nonempty Y.Component] {m : ℤ} (hdeg : Y.degree = 4 * m)
    (col : Y.Colouring) (c : GaussianInt) :
    c • (DotReplacement.single Y :
        Free.of GaussianInt DisorientedSmoothing.empty ⟶
          Free.of GaussianInt DisorientedSmoothing.empty) ∈
      relationSpan (relations GaussianInt gaussianI) _ _ ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]; exact zero_mem _⟩
  let : Algebra GaussianInt ℂ := GaussianInt.toComplex.toAlgebra
  have hω : algebraMap GaussianInt ℂ (gaussianI : GaussianInt) = (imaginaryUnit : ℂ) := by
    show GaussianInt.toComplex _ = Complex.I
    simp [gaussianI, GaussianInt.toComplex_def]
  have h₀ := map_mul_twistSum_eq_zero imaginaryUnit_mul_self two_mul_rootHalf_sq hω Y h
  rw [twistSum_of_connected imaginaryUnit_mul_self Y hdeg col] at h₀
  exact GaussianInt.toComplex_eq_zero.1
    ((mul_eq_zero.1 h₀).resolve_right (mul_ne_zero two_ne_zero (Units.ne_zero _)))

section boundary

open DottedDiscs

variable {S T : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source]
  [IsEmpty T.Sink]

/-- The degree of discs over circles. -/
theorem degree_cups [Fintype S.Circle] (d : S.Circle → ℕ) :
    (cups d).degree = Fintype.card S.Circle - 2 * ∑ c, (d c : ℤ) := by
  show ∑ᶠ _c : S.Circle, (1 : ℤ) - _ - 2 * ∑ᶠ c : S.Circle, (d c : ℤ) = _
  simp [finsum_eq_sum_of_fintype]

/-- The degree of discs under circles. -/
theorem degree_caps [Fintype T.Circle] (d : T.Circle → ℕ) :
    (caps d).degree = Fintype.card T.Circle - 2 * ∑ c, (d c : ℤ) := by
  show ∑ᶠ _c : T.Circle, (1 : ℤ) - _ - 2 * ∑ᶠ c : T.Circle, (d c : ℤ) = _
  simp [finsum_eq_sum_of_fintype]

/-- **Before genus three is evaluated, a connected coloured surface with a boundary circle is
free**, whatever its genus, dots and seams: Lemma 2.1 (1). -/
theorem smul_single_mem_iff (Y : DisorientedSurface S T) [Subsingleton Y.Component]
    [Nonempty Y.Component] [hne : Nonempty (S.Circle ⊕ T.Circle)] (p : Y.Colouring)
    (c : GaussianInt) :
    c • (DotReplacement.single Y : Free.of GaussianInt S ⟶ Free.of GaussianInt T) ∈
      relationSpan (relations GaussianInt gaussianI) _ _ ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]; exact zero_mem _⟩
  let _ : Fintype S.Circle := Fintype.ofFinite _
  let _ : Fintype T.Circle := Fintype.ofFinite _
  have hY : ∀ (d : S.Circle → ℕ) (e : T.Circle → ℕ),
      ∃ Z : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty,
        Subsingleton Z.Component ∧ Nonempty Z.Component ∧ Nonempty Z.Colouring ∧
        Z.degree = (cups d).degree + Y.degree + (caps e).degree ∧
        c • (DotReplacement.single Z :
            Free.of GaussianInt DisorientedSmoothing.empty ⟶
          Free.of GaussianInt DisorientedSmoothing.empty) ∈
          relationSpan (relations GaussianInt gaussianI) _ _ := fun d e => by
    obtain ⟨col, hcol, -⟩ := exists_colouring_comp rootHalf imaginaryUnit (cups d) Y
      ⟨fun k => p.1 (Y.regionOf (inl k)), fun z => z.elim⟩ p fun k => rfl
    obtain ⟨col', -, -⟩ := exists_colouring_comp rootHalf imaginaryUnit ((cups d).comp Y) (caps e)
      col ⟨fun k => p.1 (Y.regionOf (inr (inl k))), fun z => z.elim⟩ fun k => hcol _
    have := (cups d).subsingleton_component_comp_left Y (surjective_upperComp_cups _)
    have := (cups d).nonempty_component_comp' Y
    refine ⟨((cups d).comp Y).comp (caps e),
      ((cups d).comp Y).subsingleton_component_comp_right (caps e) (surjective_lowerComp_caps _),
      ((cups d).comp Y).nonempty_component_comp (caps e), ⟨col'⟩, ?_, ?_⟩
    · exact (Discs.degree_comp (DisorientedCobordism.mk ((cups d).comp Y))
        (DisorientedCobordism.mk (caps e))).trans
        (congrArg (· + _) (Discs.degree_comp (DisorientedCobordism.mk (cups d))
          (DisorientedCobordism.mk Y)))
    · have h' := comp_mem_relationSpan (DotReplacement.single (cups d))
        (mem_relationSpan_comp h (DotReplacement.single (caps e)))
      rwa [Linear.smul_comp, Linear.comp_smul, ← Category.assoc,
        DotReplacement.single_comp (IsHomeomorphic.rfl' _),
        DotReplacement.single_comp (IsHomeomorphic.rfl' _)] at h'
  obtain ⟨Z₀, _, _, -, hZ₀, -⟩ := hY (fun _ => 0) fun _ => 0
  obtain ⟨j, hj⟩ := exists_degree_eq_two_mul Z₀
  rw [hZ₀] at hj
  obtain ⟨d, e, m, hm⟩ : ∃ (d : S.Circle → ℕ) (e : T.Circle → ℕ) (m : ℤ),
      (cups d).degree + Y.degree + (caps e).degree = 4 * m := by
    simp only [degree_cups, degree_caps] at hj ⊢
    simp only [Nat.cast_zero, Finset.sum_const_zero, mul_zero, sub_zero] at hj
    rcases Int.even_or_odd' j with ⟨m, rfl | rfl⟩
    · exact ⟨fun _ => 0, fun _ => 0, m, by simp; linarith⟩
    · obtain ⟨x⟩ := hne
      rcases x with x | x
      · refine ⟨fun k => if k = x then 1 else 0, fun _ => 0, m, ?_⟩
        simp [Nat.cast_ite]
        linarith
      · refine ⟨fun _ => 0, fun k => if k = x then 1 else 0, m, ?_⟩
        simp [Nat.cast_ite]
        linarith
  obtain ⟨Z, _, _, ⟨col⟩, hdeg, hmem⟩ := hY d e
  exact (smul_single_closed_mem_iff Z (hdeg.trans hm) col c).1 hmem

end boundary

end FurtherTheory.UnevaluatedGenusThree

end
