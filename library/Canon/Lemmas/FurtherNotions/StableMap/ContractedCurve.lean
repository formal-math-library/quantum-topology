import Canon.Lemmas.FurtherNotions.StableMap.DegreeZero
import Canon.Lemmas.FurtherNotions.StableMap.DoubleCoverAutomorphisms
import Canon.Lemmas.FurtherNotions.StableMap.DoubleCoverStable
import Canon.Lemmas.FurtherNotions.StableMap.ExceptionalUnits

/-!
# Contracted curves

A stable map may be constant on a curve with finitely many automorphisms. The double cover
`w² = f(t)²` of the projective line consists of the lines `w = f(t)` and `w = -f(t)`. If they meet
in `0`, `1` and `∞`, and perhaps in further points, it is such a curve: an automorphism takes the
lines without these points to each other, and the coordinate to one of finitely many functions.

## Main results

* `FurtherNotions.StableMap.finite_automorphisms_lines`: two lines that meet in three or more points
  have only finitely many automorphisms.
* `FurtherNotions.StableMap.isStableMap_of_lines`: every map from such lines to the projective line is
  stable.
-/

open Polynomial CategoryTheory AlgebraicGeometry TopologicalSpace StatementNotions.GromovWitten
open scoped QuadraticAlgebra

noncomputable section

namespace FurtherNotions.StableMap

section Ring

/-- The ring of functions on the curve `w² = f(t)²`. -/
abbrev LinesRing (f : ℂ[X]) : Type := SqrtAlgebra ℂ[X] (f ^ 2)

variable {f : ℂ[X]}

/-- The equation of one of the lines, `w = f(t)` or `w = -f(t)`. -/
def lineEquation (f : ℂ[X]) (ε : ℤˣ) : LinesRing f := ω - algebraMap ℂ[X] _ (ε • f)

/-- A polynomial and its negative have the same square. -/
theorem units_smul_sq (ε : ℤˣ) (f : ℂ[X]) : (ε • f) ^ 2 = f ^ 2 := by
  rw [smul_pow, sq ε, Int.units_mul_self, one_smul]

/-- The square of the root that is adjoined for `b` is `b`. -/
theorem omega_sq (b : ℂ[X]) : (ω : SqrtAlgebra ℂ[X] b) ^ 2 = algebraMap ℂ[X] _ b := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]

/-- The product of the equations of the two lines is zero on their union. -/
theorem lineEquation_mul (ε : ℤˣ) : lineEquation f ε * lineEquation f (-ε) = 0 := by
  have h := omega_sq (f ^ 2)
  have hε := congrArg (algebraMap ℂ[X] (LinesRing f)) (units_smul_sq ε f)
  rw [map_pow] at hε
  rw [lineEquation, lineEquation, Units.neg_smul, map_neg]
  linear_combination h - hε

/-- The functions that vanish on one of the lines are the multiples of its equation. -/
theorem eq_mul_of_mul_eq_zero {ε : ℤˣ} {z : LinesRing f} (h : z * lineEquation f ε = 0) :
    z = algebraMap ℂ[X] _ z.im * lineEquation f (-ε) := by
  have h₁ : z.re - z.im * ε • f = 0 := by
    have := congrArg QuadraticAlgebra.im h
    simpa [lineEquation, mul_comm, sub_eq_add_neg] using this
  refine QuadraticAlgebra.ext ?_ ?_
  · simp [lineEquation]
    linear_combination h₁
  · simp [lineEquation]

variable (f)

/-- The restriction of functions to one of the lines. -/
def lineHom (ε : ℤˣ) : LinesRing f →ₐ[ℂ] ℂ[X] :=
  SqrtAlgebra.lift (AlgHom.id ℂ ℂ[X]) (ε • f) (units_smul_sq ε f)

/-- The restriction of a function `p + q w` to the line `w = ± f` is `p ± q f`. -/
theorem lineHom_apply (ε : ℤˣ) (z : LinesRing f) : lineHom f ε z = z.re + z.im * ε • f := rfl

/-- The restriction of a polynomial in the coordinate to one of the lines is this polynomial. -/
theorem lineHom_algebraMap (ε : ℤˣ) (p : ℂ[X]) : lineHom f ε (algebraMap ℂ[X] _ p) = p :=
  SqrtAlgebra.lift_algebraMap _ _ _ p

/-- The functions that vanish on a line are the multiples of its equation. -/
theorem eq_mul_of_lineHom_eq_zero {ε : ℤˣ} {z : LinesRing f} (h : lineHom f ε z = 0) :
    z = algebraMap ℂ[X] _ z.im * lineEquation f ε := by
  rw [lineHom_apply] at h
  refine QuadraticAlgebra.ext ?_ ?_
  · simp [lineEquation]
    linear_combination h
  · simp [lineEquation]

/-- The restriction of functions to one of the lines without the nodes. -/
def branchHom (ε : ℤˣ) : LinesRing f →ₐ[ℂ] Localization.Away f :=
  (IsScalarTower.toAlgHom ℂ ℂ[X] _).comp (lineHom f ε)

variable {f}

/-- The polynomials embed into the functions on the affine line without the zeros of a polynomial
that is not zero. -/
theorem injective_algebraMap_away (hf : f ≠ 0) :
    Function.Injective (algebraMap ℂ[X] (Localization.Away f)) :=
  IsLocalization.injective _
    (M := Submonoid.powers f) (Submonoid.powers_le.2 (mem_nonZeroDivisors_of_ne_zero hf))

/-- **Without the nodes, each of the two lines is open.** -/
theorem isLocalization_branchHom (hf : f ≠ 0) (ε : ℤˣ) :
    @IsLocalization.Away _ _ (lineEquation f (-ε)) (Localization.Away f) _
      (branchHom f ε).toRingHom.toAlgebra := by
  let _ := (branchHom f ε).toRingHom.toAlgebra
  have hr : lineHom f ε (lineEquation f (-ε)) = ε • 2 * f := by
    rw [lineHom_apply]
    simp [lineEquation, Units.smul_def]
    ring
  have h2 : IsUnit (ε • 2 : ℂ[X]) := by
    have : IsUnit (2 : ℂ[X]) := isUnit_C.2 (two_ne_zero (α := ℂ)).isUnit
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rwa [one_smul]
    · rwa [Units.neg_smul, one_smul, IsUnit.neg_iff]
  refine ⟨?_, fun z => ?_, fun {x y} hxy => ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (algebraMap ℂ[X] _ (lineHom f ε (lineEquation f (-ε) ^ n)))
    rw [map_pow, map_pow, hr, map_mul]
    exact ((h2.map _).mul (IsLocalization.Away.algebraMap_isUnit f)).pow n
  · obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj f z
    refine ⟨(algebraMap ℂ[X] _ ((ε • 2) ^ n * p), ⟨_, n, rfl⟩), ?_⟩
    change z * algebraMap ℂ[X] _ (lineHom f ε (lineEquation f (-ε) ^ n)) =
      algebraMap ℂ[X] _ (lineHom f ε _)
    rw [map_pow, hr, lineHom_algebraMap, mul_pow, map_mul, map_mul, ← hp, map_pow _ f]
    ring
  · refine ⟨⟨_, 1, rfl⟩, ?_⟩
    have h : lineHom f ε (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact injective_algebraMap_away hf hxy
    refine sub_eq_zero.1 ?_
    change lineEquation f (-ε) ^ 1 * x - lineEquation f (-ε) ^ 1 * y = 0
    rw [pow_one, ← mul_sub, eq_mul_of_lineHom_eq_zero f h, mul_left_comm,
      mul_comm _ (lineEquation f ε), lineEquation_mul, mul_zero]

/-- The local ring at a point where the lines meet is no domain. -/
theorem omega_notMem_of_isDomain {y : PrimeSpectrum (LinesRing f)} (L : Type*) [CommRing L]
    [IsDomain L] [Algebra (LinesRing f) L] [IsLocalization.AtPrime L y.asIdeal] :
    ω ∉ y.asIdeal := by
  intro hω
  have hf : algebraMap ℂ[X] (LinesRing f) f ∈ y.asIdeal := by
    refine y.isPrime.mem_of_pow_mem 2 ?_
    rw [← map_pow, ← omega_sq]
    exact Ideal.pow_mem_of_mem _ hω 2 two_pos
  have hmem (ε : ℤˣ) : lineEquation f ε ∈ y.asIdeal := by
    rw [lineEquation, Units.smul_def, map_zsmul]
    exact sub_mem hω (zsmul_mem hf _)
  have key (ε : ℤˣ) (h : algebraMap (LinesRing f) L (lineEquation f ε) = 0) : False := by
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff y.asIdeal.primeCompl L _).1 h
    refine s.2 ?_
    rw [eq_mul_of_mul_eq_zero hs]
    exact y.asIdeal.mul_mem_left _ (hmem _)
  have h := congrArg (algebraMap (LinesRing f) L) (lineEquation_mul (f := f) 1)
  rw [map_mul, map_zero] at h
  exact (mul_eq_zero.1 h).elim (key 1) (key (-1))

/-- A point where the lines do not meet lies on one of them. -/
theorem exists_lineEquation_notMem {y : PrimeSpectrum (LinesRing f)} (hω : ω ∉ y.asIdeal) :
    ∃ ε : ℤˣ, lineEquation f (-ε) ∉ y.asIdeal := by
  by_contra! h
  have h' := add_mem (h 1) (h (-1))
  have : lineEquation f (-1) + lineEquation f (- -1) = algebraMap ℂ _ 2 * ω := by
    rw [lineEquation, lineEquation, neg_neg, Units.neg_smul, map_neg, map_ofNat]
    ring
  rw [this] at h'
  refine (y.isPrime.mem_or_mem h').elim (fun h2 => y.isPrime.ne_top ?_) hω
  exact Ideal.eq_top_of_isUnit_mem _ h2 ((two_ne_zero (α := ℂ)).isUnit.map _)

end Ring

section Curve

/-- One of the lines without the nodes, as a map to the affine curve. -/
def branchMap (f : ℂ[X]) (ε : ℤˣ) : Spec (.of (Localization.Away f)) ⟶ Spec (.of (LinesRing f)) :=
  Spec.map (CommRingCat.ofHom (branchHom f ε).toRingHom)

variable {f : ℂ[X]}

/-- Each of the two lines without the nodes is an open part of the affine curve. -/
theorem isOpenImmersion_branchMap (hf : f ≠ 0) (ε : ℤˣ) : IsOpenImmersion (branchMap f ε) :=
  let _ := (branchHom f ε).toRingHom.toAlgebra
  have := isLocalization_branchHom hf ε
  IsOpenImmersion.of_isLocalization (lineEquation f (-ε))

/-- The points of one of the lines without the nodes are those where the equation of the other line
does not vanish. -/
theorem range_branchMap (hf : f ≠ 0) (ε : ℤˣ) :
    Set.range (branchMap f ε) = {y | lineEquation f (-ε) ∉ y.asIdeal} :=
  let _ := (branchHom f ε).toRingHom.toAlgebra
  have := isLocalization_branchHom hf ε
  PrimeSpectrum.localization_away_comap_range _ (lineEquation f (-ε))

/-- The lines without the nodes are dense. -/
theorem exists_mem_closure_range_branchMap (hf : f ≠ 0) (y : Spec (.of (LinesRing f))) :
    ∃ ε, y ∈ closure (Set.range (branchMap f ε)) := by
  obtain ⟨ε, hε⟩ : ∃ ε, lineEquation f ε ∈ y.asIdeal := by
    have h : lineEquation f 1 * lineEquation f (-1) ∈ y.asIdeal :=
      lineEquation_mul (f := f) 1 ▸ zero_mem _
    exact (y.isPrime.mem_or_mem h).elim (⟨_, ·⟩) (⟨_, ·⟩)
  refine ⟨ε, (PrimeSpectrum.closure_range_comap (branchHom f ε).toRingHom).ge fun z hz => ?_⟩
  rw [eq_mul_of_lineHom_eq_zero f (injective_algebraMap_away hf (hz.trans (map_zero _).symm))]
  exact y.asIdeal.mul_mem_left _ hε

/-- A point with a domain as its local ring is no node. -/
theorem omega_notMem_of_isDomain_stalk {b g : ℂ[X]} (hb : b = g ^ 2)
    (y : PrimeSpectrum (SqrtAlgebra ℂ[X] b))
    (hy : IsDomain ((Spec (.of (SqrtAlgebra ℂ[X] b))).presheaf.stalk y)) : ω ∉ y.asIdeal := by
  subst hb
  let L := (Spec (.of (LinesRing g))).presheaf.stalk y
  let _ : Algebra (LinesRing g) L := StructureSheaf.stalkAlgebra (LinesRing g) y
  have : IsLocalization.AtPrime L y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (LinesRing g) y
  exact omega_notMem_of_isDomain L

variable {m : ℕ} (hb : (f ^ 2).natDegree ≤ 2 * m)

/-- The affine curve as a chart of the projective one. -/
def linesChart : Spec (.of (LinesRing f)) ⟶ (doubleCover ℂ hb).glued := (doubleCover ℂ hb).chart 0

instance : IsOpenImmersion (linesChart hb) :=
  inferInstanceAs (IsOpenImmersion ((doubleCover ℂ hb).chart 0))

/-- One of the lines without the nodes. -/
def line (ε : ℤˣ) : Spec (.of (Localization.Away f)) ⟶ (doubleCover ℂ hb).glued :=
  branchMap f ε ≫ linesChart hb

/-- Each of the two lines without the nodes is an open part of the projective curve. -/
theorem isOpenImmersion_line (hf : f ≠ 0) (ε : ℤˣ) : IsOpenImmersion (line hb ε) :=
  have := isOpenImmersion_branchMap hf ε
  inferInstanceAs (IsOpenImmersion (branchMap f ε ≫ linesChart hb))

/-- The lines are over `ℂ`. -/
theorem line_hom (ε : ℤˣ) : line hb ε ≫ (doubleCover ℂ hb).toLine ≫ (projectiveLine ℂ).hom =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away f))) := by
  have h : linesChart hb ≫ (doubleCover ℂ hb).toLine ≫ (projectiveLine ℂ).hom =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (LinesRing f))) := LineGluing.chart_toLine_hom _ 0
  rw [line, Category.assoc, h, branchMap, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (branchHom f ε).commutes))

/-- The lines without the nodes are disjoint. -/
theorem eq_of_line_eq (hf : f ≠ 0) {ε ε' : ℤˣ} {x y : Spec (.of (Localization.Away f))}
    (hxy : line hb ε x = line hb ε' y) : ε = ε' := by
  have h₀ : branchMap f ε x = branchMap f ε' y := (linesChart hb).isOpenEmbedding.injective hxy
  have h₁ := (range_branchMap hf ε).le ⟨x, rfl⟩
  have h₂ := (range_branchMap hf ε').le ⟨y, rfl⟩
  rw [← h₀] at h₂
  by_contra hne
  obtain rfl : ε' = -ε := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
      simp_all
  rw [neg_neg] at h₂
  refine ((branchMap f ε x).isPrime.mem_or_mem ?_).elim h₂ h₁
  rw [lineEquation_mul]
  exact zero_mem _

/-- The lines without the nodes are dense in the curve. -/
theorem dense_lines (hf : f ≠ 0) : Dense (⋃ ε, Set.range (line hb ε)) := by
  intro z
  refine closure_minimal ?_ isClosed_closure
    ((doubleCover ℂ hb).denseRange_chart (injective_res ℂ hb) 0 z)
  rintro _ ⟨y, rfl⟩
  obtain ⟨ε, hε⟩ := exists_mem_closure_range_branchMap hf y
  refine closure_mono ?_ (image_closure_subset_closure_image (linesChart hb).continuous
    ⟨y, hε, rfl⟩)
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact Set.mem_iUnion.2 ⟨ε, x, rfl⟩

/-- Maps that agree on the two lines are equal. -/
theorem hom_ext_lines (hf : f ≠ 0) {S T : Scheme.{0}} {a b : (doubleCover ℂ hb).glued ⟶ S}
    (p : S ⟶ T) [IsSeparated p] (hp : a ≫ p = b ≫ p) (hab : ∀ ε, line hb ε ≫ a = line hb ε ≫ b) :
    a = b := by
  have := isReduced_doubleCover hb (pow_ne_zero 2 hf)
  refine ext_of_fromSpecResidueField_eq a b p _ (dense_lines hb hf) ?_ hp
  rintro _ ⟨_, ⟨ε, rfl⟩, x, rfl⟩
  have := isOpenImmersion_line hb hf ε
  rw [← cancel_epi (Spec.map ((line hb ε).residueFieldMap x)),
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc, hab]

/-- A point with a domain as its local ring lies on one of the lines without the nodes, if there is
a node at infinity. -/
theorem exists_mem_range_line (hf : f ≠ 0) (hm : f.natDegree < m) (x : (doubleCover ℂ hb).glued)
    (hx : IsDomain ((doubleCover ℂ hb).glued.presheaf.stalk x)) :
    ∃ ε, x ∈ Set.range (line hb ε) := by
  let D := doubleCover ℂ hb
  have h₀ (y : Spec (.of (D.A 0))) (hy : IsDomain (D.glued.presheaf.stalk (D.chart 0 y))) :
      ∃ ε, D.chart 0 y ∈ Set.range (line hb ε) := by
    have hω := omega_notMem_of_isDomain_stalk (g := f) rfl y
      ((asIso ((D.chart 0).stalkMap y)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _)
    obtain ⟨ε, hε⟩ := exists_lineEquation_notMem hω
    obtain ⟨z, rfl⟩ := (range_branchMap hf ε).ge hε
    exact ⟨ε, z, rfl⟩
  obtain ⟨i, y, rfl⟩ := D.exists_chart_eq x
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact h₀ y hx
  have hr : (f ^ 2).reflect (2 * m) = (f.reflect m) ^ 2 := by
    rw [sq, two_mul, reflect_mul _ _ hm.le hm.le, sq]
  have hω := omega_notMem_of_isDomain_stalk hr y
    ((asIso ((D.chart 1).stalkMap y)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _)
  obtain ⟨w, rfl⟩ : y ∈ Set.range (D.incl 1) := by
    rw [D.mem_range_incl]
    intro hX
    obtain ⟨g, hg⟩ : X ∣ (f ^ 2).reflect (2 * m) := by
      rw [hr]
      refine (X_dvd_iff.2 ?_).trans (dvd_pow_self _ two_ne_zero)
      rw [coeff_reflect, revAt_le (Nat.zero_le m), Nat.sub_zero, coeff_eq_zero_of_natDegree_lt hm]
    have h₁ := (omega_sq ((f ^ 2).reflect (2 * m))).trans ((congrArg _ hg).trans (map_mul _ _ _))
    exact hω (y.isPrime.mem_of_pow_mem 2 (h₁ ▸ y.asIdeal.mul_mem_right _ hX))
  have hw : D.chart 1 (D.incl 1 w) = D.chart 0 (D.incl 0 w) := congr($(D.incl_chart 1 0) w)
  rw [hw] at hx ⊢
  exact h₀ _ hx

/-- An automorphism takes each of the lines without the nodes to such a line. -/
theorem exists_line_comp_eq (hf : f ≠ 0) (hm : f.natDegree < m)
    (e : (doubleCover ℂ hb).glued ≅ (doubleCover ℂ hb).glued)
    (he : e.hom ≫ (doubleCover ℂ hb).toLine ≫ (projectiveLine ℂ).hom =
      (doubleCover ℂ hb).toLine ≫ (projectiveLine ℂ).hom) (ε : ℤˣ) :
    ∃ (ε' : ℤˣ) (τ : Localization.Away f →ₐ[ℂ] Localization.Away f), Function.Injective τ ∧
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ line hb ε' = line hb ε ≫ e.hom := by
  have hA : IsDomain (Localization.Away f) := IsLocalization.isDomain_localization
    (Submonoid.powers_le.2 (mem_nonZeroDivisors_of_ne_zero hf))
  have := isOpenImmersion_line hb hf
  have hx (x : Spec (.of (Localization.Away f))) :
      ∃ ε', (line hb ε ≫ e.hom) x ∈ Set.range (line hb ε') :=
    exists_mem_range_line hb hf hm _
      ((asIso ((line hb ε ≫ e.hom).stalkMap x)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _)
  obtain ⟨ε', hε'⟩ : ∃ ε', Set.range (line hb ε ≫ e.hom) ⊆ Set.range (line hb ε') := by
    have hd : Disjoint (Set.range (line hb 1)) (Set.range (line hb (-1))) := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact absurd (eq_of_line_eq hb hf hy) (by decide)
    refine (IsPreconnected.subset_or_subset (line hb 1).isOpenEmbedding.isOpen_range
      (line hb (-1)).isOpenEmbedding.isOpen_range hd ?_
      (isPreconnected_range (line hb ε ≫ e.hom).continuous)).elim (⟨_, ·⟩) (⟨_, ·⟩)
    rintro _ ⟨x, rfl⟩
    obtain ⟨ε', hε'⟩ := hx x
    rcases Int.units_eq_one_or ε' with rfl | rfl
    exacts [Or.inl hε', Or.inr hε']
  let l := IsOpenImmersion.lift (line hb ε') (line hb ε ≫ e.hom) hε'
  have hl : l ≫ line hb ε' = line hb ε ≫ e.hom := IsOpenImmersion.lift_fac _ _ _
  have hlo : IsOpenImmersion l := by
    have : IsOpenImmersion (l ≫ line hb ε') := hl ▸ inferInstance
    exact .of_comp l (line hb ε')
  obtain ⟨τ, hτ⟩ := Spec.map_surjective l
  have hτ' (c : ℂ) : τ.hom (algebraMap ℂ _ c) = algebraMap ℂ _ c := by
    have h₁ : l ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away f))) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away f))) := by
      rw [← line_hom hb ε', ← Category.assoc, hl, Category.assoc, he, line_hom, line_hom]
    rw [← hτ, ← Spec.map_comp] at h₁
    exact congr($(Spec.map_injective h₁) c)
  refine ⟨ε', { τ.hom with commutes' := hτ' }, (injective_iff_map_eq_zero τ.hom).2 fun z hz => ?_,
    hτ ▸ hl⟩
  have hd : DenseRange (Spec.map τ) :=
    hτ ▸ l.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty l)
  have := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical τ.hom).1 hd hz
  rwa [nilradical_eq_zero] at this

/-- **Two lines that meet in three points have only finitely many automorphisms.** -/
theorem finite_automorphisms_lines (hf : f ≠ 0) (hm : f.natDegree < m) (hX : X ^ 2 - X ∣ f) :
    Finite {e : (doubleCover ℂ hb).glued ≅ (doubleCover ℂ hb).glued //
      e.hom ≫ (doubleCover ℂ hb).toLine ≫ (projectiveLine ℂ).hom =
        (doubleCover ℂ hb).toLine ≫ (projectiveLine ℂ).hom} := by
  let A := Localization.Away f
  let ι := algebraMap ℂ[X] A
  have hu : IsUnit (ι X * ι (X - 1)) := by
    refine isUnit_of_dvd_unit ?_ (IsLocalization.Away.algebraMap_isUnit (S := A) f)
    rw [← map_mul, mul_sub, mul_one, ← sq]
    exact map_dvd ι hX
  let S : Set A := {u | IsUnit u ∧ IsUnit (u - 1) ∧ ∀ c : ℂ, u ≠ ι (C c)}
  have hS : Finite S := (finite_exceptionalUnits f A hf).to_subtype
  let T := {τ : A →ₐ[ℂ] A // τ (ι X) ∈ S}
  have hT : Finite T := by
    refine Finite.of_injective (fun τ : T => (⟨τ.1 (ι X), τ.2⟩ : S)) fun τ τ' hτ => Subtype.ext ?_
    have : τ.1.comp (IsScalarTower.toAlgHom ℂ ℂ[X] A) =
      τ'.1.comp (IsScalarTower.toAlgHom ℂ ℂ[X] A) := Polynomial.algHom_ext (congrArg Subtype.val hτ)
    exact AlgHom.coe_ringHom_injective
      (IsLocalization.ringHom_ext (Submonoid.powers f) congr(($this).toRingHom))
  let M := Set.range fun x : ℤˣ × T => Spec.map (CommRingCat.ofHom x.2.1.toRingHom) ≫ line hb x.1
  have hM : Finite M := (Set.finite_range _).to_subtype
  refine Finite.of_injective (fun e (ε : ℤˣ) => (⟨line hb ε ≫ e.1.hom, ?_⟩ : M)) fun e e' he => ?_
  · obtain ⟨ε', τ, hτ, h'⟩ := exists_line_comp_eq hb hf hm e.1 e.2 ε
    refine ⟨⟨ε', τ, (isUnit_of_mul_isUnit_left hu).map τ, ?_, fun c hc => ?_⟩, h'⟩
    · have := (isUnit_of_mul_isUnit_right hu).map τ
      rwa [map_sub, map_sub, map_one, map_one] at this
    · exact X_ne_C c (injective_algebraMap_away hf (hτ (hc.trans (τ.commutes c).symm)))
  · refine Subtype.ext (Iso.ext (hom_ext_lines hb hf
      ((doubleCover ℂ hb).toLine ≫ (projectiveLine ℂ).hom) (e.2.trans e'.2.symm) fun ε => ?_))
    exact congrArg Subtype.val (congrFun he ε)

end Curve

/-- The polynomial `x² - x` has no double zero. -/
theorem separable_sq_sub : (X ^ 2 - X : ℂ[X]).Separable :=
  ⟨-4, 2 * X - 1, by
    rw [derivative_sub, derivative_X, derivative_X_pow, Nat.cast_ofNat, map_ofNat]
    ring⟩

/-- **Every map from two lines that meet in three or more points is stable**, also if it is constant
on one or both of them. -/
theorem isStableMap_of_lines {f : ℂ[X]} {m : ℕ} (hb : (f ^ 2).natDegree ≤ 2 * m)
    (hm : f.natDegree + 1 = m) (hf : f.Separable) (hX : X ^ 2 - X ∣ f)
    {ψ : (doubleCover ℂ hb).glued ⟶ (projectiveLine ℂ).left}
    (hψ : ψ ≫ (projectiveLine ℂ).hom = (doubleCover ℂ hb).toLine ≫ (projectiveLine ℂ).hom) {d : ℕ}
    (hd : ∀ η : (projectiveLine ℂ).left, IsGenericPoint η Set.univ → ψ.finrank η = d) :
    IsStableMap ψ f.natDegree d := by
  subst hm
  have h := (isStableMap_doubleCover_iff hb).2 ⟨Nat.succ_pos _, fun a h => ?_, by
    rw [natDegree_pow, mul_add], rfl, rfl⟩
  · have := h.isProper
    have := finite_automorphisms_lines hb hf.ne_zero (Nat.lt_succ_self _) hX
    exact
      { isProper := hψ ▸ h.isProper
        connectedSpace := h.connectedSpace
        exists_etale := hψ ▸ h.exists_etale
        genus := by
          rw [hψ]
          exact h.genus
        degree := hd
        finite_automorphisms := Finite.of_injective (fun e =>
          (⟨e.1, by rw [← hψ, ← Category.assoc, e.2]⟩ : {e : _ ≅ _ // e.hom ≫
            (doubleCover ℂ hb).toLine ≫ (projectiveLine ℂ).hom =
              (doubleCover ℂ hb).toLine ≫ (projectiveLine ℂ).hom}))
          fun e e' he => Subtype.ext (Subtype.mk.inj he) }
  · have hp := prime_X_sub_C a
    obtain ⟨g, rfl⟩ := hp.dvd_of_dvd_pow ((dvd_pow_self _ three_ne_zero).trans h)
    rw [mul_pow, pow_succ] at h
    have := hp.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).1 h)
    exact hp.not_isUnit (hf.squarefree _ (mul_dvd_mul_left _ this))

end FurtherNotions.StableMap
