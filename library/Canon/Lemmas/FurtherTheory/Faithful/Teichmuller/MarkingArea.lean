/-
The polygon of the relator of a discrete faithful representation has an area that is not zero.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.MarkingHom
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Area
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Cone
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Degree
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Harmonic
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Polygon
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Translation

/-!
# The area of the relator polygon

Sums over the cones of the relator polygon of invariant densities are proportional to their
integrals over the quotient.  If the area vanished, so would the sum for the product of a
holomorphic form and the `∂̄` of a function with constant periods; this is the cup product of the
periods, so all periods of holomorphic forms would be zero, against the Hodge theorem.  So every
discrete faithful representation of the surface group in `SL(2, ℝ)` is a point of Teichmüller
space or the mirror image of one.

## Main results

* `FurtherTheory.Faithful.relatorArea_inflate_ne_zero`
* `FurtherTheory.Faithful.isTeichmullerPoint_mirror`
* `FurtherTheory.Faithful.isTeichmullerPoint_of_connected`
-/

open Complex FlatConnection FockGoncharov LowDimensionalTopology.TwistedHodge MeasureTheory QuantumRep.SUn
  FurtherTheory.Faithful.Marking Set
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g : ℕ}

/-! ### The cup product of periods -/

/-- A sum over the letters of a word, with what comes before them. -/
def letterSum {Y R : Type*} [AddCommMonoid R] (f : List Y → Y → R) (p L : List Y) : R :=
  ∑ l : Fin L.length, f (p ++ L.take l) (L.get l)

/-- The sum with the first letter taken out. -/
theorem letterSum_cons {Y R : Type*} [AddCommMonoid R] (f : List Y → Y → R) (p : List Y) (y : Y)
    (L : List Y) : letterSum f p (y :: L) = f p y + letterSum f (p ++ [y]) L := by
  refine (Fin.sum_univ_succ _).trans (congrArg₂ _ (by simp) (Finset.sum_congr rfl fun l _ => ?_))
  simp

/-- The term of a letter in the cup product. -/
def cupTerm (a W : Fin g × Fin 2 → ℂ) (p : List ((Fin g × Fin 2) × Bool))
    (y : (Fin g × Fin 2) × Bool) : ℂ :=
  cond y.2 ((p.map (letterSign a)).sum * W y.1) (-(((p.map (letterSign a)).sum - a y.1) * W y.1))

/-- **The cup product on the relator.** -/
theorem letterSum_cupTerm (a W : Fin g × Fin 2 → ℂ) :
    letterSum (cupTerm a W) [] (surfaceWord g) =
      ∑ i, (a (i, 0) * W (i, 1) - a (i, 1) * W (i, 0)) := by
  have key : ∀ (M : List (Fin g)) (p : List ((Fin g × Fin 2) × Bool)),
      letterSum (cupTerm a W) p (M.flatMap fun i =>
          [((i, 0), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]) =
        (M.map fun i => a (i, 0) * W (i, 1) - a (i, 1) * W (i, 0)).sum := by
    intro M
    induction M with
    | nil => exact fun p => rfl
    | cons i M ih =>
      intro p
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, letterSum_cons, ih,
        List.map_cons, List.sum_cons]
      simp [cupTerm, letterSign]
      ring
  exact (key _ _).trans (by rw [Fin.sum_univ_def])

/-! ### Integrals round the polygon -/

variable {ι : RelatorGroup g →* SL(2, ℝ)} {A q : ℂ → ℂ} {α : RelatorGroup g →* Multiplicative ℂ}

/-- The integral of a form along the path of a generator. -/
def generatorPeriod (ι : RelatorGroup g →* SL(2, ℝ)) (q : ℂ → ℂ) (x : Fin g × Fin 2) : ℂ :=
  edgeIntegral q (basePath (moebius (markedGenerator (inflate ι) x) I))
    (basePathDeriv (moebius (markedGenerator (inflate ι) x) I))

/-- The value of a character at a word. -/
theorem toAdd_map_mk (α : RelatorGroup g →* Multiplicative ℂ) (L : List ((Fin g × Fin 2) × Bool)) :
    (α (PresentedGroup.mk _ (FreeGroup.mk L))).toAdd =
      (L.map (letterSign fun x => (α (PresentedGroup.of x)).toAdd)).sum := by
  have e : α.comp (PresentedGroup.mk _) = FreeGroup.lift fun x => α (PresentedGroup.of x) :=
    FreeGroup.ext_hom _ _ fun x => by simp [PresentedGroup.of]
  have := DFunLike.congr_fun e (FreeGroup.mk L)
  rw [MonoidHom.comp_apply, FreeGroup.lift_mk] at this
  rw [this]
  clear this
  induction L with
  | nil => rfl
  | cons y L ih =>
    rw [List.map_cons, List.prod_cons, toAdd_mul, ih, List.map_cons, List.sum_cons]
    rcases y with ⟨x, _ | _⟩ <;> rfl

/-- The integral round the polygon of a form times a function with constant periods. -/
theorem sum_edgeIntegral_relatorEdge (hA : ContDiffOn ℝ 1 A upperHalfPlaneSet)
    (hAe : ∀ γ, ∀ z ∈ upperHalfPlaneSet, A (moebius (ι γ) z) = (α γ).toAdd + A z)
    (hq : ContinuousOn q upperHalfPlaneSet)
    (hqi : ∀ γ, ∀ z ∈ upperHalfPlaneSet, deriv (moebius (ι γ)) z * q (moebius (ι γ) z) = q z) :
    ∑ l, edgeIntegral (fun z => A z * q z) (relatorEdge (inflate ι) ι l)
        (relatorEdgeDeriv (inflate ι) ι l) =
      ∑ i, ((α (PresentedGroup.of (i, 0))).toAdd * generatorPeriod ι q (i, 1) -
        (α (PresentedGroup.of (i, 1))).toAdd * generatorPeriod ι q (i, 0)) := by
  rw [← letterSum_cupTerm (fun x => (α (PresentedGroup.of x)).toAdd) (generatorPeriod ι q),
    ← sub_eq_zero, letterSum, ← Finset.sum_sub_distrib,
    ← sum_letterSign_eq_zero (generatorPeriod ι fun z => A z * q z)]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hf : edgeIntegral (fun z => A z * q z) (forwardEdge (inflate ι) ι l)
      (forwardEdgeDeriv (inflate ι) ι l) =
      (α (letterShift g l)).toAdd * generatorPeriod ι q ((surfaceWord g).get l).1 +
        generatorPeriod ι (fun z => A z * q z) ((surfaceWord g).get l).1 := by
    have he := isEdge_basePath (moebius (markedGenerator (inflate ι) ((surfaceWord g).get l).1) I)
    have hc : ∀ {f : ℂ → ℂ}, ContinuousOn f upperHalfPlaneSet → Continuous fun t =>
        f (basePath (moebius (markedGenerator (inflate ι) ((surfaceWord g).get l).1) I) t) *
          basePathDeriv (moebius (markedGenerator (inflate ι) ((surfaceWord g).get l).1) I) t :=
      fun hf => (hf.comp_continuous (continuous_iff_continuousAt.2 fun t =>
        (he.hasDerivAt t).continuousAt) he.mem).mul he.continuous_deriv
    rw [generatorPeriod, generatorPeriod, edgeIntegral, edgeIntegral, edgeIntegral,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (((hc hq).const_mul _).intervalIntegrable 0 1)
        ((hc (f := fun z => A z * q z) (hA.continuousOn.mul hq)).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [forwardEdge, forwardEdgeDeriv, movedPath, movedPathDeriv]
    rw [hAe _ _ (he.mem t), ← hqi (letterShift g l) _ (he.mem t)]
    ring
  rw [edgeIntegral_relatorEdge, hf]
  have hp : (α (relatorPrefix g l)).toAdd = _ := toAdd_map_mk α ((surfaceWord g).take l)
  unfold letterShift cupTerm letterSign
  cases ((surfaceWord g).get l).2 <;>
  simp only [cond_false, cond_true, map_mul, map_inv, toAdd_mul, toAdd_inv, hp, List.nil_append]
  · unfold letterSign
    ring
  · unfold letterSign
    ring

/-- **If the relator polygon has area zero, holomorphic forms have no periods against functions
with constant periods.** -/
theorem sum_edgeIntegral_eq_zero (hp : IsProperCocompact ι)
    (h0 : relatorArea (inflate ι) UpperHalfPlane.I = 0)
    (hA : ContDiffOn ℝ ∞ A upperHalfPlaneSet)
    (hAe : IsAffineEquivariant ι 1 (fun γ => (α γ).toAdd) A)
    (hq : DifferentiableOn ℂ q upperHalfPlaneSet)
    (hqi : ∀ γ, ∀ z ∈ upperHalfPlaneSet, deriv (moebius (ι γ)) z * q (moebius (ι γ) z) = q z) :
    ∑ l, edgeIntegral (fun z => A z * q z) (relatorEdge (inflate ι) ι l)
        (relatorEdgeDeriv (inflate ι) ι l) = 0 := by
  have hU := isOpen_upperHalfPlaneSet
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator (inflate ι) x := fun x =>
    (markedGenerator_inflate ι x).symm
  obtain ⟨χ, hχ, hχc, hχU, hχ0, hχ1⟩ := hp.exists_cutoff
  have hA1 : ContDiffOn ℝ 1 A upperHalfPlaneSet := hA.of_le (by norm_num)
  obtain ⟨hq1, hqb⟩ := dzbar_eq_zero_of_differentiableOn hq
  -- the invariant density
  set η : ℂ → ℂ := fun z => q z * dzbar A z with hη
  have hAb : ContDiffOn ℝ 1 (dzbar A) upperHalfPlaneSet := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ A) upperHalfPlaneSet := hA.fderiv_of_isOpen hU (by norm_num)
    have hv : ∀ v, ContDiffOn ℝ ∞ (fun z => fderiv ℝ A z v) upperHalfPlaneSet := fun v =>
      hfd.clm_apply contDiffOn_const
    exact (((hv 1).add ((hv I).const_smul I)).const_smul (2⁻¹ : ℂ)).of_le (by norm_num)
  have hηi : ∀ γ, ∀ z ∈ upperHalfPlaneSet, movedDensity (ι γ) η z = η z := fun γ z hz => by
    have h1 := (hAe.dz_moebius hA1 γ hz).2
    rw [MonoidHom.one_apply, LinearIsometryEquiv.coe_one, id_eq, smul_eq_mul] at h1
    rw [movedDensity, hη, ← normSq_eq_norm_sq, normSq_eq_conj_mul_self]
    simp only
    rw [← hqi γ z hz, ← h1]
    ring
  have hdb : ∀ z ∈ upperHalfPlaneSet, dzbar (fun w => A w * q w) z = η z := fun z hz => by
    have hd : ∀ {f : ℂ → ℂ}, ContDiffOn ℝ 1 f upperHalfPlaneSet → HasFDerivAt f (fderiv ℝ f z) z :=
      fun hf => ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    refine (dz_eq_of_hasFDerivAt ((hd hA1).mul (hd hq1)) (a := A z * dz q z + q z * dz A z)
      fun v => ?_).2
    simp only [_root_.add_apply, _root_.smul_apply, fderiv_apply_eq_dz, hqb z hz, smul_eq_mul, hη]
    ring
  have hclosed : ∀ q : ℂ → ℂ, ContDiffOn ℝ 1 q upperHalfPlaneSet →
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, deriv (moebius (ι γ)) z * q (moebius (ι γ) z) = q z) →
      ∑ l, (edgeIntegral q (relatorEdge (inflate ι) ι l) (relatorEdgeDeriv (inflate ι) ι l) +
        rayIntegral I q (relatorEdge (inflate ι) ι l 0) -
          rayIntegral I q (relatorEdge (inflate ι) ι l 1)) = 0 :=
    fun q _ hq => sum_relatorEdge_closed hι hq
  have key := hp.cone_mul_integral_eq (fun l => isEdge_relatorEdge (inflate ι) ι l) hI hclosed
    hχ hχc hχU hχ1 (hq1.mul hAb) (contDiffOn_areaDensity.of_le (by simp)) hηi
    fun γ z hz => movedDensity_areaDensity _ hz
  -- the cones of the polygon have area zero
  have hcone : ∑ l, coneIntegral I (relatorEdge (inflate ι) ι l) (relatorEdgeDeriv (inflate ι) ι l)
      areaDensity = 0 := by
    refine Complex.ext ((re_sum_coneIntegral_area hι).trans h0) (conj_eq_iff_im.1 ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← coneIntegral_conj]
    exact congrArg _ (funext fun z => conj_ofReal _)
  have harea : ∫ z, (χ z : ℂ) * areaDensity z ≠ 0 := by
    obtain ⟨γ, hγ⟩ : ∃ γ, χ (moebius (ι γ) I) ≠ 0 := by
      by_contra! hall
      simpa [periodize, hall] using hχ1 I hI
    have him : 0 < (moebius (ι γ) I).im := moebius_mem _ hI
    have hpos : 0 < ∫ z, χ z * (z.im ^ 2)⁻¹ :=
      (ContinuousOn.continuous_of_tsupport_subset (hχ.continuous.continuousOn.mul
        ((continuous_im.continuousOn.pow 2).inv₀ fun z hz => pow_ne_zero 2
          (ne_of_gt (show 0 < z.im from hz)))) hU ((tsupport_mul_subset_left).trans hχU))
        |>.integral_pos_of_hasCompactSupport_nonneg_nonzero hχc.mul_right
          (fun z => mul_nonneg (hχ0 z) (inv_nonneg.2 (sq_nonneg _)))
          (mul_ne_zero hγ (inv_ne_zero (pow_ne_zero 2 him.ne')))
    have e : ∫ z, (χ z : ℂ) * areaDensity z = ((∫ z, χ z * (z.im ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [areaDensity])
    rw [e]
    exact ofReal_ne_zero.2 hpos.ne'
  rw [hcone, zero_mul, mul_eq_zero, or_iff_left harea] at key
  have hst : ∀ l, edgeIntegral (fun z => A z * q z) (relatorEdge (inflate ι) ι l)
      (relatorEdgeDeriv (inflate ι) ι l) =
      2 * I * coneIntegral I (relatorEdge (inflate ι) ι l) (relatorEdgeDeriv (inflate ι) ι l) η -
        (rayIntegral I (fun z => A z * q z) (relatorCorner ι l) -
          rayIntegral I (fun z => A z * q z) (relatorCorner ι (l + 1))) := fun l => by
    have h1 := (isEdge_relatorEdge (inflate ι) ι l).cone_stokes hI (hA1.mul hq1)
    rw [(relatorEdge_ends hι l).1, (relatorEdge_ends hι l).2] at h1
    rw [← coneIntegral_congr fun z hz =>
      hdb z ((isEdge_relatorEdge (inflate ι) ι l).coneSet_subset hI hz)]
    linear_combination -h1
  simp only [hst, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [key, ← Finset.sum_sub_distrib, sum_relatorCorner_sub]
  simp

/-- A character of the surface group with given values at the generators. -/
theorem exists_character (f : Fin g × Fin 2 → ℂ) :
    ∃ α : RelatorGroup g →* Multiplicative ℂ, ∀ x, (α (PresentedGroup.of x)).toAdd = f x :=
  ⟨PresentedGroup.toGroup (f := fun x => Multiplicative.ofAdd (f x)) (by
    rintro r rfl
    exact Marking.lift_surfaceWord_eq_one g _), fun x => by simp⟩

/-- **The area of the relator polygon is not zero.** -/
theorem relatorArea_inflate_ne_zero (hg : 0 < g) (hp : IsProperCocompact ι) :
    relatorArea (inflate ι) UpperHalfPlane.I ≠ 0 := by
  intro h0
  have hex : ∀ α : RelatorGroup g →* Multiplicative ℂ, ∃ P : ℂ → ℂ,
      IsAffineEquivariant ι 1 (fun γ => (α γ).toAdd) P ∧ ContDiffOn ℝ ∞ P upperHalfPlaneSet ∧
      DifferentiableOn ℂ (dz P) upperHalfPlaneSet ∧
      ∀ v, DifferentiableOn ℂ (fun z => inner ℂ (dzbar P z) v) upperHalfPlaneSet := fun α =>
    exists_harmonic_equivariant hp fun γ δ => by simp
  -- holomorphic forms have no periods
  have hper : ∀ q : ℂ → ℂ, DifferentiableOn ℂ q upperHalfPlaneSet →
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, deriv (moebius (ι γ)) z * q (moebius (ι γ) z) = q z) →
      ∀ x, generatorPeriod ι q x = 0 := by
    intro q hq hqi x
    have hsum : ∀ f : Fin g × Fin 2 → ℂ, ∑ i, (f (i, 0) * generatorPeriod ι q (i, 1) -
        f (i, 1) * generatorPeriod ι q (i, 0)) = 0 := fun f => by
      obtain ⟨α, hα⟩ := exists_character f
      obtain ⟨P, hP, hPs, -⟩ := hex α
      rw [← sum_edgeIntegral_eq_zero hp h0 hPs hP hq hqi, sum_edgeIntegral_relatorEdge
        (hPs.of_le (by norm_num)) hP hq.continuousOn hqi]
      simp only [hα]
    obtain ⟨i, j⟩ := x
    fin_cases j
    · simpa [Pi.single_apply, Prod.ext_iff] using hsum (Pi.single (i, 1) 1)
    · simpa [Pi.single_apply, Prod.ext_iff] using hsum (Pi.single (i, 0) 1)
  obtain ⟨α, hα⟩ := exists_character (g := g) fun _ => 1
  obtain ⟨P, hP, hPs, hPz, hPb⟩ := hex α
  have hP1 : ContDiffOn ℝ 1 P upperHalfPlaneSet := hPs.of_le (by norm_num)
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  set x : Fin g × Fin 2 := (⟨0, hg⟩, 0)
  have h1 := hper (dz P) hPz (fun γ z hz => (hP.dz_moebius hP1 γ hz).1) x
  have h2 := hper (fun z => conj (dzbar P z)) (by simpa using hPb 1) (fun γ z hz => by
    have := congrArg conj (hP.dz_moebius hP1 γ hz).2
    simpa using this) x
  have h3 := hP (PresentedGroup.of x) I hI
  set a := moebius (markedGenerator (inflate ι) x) I with ha
  have he := isEdge_basePath a
  have hc : Continuous (basePath a) := continuous_iff_continuousAt.2 fun t =>
    (he.hasDerivAt t).continuousAt
  have hd := continuousOn_dz isOpen_upperHalfPlaneSet hP1
  have c1 : Continuous fun t => dz P (basePath a t) * basePathDeriv a t :=
    (hd.1.comp_continuous hc he.mem).mul he.continuous_deriv
  have c2 : Continuous fun t => dzbar P (basePath a t) * conj (basePathDeriv a t) :=
    (hd.2.comp_continuous hc he.mem).mul (continuous_conj.comp he.continuous_deriv)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun t => P (basePath a t)) (f' := fun t => dz P (basePath a t) * basePathDeriv a t +
      dzbar P (basePath a t) * conj (basePathDeriv a t)) (fun t _ => by
        refine (((hP1.differentiableOn one_ne_zero).differentiableAt
          (isOpen_upperHalfPlaneSet.mem_nhds (he.mem t))).hasFDerivAt.comp_hasDerivAt t
            (he.hasDerivAt t)).congr_deriv ?_
        rw [fderiv_apply_eq_dz, smul_eq_mul, smul_eq_mul]
        ring) ((c1.add c2).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add (c1.intervalIntegrable 0 1) (c2.intervalIntegrable 0 1)] at hint
  have h2' : ∫ t in (0 : ℝ)..1, dzbar P (basePath a t) * conj (basePathDeriv a t) = 0 := by
    have := congrArg conj h2
    rw [generatorPeriod, edgeIntegral, intervalIntegral.integral_of_le zero_le_one,
      ← integral_conj, map_zero] at this
    rw [intervalIntegral.integral_of_le zero_le_one, ← this]
    simp [ha]
  rw [show ∫ t in (0 : ℝ)..1, dz P (basePath a t) * basePathDeriv a t = 0 from h1, h2',
    basePath_zero, basePath_one (moebius_mem _ hI), markedGenerator_inflate, h3] at hint
  simp [hα] at hint

/-! ### The orientation -/

/-- The mirror image of a discrete faithful representation of negative area is a point of
Teichmüller space. -/
theorem isTeichmullerPoint_mirror (h : IsDiscreteFaithful (projectivise ι))
    (ha : relatorArea (inflate ι) UpperHalfPlane.I < 0) :
    IsTeichmullerPoint (inflate (mirror.comp ι)) := by
  have hinv : ∀ a, mirror (mirror a) = a := fun a => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_mirror]
  have hcont : Continuous (mirror : SL(2, ℝ) → SL(2, ℝ)) := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have := discreteTopology_range h.2
  have hmem : ∀ k : (mirror.comp ι).range, mirror k.1 ∈ ι.range := fun ⟨_, γ, hγ⟩ =>
    ⟨γ, (hinv _).symm.trans (congrArg mirror hγ)⟩
  have hd : DiscreteTopology (mirror.comp ι).range := DiscreteTopology.of_continuous_injective
    ((hcont.comp continuous_subtype_val).subtype_mk hmem) fun k k' e => Subtype.ext <| by
      rw [← hinv k.1, ← hinv k'.1, show mirror k.1 = mirror k'.1 from congrArg Subtype.val e]
  refine isTeichmullerPoint_inflate_iff.2 ⟨isDiscreteFaithful_projectivise hd fun γ hγ =>
    eq_one_of_mem_center h.1 <| Subgroup.mem_center_iff.2 fun b => ?_, ?_⟩
  · have := congrArg mirror (Subgroup.mem_center_iff.1 hγ (mirror b))
    simpa [hinv] using this
  · rw [relatorArea_eq_of_point (inflate_centre _) (UpperHalfPlane.J • UpperHalfPlane.I),
      relatorArea_reflect (h := inflate ι) fun y p => by
        rw [show inflate (mirror.comp ι) y = mirror (inflate ι y) from rfl, mirror_smul]]
    exact neg_pos.2 ha

/-- The area depends continuously on the generators. -/
theorem continuous_relatorArea {E : Type*} [TopologicalSpace E] {f : E → RelatorGroup g →* SL(2, ℝ)}
    (hf : ∀ x, Continuous fun y => f y (PresentedGroup.of x)) :
    Continuous fun y => relatorArea (inflate (f y)) UpperHalfPlane.I := by
  have hv : ∀ j, Continuous fun y => relatorVertex (inflate (f y)) UpperHalfPlane.I j := fun j => by
    have hc : Continuous fun y => (((surfaceWord g).take j).map fun x =>
        cond x.2 (f y (PresentedGroup.of x.1)) (f y (PresentedGroup.of x.1))⁻¹).prod :=
      continuous_list_prod _ fun x _ => by
        rcases x with ⟨x, _ | _⟩
        exacts [(hf x).inv, hf x]
    simp only [relatorVertex_eq, markedGenerator_inflate, ← List.map_take]
    exact hc.smul continuous_const
  exact continuous_finsetSum _ fun j _ => continuous_geodesicAreaIntegral (hv _) (hv _)

/-- A proper cocompact action on the upper half plane, in terms of sets of complex numbers. -/
private theorem isProperCocompact_of_smul
    (h : (∀ K L : Set UpperHalfPlane, IsCompact K → IsCompact L →
        {γ | ∃ z ∈ K, ι γ • z ∈ L}.Finite) ∧
      ∃ K : Set UpperHalfPlane, IsCompact K ∧ ∀ w : UpperHalfPlane, ∃ γ, ι γ • w ∈ K) :
    IsProperCocompact ι := by
  have e : ∀ (a : SL(2, ℝ)) (z : UpperHalfPlane),
      moebius a (z : ℂ) = ((a • z : UpperHalfPlane) : ℂ) := fun a z => by
    first
    | rfl
    | exact (UpperHalfPlane.coe_specialLinearGroup_apply a z).symm
    | (simp [moebius, UpperHalfPlane.coe_specialLinearGroup_apply]; done)
  have hc : ∀ K : Set ℂ, IsCompact K → K ⊆ upperHalfPlaneSet →
      IsCompact ((fun z : UpperHalfPlane => (z : ℂ)) ⁻¹' K) := fun K hK hKU =>
    (UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isInducing.isCompact_preimage_iff
      fun z hz => ⟨⟨z, hKU hz⟩, rfl⟩).2 hK
  obtain ⟨h1, K₀, hK₀, h2⟩ := h
  refine ⟨fun K L hK hKU hL hLU => (h1 _ _ (hc K hK hKU) (hc L hL hLU)).subset ?_,
    (fun z : UpperHalfPlane => (z : ℂ)) '' K₀, hK₀.image UpperHalfPlane.continuous_coe, ?_,
    fun z hz => ?_⟩
  · rintro γ ⟨z, hz, hγ⟩
    refine ⟨⟨z, hKU hz⟩, hz, ?_⟩
    show ((ι γ • (⟨z, hKU hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) ∈ L
    rw [← e]
    exact hγ
  · rintro _ ⟨z, -, rfl⟩
    exact z.im_pos
  · obtain ⟨γ, hγ⟩ := h2 ⟨z, hz⟩
    exact ⟨γ, _, hγ, (e _ _).symm⟩

/-- **A connected family of discrete faithful representations is in Teichmüller space when one of
them is.** -/
theorem isTeichmullerPoint_of_connected (hg : 2 ≤ g) {E : Type*} [TopologicalSpace E]
    [PreconnectedSpace E] {f : E → RelatorGroup g →* SL(2, ℝ)}
    (hf : ∀ x, Continuous fun y => f y (PresentedGroup.of x))
    (hd : ∀ y, IsDiscreteFaithful (projectivise (f y))) {y₀ : E}
    (h₀ : IsTeichmullerPoint (inflate (f y₀))) (y : E) : IsTeichmullerPoint (inflate (f y)) := by
  refine isTeichmullerPoint_inflate_iff.2 ⟨hd y, lt_of_not_ge fun hy => ?_⟩
  obtain ⟨z, hz⟩ := intermediate_value_univ y y₀ (continuous_relatorArea hf) ⟨hy, h₀.2.2.2.le⟩
  exact relatorArea_inflate_ne_zero (zero_lt_two.trans_le hg)
    (isProperCocompact_of_smul (isProperCocompact_of_isDiscreteFaithful hg (hd z))) hz

end FurtherTheory.Faithful
