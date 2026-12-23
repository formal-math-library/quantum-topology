import Canon.Lemmas.FurtherTheory.StolzTeichner.Branch
import Canon.Lemmas.FurtherTheory.StolzTeichner.Translation

/-!
# The super Euclidean cylinder

The quotient of the super Euclidean plane by the translation `z ↦ z + 1`, over a superdomain of
parameters, is the plane without the origin; its charts are the branches of the logarithm.

## Main definitions

* `FurtherTheory.SuperCylinder.cylinderFamily V q`: the quotient as a family over the superdomain
  `V^{p|q}`.
* `FurtherTheory.SuperCylinder.cylinderHeight`: the imaginary part of `z`.
* `FurtherTheory.SuperCylinder.cylinderTranslation q hτ`: the translation by a smooth function of
  the parameters.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.SuperCylinder

open CSManifold Supermanifold

variable {p : ℕ}

/-- The product of an open set of parameters with the complex plane without the origin. -/
def cylinderOpens (V : Opens (EuclideanSpace ℝ (Fin p))) : Opens (EuclideanSpace ℝ (Fin p) × ℂ) :=
  ⟨{x | x.1 ∈ V ∧ x.2 ≠ 0}, (V.2.preimage continuous_fst).inter
    (isOpen_ne.preimage continuous_snd)⟩

/-- The part of the cylinder where the branch of the number `a` is smooth. -/
def branchOpens (V : Opens (EuclideanSpace ℝ (Fin p))) (a : ℝ) :
    Opens (EuclideanSpace ℝ (Fin p) × ℂ) :=
  ⟨{x | x.1 ∈ V ∧ x.2 * wind (-a) ∈ Complex.slitPlane}, (V.2.preimage continuous_fst).inter
    (Complex.isOpen_slitPlane.preimage (continuous_snd.mul continuous_const))⟩

/-- The strip of width one around the real number `a`. -/
def stripOpens (V : Opens (EuclideanSpace ℝ (Fin p))) (a : ℝ) :
    Opens (EuclideanSpace ℝ (Fin p) × ℂ) :=
  ⟨{x | x.1 ∈ V ∧ |x.2.re - a| < 1 / 2}, (V.2.preimage continuous_fst).inter
    (isOpen_lt ((Complex.continuous_re.comp continuous_snd).sub continuous_const).abs
      continuous_const)⟩

variable {V : Opens (EuclideanSpace ℝ (Fin p))}

theorem branchOpens_le (a : ℝ) : branchOpens V a ≤ cylinderOpens V := fun _ hx =>
  ⟨hx.1, fun h => Complex.slitPlane_ne_zero hx.2 (by rw [h, zero_mul])⟩

theorem contDiffOn_branch (a : ℝ) :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin p) × ℂ => branch a x.2) (branchOpens V a) :=
  fun x hx => ((contDiffAt_branch hx.2).comp x contDiffAt_snd).contDiffWithinAt

theorem contDiff_wind : ContDiff ℝ ∞ wind :=
  (Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul contDiff_id)

variable (q : ℕ) (V)

/-- The chart of the cylinder given by a branch of the logarithm. -/
def branchChart (a : ℝ) : PlaneChart (planeDomain q (cylinderOpens V)) :=
  planeChart q (cylinderOpens V) (contDiffOn_branch (V := V) a)

variable {V} in
theorem fst_mem_of_mem {x : EuclideanSpace ℝ (Fin p) × ℂ} (hx : x ∈ cylinderOpens V) : x.1 ∈ V :=
  hx.1

/-- The projection of the cylinder to the parameters. -/
def cylinderProj : Hom (planeDomain q (cylinderOpens V)) (superDomain p q V) :=
  planeProj q fun _ => fst_mem_of_mem

theorem isOpenEmbedding_branchChart (a : ℝ) :
    (branchChart V q a).IsOpenEmbedding (cylinderProj V q) :=
  isOpenEmbedding_planeChart (F := fun x => branch a x.2) (E := fun x => wind x.2)
    (O := stripOpens V a) (contDiffOn_branch a) (contDiff_wind.comp contDiff_snd).contDiffOn
    (branchOpens_le a) (fun _ hx => ⟨hx.1, abs_re_branch hx.2⟩)
    (fun _ hx => ⟨hx.1, wind_mem_slitPlane hx.2⟩)
    (fun _ hx => wind_branch a (branchOpens_le a hx).2) (fun _ hx => branch_wind hx.2) _

theorem exists_branchChart (y : joinOpens (cylinderOpens V)) :
    ∃ a, y ∈ (branchChart V q a).domain := by
  have h := wind_mem_slitPlane (a := (branch 0 (splitPlane p y.1).2).re) (z := branch 0
    (splitPlane p y.1).2) (by simp)
  rw [wind_branch 0 y.2.2] at h
  exact ⟨_, y.2.1, h⟩

variable {V} in
/-- A chart whose function `G` winds around the cylinder like a translation of the coordinate is
isometric to the branches of the logarithm. -/
theorem isometricAt_branchChart (a : ℝ) {W : Opens (EuclideanSpace ℝ (Fin p) × ℂ)}
    {G : EuclideanSpace ℝ (Fin p) × ℂ → ℂ} (hG : ContinuousOn G W)
    {τ : EuclideanSpace ℝ (Fin p) → ℂ} (hτ : ContDiffOn ℝ ∞ τ V)
    (hw : ∀ x ∈ W, wind (G x) = wind (τ x.1) * x.2)
    (c : PlaneChart (planeDomain q (cylinderOpens V)))
    (hc : pairOpens q (cylinderOpens V) W ≤ c.domain)
    (hz : ∀ x, ((planeDomain q (cylinderOpens V)).restrict hc c.coords.z).1 x =
      algebraMap ℂ _ (G (splitPlane p x.1)))
    (hzbar : ∀ x, ((planeDomain q (cylinderOpens V)).restrict hc c.coords.zbar).1 x =
      algebraMap ℂ _ (starRingEnd ℂ (G (splitPlane p x.1))))
    (hθ : ∀ x, ((planeDomain q (cylinderOpens V)).restrict hc c.coords.θ).1 x =
      ExteriorAlgebra.ι ℂ (Pi.single (Fin.last q) 1)) {y : joinOpens (cylinderOpens V)}
    (hy : splitPlane p y.1 ∈ W) (hy' : splitPlane p y.1 ∈ branchOpens V a) :
    PlaneChart.IsometricAt (cylinderProj V q) (branchChart V q a) c y := by
  obtain ⟨n, hn⟩ := exists_int_add (f := fun x => τ x.1 + branch a x.2) (g := G)
    (y := splitPlane p y.1)
    (((hτ.contDiffAt (V.2.mem_nhds y.2.1)).continuousAt.comp continuousAt_fst).add
      ((contDiffOn_branch a).contDiffAt ((branchOpens V a).2.mem_nhds hy')).continuousAt)
    (hG.continuousAt (W.2.mem_nhds hy)) (by
      filter_upwards [W.2.eventually_mem hy, (branchOpens V a).2.eventually_mem hy'] with x hx hx'
      rw [hw x hx, wind_add, wind_branch a (branchOpens_le a hx').2])
  obtain ⟨W', hW', ho, hyW⟩ := mem_nhds_iff.1 (hn.and ((W.2.eventually_mem hy).and
      ((branchOpens V a).2.eventually_mem hy')))
  have hWW : pairOpens q (cylinderOpens V) ⟨W', ho⟩ ≤ pairOpens q (cylinderOpens V) W :=
    fun x hx => (hW' hx).2.1
  refine isometricAt_planeChart (W := ⟨W', ho⟩) (τ := fun s => n + τ s) _ (contDiffOn_branch a)
    (fun x hx => (hW' hx).2.2) (contDiffOn_const.add hτ) c (hWW.trans hc) (fun x => ?_)
    (fun x => ?_) (fun x => hθ ⟨x.1, openImage_mono hWW x.2⟩) hyW
  · exact (hz ⟨x.1, openImage_mono hWW x.2⟩).trans
      (congrArg _ ((hW' (mem_openImage x).2).1.trans (add_assoc _ _ _).symm))
  · exact (hzbar ⟨x.1, openImage_mono hWW x.2⟩).trans (congrArg _ (congrArg _
      ((hW' (mem_openImage x).2).1.trans (add_assoc _ _ _).symm)))

/-- The family of cylinders `ℤ\𝔼^{2|1}` over a superdomain. -/
def cylinderFamily : EuclideanFamily (superDomain p q V) where
  total := planeDomain q (cylinderOpens V)
  proj := cylinderProj V q
  atlas := range (branchChart V q)
  isOpenEmbedding := forall_mem_range.2 (isOpenEmbedding_branchChart V q)
  exists_chart y := let ⟨a, ha⟩ := exists_branchChart V q y; ⟨_, mem_range_self a, ha⟩
  isometricAt := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ y hy hy'
    refine isometricAt_branchChart q a (W := branchOpens V b) (contDiffOn_branch b).continuousOn
      (τ := 0) contDiffOn_const (fun x hx => ?_) _ le_rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) hy' hy
    rw [wind_branch b (branchOpens_le b hx).2, Pi.zero_apply, wind, mul_zero, Complex.exp_zero,
      one_mul]

variable {V}

/-- The parameters of a point of the cylinder. -/
def param (y : joinOpens (cylinderOpens V)) : V := ⟨(splitPlane p y.1).1, y.2.1⟩

/-- The map of the product of the parameters with the plane to the cylinder. -/
def cover (x : V × ℂ) : joinOpens (cylinderOpens V) :=
  ⟨(splitPlane p).symm (x.1.1, wind x.2), symm_mem_joinOpens ⟨x.1.2, wind_ne_zero _⟩⟩

theorem splitPlane_cover (x : V × ℂ) : splitPlane p (cover x).1 = (x.1.1, wind x.2) :=
  (splitPlane p).apply_symm_apply _

theorem cover_congr (s : V) {z z' : ℂ} (h : wind z = wind z') : cover (s, z) = cover (s, z') :=
  Subtype.ext (congrArg (fun w => (splitPlane p).symm (s.1, w)) h)

theorem param_cover (x : V × ℂ) : param (cover x) = x.1 :=
  Subtype.ext (congrArg Prod.fst (splitPlane_cover x))

theorem continuous_cover : Continuous (cover (V := V)) :=
  ((splitPlane p).symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (contDiff_wind.continuous.comp continuous_snd))).subtype_mk _

theorem continuous_param : Continuous (param (V := V)) :=
  (continuous_fst.comp ((splitPlane p).continuous.comp continuous_subtype_val)).subtype_mk _

theorem exists_cover (y : joinOpens (cylinderOpens V)) : ∃ z, cover (param y, z) = y :=
  ⟨branch 0 (splitPlane p y.1).2, Subtype.ext ((splitPlane p).symm_apply_eq.2
    (Prod.ext rfl (wind_branch 0 y.2.2)))⟩

/-- The imaginary part of the coordinate `z` as a function on the cylinder. -/
def cylinderHeight (y : joinOpens (cylinderOpens V)) : ℝ := height (splitPlane p y.1).2

theorem cylinderHeight_cover (x : V × ℂ) : cylinderHeight (cover x) = x.2.im := by
  rw [cylinderHeight, splitPlane_cover, height_wind]

theorem continuous_cylinderHeight : Continuous (cylinderHeight (V := V)) :=
  continuousOn_height.comp_continuous
    (continuous_snd.comp ((splitPlane p).continuous.comp continuous_subtype_val)) fun y => y.2.2

/-- A band of bounded height in the cylinder is proper over the parameters. -/
theorem isProperMap_band {h : V → ℝ} (hh : Continuous h) (h0 : ∀ s, 0 ≤ h s)
    {C : Set (joinOpens (cylinderOpens V))}
    (hC : ∀ y, y ∈ C ↔ 0 ≤ cylinderHeight y ∧ cylinderHeight y ≤ h (param y)) :
    IsProperMap fun y : C => param y.1 := by
  let F : V × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → C := fun x =>
    ⟨cover (x.1, ⟨x.2.1, x.2.2 * h x.1⟩), (hC _).2 (by
      rw [cylinderHeight_cover, param_cover]
      exact ⟨mul_nonneg x.2.2.2.1 (h0 _), mul_le_of_le_one_left (h0 _) x.2.2.2.2⟩)⟩
  have hF : Continuous F := by
    refine (continuous_cover.comp (continuous_fst.prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_)))).subtype_mk _
    · exact continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    · exact (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).mul
        (hh.comp continuous_fst)
  have hp : (fun y : C => param y.1) ∘ F = Prod.fst := funext fun x => param_cover _
  refine isProperMap_of_comp_of_surj hF (continuous_param.comp continuous_subtype_val)
    (hp ▸ isProperMap_fst_of_compactSpace) fun ⟨y, hy⟩ => ?_
  obtain ⟨z, hz⟩ := exists_cover y
  have hy' := (hC y).1 hy
  rw [← hz, cylinderHeight_cover, param_cover] at hy'
  refine ⟨(param y, ⟨Int.fract z.re, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨z.im / h (param y), div_nonneg hy'.1 (h0 _), div_le_one_of_le₀ hy'.2 (h0 _)⟩), Subtype.ext ?_⟩
  refine (cover_congr (param y) (wind_eq_iff.2 ⟨-⌊z.re⌋, Complex.ext ?_ ?_⟩)).trans hz
  · simp [Int.fract, sub_eq_add_neg]
  · simp only [Complex.add_im, Int.cast_neg, Complex.neg_im, Complex.intCast_im, neg_zero, add_zero]
    exact div_mul_cancel_of_imp fun h' => (hy'.2.trans h'.le).antisymm hy'.1

theorem mem_closure_cylinder {y : joinOpens (cylinderOpens V)} (hy : cylinderHeight y = 0) :
    y ∈ closure {y | 0 < cylinderHeight (V := V) y} ∧ y ∈ closure {y | cylinderHeight y < 0} := by
  obtain ⟨z, rfl⟩ : ∃ x, cover x = y := (exists_cover y).imp' _ fun _ => id
  rw [cylinderHeight_cover] at hy
  have hc : Continuous fun t : ℝ => cover (z.1, z.2 + t * Complex.I) :=
    continuous_cover.comp (continuous_const.prodMk (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)))
  have h0 : cover (z.1, z.2 + (0 : ℝ) * Complex.I) = cover z := by simp
  have ht : ∀ t : ℝ, cylinderHeight (cover (z.1, z.2 + t * Complex.I)) = t := fun t => by
    rw [cylinderHeight_cover]
    simp [hy]
  constructor
  · refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (h0 ▸ hc.continuousWithinAt.tendsto) ?_
    exact eventually_mem_nhdsWithin.mono fun t h => (mem_Ioi.1 h).trans_eq (ht t).symm
  · refine mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ)) (h0 ▸ hc.continuousWithinAt.tendsto) ?_
    exact eventually_mem_nhdsWithin.mono fun t h => (ht t).trans_lt (mem_Iio.1 h)

variable (V)

/-- The part of the cylinder above the circle. -/
def above : Opens (joinOpens (cylinderOpens V)) :=
  ⟨cylinderHeight ⁻¹' Ioi 0, isOpen_Ioi.preimage continuous_cylinderHeight⟩

/-- The part of the cylinder below the circle. -/
def below : Opens (joinOpens (cylinderOpens V)) :=
  ⟨cylinderHeight ⁻¹' Iio 0, isOpen_Iio.preimage continuous_cylinderHeight⟩

theorem disjoint_above_below :
    Disjoint (above V : Set (joinOpens (cylinderOpens V))) (below V) :=
  disjoint_left.2 fun y (h : 0 < cylinderHeight y) (h' : cylinderHeight y < 0) => lt_asymm h h'

theorem compl_height : (cylinderHeight (V := V) ⁻¹' {0})ᶜ =
    (above V : Set (joinOpens (cylinderOpens V))) ∪ below V :=
  ext fun y => ne_comm.trans (ne_iff_lt_or_gt (a := 0) (b := cylinderHeight y))

theorem isProperMap_height : IsProperMap fun y : cylinderHeight (V := V) ⁻¹' {0} => param y.1 :=
  isProperMap_band (h := 0) continuous_const (fun _ => le_rfl) fun y =>
    (le_antisymm_iff (a := cylinderHeight y)).trans and_comm

variable {V}

/-- The circle consists of the points where the coordinate `z` is real. -/
theorem height_eq_zero_iff (a : ℝ) {x : joinOpens (cylinderOpens V)}
    (hx : x ∈ (branchChart V q a).domain) : cylinderHeight x = 0 ↔
      ∃ r : ℝ, (planeDomain q (cylinderOpens V)).HasValue (branchChart V q a).coords.z x r := by
  have hv := hasValue_planeFunction (q := q) (contDiffOn_branch a) x hx
  have hh := height_eq a x.2.2
  refine ⟨fun h => ⟨(branch a (splitPlane p x.1).2).re, ?_⟩, fun ⟨r, hr⟩ => ?_⟩
  · rwa [Complex.ext (z := branch a (splitPlane p x.1).2)
      (w := ((branch a (splitPlane p x.1).2).re : ℝ)) rfl (hh.symm.trans h)] at hv
  · exact hh.trans (congrArg Complex.im (hv.unique hx hr))

theorem branch_sub_conj (n : ℕ) (a : ℝ) {w : ℂ} (hw : w ≠ 0) :
    algebraMap ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) (branch a w) -
      algebraMap ℂ _ (starRingEnd ℂ (branch a w)) =
        algebraMap ℂ _ ((2 * height w : ℝ) * Complex.I) := by
  rw [← map_sub, Complex.sub_conj, height_eq a hw]

/-- The function `z - z̄` is the same for all branches. -/
theorem restrict_branch_sub (a b : ℝ) {W : Opens (joinOpens (cylinderOpens V))}
    (h : W ≤ (branchChart V q a).domain) (h' : W ≤ (branchChart V q b).domain) :
    (planeDomain q (cylinderOpens V)).restrict h'
        ((branchChart V q b).coords.z - (branchChart V q b).coords.zbar) =
      (planeDomain q (cylinderOpens V)).restrict h
        ((branchChart V q a).coords.z - (branchChart V q a).coords.zbar) :=
  Subtype.ext (funext fun x => (branch_sub_conj _ b (mem_openImage x).1.2).trans
    (branch_sub_conj _ a (mem_openImage x).1.2).symm)

variable {τ : EuclideanSpace ℝ (Fin p) → ℂ}

theorem contDiffOn_rotate (hτ : ContDiffOn ℝ ∞ τ V) :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin p) × ℂ => wind (τ x.1) * x.2) (cylinderOpens V) :=
  (contDiff_wind.comp_contDiffOn (hτ.comp contDiffOn_fst fun _ hx => hx.1)).mul contDiffOn_snd

theorem rotate_mem {x : EuclideanSpace ℝ (Fin p) × ℂ} (hx : x ∈ cylinderOpens V) :
    (x.1, wind (τ x.1) * x.2) ∈ cylinderOpens V :=
  ⟨hx.1, mul_ne_zero (wind_ne_zero _) hx.2⟩

/-- The translation of the cylinder by a smooth function of the parameters, as a morphism. -/
def translate (hτ : ContDiffOn ℝ ∞ τ V) :
    Hom (planeDomain q (cylinderOpens V)) (planeDomain q (cylinderOpens V)) :=
  fibreMap q (contDiffOn_rotate hτ) fun _ => rotate_mem

theorem splitPlane_translate (hτ : ContDiffOn ℝ ∞ τ V) (x : joinOpens (cylinderOpens V)) :
    splitPlane p (translate q hτ x).1 =
      ((splitPlane p x.1).1, wind (τ (splitPlane p x.1).1) * (splitPlane p x.1).2) :=
  (splitPlane p).apply_symm_apply _

theorem translate_mem_iff (hτ : ContDiffOn ℝ ∞ τ V) (b : ℝ) (x : joinOpens (cylinderOpens V)) :
    translate q hτ x ∈ (branchChart V q b).domain ↔
      ((splitPlane p x.1).1, wind (τ (splitPlane p x.1).1) * (splitPlane p x.1).2) ∈
        branchOpens V b :=
  iff_of_eq (congrArg (· ∈ branchOpens V b) (splitPlane_translate q hτ x))

/-- The pairs that are translated into the domain of a branch. -/
def translateOpens (hτ : ContDiffOn ℝ ∞ τ V) (b : ℝ) : Opens (EuclideanSpace ℝ (Fin p) × ℂ) :=
  ⟨{x | x ∈ cylinderOpens V ∧ (x.1, wind (τ x.1) * x.2) ∈ branchOpens V b},
    (continuousOn_fst.prodMk (contDiffOn_rotate hτ).continuousOn).isOpen_inter_preimage
      (cylinderOpens V).2 (branchOpens V b).2⟩

theorem continuousOn_translate_branch (hτ : ContDiffOn ℝ ∞ τ V) (b : ℝ) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin p) × ℂ => branch b (wind (τ x.1) * x.2))
      (translateOpens hτ b) := fun x hx =>
  have h : wind (τ x.1) * x.2 * wind (-b) ∈ Complex.slitPlane := hx.2.2
  ContinuousAt.comp_continuousWithinAt (g := branch b) (contDiffAt_branch h).continuousAt
    (((contDiffOn_rotate hτ).continuousOn x hx.1).mono fun _ h => h.1)

theorem isometricAt_translate (hτ : ContDiffOn ℝ ∞ τ V) (a b : ℝ)
    {y : joinOpens (cylinderOpens V)} (hy : y ∈ (branchChart V q a).domain)
    (hy' : translate q hτ y ∈ (branchChart V q b).domain) :
    PlaneChart.IsometricAt (cylinderProj V q) (branchChart V q a)
      ((branchChart V q b).pullback (translate q hτ)) y := by
  have h₁ : pairOpens q (cylinderOpens V) (translateOpens hτ b) ≤
      ((branchChart V q b).pullback (translate q hτ)).domain := fun x hx =>
    (translate_mem_iff q hτ b x).2 hx.2
  refine isometricAt_branchChart q a (continuousOn_translate_branch hτ b) hτ
    (fun x hx => wind_branch b (branchOpens_le b hx.2).2) _ h₁ (fun x => ?_) (fun x => ?_)
    (fun x => ExteriorAlgebra.map_apply_ι _ _) ⟨y.2, (translate_mem_iff q hτ b y).1 hy'⟩ hy
  · refine Eq.trans (b := ExteriorAlgebra.map .id (algebraMap ℂ _ (branch b
      (splitPlane p (translate q hτ ⟨x.1, (mem_openImage x).1⟩).1).2))) rfl ?_
    rw [AlgHom.commutes, splitPlane_translate q hτ ⟨x.1, (mem_openImage x).1⟩]
  · refine Eq.trans (b := ExteriorAlgebra.map .id (algebraMap ℂ _ (starRingEnd ℂ (branch b
      (splitPlane p (translate q hτ ⟨x.1, (mem_openImage x).1⟩).1).2)))) rfl ?_
    rw [AlgHom.commutes, splitPlane_translate q hτ ⟨x.1, (mem_openImage x).1⟩]

/-- The translation of the cylinder by a smooth complex function of the parameters. -/
def cylinderTranslation (hτ : ContDiffOn ℝ ∞ τ V) :
    EuclideanFamily.Isometry (.id _) (cylinderFamily V q) (cylinderFamily V q) where
  map := translate q hτ
  proj_comp := planeProj_comp_fibreMap _ _ (fun _ => fst_mem_of_mem) fun _ => fst_mem_of_mem
  isometricAt := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ y hy hy'
    exact isometricAt_translate q hτ a b hy hy'

theorem translate_cover (hτ : ContDiffOn ℝ ∞ τ V) (x : V × ℂ) :
    translate q hτ (cover x) = cover (x.1, τ x.1 + x.2) :=
  Subtype.ext ((splitPlane p).injective ((splitPlane_translate q hτ _).trans (by
    rw [splitPlane_cover, splitPlane_cover, wind_add])))

theorem height_translate (hτ : ContDiffOn ℝ ∞ τ V) (y : joinOpens (cylinderOpens V)) :
    cylinderHeight (translate q hτ y) = (τ (param y)).im + cylinderHeight y := by
  obtain ⟨z, rfl⟩ : ∃ x, cover x = y := (exists_cover y).imp' _ fun _ => id
  rw [translate_cover, cylinderHeight_cover, cylinderHeight_cover, param_cover, Complex.add_im]

theorem height_rotate (hτ : ContDiffOn ℝ ∞ τ V) (h : ∀ s ∈ V, (τ s).im = 0)
    (y : joinOpens (cylinderOpens V)) : cylinderHeight (translate q hτ y) = cylinderHeight y := by
  rw [height_translate, h _ (param y).2, zero_add]

/-- A translation by real numbers preserves the function `z - z̄`. -/
theorem restrict_translate_sub (hτ : ContDiffOn ℝ ∞ τ V) (h : ∀ s ∈ V, (τ s).im = 0) (a b : ℝ)
    {W : Opens (joinOpens (cylinderOpens V))} (h₁ : W ≤ (branchChart V q a).domain)
    (h₂ : W ≤ ((branchChart V q b).pullback (translate q hτ)).domain) :
    (planeDomain q (cylinderOpens V)).restrict h₂
        (((branchChart V q b).pullback (translate q hτ)).coords.z -
          ((branchChart V q b).pullback (translate q hτ)).coords.zbar) =
      (planeDomain q (cylinderOpens V)).restrict h₁
        ((branchChart V q a).coords.z - (branchChart V q a).coords.zbar) := by
  refine Subtype.ext (funext fun x => ?_)
  have hx := (mem_openImage x).1
  have hn : ‖wind (τ (splitPlane p x.1).1)‖ = 1 := by
    rw [norm_wind, h _ hx.1, mul_zero, neg_zero, Real.exp_zero]
  refine Eq.trans (b := ExteriorAlgebra.map .id (algebraMap ℂ _ (branch b
      (splitPlane p (translate q hτ ⟨x.1, hx⟩).1).2)) - ExteriorAlgebra.map .id (algebraMap ℂ _
        (starRingEnd ℂ (branch b (splitPlane p (translate q hτ ⟨x.1, hx⟩).1).2)))) rfl ?_
  rw [AlgHom.commutes, AlgHom.commutes, branch_sub_conj _ _ (translate q hτ ⟨x.1, hx⟩).2.2,
    splitPlane_translate q hτ ⟨x.1, hx⟩, height, norm_mul, hn, one_mul]
  exact (branch_sub_conj _ a hx.2).symm

theorem cover_eq_iff {x y : V × ℂ} : cover x = cover y ↔ x.1 = y.1 ∧ wind x.2 = wind y.2 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · have := (splitPlane_cover x).symm.trans ((congrArg (fun y => splitPlane p y.1) h).trans
      (splitPlane_cover y))
    exact ⟨Subtype.ext (congrArg Prod.fst this), congrArg Prod.snd this⟩
  · obtain ⟨s, z⟩ := x
    obtain rfl : s = y.1 := h₁
    exact cover_congr _ h₂

theorem surjective_cover : Function.Surjective (cover (V := V)) := fun y =>
  (exists_cover y).imp' _ fun _ => id

section

variable {f : joinOpens (cylinderOpens V) → joinOpens (cylinderOpens V)}
  (hf : ∀ s z, f (cover (s, z)) = cover (s, τ s + z))

include hf

theorem injective_of_cover : Function.Injective f := fun x y h => by
  obtain ⟨⟨s, z⟩, rfl⟩ := surjective_cover x
  obtain ⟨⟨s', z'⟩, rfl⟩ := surjective_cover y
  rw [hf, hf] at h
  obtain ⟨rfl, h₂⟩ := cover_eq_iff.1 h
  rw [wind_add, wind_add] at h₂
  exact cover_congr s (mul_left_cancel₀ (wind_ne_zero _) h₂)

/-- A translation moves the height by the imaginary part. -/
theorem image_height (P : V → ℝ → Prop) : f '' {x | P (param x) (cylinderHeight x)} =
    {y | P (param y) (cylinderHeight y - (τ (param y)).im)} := by
  ext y
  obtain ⟨⟨s, z⟩, rfl⟩ := surjective_cover y
  rw [mem_ofPred_eq, cylinderHeight_cover, param_cover, ← Complex.sub_im]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨⟨s', z'⟩, rfl⟩ := surjective_cover x
    rw [hf] at h
    obtain ⟨rfl, h₂⟩ := cover_eq_iff.1 h
    obtain ⟨n, hn⟩ := wind_eq_iff.1 h₂
    rw [mem_ofPred_eq, cylinderHeight_cover, param_cover] at hx
    have : (z - τ s').im = z'.im := by
      have := congrArg Complex.im hn
      simp at this ⊢
      linarith
    exact this ▸ hx
  · intro h
    refine ⟨cover (s, z - τ s), ?_, ?_⟩
    · rw [mem_ofPred_eq, cylinderHeight_cover, param_cover]
      exact h
    · rw [hf, add_sub_cancel]

end

theorem image_translate (hτ : ContDiffOn ℝ ∞ τ V) (P : V → ℝ → Prop) :
    (cylinderTranslation q hτ).map ''
        {x : joinOpens (cylinderOpens V) | P (param x) (cylinderHeight x)} =
      {y : joinOpens (cylinderOpens V) | P (param y) (cylinderHeight y - (τ (param y)).im)} :=
  image_height (fun s z => translate_cover q hτ (s, z)) P

theorem continuous_im (hτ : ContDiffOn ℝ ∞ τ V) : Continuous fun s : V => (τ s).im :=
  Complex.continuous_im.comp (continuousOn_iff_continuous_domRestrict.1 hτ.continuousOn)

theorem translate_comp {τ' σ : EuclideanSpace ℝ (Fin p) → ℂ} (hτ : ContDiffOn ℝ ∞ τ V)
    (hτ' : ContDiffOn ℝ ∞ τ' V) (hσ : ContDiffOn ℝ ∞ σ V)
    (h : ∀ s ∈ V, wind (σ s) = wind (τ' s + τ s)) :
    (translate q hτ').comp (translate q hτ) = translate q hσ :=
  fibreMap_comp fun x hx => by rw [h _ hx.1, wind_add, mul_assoc]

end FurtherTheory.SuperCylinder

end
