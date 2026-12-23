/-
A link in a piece of space, times a monomial, is not zero in the completed skein.
-/
import Canon.Lemmas.Geometry.SkeinCount.SeriesCoeff
import Canon.Lemmas.FurtherNotions.SkeinCountTests.LinkingUnit

/-!
# Links are not zero in the completed skein

For `a = i` and `z = 2 i` the power `i ^ ν` of the total linking number `ν` satisfies the relations
of the framed skein of space.  As `2 i` is no unit of the Gaussian integers, no monomial times a
link is zero in the completed skein of an oriented threefold which embeds in space.

## Main results

* `FurtherNotions.SkeinCountTests.mk_link_ne_zero`: monomials times links are not zero.
-/

noncomputable section

open Homfly Manifold.Orientation Skein SkeinsOnBranes
open scoped Manifold ContDiff

namespace FurtherNotions.SkeinCountTests

/-- The value of the coefficients when every framing variable is `i`. -/
def atI (M : Type*) [TopologicalSpace M] : FramingRing M →+* GaussianInt :=
  ((AddMonoidAlgebra.lift ℤ GaussianInt (ConnectedComponents M →₀ ℤ))
    { toFun := fun v => ((gaussianI ^ (v.toAdd.sum fun _ k => k) : GaussianIntˣ) : GaussianInt)
      map_one' := by simp
      map_mul' := fun v w => by
        rw [toAdd_mul, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), zpow_add,
          Units.val_mul] }).toRingHom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The value of a monomial. -/
theorem atI_single (v : ConnectedComponents M →₀ ℤ) :
    atI M (.single v 1) = ((gaussianI ^ (v.sum fun _ k => k) : GaussianIntˣ) : GaussianInt) :=
  (AddMonoidAlgebra.lift_single ..).trans (one_smul _ _)

/-- The value of a combination of links for `a = i` when the links have the values `g`. -/
def linkValue (g : OrientedLinkClass I M → GaussianIntˣ) :
    (OrientedLinkClass I M →₀ FramingRing M) →+ GaussianInt :=
  Finsupp.liftAddHom fun c =>
    (AddMonoidHom.mulRight (g c : GaussianInt)).comp (atI M).toAddMonoidHom

/-- The value of a multiple of a link. -/
theorem linkValue_single (g : OrientedLinkClass I M → GaussianIntˣ) (c : OrientedLinkClass I M)
    (s : FramingRing M) : linkValue g (Finsupp.single c s) = atI M s * g c :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- The value of a multiple. -/
theorem linkValue_smul (g : OrientedLinkClass I M → GaussianIntˣ) (s : FramingRing M)
    (x : OrientedLinkClass I M →₀ FramingRing M) :
    linkValue g (s • x) = atI M s * linkValue g x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]
  | single c r => rw [Finsupp.smul_single, linkValue_single, linkValue_single, smul_eq_mul, map_mul,
      mul_assoc]

/-- The values of a series of links. -/
def seriesValue (g : OrientedLinkClass I M → GaussianIntˣ) (f : SeriesSpace I M) :
    LaurentSeries GaussianInt :=
  HahnModule.value (linkValue g) (SeriesSpace.toHahnModule f)

/-- The value of a link. -/
theorem seriesValue_link (g : OrientedLinkClass I M → GaussianIntˣ) (c : OrientedLinkClass I M) :
    seriesValue g (.link c) = HahnSeries.C (g c : GaussianInt) := by
  refine HahnSeries.ext (funext fun n => ?_)
  change linkValue g ((SeriesSpace.link c).coeff n) = _
  rw [SeriesSpace.coeff_link, HahnSeries.C_apply]
  split_ifs with h
  · rw [linkValue_single, map_one, one_mul, h, HahnSeries.coeff_single_same]
  · rw [map_zero, HahnSeries.coeff_single_of_ne h]

/-- The value of a difference. -/
theorem seriesValue_sub (g : OrientedLinkClass I M → GaussianIntˣ) (x y : SeriesSpace I M) :
    seriesValue g (x - y) = seriesValue g x - seriesValue g y :=
  (congrArg _ (map_sub _ _ _)).trans (map_sub _ _ _)

/-- The value of a multiple. -/
theorem seriesValue_smul (g : OrientedLinkClass I M → GaussianIntˣ)
    (r : LaurentSeries (FramingRing M)) (x : SeriesSpace I M) :
    seriesValue g (r • x) = HahnSeries.map r (atI M) * seriesValue g x :=
  HahnModule.value_smul (linkValue_smul g) r (SeriesSpace.toHahnModule x)

/-- The value of `z - 2 i`. -/
abbrev genusSub : LaurentSeries GaussianInt :=
  HahnSeries.single 1 1 - HahnSeries.C (2 * gaussianI : GaussianInt)

/-- The value of `z`. -/
theorem map_genus : HahnSeries.map (HahnSeries.single 1 1 : LaurentSeries (FramingRing M)) (atI M) =
    HahnSeries.single 1 1 :=
  (HahnSeries.map_single (atI M : ZeroHom (FramingRing M) GaussianInt)).trans
    (congrArg _ (map_one (atI M)))

/-- The value of the framing variables. -/
theorem map_framingPower (m : M) (k : ℤ) : HahnSeries.map (framingPower m k) (atI M) =
    HahnSeries.C ((gaussianI ^ k : GaussianIntˣ) : GaussianInt) := by
  refine (HahnSeries.map_single (atI M : ZeroHom (FramingRing M) GaussianInt)).trans
    (congrArg _ ((atI_single _).trans ?_))
  rw [Finsupp.sum_single_index rfl]

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → EuclideanSpace ℝ (Fin 3)}

/-- The values `i ^ ν` of the links, with `ν` the total linking number, give the relations multiples
of `z - 2 i`. -/
theorem exists_genusSub_dvd (hj : ContMDiff I (𝓡 3) ∞ j) (hi : Function.Injective j)
    (ho : o.Preserves (euclidean 3) j) : ∃ g : OrientedLinkClass I M → GaussianIntˣ,
      (∀ x ∈ relators o, genusSub ∣ seriesValue g x) ∧
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b) (k : ℤ),
        totalLinkingIntegral (fun i p => j (b i p)) = 4 * Real.pi * k →
          g (.mk b hb) = gaussianI ^ k := by
  obtain ⟨g, h1, h2, h3, h5⟩ := exists_linkingUnit_eq hj hi ho
  refine ⟨g, ?_, h5⟩
  rintro _ ((⟨n, m, bp, bm, bz, hp, hm, hz, h, rfl⟩ | ⟨n, b, k, c, hb, hc, h, rfl⟩) |
    ⟨n, b, φ, hb, hb', hφ, hd, rfl⟩)
  · refine ⟨-HahnSeries.C (g (.mk bz hz) : GaussianInt), ?_⟩
    rw [seriesValue_sub, seriesValue_sub, seriesValue_smul, seriesValue_link, seriesValue_link,
      seriesValue_link, map_genus, ← map_sub, h1 n m bp bm bz hp hm hz h, map_mul]
    ring
  · refine ⟨0, ?_⟩
    rw [seriesValue_sub, seriesValue_smul, seriesValue_link, seriesValue_link, map_framingPower,
      h2 n b k c hb hc h, map_mul, zpow_one, sub_self, mul_zero]
  · refine ⟨HahnSeries.C (g (.mk b hb) : GaussianInt), ?_⟩
    have h4 : ((gaussianI ^ (1 : ℤ) : GaussianIntˣ) : GaussianInt) -
        (gaussianI ^ (-1 : ℤ) : GaussianIntˣ) = 2 * gaussianI := by
      ext <;> simp [gaussianI]
    rw [seriesValue_sub, seriesValue_smul,
      sub_smul (framingPower (φ 0) 1) (framingPower (φ 0) (-1)) (SeriesSpace.link (.mk b hb)),
      seriesValue_sub, seriesValue_smul, seriesValue_smul, seriesValue_link, seriesValue_link,
      map_genus, map_framingPower, map_framingPower, h3 n b φ hb hb' hφ hd, ← sub_mul, ← map_sub,
      h4,
      ← sub_mul]

/-- The values of a series which is zero in the completed skein are, up to any degree, those of a
multiple of `z - 2 i`. -/
theorem exists_coeff_eq {g : OrientedLinkClass I M → GaussianIntˣ}
    (hg : ∀ x ∈ relators o, genusSub ∣ seriesValue g x) {f : SeriesSpace I M}
    (h : CompletedSkein.mk o f = 0) (N : ℤ) : ∃ y : LaurentSeries GaussianInt,
      ∀ n < N, y.coeff (n - 1) - 2 * gaussianI * y.coeff n = linkValue g (f.coeff n) := by
  have hd : ∀ x ∈ Submodule.span (LaurentSeries (FramingRing M)) (relators o),
      genusSub ∣ seriesValue g x := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hg x hx
    | zero => rw [seriesValue, map_zero, map_zero]; exact dvd_zero _
    | add x y _ _ hx hy => rw [seriesValue, map_add, map_add]; exact dvd_add hx hy
    | smul r x _ hx => rw [seriesValue_smul]; exact hx.mul_left _
  obtain ⟨x, hx, hxc⟩ := (Submodule.Quotient.mk_eq_zero _).1 h N
  obtain ⟨y, hy⟩ := hd x hx
  refine ⟨y, fun n hn => ?_⟩
  have h2 : (seriesValue g x).coeff n = linkValue g (x.coeff n) := rfl
  rw [hxc n hn, hy, genusSub, sub_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, one_mul] at h2
  exact h2

/-- A multiple of `z - 2 i` which begins in degree `m` comes from a series that does. -/
theorem coeff_eq_zero_of_forall {y : LaurentSeries GaussianInt} {m : ℤ}
    (h : ∀ n < m, y.coeff (n - 1) - 2 * gaussianI * y.coeff n = 0) : ∀ n < m, y.coeff n = 0 := by
  intro n hn
  by_contra hne
  have h3 := HahnSeries.order_le_of_coeff_ne_zero hne
  have h4 := h y.order (by omega)
  rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_sub, neg_eq_zero] at h4
  refine HahnSeries.coeff_order_eq_zero.not.2 ?_
    ((mul_eq_zero.1 h4).resolve_left (mul_ne_zero two_ne_zero gaussianI.ne_zero))
  rintro rfl
  exact hne rfl

/-- Twice a Gaussian integer is no unit. -/
theorem two_mul_ne_unit (x : GaussianInt) (u : GaussianIntˣ) : 2 * x ≠ u := fun h =>
  absurd (Zsqrtd.norm_eq_one_iff.2 (isUnit_of_mul_isUnit_left (h ▸ u.isUnit))) (by decide)

/-- **A monomial times a link is not zero** in the completed skein. -/
theorem mk_link_ne_zero (hj : ContMDiff I (𝓡 3) ∞ j) (hi : Function.Injective j)
    (ho : o.Preserves (euclidean 3) j) (c : OrientedLinkClass I M) (m : ℤ)
    (e : ConnectedComponents M →₀ ℤ) {f : SeriesSpace I M}
    (hf : ∀ n, f.coeff n = if n = m then Finsupp.single c (.single e 1) else 0) :
    CompletedSkein.mk o f ≠ 0 := fun h => by
  obtain ⟨g, hg, -⟩ := exists_genusSub_dvd hj hi ho
  obtain ⟨y, hy⟩ := exists_coeff_eq hg h (m + 1)
  have h2 := coeff_eq_zero_of_forall (y := y) (m := m) fun n hn => by
    rw [hy n (by omega), hf, if_neg hn.ne, map_zero]
  have h3 := hy m (by omega)
  rw [h2 _ (by omega), zero_sub, hf, if_pos rfl, linkValue_single, atI_single, mul_assoc, ← mul_neg,
    ← Units.val_mul] at h3
  exact two_mul_ne_unit _ _ h3

/-- **Linking is seen.**  If the link `c'` has twice an odd total linking number more than `c`, then
`z c'` is not `(a - a⁻¹) c`. -/
theorem mk_ne_zero_of_neg {g : OrientedLinkClass I M → GaussianIntˣ}
    (hg : ∀ x ∈ relators o, genusSub ∣ seriesValue g x) {c c' : OrientedLinkClass I M}
    (hc : g c' = -g c) (m : ConnectedComponents M) {f : SeriesSpace I M}
    (hf : ∀ n : ℤ, f.coeff n = (if n = 1 then Finsupp.single c' 1 else 0) -
      if n = 0 then Finsupp.single c (.single (.single m 1) 1 - .single (.single m (-1)) 1)
        else 0) :
    CompletedSkein.mk o f ≠ 0 := fun h => by
  obtain ⟨y, hy⟩ := exists_coeff_eq hg h 3
  have h2 := coeff_eq_zero_of_forall (y := y) (m := 0) fun n hn => by
    rw [hy n (by omega), hf, if_neg (by omega), if_neg (by omega), sub_zero, map_zero]
  have hI : (gaussianI * gaussianI : GaussianInt) = -1 := by ext <;> simp [gaussianI]
  have ha : atI M (.single (.single m 1) 1 - .single (.single m (-1)) 1) = 2 * gaussianI := by
    rw [map_sub, atI_single, atI_single, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    ext <;> simp [gaussianI]
  have h3 := hy 0 (by norm_num)
  rw [h2 _ (by norm_num), hf, if_neg (by norm_num), if_pos rfl, map_sub, map_zero,
    linkValue_single, ha, zero_sub, zero_sub, neg_inj] at h3
  have h4 := hy 1 (by norm_num)
  rw [hf, if_pos rfl, if_neg one_ne_zero, sub_zero, linkValue_single, map_one, one_mul, hc,
    sub_self, mul_left_cancel₀ (mul_ne_zero two_ne_zero gaussianI.ne_zero) h3, Units.val_neg] at h4
  have h5 := hy 2 (by norm_num)
  rw [hf, if_neg (by norm_num), if_neg two_ne_zero, sub_zero, map_zero, sub_eq_zero] at h5
  have h6 : (2 : GaussianInt) * (gaussianI * y.coeff 1) = 2 * g c := by linear_combination -h4
  refine two_mul_ne_unit (-y.coeff 2) (g c) (Eq.trans ?_ (mul_left_cancel₀ two_ne_zero h6))
  rw [show y.coeff 1 = _ from h5]
  linear_combination (-2 * y.coeff 2) * hI

end FurtherNotions.SkeinCountTests

end
