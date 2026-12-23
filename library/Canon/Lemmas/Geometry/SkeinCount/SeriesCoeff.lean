/-
Lemmas only: the coefficients of series of framed links.
-/
import Canon.Geometry.SkeinCount.Series
import Canon.Lemmas.RingTheory.HahnModuleValue

/-!
# The coefficients of series of framed links

A linear form on the combinations of links that vanishes on the relations vanishes on their closure.

* `SkeinsOnBranes.SeriesSpace.exists_linearCombination`: up to a degree a series is a combination of
  links.
* `SkeinsOnBranes.SeriesSpace.value_eq_zero`: linear forms on the completed skein.
* `SkeinsOnBranes.exists_skeinMap`: the map from the framed skein of a connected manifold.

This file contains lemmas and auxiliary definitions only.
-/

open Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace SeriesSpace

/-- Two series with the same coefficients are one series. -/
theorem ext {f g : SeriesSpace IM M} (h : ∀ n, f.coeff n = g.coeff n) : f = g :=
  Subtype.ext (funext h)

/-- Series are subtracted degree by degree. -/
theorem coeff_sub (f g : SeriesSpace IM M) (n : ℤ) : (f - g).coeff n = f.coeff n - g.coeff n :=
  rfl

/-- The coefficient in one degree as a homomorphism. -/
def coeffHom (n : ℤ) : SeriesSpace IM M →+ OrientedLinkClass IM M →₀ FramingRing M where
  toFun f := f.coeff n
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The coefficient in one degree as a value of the homomorphism. -/
theorem coeffHom_apply (n : ℤ) (f : SeriesSpace IM M) : coeffHom n f = f.coeff n :=
  rfl

/-- A monomial `x z^j` multiplies the coefficients by `x` and moves them up by `j`. -/
theorem coeff_single_smul (j n : ℤ) (x : FramingRing M) (f : SeriesSpace IM M) :
    ((HahnSeries.single j x : LaurentSeries (FramingRing M)) • f).coeff n =
      x • f.coeff (n - j) := by
  have h := HahnModule.coeff_single_smul_vadd (r := x) (x := toHahnModule f) (a := n - j) (b := j)
  rw [show j +ᵥ (n - j) = n from add_sub_cancel j n] at h
  exact h

/-- The coefficients of one link. -/
theorem coeff_link (c : OrientedLinkClass IM M) (n : ℤ) :
    (link c).coeff n = if n = 0 then Finsupp.single c 1 else 0 := by
  change (HahnSeries.single 0 (Finsupp.single c (1 : FramingRing M))).coeff n = _
  split_ifs with h
  · rw [h, HahnSeries.coeff_single_same]
  · exact HahnSeries.coeff_single_of_ne h

/-- The coefficients of a monomial times one link. -/
theorem coeff_single_smul_link (j n : ℤ) (x : FramingRing M) (c : OrientedLinkClass IM M) :
    ((HahnSeries.single j x : LaurentSeries (FramingRing M)) • link c).coeff n =
      if n = j then Finsupp.single c x else 0 := by
  rw [coeff_single_smul, coeff_link]
  by_cases h : n = j
  · simp [h, Finsupp.smul_single]
  · rw [if_neg h, if_neg (sub_ne_zero.2 h), smul_zero]

/-- The coefficients of a multiple of one link. -/
theorem coeff_smul_link (r : LaurentSeries (FramingRing M)) (c : OrientedLinkClass IM M) (n : ℤ) :
    (r • link c).coeff n = Finsupp.single c (r.coeff n) := by
  have h (j : ℤ) : ((HahnModule.of (FramingRing M)).symm (toHahnModule (link c))).coeff j =
      if j = 0 then Finsupp.single c 1 else 0 := coeff_link c j
  refine (HahnModule.coeff_smul r (toHahnModule (link c)) n).trans
    ((Finset.sum_eq_single (n, 0) (fun ij hij hne => ?_) fun hn => ?_).trans ?_)
  · have h1 : ij.1 + ij.2 = n := ((Finset.mem_vaddAntidiagonal _ _).1 hij).2.2
    rw [h, if_neg fun h2 => hne (Prod.ext (by omega) h2), smul_zero]
  · by_contra h1
    exact hn ((Finset.mem_vaddAntidiagonal _ _).2 ⟨fun h2 => h1 (by rw [h2, zero_smul]),
      fun h2 => h1 ((congrArg _ h2).trans (smul_zero _)), add_zero n⟩)
  · rw [h, if_pos rfl, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Below each degree a series is a combination of links. -/
theorem exists_linearCombination (f : SeriesSpace IM M) (N : ℤ) :
    ∃ x : OrientedLinkClass IM M →₀ LaurentSeries (FramingRing M),
      ∀ n < N, (Finsupp.linearCombination _ link x).coeff n = f.coeff n := by
  obtain ⟨n₀, h⟩ : ∃ n₀ : ℤ, ∀ n < n₀, f.coeff n = 0 := f.2
  refine ⟨∑ m ∈ Finset.Ico n₀ N, (f.coeff m).mapRange (HahnSeries.single m) (by simp),
    fun n hn => ?_⟩
  rw [map_sum]
  refine (map_sum (coeffHom n) _ _).trans ?_
  have h1 (m : ℤ) : coeffHom n (Finsupp.linearCombination (LaurentSeries (FramingRing M)) link
      ((f.coeff m).mapRange (HahnSeries.single m) (by simp))) =
      if n = m then f.coeff m else 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
    simp only [coeffHom_apply, coeff_single_smul_link]
    split_ifs
    · exact Finsupp.sum_single _
    · exact Finsupp.sum_fun_zero _
  simp only [h1, Finset.sum_ite_eq, Finset.mem_Ico]
  split_ifs with h2
  · rfl
  · exact (h n (by omega)).symm

/-- A linear form on the combinations of links which vanishes on the relations vanishes on the
series that are zero in the completed skein. -/
theorem value_eq_zero [IsManifold IM ∞ M] {o : Manifold.Orientation IM M} {S : Type*} [CommRing S]
    {φ : (OrientedLinkClass IM M →₀ FramingRing M) →+ S} {ev : FramingRing M →+* S}
    (h : ∀ p y, φ (p • y) = ev p * φ y) (h' : ∀ x ∈ relators o, ∀ n, φ (x.coeff n) = 0)
    {f : SeriesSpace IM M} (hf : CompletedSkein.mk o f = 0) (n : ℤ) : φ (f.coeff n) = 0 := by
  have h1 : ∀ x ∈ Submodule.span (LaurentSeries (FramingRing M)) (relators o),
      HahnModule.value φ (toHahnModule x) = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact HahnSeries.ext (funext (h' x hx))
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul r x _ hx =>
      exact (HahnModule.value_smul h r (toHahnModule x)).trans (by rw [hx, mul_zero])
  obtain ⟨x, hx, hxf⟩ := (Submodule.Quotient.mk_eq_zero _).1 hf (n + 1)
  rw [← hxf n (by omega)]
  exact congrArg (fun s => HahnSeries.coeff s n) (h1 x hx)

end SeriesSpace

variable [IsManifold IM ∞ M]

/-- The class of a multiple of a series is the multiple of the class. -/
theorem CompletedSkein.mk_smul (o : Manifold.Orientation IM M)
    (r : LaurentSeries (FramingRing M)) (f : SeriesSpace IM M) :
    CompletedSkein.mk o (r • f) = r • CompletedSkein.mk o f :=
  rfl

/-- The relations are zero in the completed skein. -/
theorem mk_eq_zero_of_mem_relators {o : Manifold.Orientation IM M} {x : SeriesSpace IM M}
    (hx : x ∈ relators o) : CompletedSkein.mk o x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 fun _ => ⟨x, Submodule.subset_span hx, fun _ _ => rfl⟩

/-- The framed skein of a connected manifold, with one framing variable, maps to the completed
skein, and each element of this is the image of an element of the framed skein up to a series of
high degree. -/
theorem exists_skeinMap [ConnectedSpace M] (o : Manifold.Orientation IM M) (p : M)
    {δ : LaurentSeries (FramingRing M)}
    (hδ : HahnSeries.single 1 1 * δ = framingPower p 1 - framingPower p (-1)) :
    ∃ Φ : Homfly.FramedSkein o (framingPower p 1) (HahnSeries.single 1 1) δ
        →ₗ[LaurentSeries (FramingRing M)] CompletedSkein o,
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily IM b),
        Φ (Homfly.FramedSkein.mk o _ _ _ b hb) = CompletedSkein.mk o (.link (.mk b hb))) ∧
      ∀ (f : SeriesSpace IM M) (N : ℤ), ∃ y, ∃ g : SeriesSpace IM M,
        (∀ n < N, g.coeff n = 0) ∧ CompletedSkein.mk o f = Φ y + CompletedSkein.mk o g := by
  have h1 : ∀ (q : M) (k : ℤ), framingPower q k = framingPower p k := fun q k =>
    congrArg (fun i => HahnSeries.single 0 (.single (.single i k) 1 : FramingRing M))
      (Subsingleton.elim _ _)
  refine ⟨Homfly.FramedSkein.lift (fun c => CompletedSkein.mk o (.link c))
    (fun n m bp bm bz hp hm hz h => ?_) (fun n b k c hb hc h => ?_)
    (fun n b φ hb hb' hφ hd => ?_), fun n b hb => Homfly.FramedSkein.lift_mk _ _ _ _ b hb,
    fun f N => ?_⟩
  · have := mk_eq_zero_of_mem_relators (Or.inl (Or.inl ⟨n, m, bp, bm, bz, hp, hm, hz, h, rfl⟩))
    rw [map_sub, map_sub, CompletedSkein.mk_smul] at this
    exact sub_eq_zero.1 this
  · have := mk_eq_zero_of_mem_relators (Or.inl (Or.inr ⟨n, b, k, c, hb, hc, h, rfl⟩))
    rw [map_sub, CompletedSkein.mk_smul, h1] at this
    exact sub_eq_zero.1 this
  · have := mk_eq_zero_of_mem_relators (Or.inr ⟨n, b, φ, hb, hb', hφ, hd, rfl⟩)
    rw [map_sub, CompletedSkein.mk_smul, CompletedSkein.mk_smul, h1, h1 _ (-1), ← hδ, mul_smul,
      sub_eq_zero] at this
    have hz : (HahnSeries.single (-1) 1 : LaurentSeries (FramingRing M)) * HahnSeries.single 1 1 =
        1 := by
      rw [HahnSeries.single_mul_single, one_mul, neg_add_cancel]
      rfl
    have h2 := congrArg ((HahnSeries.single (-1) 1 : LaurentSeries (FramingRing M)) • ·) this
    simpa only [smul_smul, ← mul_assoc, hz, one_smul, one_mul] using h2
  · obtain ⟨x, hx⟩ := f.exists_linearCombination N
    refine ⟨Submodule.Quotient.mk x, f - Finsupp.linearCombination _ SeriesSpace.link x,
      fun n hn => (SeriesSpace.coeff_sub _ _ n).trans (sub_eq_zero.2 (hx n hn).symm), ?_⟩
    refine ((congrArg (· + _) ((Submodule.liftQ_apply _ _ _).trans (Finsupp.apply_linearCombination
      _ (relationClosure o).mkQ SeriesSpace.link x).symm)).trans ?_).symm
    exact (map_add (CompletedSkein.mk o) _ _).symm.trans (congrArg _ (add_sub_cancel _ _))

/-- A linear map of the series which on links is one of the framed skein is zero on the
relations. -/
theorem map_eq_zero_of_mem_relators [ConnectedSpace M] {o : Manifold.Orientation IM M} {p : M}
    {δ : LaurentSeries (FramingRing M)}
    (hδ : HahnSeries.single 1 1 * δ = framingPower p 1 - framingPower p (-1)) {P : Type*}
    [AddCommGroup P] [Module (LaurentSeries (FramingRing M)) P]
    {T : SeriesSpace IM M →ₗ[LaurentSeries (FramingRing M)] P}
    {U : Homfly.FramedSkein o (framingPower p 1) (HahnSeries.single 1 1) δ
      →ₗ[LaurentSeries (FramingRing M)] P}
    (hT : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily IM b),
      T (.link (.mk b hb)) = U (Homfly.FramedSkein.mk o _ _ _ b hb)) {x : SeriesSpace IM M}
    (hx : x ∈ relators o) : T x = 0 := by
  have h1 : ∀ (q : M) (k : ℤ), framingPower q k = framingPower p k := fun q k =>
    congrArg (fun i => HahnSeries.single 0 (.single (.single i k) 1 : FramingRing M))
      (Subsingleton.elim _ _)
  rcases hx with (⟨n, m, bp, bm, bz, hp, hm, hz, h, rfl⟩ | ⟨n, b, k, c, hb, hc, h, rfl⟩) |
    ⟨n, b, φ, hb, hb', hφ, hd, rfl⟩
  · have h2 := congrArg U (Homfly.FramedSkein.mk_triple hp hm hz h)
    rw [map_sub, map_smul, ← sub_eq_zero] at h2
    rw [map_sub, map_sub, map_smul, hT, hT, hT]
    exact h2
  · have h2 := congrArg U (Homfly.FramedSkein.mk_twist hb hc h)
    rw [map_smul] at h2
    rw [map_sub, map_smul, hT, hT, h2, h1 (b k 0), sub_self]
  · have h2 := congrArg U (Homfly.FramedSkein.mk_circle hb hb' hφ hd)
    rw [map_smul] at h2
    rw [map_sub, map_smul, map_smul, hT, hT, h2, h1 (φ 0) 1, h1 (φ 0) (-1), ← hδ, mul_smul,
      sub_self]

end SkeinsOnBranes

end
