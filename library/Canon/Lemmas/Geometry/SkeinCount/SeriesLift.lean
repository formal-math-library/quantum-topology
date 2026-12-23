/-
Lemmas only: additive maps out of the completed skein.
-/
import Canon.Lemmas.Geometry.SkeinCount.SeriesCoeff

/-!
# Additive maps out of the completed skein

A function of the monomials `z^n a^e L` which satisfies the three relations, and vanishes for
large `n`, extends uniquely to the completed skein.

* `SkeinsOnBranes.SeriesSpace.monomial`: the series `z^n a^e L`.
* `SkeinsOnBranes.SeriesSpace.hom_ext`: two continuous additive maps which agree on monomials are
  equal.
* `SkeinsOnBranes.CompletedSkein.existsUnique_addMonoidHom`: the extension.

This file contains lemmas and auxiliary definitions only.
-/

open Skein Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {P : Type*} [AddCommGroup P]

namespace SeriesSpace

/-- The series `z^m x`. -/
def term (m : ℤ) : (OrientedLinkClass IM M →₀ FramingRing M) →+ SeriesSpace IM M where
  toFun x := toHahnModule.symm (HahnModule.of _ (HahnSeries.single m x))
  map_zero' := ext fun n => congrArg (fun s => HahnSeries.coeff s n) (HahnSeries.single_eq_zero)
  map_add' x y := ext fun n => congrArg (fun s => HahnSeries.coeff s n)
    ((HahnSeries.single.addMonoidHom m).map_add x y)

/-- The coefficients of `z^m x`. -/
theorem coeff_term (m n : ℤ) (x : OrientedLinkClass IM M →₀ FramingRing M) :
    (term m x).coeff n = if n = m then x else 0 := by
  change (HahnSeries.single m x).coeff n = _
  split_ifs with h
  · rw [h, HahnSeries.coeff_single_same]
  · exact HahnSeries.coeff_single_of_ne h

/-- The series `z^n a^e L`. -/
def monomial (n : ℤ) (e : ConnectedComponents M →₀ ℤ) (c : OrientedLinkClass IM M) :
    SeriesSpace IM M :=
  (HahnSeries.single n (.single e 1) : LaurentSeries (FramingRing M)) • link c

/-- A monomial as a term. -/
theorem monomial_eq_term (n : ℤ) (e : ConnectedComponents M →₀ ℤ) (c : OrientedLinkClass IM M) :
    monomial n e c = term n (Finsupp.single c (.single e 1)) :=
  ext fun m => by rw [monomial, coeff_single_smul_link, coeff_term]

/-- A series which begins in degree `n₀` is the sum of its terms up to any degree. -/
theorem coeff_sub_sum_term {f : SeriesSpace IM M} {n₀ N : ℤ} (h : ∀ n < n₀, f.coeff n = 0) :
    ∀ n < N, (f - ∑ m ∈ Finset.Ico n₀ N, term m (f.coeff m)).coeff n = 0 := by
  intro n hn
  rw [coeff_sub]
  refine sub_eq_zero.2 (((map_sum (coeffHom n) _ _).trans ?_).symm)
  simp only [coeffHom_apply, coeff_term, Finset.sum_ite_eq, Finset.mem_Ico]
  split_ifs with h2
  · rfl
  · exact (h n (by omega)).symm

/-- A series is a finite sum of terms up to any degree. -/
theorem exists_sum_term (f : SeriesSpace IM M) (N : ℤ) :
    ∃ n₀, ∀ n < N, (f - ∑ m ∈ Finset.Ico n₀ N, term m (f.coeff m)).coeff n = 0 :=
  f.2.imp fun _ => coeff_sub_sum_term

/-- Two additive maps which vanish on the series of high degree and agree on the monomials are
equal. -/
theorem hom_ext {D D' : SeriesSpace IM M →+ P} {N : ℤ}
    (hD : ∀ f : SeriesSpace IM M, (∀ n < N, f.coeff n = 0) → D f = D' f)
    (h : ∀ n e c, D (monomial n e c) = D' (monomial n e c)) : D = D' := by
  have h1 : ∀ m, D.comp (term m) = D'.comp (term m) := fun m =>
    Finsupp.addHom_ext' fun c => AddMonoidAlgebra.addHom_ext' fun e => AddMonoidHom.ext_int <| by
      have h2 := h m e c
      rwa [monomial_eq_term] at h2
  ext f
  obtain ⟨n₀, hn₀⟩ := f.exists_sum_term N
  have h2 := hD _ hn₀
  rw [map_sub, map_sub, map_sum, map_sum] at h2
  have h3 : ∀ m, D (term m (f.coeff m)) = D' (term m (f.coeff m)) := fun m =>
    DFunLike.congr_fun (h1 m) _
  simpa only [h3, sub_left_inj] using h2

/-- A series beginning in degree `a` times one beginning in degree `b` begins in degree `a + b`. -/
theorem coeff_smul_eq_zero {r : LaurentSeries (FramingRing M)} {f : SeriesSpace IM M} {a b : ℤ}
    (hr : ∀ i < a, r.coeff i = 0) (hf : ∀ j < b, f.coeff j = 0) {n : ℤ} (hn : n < a + b) :
    (r • f).coeff n = 0 := by
  refine (HahnModule.coeff_smul r (toHahnModule f) n).trans (Finset.sum_eq_zero fun ij hij => ?_)
  obtain ⟨hi, hj, h⟩ := (Finset.mem_vaddAntidiagonal _ _).1 hij
  have h2 : ij.1 + ij.2 = n := h
  rcases lt_or_ge ij.1 a with h3 | h3
  · exact absurd (hr _ h3) hi
  · exact absurd (hf _ (by omega)) hj

/-- The value on combinations of links with given values on the elements `a^e L`. -/
def combine (φ : (ConnectedComponents M →₀ ℤ) → OrientedLinkClass IM M → P) :
    (OrientedLinkClass IM M →₀ FramingRing M) →+ P :=
  Finsupp.liftAddHom fun c => (Finsupp.liftAddHom fun e => zmultiplesHom P (φ e c)).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- The value on one monomial. -/
theorem combine_single (φ : (ConnectedComponents M →₀ ℤ) → OrientedLinkClass IM M → P)
    (c : OrientedLinkClass IM M) (e : ConnectedComponents M →₀ ℤ) :
    combine φ (Finsupp.single c (.single e 1)) = φ e c := by
  refine (Finsupp.liftAddHom_apply_single _ _ _).trans
    ((Finsupp.liftAddHom_apply_single _ _ _).trans ?_)
  simp

/-- The value in another group. -/
theorem map_combine {Q : Type*} [AddCommGroup Q] (θ : P →+ Q)
    (φ : (ConnectedComponents M →₀ ℤ) → OrientedLinkClass IM M → P)
    (x : OrientedLinkClass IM M →₀ FramingRing M) :
    θ (combine φ x) = combine (fun e c => θ (φ e c)) x := by
  refine DFunLike.congr_fun (f := θ.comp (combine φ)) (Finsupp.addHom_ext' fun c =>
    AddMonoidAlgebra.addHom_ext' fun e => AddMonoidHom.ext_int ?_) x
  exact (congrArg θ (combine_single φ c e)).trans (combine_single (fun e c => θ (φ e c)) c e).symm

/-- The value on no element. -/
theorem combine_zero : combine (0 : (ConnectedComponents M →₀ ℤ) → OrientedLinkClass IM M → P) =
    0 :=
  Finsupp.addHom_ext' fun c => AddMonoidAlgebra.addHom_ext' fun e =>
    AddMonoidHom.ext_int (combine_single 0 c e)

variable {φ : ℤ → (ConnectedComponents M →₀ ℤ) → OrientedLinkClass IM M → P} {N : ℤ}

/-- Only finitely many degrees contribute to the value of a series. -/
theorem finite_support_combine (hφ : ∀ n, N ≤ n → φ n = 0) (f : SeriesSpace IM M) :
    (Function.support fun n => combine (φ n) (f.coeff n)).Finite := by
  obtain ⟨n₀, h⟩ : ∃ n₀ : ℤ, ∀ n < n₀, f.coeff n = 0 := f.2
  refine (Set.finite_Ico n₀ N).subset fun n hn => ?_
  by_contra h1
  refine hn ?_
  rcases lt_or_ge n n₀ with h2 | h2
  · simp only [h n h2, map_zero]
  · simp only [hφ n (not_lt.1 fun h3 => h1 ⟨h2, h3⟩), combine_zero, AddMonoidHom.zero_apply]

/-- The additive map on series with given values on the monomials, which vanish in high degrees. -/
def lift (hφ : ∀ n, N ≤ n → φ n = 0) : SeriesSpace IM M →+ P where
  toFun f := ∑ᶠ n, combine (φ n) (f.coeff n)
  map_zero' := finsum_eq_zero_of_forall_eq_zero fun n => map_zero (combine (φ n))
  map_add' f g := (finsum_congr fun n => map_add (combine (φ n)) (f.coeff n) (g.coeff n)).trans
    (finsum_add_distrib (finite_support_combine hφ f) (finite_support_combine hφ g))

/-- The value on a monomial. -/
theorem lift_monomial (hφ : ∀ n, N ≤ n → φ n = 0) (n : ℤ) (e : ConnectedComponents M →₀ ℤ)
    (c : OrientedLinkClass IM M) : lift hφ (monomial n e c) = φ n e c := by
  refine (finsum_eq_single _ n fun m hm => ?_).trans ?_
  · rw [monomial_eq_term, coeff_term, if_neg hm, map_zero]
  · rw [monomial_eq_term, coeff_term, if_pos rfl, combine_single]

/-- The value on a series of high degree. -/
theorem lift_eq_zero (hφ : ∀ n, N ≤ n → φ n = 0) {f : SeriesSpace IM M}
    (hf : ∀ n < N, f.coeff n = 0) : lift hφ f = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun n => ?_
  rcases lt_or_ge n N with h | h
  · rw [hf n h, map_zero]
  · rw [hφ n h, combine_zero, AddMonoidHom.zero_apply]

/-- An additive map which vanishes on the series of high degree, and on all multiples of `x` by
monomials, vanishes on all multiples of `x`. -/
theorem map_smul_eq_zero {Γ : SeriesSpace IM M →+ P}
    (hΓ : ∀ f : SeriesSpace IM M, (∀ n < N, f.coeff n = 0) → Γ f = 0) {x : SeriesSpace IM M}
    (hx : ∀ n (e : ConnectedComponents M →₀ ℤ),
      Γ ((HahnSeries.single n (.single e 1) : LaurentSeries (FramingRing M)) • x) = 0)
    (r : LaurentSeries (FramingRing M)) : Γ (r • x) = 0 := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ n < b, x.coeff n = 0 := x.2
  have h1 (m : ℤ) (y : FramingRing M) :
      Γ ((HahnSeries.single m y : LaurentSeries (FramingRing M)) • x) = 0 := by
    let D : FramingRing M →+ P := Γ.comp (((smulAddHom (LaurentSeries (FramingRing M))
      (SeriesSpace IM M)).flip x).comp (HahnSeries.single.addMonoidHom m))
    have hD : D = 0 := AddMonoidAlgebra.addHom_ext' fun e => AddMonoidHom.ext_int (hx m e)
    exact DFunLike.congr_fun hD y
  set s : LaurentSeries (FramingRing M) :=
    ∑ m ∈ Finset.Ico r.order (N - b), HahnSeries.single m (r.coeff m)
  have hs : ∀ i < N - b, (r - s).coeff i = 0 := fun i hi => by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, sub_eq_zero]
    by_cases h2 : r.order ≤ i
    · rw [Finset.sum_eq_single i (fun m _ hm => HahnSeries.coeff_single_of_ne hm.symm)
        fun h3 => absurd (Finset.mem_Ico.2 ⟨h2, hi⟩) h3, HahnSeries.coeff_single_same]
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (not_le.1 h2)]
      refine (Finset.sum_eq_zero fun m hm => HahnSeries.coeff_single_of_ne ?_).symm
      rintro rfl
      exact h2 (Finset.mem_Ico.1 hm).1
  rw [← sub_add_cancel r s, add_smul, map_add, hΓ _ fun n hn => coeff_smul_eq_zero hs hb
    (by omega), zero_add, Finset.sum_smul, map_sum]
  exact Finset.sum_eq_zero fun m _ => h1 m _

/-- A monomial times a link. -/
theorem single_smul_link (n : ℤ) (e : ConnectedComponents M →₀ ℤ) (c : OrientedLinkClass IM M) :
    (HahnSeries.single n (.single e 1) : LaurentSeries (FramingRing M)) • link c = monomial n e c :=
  rfl

/-- A monomial times `z^k` and a link. -/
theorem single_smul_single_smul_link (n k : ℤ) (e : ConnectedComponents M →₀ ℤ)
    (c : OrientedLinkClass IM M) :
    (HahnSeries.single n (.single e 1) : LaurentSeries (FramingRing M)) •
      (HahnSeries.single k 1 : LaurentSeries (FramingRing M)) • link c = monomial (n + k) e c := by
  rw [smul_smul, HahnSeries.single_mul_single, mul_one, monomial]

/-- A monomial times a power of a framing variable and a link. -/
theorem single_smul_framingPower_smul_link (n k : ℤ) (m : M) (e : ConnectedComponents M →₀ ℤ)
    (c : OrientedLinkClass IM M) :
    (HahnSeries.single n (.single e 1) : LaurentSeries (FramingRing M)) •
      framingPower m k • link c = monomial n (e + .single (m : ConnectedComponents M) k) c := by
  rw [smul_smul, framingPower, HahnSeries.single_mul_single, AddMonoidAlgebra.single_mul_single,
    mul_one, add_zero, monomial]

end SeriesSpace

/-- **Additive maps out of the completed skein.**  A function `φ` of the monomials `z^n a^e L` which
vanishes for large `n` and satisfies the three relations has exactly one additive extension to the
completed skein that vanishes on the series of high degree. -/
theorem CompletedSkein.existsUnique_addMonoidHom [IsManifold IM ∞ M] (o : Manifold.Orientation IM M)
    {φ : ℤ → (ConnectedComponents M →₀ ℤ) → OrientedLinkClass IM M → P} {N : ℤ}
    (hφ : ∀ n, N ≤ n → φ n = 0)
    (htriple : ∀ n e (k l : ℕ) (bp bm : Fin k → ℝ × ℝ → M) (bz : Fin l → ℝ × ℝ → M)
      (hp : IsBandFamily IM bp) (hm : IsBandFamily IM bm) (hz : IsBandFamily IM bz),
      Homfly.IsFramedSkeinTriple o bp bm bz →
        φ n e (.mk bp hp) - φ n e (.mk bm hm) = φ (n + 1) e (.mk bz hz))
    (htwist : ∀ n e (k : ℕ) (b : Fin k → ℝ × ℝ → M) (i : Fin k) (c : ℝ × ℝ → M)
      (hb : IsBandFamily IM b) (hc : IsBandFamily IM (Function.update b i c)),
      IsFramingTwistAt o b i c →
        φ n e (.mk _ hc) = φ n (e + .single (b i 0 : ConnectedComponents M) 1) (.mk b hb))
    (hcircle : ∀ n e (k : ℕ) (b : Fin k → ℝ × ℝ → M) (ψ : EuclideanSpace ℝ (Fin 3) → M)
      (hb : IsBandFamily IM b) (hb' : IsBandFamily IM (Fin.append b (Homfly.circleBand ψ))),
      IsOrientedBall o ψ → Disjoint (ψ '' standardBall) (bandSet b) →
        φ (n + 1) e (.mk _ hb') =
          φ n (e + .single (ψ 0 : ConnectedComponents M) 1) (.mk b hb) -
            φ n (e + .single (ψ 0 : ConnectedComponents M) (-1)) (.mk b hb)) :
    ∃! γ : CompletedSkein o →+ P,
      (∀ f : SeriesSpace IM M, (∀ n < N, f.coeff n = 0) → γ (CompletedSkein.mk o f) = 0) ∧
        ∀ n e c, γ (CompletedSkein.mk o (SeriesSpace.monomial n e c)) = φ n e c := by
  have h0 : ∀ x ∈ relators o, ∀ (n : ℤ) (e : ConnectedComponents M →₀ ℤ), SeriesSpace.lift hφ
      ((HahnSeries.single n (.single e 1) : LaurentSeries (FramingRing M)) • x) = 0 := by
    rintro x ((⟨k, l, bp, bm, bz, hp, hm, hz, h, rfl⟩ | ⟨k, b, i, c, hb, hc, h, rfl⟩) |
      ⟨k, b, ψ, hb, hb', h, hd, rfl⟩) n e
    · rw [smul_sub, smul_sub, SeriesSpace.single_smul_single_smul_link, map_sub, map_sub,
        SeriesSpace.single_smul_link, SeriesSpace.single_smul_link, SeriesSpace.lift_monomial,
        SeriesSpace.lift_monomial, SeriesSpace.lift_monomial, sub_eq_zero]
      exact htriple n e k l bp bm bz hp hm hz h
    · rw [smul_sub, SeriesSpace.single_smul_framingPower_smul_link, map_sub,
        SeriesSpace.single_smul_link, SeriesSpace.lift_monomial, SeriesSpace.lift_monomial,
        sub_eq_zero]
      exact htwist n e k b i c hb hc h
    · rw [sub_smul, smul_sub, smul_sub, SeriesSpace.single_smul_single_smul_link,
        SeriesSpace.single_smul_framingPower_smul_link,
        SeriesSpace.single_smul_framingPower_smul_link, map_sub, map_sub,
        SeriesSpace.lift_monomial, SeriesSpace.lift_monomial, SeriesSpace.lift_monomial,
        sub_eq_zero]
      exact hcircle n e k b ψ hb hb' h hd
  have h1 : ∀ x ∈ Submodule.span (LaurentSeries (FramingRing M)) (relators o),
      ∀ r : LaurentSeries (FramingRing M), SeriesSpace.lift hφ (r • x) = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      exact SeriesSpace.map_smul_eq_zero (fun f => SeriesSpace.lift_eq_zero hφ) (h0 x hx)
    | zero => intro r; rw [smul_zero, map_zero]
    | add x y _ _ hx hy => intro r; rw [smul_add, map_add, hx, hy, add_zero]
    | smul s x _ hx => intro r; rw [smul_smul, hx]
  have h2 : ∀ x ∈ relationClosure o, SeriesSpace.lift hφ x = 0 := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hx N
    have h3 := SeriesSpace.lift_eq_zero hφ (f := x - y) fun n hn => by
      rw [SeriesSpace.coeff_sub, hyx n hn, sub_self]
    have h4 := h1 y hy 1
    rw [one_smul] at h4
    rwa [map_sub, h4, sub_zero] at h3
  refine ⟨QuotientAddGroup.lift (relationClosure o).toAddSubgroup (SeriesSpace.lift hφ) h2,
    ⟨fun f hf => SeriesSpace.lift_eq_zero hφ hf, SeriesSpace.lift_monomial hφ⟩, ?_⟩
  rintro γ ⟨hγ, hγ'⟩
  have h3 : γ.comp (CompletedSkein.mk o) = SeriesSpace.lift hφ := SeriesSpace.hom_ext (N := N)
    (fun f hf => (hγ f hf).trans (SeriesSpace.lift_eq_zero hφ hf).symm)
    fun n e c => (hγ' n e c).trans (SeriesSpace.lift_monomial hφ n e c).symm
  ext x
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact DFunLike.congr_fun h3 f

/-- The value on a series of an additive map which vanishes in high degrees. -/
theorem CompletedSkein.map_mk [IsManifold IM ∞ M] {o : Manifold.Orientation IM M}
    {γ : CompletedSkein o →+ P}
    {φ : ℤ → (ConnectedComponents M →₀ ℤ) → OrientedLinkClass IM M → P} {n₀ N : ℤ}
    (h : ∀ f : SeriesSpace IM M, (∀ n < N, f.coeff n = 0) → γ (CompletedSkein.mk o f) = 0)
    (hφ : ∀ n e c, γ (CompletedSkein.mk o (.monomial n e c)) = φ n e c)
    {f : SeriesSpace IM M} (hf : ∀ n < n₀, f.coeff n = 0) :
    γ (CompletedSkein.mk o f) =
      ∑ n ∈ Finset.Ico n₀ N, SeriesSpace.combine (φ n) (f.coeff n) := by
  have h1 (n : ℤ) : (γ.comp (CompletedSkein.mk o)).comp (SeriesSpace.term n) =
      SeriesSpace.combine (φ n) :=
    Finsupp.addHom_ext' fun c => AddMonoidAlgebra.addHom_ext' fun e => AddMonoidHom.ext_int <| by
      have h2 := hφ n e c
      rw [SeriesSpace.monomial_eq_term] at h2
      exact h2.trans (SeriesSpace.combine_single (φ n) c e).symm
  have h2 := h _ (SeriesSpace.coeff_sub_sum_term hf)
  rw [map_sub, map_sub, map_sum, map_sum, sub_eq_zero] at h2
  exact h2.trans (Finset.sum_congr rfl fun n _ => DFunLike.congr_fun (h1 n) _)

end SkeinsOnBranes
