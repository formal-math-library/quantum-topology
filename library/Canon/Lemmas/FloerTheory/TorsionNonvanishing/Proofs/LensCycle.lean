/-
The top of a table of lenses is a cycle with twisted coefficients.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.LensCounts
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction

/-!
# Cycles in tables of lenses

When the regions of a diagram without the basepoint are lenses in pairs, every disc of index one
from a tuple of upper crossings has multiplicity zero at the basepoint and so at every point of
its region: the index is twice that multiplicity plus the lower crossings of the target.  So for
generic paths these discs are finitely many, two to each flip, and their sum of weights vanishes
at any such points.  The diagram is admissible.

## Main results

* `FloerTheory.TorsionNonvanishing.isAdmissible_of_lensTable`: admissibility.
* `FloerTheory.TorsionNonvanishing.holdsForGenericPath_lensCycle`: the cycle.
-/

open Set Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
open FloerAnalysis.Degeneration (Disc exponent exponent_apply)
open scoped Manifold ContDiff

noncomputable section

universe v

namespace FloerTheory.TorsionNonvanishing

variable {D : PointedDiagram} {ι C : Type*}
  {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w) (ι × Bool) C} {e : ι × Bool → C}

/-- **A diagram with a table of lenses is admissible**: the two lenses of a band have opposite
values in a periodic domain. -/
theorem isAdmissible_of_lensTable
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) :
    D.IsAdmissible := by
  intro f hf hnn y hy
  have heq := T.eqOn_spread (DomainBoundary.eq_on_regions_of_isPeriodicDomain hf)
    fun w hw => hf.2.1 w hw
  set v : ι × Bool → ℤ := fun c => regionValue f (T.region c)
  have hv : ∀ c, 0 ≤ v c := fun c => by
    obtain ⟨p, hp⟩ := T.region_nonempty c
    have hpo := RegionTable.mem_offCurves (T.region_mem c) hp
    rw [← T.spread_apply v hp, ← heq hpo]
    exact hnn p ⟨mem_univ _, hpo⟩
  have hzero : v = 0 := funext fun ⟨i, s⟩ => by
    have h := DomainBoundary.alternatingSum_eq_zero hf (T.crossing (e (i, true))).2
      (T.isCrossingChart (e (i, true)))
    simp only [CornerChart.alternatingSum,
      heq (quadrantPoint_mem_offCurves (T.isCrossingChart (e (i, true))) _),
      T.spread_quadrantPoint] at h
    rw [(quarterValue_sums he v (i, true)).1, if_pos rfl, one_mul, pairValue] at h
    have := hv (i, true)
    have := hv (i, false)
    dsimp only at h
    cases s <;> simp only [Pi.zero_apply] <;> omega
  rw [heq (show y ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) from hy.2), hzero,
    RegionTable.spread]
  split_ifs <;> rfl

variable [Fintype ι]

open scoped Classical in
/-- **The top of a table of lenses is a cycle**: for generic paths the discs from a tuple of upper
crossings are finitely many, have multiplicity zero at every point in the region of the basepoint
and their weights at such points add up to zero in characteristic two. -/
theorem holdsForGenericPath_lensCycle (hinj : Injective e)
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none) (hk : D.k = 1)
    (hchoice : ∀ x : D.Generator, IsBandChoice T e x.1) (hd : Nonempty ι → 2 ≤ D.d)
    (hclosed : ∀ n, Nonempty (closure (T.region n) ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => ∀ top : D.Generator, lowerCount T e top.1 = 0 →
      (∀ y, Finite (Disc D.lower D.upper J top y)) ∧
      ∀ (l : ℕ) (q : Fin l → D.Surface),
        (∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) →
        (∀ i m, D.w m ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper))
          (q i)) →
        (∀ y (t : Disc D.lower D.upper J top y) i,
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (q i) t.1.1 0) ∧
        ∀ (R : Type v) [CommRing R] [CharP R 2] (u : Fin l → R) (y : D.Generator),
          Weighted.discSum u D.lower D.upper q J top y = 0 := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  let m : Fin D.k := ⟨0, by omega⟩
  have hz : D.w m ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem m
  have hconst : ∀ {x y : D.Generator} {φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1} {f : D.Surface → ℤ},
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → ∀ p ∈ range D.w, f p = f (D.w m) := by
    rintro x y φ f - _ ⟨i, rfl⟩
    rw [Subsingleton.elim i m]
  obtain ⟨G, hG, hdense, hP⟩ := holdsForGenericPath_oddLenses_of_flat hinj he hne hk subset_rfl
    (fun x y φ f hf h0 p hp => (hconst hf p hp).trans (h0 m)) hchoice hd hclosed A
  refine ⟨G, hG, hdense, fun J hJ top htop => ?_⟩
  have hnn : ∀ {x y : D.Generator} (t : Disc D.lower D.upper J.1 x y) {f : D.Surface → ℤ},
      IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 f →
      ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p := fun {x y} t f hf p hp => by
    obtain ⟨v, hv, -⟩ := t.2.2
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData J.2.1 hv hp ((hf p hp _).2 rfl)
  have hbase : ∀ y (t : Disc D.lower D.upper J.1 top y) f,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 f → f (D.w m) = 0 := fun y t f hf => by
    have h := maslovIndex_eq_lowerCount hinj he hne hk (hchoice top) (hchoice y) t.1.2 hf
      (hconst hf)
    have := hnn t hf _ hz
    rw [htop] at h
    omega
  -- the discs off the basepoint are in finitely many lenses
  have hfin : ∀ x y : D.Generator, {t : Disc D.lower D.upper J.1 x y |
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 0}.Finite := by
    intro x y
    have hlens : ∀ t : Disc D.lower D.upper J.1 x y,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 0 →
        ∃ n : ι × Bool, IsFlip T e x.1 y.1 n.1 ∧
          IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 (T.spread (Pi.single n 1)) :=
      fun t ht => by
      obtain ⟨f, hf⟩ := exists_isDomain t.1.1
      have h0 : f (D.w m) = 0 := ((hf _ hz 0).1 ht).symm
      obtain ⟨i, s, heq, hflip⟩ := exists_single_of_index_one hinj he hne hk hchoice t.1.2 hf
        (fun p hp => (hconst hf p hp).trans h0) (hnn t hf) rfl
      exact ⟨(i, s), hflip, fun p hp n => heq hp ▸ hf p hp n⟩
    refine ((Set.toFinite {n : ι × Bool | IsFlip T e x.1 y.1 n.1}).biUnion
      (t := fun n => {t : Disc D.lower D.upper J.1 x y |
        IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 (T.spread (Pi.single n 1))})
      fun n hn => ?_).subset fun t ht => mem_iUnion₂.2 (hlens t ht |>.imp fun n h => ⟨h.1, h.2⟩)
    refine Set.finite_of_ncard_ne_zero ?_
    rw [← Nat.card_coe_set_eq]
    exact (hP J hJ x y n.1 n.2 hn).pos.ne'
  have hall : ∀ y (t : Disc D.lower D.upper J.1 top y),
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 0 := fun y t => by
    obtain ⟨f, hf⟩ := exists_isDomain t.1.1
    exact (hf _ hz 0).2 (hbase y t f hf).symm
  have hfinite : ∀ y, Finite (Disc D.lower D.upper J.1 top y) := fun y =>
    Set.finite_univ_iff.1 ((hfin top y).subset fun t _ => hall y t)
  refine ⟨hfinite, fun l q hq hqz => ?_⟩
  have hmult : ∀ y (t : Disc D.lower D.upper J.1 top y) i,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (q i) t.1.1 0 := fun y t i => by
    obtain ⟨f, hf⟩ := exists_isDomain t.1.1
    refine (hf _ (hq i) 0).2 ?_
    rw [← hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
      (fun k => (D.isClosed_circles k).2) (hq i) (hqz i m), hbase y t f hf]
  refine ⟨hmult, fun R _ _ u y => ?_⟩
  have := hfinite y
  have := Fintype.ofFinite (Disc D.lower D.upper J.1 top y)
  -- at the value zero at the basepoint the weights are one
  have hexp : ∀ (x y : D.Generator) (t : Disc D.lower D.upper J.1 x y),
      exponent D.lower D.upper (fun _ : Fin 1 => D.w m) t.1.1 0 = 0 →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 0 := fun x y t h => by
    obtain ⟨f, hf⟩ := exists_isDomain t.1.1
    refine (hf _ hz 0).2 ?_
    have h' := exponent_apply (α := D.lower) (β := D.upper) (w := fun _ : Fin 1 => D.w m)
      (i := 0) (fun _ => hz) ((hf _ hz _).2 rfl)
    rw [h] at h'
    have := hnn t hf _ hz
    omega
  have h : IsLensPair T e (fun _ : Fin 1 => (0 : ZMod 2)) (fun _ => D.w m) 0 J.1 :=
    { injective := hinj
      quarter := he
      quarter_other := hne
      k_eq := hk
      choice := hchoice
      flat := fun x y φ f hf p hp => hconst hf p hp
      base_mem := mem_range_self m
      off := fun _ => hz
      nilpotent := IsNilpotent.zero
      value_one := fun k hk' => absurd (Subsingleton.elim k 0) hk'
      finite := fun x y => (hfin x y).subset fun t ht => hexp x y t <| by
        by_contra h0
        exact ht (by simp [Weighted.discWeight, Weighted.weight, zero_pow h0])
      nonneg := fun x y t f hf => hnn t hf
      odd := hP J hJ }
  have hsum := h.discSum_eq_zero htop y
  simp only [Weighted.discSum, finsum_eq_sum_of_fintype, Weighted.discWeight,
    Weighted.weight] at hsum ⊢
  simp only [exponent_apply (fun _ : Fin 1 => hz) (hall y _), exponent_apply hq (hmult y _ _),
    Int.toNat_zero, pow_zero, Finset.prod_const_one, Finset.sum_const, nsmul_one] at hsum ⊢
  exact (CharP.cast_eq_zero_iff R 2 _).2 ((CharP.cast_eq_zero_iff (ZMod 2) 2 _).1 hsum)

end FloerTheory.TorsionNonvanishing

end
