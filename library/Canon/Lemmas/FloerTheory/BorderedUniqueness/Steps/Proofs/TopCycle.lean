/-
Lemmas only: the top of two small waves is a cycle modulo two.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.BandPairBigons
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.HatClasses
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.PolygonPersistence

/-!
# A band pair has zero differential modulo two

Near the complex structure each of the two bigons in a band has one orbit, and no other class
has one, so the hat differential of a band pair vanishes there; in particular the top is a cycle
(Ozsváth and Szabó, Proposition 9.4).

## Main results

* `FloerTheory.BorderedUniqueness.eventually_hatDifferential_eq_zero`: for band pairs.
* `FloerTheory.BorderedUniqueness.eventually_hatDifferential_topPoint_eq_zero`: for two waves.
-/

open Set Filter Topology Function Finsupp HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

open FloerAnalysis FloerAnalysis.Isotopy FarFloer.Based FarFloer.Based.Isotopy

variable {D : FarFloer.Based.BasedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **The bigon in a lens**, beside any choice of crossings in the other bands. -/
theorem exists_bigon_of_choice (h : FarFloer.Based.Isotopy.IsBandPair D G)
    {R : FarFloer.Based.Isotopy.PairRealisation D}
    (hR : ∀ c, (R.table.crossing c : D.Surface) = G c.1 (FloerAnalysis.Isotopy.cornerAngle c.2, 0) ∧
      R.table.region c = bandLenses (G c.1) c.2)
    (a : Fin D.d → Bool) (i : Fin D.d) (s : Bool) (hai : a i = true) :
    Cells.HasNoFlatDomainsBelow D ((R.table.region (i, s)).indicator 1) ∧
      (∃ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (R.generator a).1 (R.generator (update a i false)).1,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ ((R.table.region (i, s)).indicator 1) ∧
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1) ∧
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 (R.generator a).1
        (R.generator (update a i false)).1 ((R.table.region (i, s)).indicator 1) := by
  classical
  obtain ⟨G', h', h0, hπ', hreg⟩ : ∃ G' : Fin D.d → ℝ × ℝ → D.Surface,
      FarFloer.Based.Isotopy.IsBandPair D G' ∧
      G' i (0, 0) = G i (0, 0) ∧ G' i (Real.pi, 0) = G i (Real.pi, 0) ∧
      G' i '' Surgery.lensSet 0 Real.pi lensHeight = R.table.region (i, s) := by
    rw [(hR (i, s)).2]
    cases s
    · refine ⟨_, h.neg, by simp, ?_, h.bandLens_neg i⟩
      simp only [Prod.neg_mk, neg_zero]
      rw [← (h.bands.isBand i).periodic (-Real.pi) 0]
      ring_nf
    · exact ⟨G, h, rfl, rfl, (if_pos rfl).symm⟩
  have W := h'.isLensWindow i
  have hpts : ∀ (b : Fin D.d → Bool), (∀ k ≠ i, b k = a k) →
      SymmetricProductSpace.points (R.generator b).1 = R.tuple b i ::ₘ
        ((Finset.univ : Finset (Fin D.d)).val.erase i).map (R.tuple a) := fun b hb => by
    show SymmetricProductSpace.points (SymmetricProductSpace.mk (R.tuple b)) = _
    rw [SymmetricProductSpace.points_mk, ← Fin.univ_val_map,
      ← Multiset.cons_erase (Finset.mem_univ_val i), Multiset.map_cons, Multiset.erase_cons_head]
    refine congrArg _ (Multiset.map_congr rfl fun k hk => ?_)
    have hki : k ≠ i := ((Finset.univ : Finset (Fin D.d)).nodup.mem_erase_iff.1 hk).1
    simp only [FarFloer.Based.Isotopy.PairRealisation.tuple, hb k hki]
  have hx := hpts a fun _ _ => rfl
  have hy := hpts (update a i false) fun k hk => update_of_ne hk _ _
  rw [show R.tuple a i = G' i (0, 0) by
    rw [h0, FarFloer.Based.Isotopy.PairRealisation.tuple, hai, (hR (i, true)).1]
    simp [FloerAnalysis.Isotopy.cornerAngle]] at hx
  rw [show R.tuple (update a i false) i = G' i (Real.pi, 0) by
    rw [hπ', FarFloer.Based.Isotopy.PairRealisation.tuple, Function.update_self, (hR (i, false)).1]
    simp [FloerAnalysis.Isotopy.cornerAngle]] at hy
  rw [← hreg]
  exact ⟨W.hasNoFlatDomainsBelow, W.exists_class hx hy⟩

/-- A non-negative domain of index one that vanishes at the basepoints is a lens, and lowers the
choice in its band. -/
theorem exists_eq_lens_of_choice (R : FarFloer.Based.Isotopy.PairRealisation D)
    {a b : Fin D.d → Bool}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (R.generator a).1 (R.generator b).1} {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hw : ∀ m, f (D.w m) = 0)
    (hnn : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) :
    ∃ i s, a i = true ∧ b = update a i false ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ ((R.table.region (i, s)).indicator 1) := by
  classical
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have heq := R.table.eqOn_spread (fun z hz q hq => hf.eq_of_mem_connectedComponentIn
    (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2) hz hq)
    (forall_mem_range.2 hw)
  set u := fun n => regionValue f (R.table.region n)
  have hu0 : ∀ n, 0 ≤ u n := fun n => by
    obtain ⟨p, hp⟩ := R.table.region_nonempty n
    have hpo := RegionTable.mem_offCurves (R.table.region_mem n) hp
    exact (heq hpo).trans (R.table.spread_apply u hp) ▸ hnn p hpo
  have hfu : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (R.table.spread u) := fun p hp n => by
    rw [← heq hp]; exact hf p hp n
  have hpair := (R.hasCorners_spread_iff u a b).1
    (hfu.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses)
  have hsum := R.index_eq hfu hμ
  have hnn' : ∀ i, 0 ≤ pairValue u i := fun i => add_nonneg (hu0 _) (hu0 _)
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ pairValue u i := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ one_ne_zero)
    exact ⟨i, Int.lt_iff_add_one_le.1 ((hnn' i).lt_of_ne' hi)⟩
  have hle := Finset.single_le_sum (fun k _ => hnn' k) (Finset.mem_univ i)
  have hi1 : pairValue u i = 1 := le_antisymm (hle.trans hsum.ge) hi
  have hoth : ∀ k ≠ i, pairValue u k = 0 := fun k hk => by
    have h2 : pairValue u i + pairValue u k ≤ ∑ l, pairValue u l := by
      rw [← Finset.sum_pair hk.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => hnn' l
    have := hnn' k
    omega
  have hab : a i = true ∧ b = update a i false := by
    have hi' := hpair i
    rw [hi1] at hi'
    refine ⟨?_, funext fun k => ?_⟩
    · cases ha : a i <;> cases hb : b i <;> simp [choiceDiff, ha, hb] at hi' ⊢
    rcases eq_or_ne k i with rfl | hk
    · rw [Function.update_self]
      cases ha : a k <;> cases hb : b k <;> simp [choiceDiff, ha, hb] at hi' ⊢
    · have hk' := hpair k
      rw [hoth k hk] at hk'
      rw [update_of_ne hk]
      cases ha : a k <;> cases hb : b k <;> simp [choiceDiff, ha, hb] at hk' ⊢
  obtain ⟨s, hs⟩ : ∃ s, u = Pi.single (i, s) 1 := by
    refine ⟨decide (u (i, true) = 1), funext fun ⟨k, t⟩ => ?_⟩
    have h1 := hu0 (k, true)
    have h2 := hu0 (k, false)
    rcases eq_or_ne k i with rfl | hk
    · simp only [pairValue] at hi1
      by_cases ht : u (k, true) = 1 <;> cases t <;> simp [ht] <;> omega
    · have h3 := hoth k hk
      simp only [pairValue] at h3
      cases t <;> simp [hk] <;> omega
  exact ⟨i, s, hab.1, hab.2, fun p hp n => by
    rw [FarFloer.Based.Isotopy.IsBandPair.indicator_eq_spread (R := R) (i, s) hp, ← hs]
    exact hfu p hp n⟩

/-- **A band pair has zero differential** modulo two at every path near the complex structure: from
a choice of crossings each lowered choice in one band is the end of two bigons. -/
theorem eventually_hatDifferential_eq_zero (h : FarFloer.Based.Isotopy.IsBandPair D G)
    (A : FarFloer.Based.AnalyticData D) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      D.hatDifferential K = 0 := by
  classical
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  obtain ⟨R, hR⟩ := h.exists_pairRealisation
  set F : Fin D.d × Bool → D.Surface → ℤ := fun c => (R.table.region c).indicator 1
  have hFw : ∀ c m, F c (D.w m) = 0 := fun c m =>
    indicator_of_notMem (fun hm => disjoint_left.1 (R.table.disjoint_marked c) hm
      (mem_range_self m)) _
  have hev : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      ∀ a i s, a i = true →
        (⋃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (R.generator a).1 (R.generator (update a i false)).1)
          (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (F (i, s))),
          unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) (R.generator a).1 (R.generator (update a i false)).1 φ).ncard
          = 1 := by
    refine eventually_all.2 fun a => eventually_all.2 fun i => eventually_all.2 fun s => ?_
    by_cases hai : a i = true
    · obtain ⟨hflat, ⟨ψ, hψ, hψμ⟩, hpoly⟩ := exists_bigon_of_choice h hR a i s hai
      filter_upwards [eventually_ncard_eq_one_of_below A hψ (hFw _) hψμ hflat (Or.inl hpoly)]
        with K hK _ using hK
    · exact Eventually.of_forall fun K h' => absurd h' hai
  filter_upwards [hev, eventually_mem_nhdsWithin] with J hJ1 (hJp : A.IsPath J)
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  simp only [LinearMap.coe_comp, comp_apply, lsingle_apply, LinearMap.zero_apply,
    Finsupp.coe_zero, Pi.zero_apply]
  obtain ⟨a, rfl⟩ := R.bijective_generator.surjective x
  obtain ⟨b, rfl⟩ := R.bijective_generator.surjective y
  refine (HatDifferential.single_apply (R.generator a) (R.generator b)).trans ?_
  unfold HeegaardFloer.diskCount
  have hP : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (R.generator a).1 (R.generator b).1),
      (HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ
          → μ = 1) ∧
          ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
            (D.w i) φ n ↔ n = 0) ↔ IsHatClass D _ _ φ := fun φ =>
    ⟨fun h => ⟨fun μ => ⟨h.2.1 μ, fun e => e ▸ h.1⟩, h.2.2⟩,
      fun h => ⟨(h.1 1).2 rfl, fun μ => (h.1 μ).1, h.2⟩⟩
  have honly : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (R.generator a).1 (R.generator b).1), IsHatClass D _ _ φ →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (R.generator a).1 (R.generator b).1 φ).Nonempty →
        ∃ i s, a i = true ∧ b = update a i false ∧
          IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (F (i, s)) := by
    rintro φ hφ ⟨o, ho⟩
    obtain ⟨v, hv, -⟩ := id ho
    obtain ⟨f, hf⟩ := exists_isDomain φ
    exact exists_eq_lens_of_choice R hf ((hφ.1 1).2 rfl)
      (fun m => ((hf _ (D.w_notMem m) 0).1 ((hφ.2 m 0).2 rfl)).symm)
      fun q hq => GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJp hv hq
        ((hf q hq _).2 rfl)
  by_cases hab : ∃ i, a i = true ∧ b = update a i false
  swap
  · refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
    split_ifs with hφ
    · by_cases hne : (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (R.generator a).1 (R.generator b).1 φ).Nonempty
      · obtain ⟨i, s, hi, hb, -⟩ := honly φ ((hP φ).1 hφ) hne
        exact absurd ⟨i, hi, hb⟩ hab
      · erw [not_nonempty_iff_eq_empty.1 hne, ncard_empty, Nat.cast_zero]
    · rfl
  obtain ⟨i, hai, rfl⟩ := hab
  choose orb horb using fun s => ncard_eq_one.1 (hJ1 a i s hai)
  choose cls hcls hmem using fun s => mem_iUnion₂.1 ((horb s).ge (mem_singleton (orb s)))
  choose ψ hψ hψμ using fun s => (exists_bigon_of_choice h hR a i s hai).2.1
  have hhat : ∀ s, IsHatClass D _ _ (cls s) := fun s =>
    isHatClass_of_isDomain (hψ s) (hψμ s) (hFw _) (hcls s)
  have hmod : ∀ s, (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (R.generator a).1 (R.generator (update a i false)).1
        (cls s)).ncard = 1 :=
    fun s => ncard_eq_one.2 ⟨orb s, Subset.antisymm
      (fun o ho => (horb s).le (mem_iUnion₂.2 ⟨_, hcls s, ho⟩))
      (singleton_subset_iff.2 (hmem s))⟩
  have hne : cls true ≠ cls false := fun e => by
    obtain ⟨p, hp⟩ := R.table.region_nonempty (i, true)
    have hpo := RegionTable.mem_offCurves (R.table.region_mem _) hp
    have h1 := (hcls false _ hpo _).2 rfl
    rw [← e] at h1
    have h2 := (hcls true _ hpo _).1 h1
    have ht : F (i, true) p = 1 := indicator_of_mem hp _
    have hf : F (i, false) p = 0 := indicator_of_notMem (fun hm =>
      absurd (R.table.region_eq hm hp) (by simp)) _
    rw [ht, hf] at h2
    exact zero_ne_one h2
  refine (finsum_eq_sum_of_support_subset _ (s := {cls true, cls false}) ?_).trans ?_
  rotate_left
  · erw [Finset.sum_pair hne]
    erw [if_pos ((hP _).2 (hhat true)), if_pos ((hP _).2 (hhat false)), hmod true, hmod false]
    decide
  intro φ hφ
  have hne' := Function.mem_support.1 hφ
  split_ifs at hne' with hφ'
  swap
  · exact absurd rfl hne'
  obtain ⟨o, ho⟩ := nonempty_of_ncard_ne_zero fun h0 => hne' (by erw [h0]; exact Nat.cast_zero)
  obtain ⟨j, s, hj, hb, hd⟩ := honly φ ((hP φ).1 hφ') ⟨o, ho⟩
  obtain rfl : j = i := by
    by_contra hji
    have := congrFun hb j
    simp [update_of_ne hji, hj] at this
  have hoc : o = orb s := mem_singleton_iff.1 ((horb s).le (mem_iUnion₂.2 ⟨φ, hd, ho⟩))
  obtain rfl := eq_of_mem_unparametrizedModuli (hmem s) (hoc ▸ ho)
  cases s <;> simp

/-- **The top of a band pair is a cycle** at every path near the complex structure. -/
theorem eventually_hatDifferential_top_eq_zero (h : FarFloer.Based.Isotopy.IsBandPair D G)
    (A : FarFloer.Based.AnalyticData D) (θ : D.Generator)
    (_hθ : θ.1 = SymmetricProductSpace.mk fun k => G k (0, 0)) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      D.hatDifferential K (single θ 1) = 0 := by
  filter_upwards [eventually_hatDifferential_eq_zero h A] with K hK
  rw [hK, LinearMap.zero_apply]

/-- **The top of two small waves is a cycle** at every path near the complex structure. -/
theorem eventually_hatDifferential_topPoint_eq_zero {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily (range D.w) G) {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')
    (hl : ∀ i, range (D.lower i) = range (bandCurve G v i))
    (hu : ∀ i, range (D.upper i) = range (bandCurve G v' i)) (A : FarFloer.Based.AnalyticData D)
    (θ : D.Generator) (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v')) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      D.hatDifferential K (single θ 1) = 0 := by
  obtain ⟨G', hG', htop⟩ := FarFloer.Based.Isotopy.exists_isBandPair_wave hG hv hv' hne hl hu
  exact eventually_hatDifferential_top_eq_zero hG' A θ
    (hθ.trans (congrArg SymmetricProductSpace.mk (funext fun k => (htop k).symm)))

end FloerTheory.BorderedUniqueness

end
