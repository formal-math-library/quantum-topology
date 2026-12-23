import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.PolygonCounts
import Canon.Lemmas.FloerApplications.Signs.Cycle.Proofs.PointTwist
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Signs.Triangle.Characters
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.LensCounts
import Canon.Lemmas.FloerAnalysis.SURG.WindingTheta

/-!
# A signed cycle in a table of lenses

Let the regions of a diagram without the basepoint be lenses in pairs and let every generator
take one crossing in every band.  Near the complex structure the two lenses of a band carry one
disc each from a generator to its flip there and no other class of index one off the basepoint has
one.  Twisting by the multiplicities in one lens of each band makes the two signs opposite, so
the generator is a cycle of some system (Ozsváth and Szabó, Proposition 9.4).  The winding family
and the cores are such a diagram, and the two basepoints of a winding frame lie in one of its
regions.

## Main results

* `FurtherProofs.DInvariant.FarFloer.LensSpace.exists_system_lensCycle`: in a table of lenses.
* `FurtherProofs.DInvariant.FarFloer.LensSpace.nonempty_whitneyClass_lensTable`: its generators
  are joined.
* `FurtherProofs.DInvariant.FarFloer.LensSpace.exists_thetaSystems`: the distinguished point of a
  winding triple, at both basepoints.
* `FurtherProofs.DInvariant.FarFloer.LensSpace.nonempty_whitneyClass_winding_core`: the generators
  there are joined.
-/

open Set Filter Function Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
  FarFloer.Signs

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.LensSpace

open _root_.FarFloer

open FloerAnalysis.Isotopy.LensTable (IsBandChoice IsFlip)

section Table

variable {D : PointedDiagram} {ι C : Type*} [Fintype ι]
  {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w) (ι × Bool) C} {e : ι × Bool → C}

open scoped Classical in
/-- **A cycle in a table of lenses.**  At generic paths near the complex structure every generator
is a cycle of some system. -/
theorem exists_system_lensCycle (hinj : Injective e)
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none) (hk : D.k = 1)
    (hchoice : ∀ x : D.Generator, IsBandChoice T e x.1) (hd : Nonempty ι → 2 ≤ D.d)
    (A : AnalyticData D) (θ : D.Generator) :
    ∃ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
      ∃ P, A.HoldsForGenericPath P ∧ ∀ J ∈ O, A.IsPath J → P J →
        ∃ o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)), blockedDifferential ∅ o J (single θ 1) = 0 := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have := D.finite_generator
  obtain ⟨o₀⟩ := nonempty_pointedOrientation A
  have hnice : IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
    LensTable.isNiceDiagram hinj he hne
  -- the flips of the generator
  set K := {i : ι // ∃ y : D.Generator, IsFlip T e θ.1 y.1 i}
  choose Y hY using fun k : K => k.2
  have hYuniq : ∀ (k : K) {y : D.Generator}, IsFlip T e θ.1 y.1 k.1 → y = Y k := fun k y hy =>
    Subtype.ext (LensTable.eq_of_points_eq (hy.points_eq (hY k) (hchoice y).1 (hchoice (Y k)).1))
  have hYinj : ∀ k k' : K, Y k = Y k' → k = k' := fun k k' h => Subtype.ext <| by
    by_contra hne
    have h₁ := hY k (e (k.1, true))
    have h₂ := hY k' (e (k.1, true))
    rw [← h] at h₂
    simp [hinj.eq_iff, hne] at h₁ h₂
    omega
  -- their lenses
  set F : ι × Bool → D.Surface → ℤ := fun c => T.spread (Pi.single c 1)
  have hFw : ∀ c m, F c (D.w m) = 0 := fun c m =>
    T.spread_eq_zero _ (mem_range_self m) (mem_connectedComponentIn (D.w_notMem m))
  have hzero : ∀ c, ∀ q ∈ range D.w, F c q = 0 := by
    rintro c _ ⟨m, rfl⟩
    exact hFw c m
  have hlens : ∀ c : K × Bool, ∃ ψ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) θ.1 (Y c.1).1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ (F (c.1.1, c.2)) ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 := by
    rintro ⟨k, s⟩
    obtain ⟨ψ, hψ⟩ := D.exists_isDomain_of_hasCorners (hd ⟨k.1⟩) θ (Y k)
      (fun p hp q hq => T.spread_constant _ p hp q hq)
      (LensTable.hasCorners_spread_single hinj he hne s (hY k))
    obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex ψ
    have h := LensTable.maslovIndex_eq_lowerCount (n := 0) hinj he hne hk (hchoice θ)
      (hchoice (Y k)) hμ hψ (hzero _)
    rw [(hY k).lowerCount_eq hinj] at h
    obtain rfl : μ = 1 := by
      push_cast at h
      linarith
    exact ⟨ψ, hψ, hμ⟩
  choose ψ hψ hψμ using hlens
  have hpoly : ∀ c : K × Bool,
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 θ.1 (Y c.1).1 (F (c.1.1, c.2)) ∨
        IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 θ.1 (Y c.1).1 (F (c.1.1, c.2)) :=
    fun c => Based.Cells.isEmptyPolygon_of_index_one (D := toBasedDiagram D) hnice (hψ c) (hFw _)
      (fun q _ => by
        simp only [F, RegionTable.spread]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs <;> norm_num
        · rfl)
      (D.maslovIndex_eq_measures _ _ (hψμ c) (hψ c)) rfl
  -- the finitely many twists
  choose p hp using fun i => T.region_nonempty (i, true)
  have hpo : ∀ i, p i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun i =>
    RegionTable.mem_offCurves (T.region_mem _) (hp i)
  set z := D.w ⟨0, by omega⟩
  have hFp : ∀ c i, F c (p i) = if c = (i, true) then 1 else 0 := fun c i => by
    simp only [F, T.spread_apply _ (hp i), Pi.single_apply, eq_comm]
  choose tw htw using fun t : ι → ℤˣ => exists_orientation_twist_at_points
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses o₀ hpo (z := z) (D.w_notMem _) t
  obtain ⟨V, hV, hVW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (Based.eventually_hasPolygonCounts (D := toBasedDiagram D) (toBasedData A) hnice)
  refine ⟨V, hV, _, holdsForGenericPath_diskSign_eq_one_or A, fun J hJV hJp hJsign => ?_⟩
  have hcount : Based.HasPolygonCounts (toBasedDiagram D) J := hVW ⟨hJV, hJp⟩
  have hJ1 : ∀ c : K × Bool, (⋃ (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) θ.1 (Y c.1).1)
      (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (F (c.1.1, c.2))),
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) θ.1 (Y c.1).1 φ).ncard = 1 := fun c =>
    (hcount θ (Y c.1) (ψ c) (((hψ c).isWFree_iff D.w_notMem).2 (hFw _)) (hψμ c)).1 _ (hψ c)
      (hpoly c)
  choose orb horb using fun c => ncard_eq_one.1 (hJ1 c)
  choose cls hcls hmem using fun c => mem_iUnion₂.1 ((horb c).ge (mem_singleton (orb c)))
  have hblock : ∀ c, IsBlockedClass D ∅ θ (Y c.1) (cls c) := fun c => by
    refine ⟨fun μ hμ => ?_, fun m n => (hcls c _ (D.w_notMem m) n).trans (by rw [hFw]),
      fun _ h => absurd h (Finset.notMem_empty _)⟩
    have h := LensTable.maslovIndex_eq_lowerCount (n := 0) hinj he hne hk (hchoice θ)
      (hchoice (Y c.1)) hμ (hcls c) (hzero _)
    rw [(hY c.1).lowerCount_eq hinj] at h
    push_cast at h
    linarith
  have hu : ∀ c, IsUnit (o₀.diskSign J (cls c) (orb c)) := fun c => by
    obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex (cls c)
    exact Int.isUnit_iff.2 (hJsign o₀ _ _ (cls c) ((hblock c).1 μ hμ ▸ hμ) (orb c) (hmem c))
  choose u hu' using hu
  set t : ι → ℤˣ := fun i =>
    if h : ∃ y : D.Generator, IsFlip T e θ.1 y.1 i then -(u (⟨i, h⟩, true) * u (⟨i, h⟩, false))
    else 1
  refine ⟨tw t, ?_⟩
  -- the signs of the twisted system
  have hratio : ∀ c : K × Bool, (tw t).diskSign J (cls c) (orb c) =
      ↑((if c.2 then t c.1.1 else 1) * u c) := fun c => by
    rw [FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (htw t _ _ _ _ (hcls c)) J (orb c), ← hu' c,
      Units.val_mul]
    congr 2
    simp only [hFp, hFw, z, sub_zero]
    obtain ⟨⟨i, hi⟩, s⟩ := c
    cases s
    · simp
    · rw [Finset.prod_eq_single i (fun j _ hj => by simp [Ne.symm hj])
        fun hi' => absurd (Finset.mem_univ i) hi']
      simp
  -- the counted orbits
  have honly : ∀ (y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) θ.1 y.1),
      IsBlockedClass D ∅ θ y φ →
      ∀ o ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) θ.1 y.1 φ,
        ∃ c : K × Bool, ∃ h : Y c.1 = y, h ▸ cls c = φ ∧ o = orb c := by
    intro y φ hφ o ho
    obtain ⟨v, hv, -⟩ := id ho
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
    have hfw : ∀ q ∈ range D.w, f q = 0 := by
      rintro _ ⟨m, rfl⟩
      exact ((hf _ (D.w_notMem m) 0).1 ((hφ.2.1 m 0).2 rfl)).symm
    obtain ⟨i, s, heq, hflip⟩ := LensTable.exists_single_of_index_one hinj he hne hk hchoice
      hμ hf hfw (fun q hq => GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJp hv hq
        ((hf q hq _).2 rfl)) (hφ.1 μ hμ)
    obtain ⟨k, rfl, rfl⟩ : ∃ k : K, k.1 = i ∧ Y k = y :=
      ⟨⟨i, y, hflip⟩, rfl, (hYuniq ⟨i, y, hflip⟩ hflip).symm⟩
    have hc : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (F (k.1, s)) :=
      fun q hq n => by rw [show F (k.1, s) q = f q from (heq hq).symm]; exact hf q hq n
    have hoc : o = orb (k, s) :=
      mem_singleton_iff.1 ((horb (k, s)).le (mem_iUnion₂.2 ⟨φ, hc, ho⟩))
    exact ⟨(k, s), rfl, eq_of_mem_unparametrizedModuli (hmem (k, s)) (hoc ▸ ho), hoc⟩
  ext y
  rw [blockedDifferential_single_apply, Finsupp.zero_apply, CoherentOrientation.signedCount]
  by_cases hy : ∃ k, Y k = y
  swap
  · refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
    split_ifs with hφ
    · refine finsum_mem_eq_zero_of_forall_eq_zero fun o ho => ?_
      obtain ⟨c, h, -⟩ := honly _ φ hφ o ho
      exact absurd ⟨c.1, h⟩ hy
    · rfl
  obtain ⟨k, rfl⟩ := hy
  have hcne : cls (k, true) ≠ cls (k, false) := fun h => by
    have h1 := (hcls (k, false) _ (hpo k.1) _).2 rfl
    rw [← h] at h1
    have h2 := (hcls (k, true) _ (hpo k.1) _).1 h1
    simp [hFp] at h2
  have hmod : ∀ s, unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) θ.1 (Y k).1 (cls (k, s)) = {orb (k, s)} := fun s =>
    Subset.antisymm (fun o ho => (horb (k, s)).le (mem_iUnion₂.2 ⟨_, hcls (k, s), ho⟩))
      (singleton_subset_iff.2 (hmem (k, s)))
  rw [finsum_eq_sum_of_support_subset _ (s := {cls (k, true), cls (k, false)}) ?_,
    Finset.sum_pair hcne]
  · rw [if_pos (hblock (k, true)), if_pos (hblock (k, false)), hmod true, hmod false,
      finsum_mem_singleton, finsum_mem_singleton, hratio (k, true), hratio (k, false),
      show t k.1 = -(u (k, true) * u (k, false)) from dif_pos k.2]
    simp only [if_true, Bool.false_eq_true, if_false, one_mul, neg_mul,
      mul_right_comm _ (u (k, false)), Int.units_mul_self, Units.val_neg, neg_add_cancel]
  · intro φ hφ
    simp only [Function.mem_support, ne_eq] at hφ
    obtain ⟨hP, hne'⟩ := ite_ne_right_iff.1 hφ
    obtain ⟨o, ho, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne'
    obtain ⟨⟨k', s⟩, h, hj, -⟩ := honly _ φ hP o ho
    obtain rfl := hYinj k' k h
    rw [← hj]
    cases s <;> simp

open scoped Classical in
/-- **The generators are joined**, if they pass equally through the crossings that see no lens. -/
theorem nonempty_whitneyClass_lensTable (he : ∀ c j, T.quarter (e c) j =
      (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none)
    (hd : Nonempty ι → 2 ≤ D.d) {x y : D.Generator} (hx : IsBandChoice T e x.1)
    (hy : IsBandChoice T e y.1) (hout : ∀ c ∉ range e,
      (SymmetricProductSpace.points x.1).count (T.crossing c : D.Surface) =
        (SymmetricProductSpace.points y.1).count (T.crossing c : D.Surface)) :
    Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain rfl : x = y := Subtype.ext (LensTable.eq_of_points_eq (Multiset.ext' fun p => by
      by_cases hp : ∃ c, (T.crossing c : D.Surface) = p
      · obtain ⟨c, rfl⟩ := hp
        exact hout c fun ⟨i, _⟩ => hι.elim i.1
      · rw [Multiset.count_eq_zero.2 fun hm => hp (hx.1 p hm),
          Multiset.count_eq_zero.2 fun hm => hp (hy.1 p hm)]))
    exact (joinedSetoid (range ∘ D.lower) (range ∘ D.upper)).refl x
  set v : ι × Bool → ℤ := fun c => if c.2 then
    ((SymmetricProductSpace.points x.1).count (T.crossing (e (c.1, true)) : D.Surface) : ℤ) -
      (SymmetricProductSpace.points y.1).count (T.crossing (e (c.1, true)) : D.Surface) else 0
  obtain ⟨φ, -⟩ := D.exists_isDomain_of_hasCorners (hd hι) x y
    (fun p hp q hq => T.spread_constant v p hp q hq) fun p hp => by
      obtain ⟨c, hc⟩ := T.crossing.surjective ⟨p, hp⟩
      obtain rfl : (T.crossing c : D.Surface) = p := congrArg Subtype.val hc
      refine ⟨T.chart c, T.straightening c, T.axes c, ?_⟩
      rw [T.alternatingSum_eq]
      by_cases hcr : c ∈ range e
      · obtain ⟨⟨i, s⟩, rfl⟩ := hcr
        rw [(LensTable.quarterValue_sums he v (i, s)).1]
        have h₁ := hx.2 i
        have h₂ := hy.2 i
        cases s <;> simp [pairValue, v]
        omega
      · simp [RegionTable.quarterValue, hne c hcr, hout c hcr]
  exact ⟨φ⟩

end Table

open _root_.FloerAnalysis.Surgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) (a b : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 4) (h0 : t ≠ 0)

open scoped Classical in
/-- Every generator of the winding family and the cores takes one crossing in every band. -/
theorem exists_windingLensTable : ∃ (n : ℕ)
    (T : RegionTable (range ∘ (F.thetaDiagram a b ht h0).lower)
      (range ∘ (F.thetaDiagram a b ht h0).upper)
      (range (F.thetaDiagram a b ht h0).w) (Fin n × Bool) ((Fin n × Bool) ⊕ Unit)),
    (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      (∀ j, T.quarter (.inr ()) j = none) ∧ (0 < n → 2 ≤ d) ∧
      ∀ x : (F.thetaDiagram a b ht h0).Generator, IsBandChoice T Sum.inl x.1 ∧
        (SymmetricProductSpace.points x.1).count (T.crossing (.inr ())).1 = 1 := by
  obtain ⟨n, T, hq, hq', hn, em, hem, hemr, hcr, -⟩ := F.exists_lensTable a b ht h0
  refine ⟨n, T, hq, hq', hn, ?_⟩
  rintro ⟨_, ⟨P, hP, rfl⟩, Q, hQ, hQP⟩
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hQP
  have hc : ∀ k, ∃ c, (T.crossing c).1 = P k := fun k =>
    (T.crossing.surjective ⟨P k, mem_iUnion.2 ⟨k, hP k⟩,
      mem_iUnion.2 ⟨τ k, (congrFun hτ k).symm ▸ hQ (τ k)⟩⟩).imp fun _ h => congrArg Subtype.val h
  have hone : ∀ {x : S} {k l : Fin d}, x ∈ range (F.winding a b k) →
      x ∈ range (F.winding a b l) → k = l := fun hk hl => by
    by_contra hkl
    exact Set.disjoint_left.1 ((F.isCurveFamily_winding a b).disjoint hkl) hk hl
  have hμ : (T.crossing (.inr ())).1 = P F.μ := by
    obtain ⟨c | ⟨⟩, hcP⟩ := hc F.μ
    · exact absurd (hone (hcr c) (hcP ▸ hP F.μ))
        (show em c.1 ∈ ({F.μ}ᶜ : Set (Fin d)) from hemr ▸ mem_range_self c.1)
    · exact hcP
  refine ⟨⟨fun p hp => ?_, fun i => ?_⟩, ?_⟩
  · erw [SymmetricProductSpace.points_mk] at hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hp)
    exact hc k
  swap
  · erw [DomainBoundary.count_points_mk]
    exact Finset.card_eq_one.2 ⟨F.μ, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hμ.symm⟩, fun k hk =>
        hone (hP k) ((Finset.mem_filter.1 hk).2 ▸ hμ ▸ hP F.μ)⟩⟩
  have hne : (T.crossing (.inl (i, true))).1 ≠ (T.crossing (.inl (i, false))).1 := fun h => by
    simpa using T.crossing.injective (Subtype.ext h)
  erw [DomainBoundary.count_points_mk, DomainBoundary.count_points_mk]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun k _ h h' =>
    hne (h.symm.trans h')), Finset.card_eq_one]
  refine ⟨em i, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun k hk => ?_⟩⟩
  · obtain ⟨⟨j, s⟩ | ⟨⟩, hcP⟩ := hc (em i)
    · obtain rfl := hem (hone (hcr (j, s)) (hcP ▸ hP (em i)))
      cases s
      exacts [Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcP.symm⟩),
        Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcP.symm⟩)]
    · exact absurd (hone (hcP ▸ hP (em i)) (hμ ▸ hP F.μ))
        (show em i ∈ ({F.μ}ᶜ : Set (Fin d)) from hemr ▸ mem_range_self i)
  · rcases (Finset.mem_union.1 hk).imp (fun h => (Finset.mem_filter.1 h).2)
      (fun h => (Finset.mem_filter.1 h).2) with h | h
    exacts [hone (hP k) (h ▸ hcr (i, true)), hone (hP k) (h ▸ hcr (i, false))]

omit [RiemannSurface S] [Nonempty S] in
/-- The basepoints are off the winding family and the cores. -/
theorem notMem_winding_core {r : ℝ} (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0) :
    F.band F.μ (F.s₀, r) ∈ offCurves (range ∘ F.winding a b) (range ∘ F.core) :=
  fun h => h.elim (F.notMem_winding a b hr)
    (F.notMem_core (hr.trans_lt (by norm_num)) hr0)

omit [Nonempty S] in
/-- The two basepoints lie in one region of the winding family and the cores. -/
theorem zPoint_mem_thetaRegion : F.zPoint ∈
    connectedComponentIn (offCurves (range ∘ F.winding a b) (range ∘ F.core)) F.wPoint := by
  obtain ⟨n, em, G, hem, hemr, hG, -, hlow, hup, -⟩ := F.exists_lensBands a b
  have hX := F.isPreconnected_winding_core a b hG.isBand hG.eq_of_apply_eq
    (fun i p q hp hq h => hG.notMem i p hp (Or.inl ⟨q, hq, h.symm⟩))
    (fun i p u hp h => hG.notMem i p hp (Or.inr ⟨u, h.symm⟩)) (by
      rw [← hemr, biUnion_range]
      exact iUnion_congr fun i => (hlow i).symm)
  have hmem : ∀ {r : ℝ}, |r| ≤ 1 / 4 → r ≠ 0 → F.band F.μ (F.s₀, r) ∈
      ((⋃ i, G i '' {p | |p.2| < 1 / 2}) ∪
        (range (F.winding a b F.μ) ∪ range (F.core F.μ)))ᶜ := by
    intro r hr hr0
    rintro (h | h | h)
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
      exact hG.notMem i p (lt_trans hp (by norm_num))
        (Or.inl ⟨(F.s₀, r), hr.trans_lt (by norm_num), he.symm⟩)
    · exact F.notMem_winding a b hr (mem_iUnion.2 ⟨F.μ, h⟩)
    · exact F.notMem_core (hr.trans_lt (by norm_num)) hr0 (mem_iUnion.2 ⟨F.μ, h⟩)
  refine hX.subset_connectedComponentIn (hmem (by norm_num) (by norm_num)) ?_
    (hmem (by norm_num) (by norm_num))
  rintro z hz (h | h) <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h <;>
    rcases eq_or_ne j F.μ with rfl | hjμ
  · exact hz (Or.inr (Or.inl hj))
  · obtain ⟨k, rfl⟩ : j ∈ range em := hemr.symm ▸ hjμ
    rw [comp_apply, hlow k] at hj
    obtain ⟨v, hv⟩ := hj
    exact hz (Or.inl (mem_iUnion.2 ⟨k, (v, 0), by norm_num, hv⟩))
  · exact hz (Or.inr (Or.inr hj))
  · obtain ⟨k, rfl⟩ : j ∈ range em := hemr.symm ▸ hjμ
    rw [comp_apply, hup k] at hj
    obtain ⟨v, hv⟩ := hj
    exact hz (Or.inl (mem_iUnion.2 ⟨k, (v, lensHeight v), abs_lensHeight_lt v, hv⟩))

/-- A class has one multiplicity at the two basepoints. -/
theorem isClassMultiplicity_zPoint_iff
    {x y : ↥(torus (range ∘ F.winding a b) ∩ torus (range ∘ F.core))}
    (φ : WhitneyClass (torus (range ∘ F.winding a b)) (torus (range ∘ F.core))
      (x : SymmetricProductSpace S d) y) (n : ℤ) :
    IsClassMultiplicity (range ∘ F.winding a b) (range ∘ F.core) F.zPoint φ n ↔
      IsClassMultiplicity (range ∘ F.winding a b) (range ∘ F.core) F.wPoint φ n := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hz := notMem_winding_core F a b (r := 1 / 4) (by norm_num) (by norm_num)
  have hw := notMem_winding_core F a b (r := -(1 / 4)) (by norm_num) (by norm_num)
  have he : f F.zPoint = f F.wPoint := hf.eq_of_mem_connectedComponentIn
    (F.isCurveFamily_winding a b).isClosed_range F.isCurveFamily_core.isClosed_range hw
    (zPoint_mem_thetaRegion F a b)
  exact (hf _ hz n).trans (he ▸ (hf _ hw n).symm)

/-- **One complex of the winding family and the cores**: it does not see which of the two
basepoints is used. -/
theorem blockedDifferential_tripleZ_theta
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ F.winding a b)) (torus (range ∘ F.core)))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    blockedDifferential (D := (F.tripleZ a b).pair 1 2 (by decide)) ∅ o J =
      blockedDifferential (D := (F.tripleW a b).pair 1 2 (by decide)) ∅ o J := by
  refine congrArg (linearCombination ℤ) (funext fun x => finsum_congr fun y => ?_)
  refine congrArg (fun P => single y (o.signedCount J x y P)) (funext fun φ => propext ?_)
  refine and_congr Iff.rfl (and_congr ?_ ⟨fun _ _ h => absurd h (Finset.notMem_empty _),
    fun _ _ h => absurd h (Finset.notMem_empty _)⟩)
  exact forall_congr' fun _ => forall_congr' fun n => iff_congr
    (isClassMultiplicity_zPoint_iff F a b φ n) Iff.rfl

/-- **The distinguished point is a signed cycle** of some system, at both basepoints, at generic
paths near the complex structure. -/
theorem exists_thetaSystems (Δ : MultiAnalyticData (F.tripleW a b)) :
    ∃ O ∈ 𝓝 (complexStructurePath (d := d) (SymmetricProductSpace S d)),
      ∃ P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Prop,
        (Δ.pairData 1 2 (by decide)).HoldsForGenericPath P ∧
        ∀ J ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J → P J →
          ∃ o : CoherentOrientation
              {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
                (Δ.pairData 1 2 (by decide)).IsPath K}
              (torus (range ∘ F.winding a b)) (torus (range ∘ F.core)),
            blockedDifferential (D := (F.tripleW a b).pair 1 2 (by decide)) ∅ o J
                (single ⟨F.theta a b, F.theta_mem a b⟩ 1) = 0 ∧
              blockedDifferential (D := (F.tripleZ a b).pair 1 2 (by decide)) ∅ o J
                (single ⟨F.theta a b, F.theta_mem a b⟩ 1) = 0 := by
  obtain ⟨n, T, hq, hq', hn, hchoice⟩ := exists_windingLensTable F a b (t := -(1 / 4))
    (by norm_num) (by norm_num)
  obtain ⟨O, hO, P, hP, h⟩ := exists_system_lensCycle (T := T) Sum.inl_injective hq
    (fun c hc => by rcases c with c | ⟨⟩; exacts [absurd ⟨c, rfl⟩ hc, hq']) rfl
    (fun x => (hchoice x).1) (fun ⟨i⟩ => hn (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
    (Δ.pairData 1 2 (by decide)) ⟨F.theta a b, F.theta_mem a b⟩
  refine ⟨O, hO, P, hP, fun J hJO hJ hPJ => ?_⟩
  obtain ⟨o, ho⟩ := h J hJO hJ hPJ
  exact ⟨o, ho, (LinearMap.congr_fun (blockedDifferential_tripleZ_theta F a b o J) _).trans ho⟩

/-- **The generators of the winding family and the cores are joined.** -/
theorem nonempty_whitneyClass_winding_core
    (y y' : ↥(torus (range ∘ F.winding a b) ∩ torus (range ∘ F.core))) :
    Nonempty (WhitneyClass (torus (range ∘ F.winding a b)) (torus (range ∘ F.core))
      (y : SymmetricProductSpace S d) y') := by
  obtain ⟨n, T, hq, hq', hn, hchoice⟩ := exists_windingLensTable F a b (t := -(1 / 4))
    (by norm_num) (by norm_num)
  refine nonempty_whitneyClass_lensTable (T := T) hq (fun c hc => ?_)
    (fun ⟨i⟩ => hn (lt_of_le_of_lt (Nat.zero_le _) i.isLt)) (hchoice y).1 (hchoice y').1
    fun c hc => ?_
  all_goals rcases c with c | ⟨⟩
  exacts [absurd ⟨c, rfl⟩ hc, hq', absurd ⟨c, rfl⟩ hc, (hchoice y).2.trans (hchoice y').2.symm]

end FurtherProofs.DInvariant.FarFloer.LensSpace

end
