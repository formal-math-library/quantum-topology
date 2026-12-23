/-
The counts of a joining family that is regular in low index commute with the differentials.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.Ends

/-!
# Counts of joining families

Let a family join two paths and let all three be regular in low index on a set of generators that is
closed under classes of discs and has a domain antichain.  The solutions of index zero from a
generator of the set to another one are finitely many for each multiplicity at the basepoint, and
their numbers modulo two commute with the counts of discs of the two paths.  A solution without
multiplicities is constant, so the numbers are triangular: only the constant solution goes from a
generator to itself, and all others lower a weight.

## Main results

* `FurtherTheory.FloerNaturality.IsLowRegularJoining.convolve_comm`: the chain map identity.
* `FurtherTheory.FloerNaturality.IsLowRegularJoining.pointCount_self_zero`: the diagonal.
* `FurtherTheory.FloerNaturality.IsLowRegularJoining.exists_weight_lt`: the weight.
* `FurtherTheory.FloerNaturality.IsLowRegularJoining.hasFiniteSupport_pointCount`: finitely many
  solutions in all, with a strong domain antichain.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality.IsLowRegularJoining

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  (H : IsLowRegularJoining A p S K J₀ J₁ T)

include H

/-- A solution whose domain vanishes off the circles is constant. -/
theorem eq_const_of_domain_eq_zero {x y : D.Generator} {φ : Cls D.lower D.upper x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ familyPoints K x y φ) {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf0 : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0) :
    y = x ∧ u = ContinuousMap.const _ x.1 := by
  obtain ⟨N, e, Tg⟩ := A.exists_isStripTarget
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hoff := A.mem_offCurves_of_range_eq hw
  obtain ⟨C₀, hC₀⟩ := Continuation.exists_dirichletIntegral_le_mul A H.joins H.isPath Tg.contMDiff
  have h0 := hC₀ x y φ u hu 0 fun z hz a ha => by
    obtain ⟨i, rfl⟩ : z ∈ range w := hw.symm ▸ hz
    exact ((hf _ (hoff i) a).1 ha).trans_le (hf0 _ (hoff i)).le
  have hsol := Continuation.isStripSolution_stripForm A H.joins H.isPath hu
  have hc : ContDiffOn ℝ 1 (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    ((Tg.contMDiff.comp_contMDiffOn hsol.contMDiffOn).mono (by simp)).contDiffOn.of_le (by simp)
  have hconst := TR.eq_const_of_eqOn_openStrip (fun q hq => Tg.isClosedEmbedding.injective
    (eqOn_const_of_dirichletIntegral_eq_zero hc (by simpa using h0) q
      ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩ (0, 0) ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩))
  obtain ⟨-, hW, -⟩ := hu
  have hx : ∀ z, u z = x.1 := fun z => (hconst z).trans <|
    (hconst StripPath.bottomPoint).symm.trans (hW.1 StripPath.bottomPoint rfl)
  exact ⟨Subtype.ext ((hW.2.1 StripPath.topPoint rfl).symm.trans (hx _)), ContinuousMap.ext hx⟩

/-- The numbers of solutions vanish for negative multiplicities. -/
theorem pointCount_of_neg (m : Fin D.k) {x : D.Generator} (y : D.Generator) {n : ℤ} (hn : n < 0) :
    DiscLevels.pointCount (familyPoints K) (D.w m) x y n = 0 := by
  have : IsEmpty (DiscLevels.Counted (A := Point (familyPoints K)) (fun _ _ t => t.1.1)
      (D.w m) x y n) :=
    ⟨fun t => absurd (nonneg_familyPoints A H.isPath ⟨_, t.1.2.2⟩ (D.w_notMem m) t.2) (not_le.2 hn)⟩
  simp [DiscLevels.pointCount]

variable (hk : D.k = 1) (m : Fin D.k)

include hk

/-- Let no class of index zero from a generator of the set to itself have a non-negative domain with
multiplicities in `N` at the basepoint, unless it vanishes.  Then the solutions of multiplicity in
`N` between generators of the set are constant or lower a weight. -/
theorem exists_weight_lt (N : AddSubmonoid ℤ)
    (hN : ∀ x ∈ S, ∀ (φ : Cls D.lower D.upper x x) (f : D.Surface → ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → (∀ i, f (D.w i) ∈ N) →
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) →
        ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0) :
    ∃ wt : S → Set S, ∀ (x y : S), ∀ n ∈ N,
      DiscLevels.pointCount (familyPoints K) (D.w m) x.1 y.1 n ≠ 0 →
        (y = x ∧ n = 0) ∨ wt y < wt x := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  set R := offCurves (range ∘ D.lower) (range ∘ D.upper)
  let Below : S → S → Prop := fun x y => ∃ (φ : Cls D.lower D.upper x.1 y.1) (f : D.Surface → ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧ (∀ i, f (D.w i) ∈ N) ∧
      (∀ q ∈ R, 0 ≤ f q) ∧ ∃ q ∈ R, f q ≠ 0
  have htrans : ∀ x y z, Below x y → Below y z → Below x z := by
    rintro x y z ⟨φ, f, hφ, hf, hfw, hf0, hf1⟩ ⟨ψ, g, hψ, hg, hgw, hg0, -⟩
    obtain ⟨h0, h1⟩ := PointedDiagram.nonneg_ne_zero_add hf0 hf1 hg0
    exact ⟨juxtapose φ ψ, f + g, (isMaslovIndex_juxtapose D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses x.1.2 y.1.2 z.1.2 hφ hψ _).2 (add_zero 0).symm,
      isDomain_juxtapose x.1.2 y.1.2 z.1.2 hf hg, fun i => N.add_mem (hfw i) (hgw i), h0, h1⟩
  have hirrefl : ∀ x, ¬ Below x x := fun x ⟨φ, f, hφ, hf, hfw, hf0, q, hq, hne⟩ =>
    hne (hN x.1 x.2 φ f hφ hf hfw hf0 q hq)
  refine ⟨fun x => {z | z = x ∨ Below x z}, fun x y n hn hne => ?_⟩
  obtain ⟨⟨⟨⟨φ, hμ⟩, u, hu⟩, hφ⟩⟩ := (Nat.card_ne_zero.1 fun h =>
    hne (by rw [DiscLevels.pointCount, h, Nat.cast_zero])).1
  obtain ⟨f, hf, hf0⟩ := Continuation.exists_nonneg_isDomain A H.isPath hu
  have hfn : n = f (D.w m) := (hf _ (D.w_notMem m) n).1 hφ
  by_cases h : ∃ q ∈ R, f q ≠ 0
  · have hxy : Below x y :=
      ⟨φ, f, hμ, hf, fun i => by rw [Subsingleton.elim i m, ← hfn]; exact hn, hf0, h⟩
    refine Or.inr (lt_of_le_not_ge (fun z hz => Or.inr ?_) fun h => ?_)
    · rcases hz with rfl | hz
      exacts [hxy, htrans x y z hxy hz]
    · rcases h (Or.inl rfl : x ∈ {z | z = x ∨ Below x z}) with rfl | hyx
      exacts [hirrefl x hxy, hirrefl x (htrans x y x hxy hyx)]
  · push Not at h
    exact Or.inl ⟨Subtype.ext (H.eq_const_of_domain_eq_zero hu hf h).1,
      hfn.trans (h _ (D.w_notMem m))⟩

/-- **The diagonal.**  With a domain antichain the constant is the only solution of index zero and
multiplicity zero from a generator of the set to itself. -/
theorem pointCount_self_zero (hanti : FlavourLevels.HasDomainAntichain D S) {x : D.Generator}
    (hx : x ∈ S) : DiscLevels.pointCount (familyPoints K) (D.w m) x x 0 = 1 := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  set c : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    ContinuousMap.const _ x.1
  have hc : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1 c :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩
  set ι : Cls D.lower D.upper x x := Quot.mk _ ⟨c, hc⟩
  have hι : (WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _) = ι :=
    (Equiv.symm_apply_eq _).2 rfl
  have hι0 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ι 0 :=
    hι ▸ MaslovSplice.maslovIndex_refl D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2
  have hιm : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) ι 0 :=
    hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff
      (notMem_of_mem_offCurves (D.w_notMem m)).1 x.2 rfl
  have hev : ∀ z ∈ ball (0 : ℂ) 1, diskExtension c z = x.1 := fun z hz => by
    simp [c, diskExtension, dif_pos (ball_subset_closedBall hz)]
  have hcmem : c ∈ familyPoints K x x ι := by
    refine ⟨H.joins.isAlmostComplexFamily, hc, rfl, contMDiffOn_const.congr hev, fun z hz => ?_⟩
    rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hev).mfderiv_eq, mfderiv_const]
    exact (map_zero (K (stripTime z) (stripCoordinate z) (diskExtension c z))).symm
  have hone : Nat.card (DiscLevels.Counted (A := Point (familyPoints K)) (fun _ _ t => t.1.1)
      (D.w m) x x 0) = 1 := by
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨⟨⟨ι, hι0⟩, c, hcmem⟩, hιm⟩, ?_⟩
    rintro ⟨⟨⟨φ, hφ⟩, u, hu⟩, hn⟩
    obtain ⟨f, hf, hf0⟩ := Continuation.exists_nonneg_isDomain A H.isPath hu
    obtain rfl : u = c := (H.eq_const_of_domain_eq_zero hu hf (hanti.eq_zero x hx φ f hφ hf
      (fun i => by
        rw [Subsingleton.elim i m, ← (hf _ (D.w_notMem m) 0).1 hn]
        exact zero_mem _) hf0)).2
    obtain ⟨-, _, hφ', -⟩ := id hu
    obtain rfl : φ = ι := hφ'.symm
    rfl
  rw [DiscLevels.pointCount, hone, Nat.cast_one]

variable (hp : 2 < p) (hp' : p ≠ ⊤) (hS : FlavourLevels.IsClassClosed D S)

include hp hp' hS

/-- The solutions from the generators of the set have the properties of the points of a chain map:
finitely many of each multiplicity, none negative, and an even number of broken pairs. -/
theorem mapInputs (hanti : FlavourLevels.HasDomainAntichain D S) :
    DiscLevels.MapInputs D.lower D.upper (D.w m) J₀ J₁
      (fun x y φ => {u ∈ familyPoints K x y φ | x ∈ S}) S where
  finite x hx y hy n := by
    obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
    have hoff := A.mem_offCurves_of_range_eq hw
    have : Finite {t : Point (familyPoints K) x y // IsClassMultiplicity (range ∘ D.lower)
        (range ∘ D.upper) (D.w m) t.1.1 n} :=
      DiscLevels.finite_of_exponent_antichain (fun t => exponent D.lower D.upper w t.1.1)
        (H.finite_points hp hp' hk (fun a ha b h => (hS a b h).1 ha) hw hx y) _
        fun t t' ht ht' => A.exponent_eq_of_le hk m hw hanti hx hy t.1.2 t'.1.2
          (fun i r hr => nonneg_familyPoints A H.isPath ⟨_, t.2.2⟩ (hoff i) hr)
          (fun i r hr => nonneg_familyPoints A H.isPath ⟨_, t'.2.2⟩ (hoff i) hr) ht ht'
    let e : Point (familyPoints K) x y ≃
        Point (fun x y φ => {u ∈ familyPoints K x y φ | x ∈ S}) x y :=
      Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun _ => (and_iff_left hx).symm
    exact Finite.of_equiv _ (e.subtypeEquiv fun t => (Iff.rfl :
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n ↔ _))
  nonneg _ _ _ hne _ hn :=
    nonneg_familyPoints A H.isPath (hne.mono fun _ h => h.1) (D.w_notMem m) hn
  ends x v χ hχ := by
    by_cases hx : x ∈ S
    · rw [← H.natCard_ends_eq_zero (fun a ha b h => (hS a b h).1 ha) hp hp' hk hx v χ hχ]
      exact congrArg Nat.cast (Nat.card_congr (Equiv.sumCongr
        (Equiv.sigmaCongrRight fun y => Equiv.sigmaCongrRight fun φ =>
          Equiv.sigmaCongrRight fun _ => Equiv.prodCongrRight fun _ =>
            Equiv.subtypeEquivRight fun _ => and_iff_left ((hS x y ⟨φ.1⟩).1 hx))
        (Equiv.sigmaCongrRight fun _ => Equiv.sigmaCongrRight fun _ =>
          Equiv.sigmaCongrRight fun _ => Equiv.prodCongrLeft fun _ =>
            Equiv.subtypeEquivRight fun _ => and_iff_left hx)))
    · refine Eq.trans (congrArg Nat.cast (Nat.card_eq_zero.2 (.inl ⟨?_⟩))) Nat.cast_zero
      rintro (⟨y, φ, ψ, -, u⟩ | ⟨y, φ, ψ, u, -⟩)
      exacts [hx ((hS x y ⟨φ.1⟩).2 u.2.2), hx u.2.2]

/-- **The numbers of solutions commute with the counts of discs** of the two paths, on a set with a
domain antichain. -/
theorem convolve_comm (hanti : FlavourLevels.HasDomainAntichain D S) :
    FlavourLevels.convolve
        (fun a b : S => DiscLevels.pointCount (familyPoints K) (D.w m) a.1 b.1)
        (FlavourLevels.setCount D m J₁ S) =
      FlavourLevels.convolve (FlavourLevels.setCount D m J₀ S)
        fun a b : S => DiscLevels.pointCount (familyPoints K) (D.w m) a.1 b.1 := by
  have := D.finite_generator
  have : Finite S := Subtype.finite
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hclosed : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S :=
    fun a ha b h => (hS a b h).1 ha
  have hnn : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
        (Orbits D.lower D.upper J φ).Nonempty → ∀ n,
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n → 0 ≤ n := by
    rintro J hJ x y φ ⟨-, u, hu, rfl⟩ n hn
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem m) hn
  have hF : (fun a b : S => DiscLevels.pointCount (familyPoints K) (D.w m) a.1 b.1) =
      fun a b : S => DiscLevels.pointCount (fun x y φ => {u ∈ familyPoints K x y φ | x ∈ S})
        (D.w m) a.1 b.1 := funext fun a => funext fun b => funext fun n =>
    congrArg Nat.cast (Nat.card_congr ((Equiv.sigmaCongrRight fun _ =>
      Equiv.subtypeEquivRight fun _ => (and_iff_left a.2).symm).subtypeEquiv fun _ => Iff.rfl))
  rw [hF]
  exact funext fun x => funext fun y => funext fun n =>
    ((H.mapInputs hk m hp hp' hS hanti).convolve_comm D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses (D.w_notMem m) (fun a b ha h => hclosed a ha b h)
      (fun a ha b hb r => H.bot.finite_levelDisc hp hp' H.isPath_bot hk hclosed hw hanti m ha hb r)
      (fun a ha b hb r => H.top.finite_levelDisc hp hp' H.isPath_top hk hclosed hw hanti m ha hb r)
      (hnn H.isPath_bot) (hnn H.isPath_top) x y n).symm

/-- **The numbers of solutions have finite support** on a set with a strong domain antichain. -/
theorem hasFiniteSupport_pointCount (hanti : FlavourLevels.HasStrongDomainAntichain D S) :
    FlavourLevels.HasFiniteSupport
      fun a b : S => DiscLevels.pointCount (familyPoints K) (D.w m) a.1 b.1 where
  neg _ y _ hn := H.pointCount_of_neg m y.1 hn
  finite x y := by
    obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
    have hoff := A.mem_offCurves_of_range_eq hw
    have : Finite {t : Point (familyPoints K) x.1 y.1 // True} :=
      DiscLevels.finite_of_exponent_antichain (T := Point (familyPoints K) x.1 y.1)
        (fun t => exponent D.lower D.upper w t.1.1)
        (H.finite_points hp hp' hk (fun a ha b h => (hS a b h).1 ha) hw x.2 y.1) (fun _ => True)
        fun t t' _ _ => A.exponent_eq_of_le_of_strong hw hanti x.2 y.2 t.1.2 t'.1.2
          (fun i r hr => nonneg_familyPoints A H.isPath ⟨_, t.2.2⟩ (hoff i) hr)
          (fun i r hr => nonneg_familyPoints A H.isPath ⟨_, t'.2.2⟩ (hoff i) hr)
    have : Finite (Point (familyPoints K) x.1 y.1) :=
      Finite.of_equiv _ (Equiv.subtypeUnivEquiv fun _ => trivial)
    refine (DiscLevels.finite_setOf_exists_isClassMultiplicity
      (fun t : Point (familyPoints K) x.1 y.1 => t.1.1) (D.w_notMem m)).subset fun n hn => ?_
    obtain ⟨⟨t, ht⟩⟩ := (Nat.card_ne_zero.1 fun h => hn (by
      rw [DiscLevels.pointCount, h, Nat.cast_zero])).1
    exact ⟨t, ht⟩

end FurtherTheory.FloerNaturality.IsLowRegularJoining
