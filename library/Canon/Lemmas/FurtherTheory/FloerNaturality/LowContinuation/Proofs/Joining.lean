/-
Families that join two paths and are regular in low index on a set of generators.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Gradient
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.FamilyPoints

/-!
# Joining families that are regular in low index

On a diagram with one basepoint let a set of generators be closed under classes of discs.  A family
of paths of the data joins two paths whose non-constant discs of index at most one between these
generators are regular, and so are its own solutions.  Then solutions have index at least zero and
those of index zero or one have charts.  A bubble takes at least two from the index, so the
solutions of one domain and index at most one are bounded, and those of index zero are finitely many
for each exponent at the marked points.  Nothing is asked of other generators.

## Main definition

* `FurtherTheory.FloerNaturality.IsLowRegularJoining A p S K J₀ J₁ T`: the setting.

## Main results

* `FurtherTheory.FloerNaturality.IsLowRegularJoining.exists_isBoundedSolution`: the bounds.
* `FurtherTheory.FloerNaturality.IsLowRegularJoining.finite_points`: finitely many solutions of
  index zero of each exponent.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Function Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis.Continuation (IsPathJoining IsRegularMember pointFamily IsBoundedSolution
  finite_of_zero_dimensional)

variable {D : PointedDiagram}

/-- The paths `K t` of the data join `J₀` to `J₁`, from time `-T` to time `T`.  Both paths and the
family are regular in low index on `S`: non-constant solutions between generators in `S` whose class
has index at most one are regular. -/
structure IsLowRegularJoining (A : AnalyticData D) (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set D.Generator)
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (T : ℝ) :
    Prop where
  joins : IsPathJoining K J₀ J₁ T
  isPath : ∀ t, A.IsPath (K t)
  bot : IsLowRegular p S J₀
  top : IsLowRegular p S J₁
  members : ∀ x ∈ S, ∀ y ∈ S, ∀ (φ : Cls D.lower D.upper x y) (μ : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
    ∀ u ∈ familyPoints K x y φ, (∃ z z', u z ≠ u z') →
      IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u

/-- In a set of generators that is closed under classes of discs a chain of classes stays. -/
theorem mem_of_chain {S : Set D.Generator}
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S) {m : ℕ}
    {q : Fin (m + 1) → D.Generator}
    (ψ : ∀ i : Fin m, Cls D.lower D.upper (q i.castSucc) (q i.succ)) (h : q 0 ∈ S) (j) :
    q j ∈ S := by
  induction j using Fin.induction with
  | zero => exact h
  | succ j hj => exact hS _ hj _ ⟨ψ j⟩

namespace IsLowRegularJoining

variable {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  (H : IsLowRegularJoining A p S K J₀ J₁ T)

include H

/-- The first path is a path of the data. -/
theorem isPath_bot : A.IsPath J₀ := H.joins.eq_bot (-T) le_rfl ▸ H.isPath (-T)

/-- The second path is a path of the data. -/
theorem isPath_top : A.IsPath J₁ := H.joins.eq_top T le_rfl ▸ H.isPath T

variable (hp : 2 < p) (hp' : p ≠ ⊤)

include hp hp'

/-- All solutions of index at most one between generators of the set are regular, also the constant
ones. -/
theorem isRegularMember {x y : D.Generator} (hx : x ∈ S) (hy : y ∈ S)
    {φ : Cls D.lower D.upper x y} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) (hμ1 : μ ≤ 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ familyPoints K x y φ) :
    IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u :=
  Continuation.isRegularMember_of_nonconstant
    (Continuation.isRegularMember_const A.toNearlySymmetricData hp hp' H.joins H.isPath x) hu
    (H.members x hx y hy φ μ hμ hμ1 u hu)

/-- Solutions between generators of the set have index at least zero. -/
theorem zero_le_index {x y : D.Generator} (hx : x ∈ S) (hy : y ∈ S)
    {φ : Cls D.lower D.upper x y} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ familyPoints K x y φ) : 0 ≤ μ := by
  by_contra hlt
  have hr := H.isRegularMember hp hp' hx hy hμ (by omega) hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id hr
  have hs := Continuation.surjective_fderiv_equation_of_isRegularMember H.joins H.isPath hp hp' hu
    hr hc hξ
  have := (Continuation.finrank_ker_of_surjective H.joins H.isPath hp hp' hu hc hξ hs hμ).2
  omega

/-- The solutions of a class of index `n`, zero or one, have charts in dimension `n`. -/
theorem exists_chart {x y : D.Generator} (hx : x ∈ S) (hy : y ∈ S) {φ : Cls D.lower D.upper x y}
    {n : ℕ} (hn : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ n) (hn1 : n ≤ 1)
    (u : familyPoints K x y φ) :
    ∃ e : OpenPartialHomeomorph (familyPoints K x y φ) (EuclideanSpace ℝ (Fin n)), u ∈ e.source :=
  Continuation.exists_chart_of_isRegularMember H.joins H.isPath hp hp' u
    (H.isRegularMember hp hp' hx hy hn (by exact_mod_cast hn1) u.2) fun _ _ _ _ _ _ hc _ hξ hs =>
      (Continuation.finrank_ker_of_surjective H.joins H.isPath hp hp' u.2 hc hξ hs hn).imp_right
        Nat.cast_inj.1

variable (hk : D.k = 1)
  (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)

include hk hS

/-- **Solutions of one domain and index at most one are bounded**, in the Dirichlet integral and
in all derivatives. -/
theorem exists_isBoundedSolution {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x y : D.Generator} (hx : x ∈ S) {ι : Type*} (i₁ : ι) {φ : ι → Cls D.lower D.upper x y}
    (hdom : ∀ i, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ a,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ i) a ↔
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ i₁) a)
    (hμ : ∀ i, ∃ μ ≤ 1, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ i) μ)
    {u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ i, u i ∈ familyPoints K x y (φ i)) :
    ∃ (B : ℝ) (C : ℕ → ℝ), 0 ≤ B ∧ ∀ i,
      IsBoundedSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e (pointFamily K) B C
        (stripForm (u i)) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨F, ⟨hfin, hoff, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hmarked : ∀ z ∈ A.marked, z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun z hz h => Set.disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])
  obtain ⟨L, hL⟩ := exists_natCast_bound hfin hoff (φ i₁)
  obtain ⟨C₀, hC₀⟩ := Continuation.exists_dirichletIntegral_le_mul A H.joins H.isPath Tg.contMDiff
  set B : ℝ := ((C₀ * L : ℝ≥0) : ℝ)
  have hdir : ∀ i, dirichletIntegral (e ∘ stripForm (u i)) univ ≤ ENNReal.ofReal B := fun i =>
    hC₀ x y (φ i) (u i) (hu i) L fun z hz a ha => hL z hz a ((hdom i z (hmarked z hz) a).1 ha)
  -- a bubble takes at least two from the index
  obtain ⟨G, hG⟩ : ∃ G : ℝ, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖fderivWithin ℝ (e ∘ stripForm (u i)) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G := by
    by_contra hcon
    push Not at hcon
    choose n P hP hbig using fun j : ℕ => hcon j
    have hm : (0 : ℕ) < D.k := by omega
    obtain ⟨U, V, hU, hV⟩ := D.exists_dual_circleMaps ⟨0, hm⟩
    obtain ⟨l, q, v, ψ, c, hp0, hp1, hv, hc, hsum⟩ :=
      Continuation.exists_bubbled_chain_domain A H.joins H.isPath Tg
      ⟨0, hm⟩ hU hV (fun j => hu (n j))
      (fun j q hq a => (hdom (n j) q hq a).trans (hdom (n 0) q hq a).symm) (fun j => hdir (n j))
      hP (tendsto_atTop_mono (fun j => (hbig j).le) tendsto_natCast_atTop_atTop)
    have hmem := mem_of_chain hS ψ (hp0 ▸ hx)
    choose ν hν _ using fun i => DiagramClasses.existsUnique_hasClassMaslovIndex
      D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (ψ i)
    have hnn : 0 ≤ ∑ i, ν i := Finset.sum_nonneg fun i _ => by
      rcases hv i with ⟨hm, hne⟩ | ⟨hm, hne⟩ | hm
      · exact zero_le_one.trans
          (H.bot.one_le hp hp' H.isPath_bot (hmem _) (hmem _) (hν i) hm hne)
      · exact zero_le_one.trans
          (H.top.one_le hp hp' H.isPath_top (hmem _) (hmem _) (hν i) hm hne)
      · exact H.zero_le_index hp hp' (hmem _) (hmem _) (hν i) hm
    obtain ⟨μ, hle, hμn⟩ := hμ (n 0)
    have he := D.index_eq_sum_add_of_chain hμn hp0 hp1 hν hsum
    rw [hk, Nat.cast_one, mul_one] at he
    omega
  have hfam : IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun _ : ι => pointFamily K) :=
    Continuation.translates_zero (K := K) (J₀ := J₀) (J₁ := J₁) ▸
      (Continuation.isStructureFamily_translates A H.joins H.isPath).comp fun _ : ι =>
        ((0 : ℝ) : EReal)
  have hsol : ∀ i, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (pointFamily K) univ (stripForm (u i)) := fun i =>
    Continuation.isStripSolution_stripForm A H.joins H.isPath (hu i)
  choose C hC using exists_deriv_bound_of_gradient_bound Tg hfam hsol isCompact_univ
    (fun _ _ _ => mem_univ _) hG
  exact ⟨B, C, NNReal.coe_nonneg _, fun i => ⟨hsol i, hdir i, fun k => hC k i⟩⟩

/-- **Compactness in index zero.**  A sequence of solutions of a class of index zero has a
convergent subsequence. -/
theorem exists_tendsto_subseq {x y : D.Generator} (hx : x ∈ S) {χ : Cls D.lower D.upper x y}
    (hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 0) (u : ℕ → familyPoints K x y χ) :
    ∃ (q : familyPoints K x y χ) (j : ℕ → ℕ), StrictMono j ∧ Tendsto (u ∘ j) atTop (𝓝 q) := by
  obtain ⟨N, e, Tg⟩ := A.toNearlySymmetricData.exists_isStripTarget
  obtain ⟨B, C, hB, hC⟩ := H.exists_isBoundedSolution hp hp' hk hS Tg hx 0 (φ := fun _ : ℕ => χ)
    (fun _ _ _ _ => Iff.rfl) (fun _ => ⟨0, zero_le_one, hχ⟩) fun n => (u n).2
  obtain ⟨σ, m, k, q, v, ψ, c, hσ, hp0, hpl, hck, hvk, hlo, hhi, hlim, hev⟩ :=
    Continuation.exists_subseq_chain_of_bounded A H.joins H.isPath Tg hB (φ := fun _ => χ)
      (fun n => (u n).2) hC
  subst hp0 hpl
  obtain ⟨n, hn⟩ := hev.exists
  obtain rfl := eq_of_heq hn
  have hmem := mem_of_chain hS ψ hx
  choose μ hμ _ using fun i => DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (ψ i)
  obtain ⟨ν, -, huniq⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (GLUA.juxtaposeChain (fun j => (q j).1) ψ)
  have hsum : (∑ i, μ i) = 0 := (huniq _ (GLUA.isMaslovIndex_juxtaposeChain
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (fun j => (q j).2) hμ)).trans
      (huniq 0 hχ).symm
  have hzero : 0 ≤ μ k := H.zero_le_index hp hp' (hmem _) (hmem _) (hμ k) hvk
  have hone : ∀ i ∈ Finset.univ.erase k, 1 ≤ μ i := fun i hi => by
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hik | hik
    · exact H.bot.one_le hp hp' H.isPath_bot (hmem _) (hmem _) (hμ i) (hlo i hik).1 (hlo i hik).2
    · exact H.top.one_le hp hp' H.isPath_top (hmem _) (hmem _) (hμ i) (hhi i hik).1 (hhi i hik).2
  have hcard : (m : ℤ) ≤ ∑ i ∈ Finset.univ.erase k, μ i := by
    simpa using Finset.card_nsmul_le_sum (Finset.univ.erase k) μ 1 hone
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum
  obtain rfl : m = 0 := by omega
  obtain rfl : k = 0 := Fin.fin_one_eq_zero k
  refine ⟨⟨v 0, hvk⟩, σ, hσ, tendsto_subtype_rng.2 ?_⟩
  refine (IsChainLimit.tendsto_translate Tg.isClosedEmbedding.isInducing hlim).congr fun n => ?_
  exact GLUB.eq_of_forall_stripPointIn fun s t => by
    rw [GLUB.translate_stripPointIn, hck n, add_zero]
    rfl

/-- A class of index zero from a generator of the set has finitely many solutions. -/
theorem finite_familyPoints {x y : D.Generator} (hx : x ∈ S) {χ : Cls D.lower D.upper x y}
    (hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 0) : (familyPoints K x y χ).Finite :=
  Set.finite_coe_iff.1 (finite_of_zero_dimensional
    (fun u => H.exists_chart hp hp' hx (hS x hx y ⟨χ⟩) (n := 0) hχ zero_le_one u)
    fun f => H.exists_tendsto_subseq hp hp' hk hS hx hχ f)

/-- **Finitely many solutions of one exponent.**  From a generator of the set there are finitely
many solutions of index zero with given multiplicities at the marked points. -/
theorem finite_points {l : ℕ} {w : Fin l → D.Surface} (hw : range w = A.marked) {x : D.Generator}
    (hx : x ∈ S) (y : D.Generator) (k : Fin l →₀ ℕ) :
    Finite {t : Point (familyPoints K) x y // exponent D.lower D.upper w t.1.1 = k} := by
  obtain ⟨N, e, Tg⟩ := A.toNearlySymmetricData.exists_isStripTarget
  set R := {φ : Cls D.lower D.upper x y | IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
    exponent D.lower D.upper w φ = k ∧ (familyPoints K x y φ).Nonempty}
  have hnonneg : ∀ φ : Cls D.lower D.upper x y, (familyPoints K x y φ).Nonempty →
      ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → 0 ≤ n :=
    fun φ hne i n hn => nonneg_familyPoints A H.isPath hne (A.mem_offCurves_of_range_eq hw i) hn
  have : Finite R := by
    refine (Set.not_infinite.1 fun hinf => ?_).to_subtype
    set g := hinf.natEmbedding _
    choose u hu using fun n => (g n).2.2.2
    have hdom : ∀ n, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ a,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (g n).1 a ↔
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (g 0).1 a := fun n =>
      A.multiplicity_congr_of_exponent hw (hnonneg _ ⟨_, hu n⟩) (hnonneg _ ⟨_, hu 0⟩)
        ((g n).2.2.1.trans (g 0).2.2.1.symm)
    obtain ⟨B, C, hB, hC⟩ := H.exists_isBoundedSolution hp hp' hk hS Tg hx 0 hdom
      (fun n => ⟨0, zero_le_one, (g n).2.1⟩) hu
    obtain ⟨σ, m, i, p, v, ψ, c, hσ, -, -, -, -, -, -, -, hev⟩ :=
      Continuation.exists_subseq_chain_of_bounded A H.joins H.isPath Tg hB hu hC
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
    have hg := g.injective
      (Subtype.ext (eq_of_heq ((hN₀ N₀ le_rfl).trans (hN₀ _ N₀.le_succ).symm)))
    exact (hσ N₀.lt_succ_self).ne hg
  have (φ : R) : Finite (familyPoints K x y φ.1) :=
    (H.finite_familyPoints hp hp' hk hS hx φ.2.1).to_subtype
  refine Finite.of_injective (β := Σ φ : R, familyPoints K x y φ.1)
    (fun q => ⟨⟨q.1.1.1, q.1.1.2, q.2, q.1.2.1, q.1.2.2⟩, q.1.2⟩) ?_
  rintro ⟨⟨⟨φ, hφ⟩, u⟩, hk⟩ ⟨⟨⟨φ', hφ'⟩, u'⟩, hk'⟩ he
  cases he
  rfl

end IsLowRegularJoining

end FurtherTheory.FloerNaturality
