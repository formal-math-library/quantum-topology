/-
Discs of index at most zero for a regular path scaled inside small squares are constant.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.MixedEnergy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.MixedCount
import Canon.Lemmas.FloerAnalysis.CPT.EnergyStrip
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Chain
import Canon.Lemmas.FloerAnalysis.TRI.EnergyBound

/-!
# No mixed discs of index at most zero

Let `J` be a path of an admissible based diagram that is regular for the classes of index at most
zero avoiding the basepoints, and let discs of such classes solve the equation of `J` scaled
towards the complex structure, the scaling differing from the identity only inside boundedly many
squares of the strip whose sides tend to zero.  Their energy is bounded, so
off the squares they converge to a chain of discs of `J`; near the marked points the structure is
the complex one also inside the squares, so the chain has at most their multiplicities, and by
admissibility exactly their domain.  Every link has index at least one, so there is no link, and
eventually the discs are constant.

## Main results

* `FloerTheory.BorderedUniqueness.exists_disc_of_strip_of_regular`: the discs of the links.
* `FloerTheory.BorderedUniqueness.eventually_forall_eq_of_scaled_offSquares`: the statement.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Topology
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FarFloer.Based
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {D : BasedDiagram} (A : AnalyticData D)
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {W : Type*} [NormedAddCommGroup W]
  {e : SymmetricProductSpace D.Surface D.d → W}

/-- A non-constant solution on the strip with ends at generators is the strip form of a disc; if
the discs of index at most zero avoiding the basepoints are regular and this one avoids them, its
index is at least one. -/
theorem exists_disc_of_strip_of_regular (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J)
    (hreg : ∀ (x y : D.Generator)
      (ψ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1) (μ : ℤ), μ ≤ 0 →
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 ψ,
        (∃ z z', u z ≠ u z') →
          TR.IsRegularDisc p J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u)
    (he : Topology.IsInducing e) {g : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hg : IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => J z.1) univ g) {a b : D.Generator}
    (hbot : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (g z)) (e a.1) < ε)
    (htop : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (g z)) (e b.1) < ε)
    (hne : ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), g z ≠ a.1) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 b.1) (μ : ℤ)
      (f : D.Surface → ℤ),
      u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) a.1 b.1 φ ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z = g z) ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) ∧
      ((∀ m, f (D.w m) = 0) → 1 ≤ μ) := by
  obtain ⟨u, hu, hug⟩ := exists_whitneyDisk_of_strip he a.2 b.2
    (hg.contMDiffOn.continuousOn.mono fun z hz => ⟨mem_univ z, hz⟩)
    (fun t => hg.edge_zero t (mem_univ _)) (fun t => hg.edge_one t (mem_univ _)) hbot htop
  have hM : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) a.1 b.1 (Quot.mk _ ⟨u, hu⟩) :=
    ⟨hJ.1, hu, rfl, isHolomorphicDisk_of_strip (fun s hs => A.sq_apply_of_isPath hJ s hs) hug
      (hg.contMDiffOn.mono fun z hz => ⟨mem_univ z, prod_mono Ioo_subset_Icc_self subset_rfl hz⟩)
      fun z hz => hg.equation z ⟨mem_univ _, hz⟩⟩
  have hnc : ∃ z z', u z ≠ u z' := by
    obtain ⟨z, hz, hza⟩ := hne
    refine ⟨StripPath.stripPoint (z.2, ⟨z.1, hz.1⟩), StripPath.bottomPoint, ?_⟩
    rw [← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm,
      hu.1 StripPath.bottomPoint rfl]
    exact (hug z hz).trans_ne hza
  obtain ⟨F, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨f, hf, hf0⟩ := exists_nonneg_isDomain (fun k => (D.isClosed_circles k).1)
    (fun k => (D.isClosed_circles k).2) A.meetsEveryRegion hV hBV hJ.2.1 hM
  obtain ⟨μ, hμ⟩ := (TR.existsUnique_isMaslovIndex
    (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1)).exists
  refine ⟨u, _, μ, f, hM, hug, hμ, hf, fun q hq => hf0 q hq, fun hw => ?_⟩
  by_contra hlt
  have hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1) := fun m n =>
    (hf _ (D.w_notMem m) n).trans (by rw [hw m])
  obtain ⟨_, _, _, _, _, _, -, _, -, -, -, -, h1⟩ := Persistence.exists_regular_chart A
    (J₀ := ⟨J, hJ⟩) hp hp' (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A))
    (fun c c' v hv => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ hv.1 hv.2)
    hM hnc (hreg a b _ μ (by omega) hfree hμ u hM hnc) hμ
  exact hlt h1

/-- **Mixed discs of index at most zero are eventually constant.** -/
theorem eventually_forall_eq_of_scaled_offSquares (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : D.IsAdmissible) (hJ : A.IsPath J)
    (hreg : ∀ (x y : D.Generator)
      (ψ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1) (μ : ℤ), μ ≤ 0 →
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 ψ,
        (∃ z z', u z ≠ u z') →
          TR.IsRegularDisc p J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1}
    (hfree : ∀ n, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (φ n))
    (hμ : ∀ n μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) μ → μ ≤ 0)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hcls : ∀ n, ∃ h : IsWhitneyDisk (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 (u n),
      Quot.mk _ ⟨u n, h⟩ = φ n)
    (hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (u n))
    (hfin : ∀ (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q) n,
      energy G (ball 0 1) (diskExtension (u n)) ≠ ⊤)
    {c : ℕ → ℂ → ℝ} (hscaled : ∀ n, IsScaledDisc J (c n) (u n))
    {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hone : ∀ n, ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, δ n < dist q (Z n i)) →
      c n (stripMap (q.1 + q.2 * Complex.I)) = 1) :
    ∀ᶠ n in atTop, ∀ z, u n z = x.1 := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hcl : (∀ k, IsClosed ((range ∘ D.lower) k)) ∧ ∀ k, IsClosed ((range ∘ D.upper) k) :=
    ⟨fun k => (D.isClosed_circles k).1, fun k => (D.isClosed_circles k).2⟩
  obtain ⟨F, ⟨hBfin, hBoff, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hmarked : ∀ z ∈ A.marked, z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun z hz h => disjoint_left.1 hBoff hz (by rwa [iUnion_union_distrib])
  have hregion : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∃ z ∈ A.marked,
      z ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) q := fun q hq => by
    simp only [offCurves, curveUnion, ← iUnion_union_distrib] at hq ⊢
    exact A.meetsEveryRegion q hq
  choose hW hφ using hcls
  choose f hf using fun n => exists_isDomain (φ n)
  have hnn : ∀ n, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f n q := fun n q hq =>
    (hscaled n).nonneg A hJ (hW n) hq ((hφ n).symm ▸ (hf n q hq _).2 rfl)
  have hw0 : ∀ n m, f n (D.w m) = 0 := fun n m =>
    (hfree n m _).1 ((hf n _ (D.w_notMem m) _).2 rfl)
  by_contra hev
  obtain ⟨σ₀, hσ₀, hnc⟩ := extraction_of_frequently_atTop (not_eventually.1 hev)
  -- finitely many domains occur
  let R : Set (A.marked → ℤ) := range fun n z => f n z.1
  have : Finite R := by
    choose m hm using fun v : R => v.2
    refine finite_of_nonneg_domain hBfin ?_ A.meetsEveryRegion hD (fun v => f (m v))
      (fun v v' => ?_) (fun v z hz => hnn _ z (hmarked z hz)) fun v => ?_
    · rw [Manifold3.circleSet, Manifold3.circleSet, ← iUnion_union_distrib]
      exact hBoff
    · refine IsDomain.isPeriodicDomain_sub hcl.1 hcl.2 (hf (m v)) (hf (m v')) ?_
      rintro _ ⟨l, rfl⟩
      simp [hw0]
    · refine (finite_singleton v).subset fun v' hv' => Subtype.ext ?_
      rw [← hm v', ← hm v]
      exact funext fun z => hv' z.2
  obtain ⟨⟨-, m₀, rfl⟩, hinf⟩ := Finite.exists_infinite_fiber
    fun k : ℕ => (⟨fun z => f (σ₀ k) z.1, σ₀ k, rfl⟩ : R)
  obtain ⟨σ₁, hσ₁, hsame⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (infinite_coe_iff.1 hinf))
  set σ : ℕ → ℕ := σ₀ ∘ σ₁
  have hσ : StrictMono σ := hσ₀.comp hσ₁
  set g := f m₀
  have hfg : ∀ k, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f (σ k) q = g q :=
    fun k q hq => by
      obtain ⟨z, hz, hzq⟩ := hregion q hq
      exact ((hf (σ k)).eq_of_mem_connectedComponentIn hcl.1 hcl.2 hq hzq).symm.trans
        ((congrFun (congrArg Subtype.val (hsame k)) ⟨z, hz⟩).trans
          ((hf m₀).eq_of_mem_connectedComponentIn hcl.1 hcl.2 hq hzq))
  -- the energy is bounded
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨C, hC⟩ := exists_energy_le_of_isScaledDisc A G hJ
  have henergy : ∀ k, ∀ M : ℕ, (∀ z ∈ A.marked, g z ≤ (M : ℤ)) →
      energy G (ball 0 1) (diskExtension (u (σ k))) ≤ C * M := fun k M hM => by
    refine hC _ _ (hscaled (σ k)) _ _ (hW _) (hfin G _) M fun z hz l hl => ?_
    rw [hφ (σ k)] at hl
    rw [(hf (σ k) z (hmarked z hz) l).1 hl, hfg k z (hmarked z hz)]
    exact hM z hz
  have := hBfin.to_subtype
  obtain ⟨M, hM⟩ := (finite_range fun z : A.marked => (g z.1).toNat).bddAbove
  have hgM : ∀ z ∈ A.marked, g z ≤ (M : ℤ) := fun z hz =>
    (Int.self_le_toNat _).trans (Int.ofNat_le.2 (hM ⟨⟨z, hz⟩, rfl⟩))
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨K, hK⟩ := exists_forall_dirichletIntegral_stripForm_le G T.contMDiff
    (isCompact_univ : IsCompact (univ : Set (SymmetricProductSpace D.Surface D.d)))
  have hdir : ∀ k, dirichletIntegral (e ∘ stripForm (u (σ k))) univ ≤
      ENNReal.ofReal ((K * (C * M) : ℝ≥0) : ℝ) := fun k => by
    refine (hK (u (σ k)) (diskExtension (u (σ k))) (fun _ _ => rfl) (mapsTo_univ _ _) fun z hz =>
      (((hscaled (σ k)).contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt).trans ?_
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
    gcongr
    exact henergy k M hgM
  -- solutions off slightly larger squares
  set Z' : ℕ → ι → ℝ × ℝ := fun k => Z (σ k)
  set δ' : ℕ → ℝ := fun k => δ (σ k) + ((k : ℝ) + 1)⁻¹
  have hδ' : Tendsto δ' atTop (𝓝 0) := by
    simpa using (hδ.comp hσ.tendsto_atTop).add
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
        tendsto_natCast_atTop_atTop))
  set O : ℕ → Set (ℝ × ℝ) := fun k => (⋃ i, closedBall (Z' k i) (δ (σ k)))ᶜ
  have hO : ∀ k, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z' k i) (δ' k)) ⊆ O k := fun k z hz h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    refine hz.2 (mem_iUnion.2 ⟨i, mem_ball.2 ((mem_closedBall.1 hi).trans_lt ?_)⟩)
    simp only [δ']
    linarith [inv_pos.2 (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  set v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d := fun k => stripForm (u (σ k))
  have hv : ∀ k, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => J z.1) (O k) (v k) := fun k =>
    ⟨(isClosed_iUnion_of_finite fun i => isClosed_closedBall).isOpen_compl,
      (TR.contMDiffOn_stripForm_of_smooth (hsm (σ k))).mono inter_subset_right,
      fun q hq => (hscaled (σ k)).stripForm_equation A hJ hq.2.1 (hone (σ k) q hq.2 fun i =>
        not_le.1 fun h => hq.1 (mem_iUnion.2 ⟨i, mem_closedBall.2 h⟩)),
      fun t _ => StripDisc.stripForm_mem_of_zero (hW (σ k)) t,
      fun t _ => StripDisc.stripForm_mem_of_one (hW (σ k)) t⟩
  have hbot : ∀ k, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (e (v k z)) (e x.1) < ε := fun k ε hε => by
    obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot (hW (σ k))
      (T.isClosedEmbedding.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (e x.1) hε))
    refine ⟨R, fun z hz => ?_⟩
    have := hR (x := (z.1, -z.2)) ⟨hz.1, by simpa [le_neg] using hz.2⟩
    simpa [v] using this
  have htop : ∀ k, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (e (v k z)) (e y.1) < ε := fun k ε hε => by
    obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top (hW (σ k))
      (T.isClosedEmbedding.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (e y.1) hε))
    exact ⟨R, fun z hz => by simpa [v] using hR (x := z) hz⟩
  -- the chain
  obtain ⟨ψ, m, cc, B', w, P, hψ, hgap, hwin, hP, hP0, hP1, hchain⟩ :=
    T.exists_chain_on_domains (A.isStructureFamily_const hJ Unit)
      (fun i a => ⟨(), by funext z; simp⟩)
      (fun r => ⟨id, (), strictMono_id, fun q z hz z' hz' => A.tendsto_chartCoeff hJ q hz hz'⟩)
      hδ' (r := fun _ => ()) hO hv (A := ((K * (C * M) : ℝ≥0) : ℝ))
      (fun k => le_trans (lintegral_mono_set sdiff_subset) (hdir k))
      (x := fun _ => x.1) (y := fun _ => y.1) (fun _ => ⟨x.2.2, x.2.1⟩) (fun _ => ⟨y.2.2, y.2.1⟩)
      hbot htop
  set gen : Fin (m + 1) → D.Generator := fun i => ⟨P i, (hP i).2, (hP i).1⟩
  choose U Φ ν h hUM hUw hν hh hh0 hh1 using fun j => exists_disc_of_strip_of_regular A hp hp' hJ
    hreg T.isClosedEmbedding.isEmbedding.isInducing (hwin j).1.choose_spec
    (a := gen j.castSucc) (b := gen j.succ) (hchain j).1 (hchain j).2.1 (hchain j).2.2
  have hle : ∀ z ∈ A.marked, ∑ j, h j z ≤ g z := fun z hz => by
    obtain ⟨W₁, hW₁, hzW₁, hW₁V⟩ := exists_isOpen_forall_mk_mem A hz
    have := ChartedSpace.locallyConnectedSpace ℂ D.Surface
    have hoffo : IsOpen (offCurves (range ∘ D.lower) (range ∘ D.upper)) :=
      isOpen_offCurves hcl.1 hcl.2
    lift g z to ℕ using ((hfg 0 z (hmarked z hz)).symm ▸ hnn _ z (hmarked z hz)) with k hk
    refine sum_multiplicity_le_of_crossings A hJ T.isClosedEmbedding.isEmbedding.isInducing
      (hW₁.inter hoffo.connectedComponentIn) ⟨z, hzW₁, mem_connectedComponentIn (hmarked z hz)⟩
      inter_subset_right (fun q hq => hW₁V q hq.1) (Z := fun n => Z' (ψ n))
      (δ := fun n => δ' (ψ n)) (v := fun n => v (ψ n)) (fun n => hO (ψ n)) (fun n => hv (ψ n))
      (fun q hq => Eventually.of_forall fun n => ?_) hgap
      (fun j => ⟨(hwin j).1.choose_spec, (hwin j).2.2.1, (hwin j).2.2.2⟩) hUM hUw
      fun j => (hh j z (hmarked z hz) _).2 rfl
    have hqo : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
      connectedComponentIn_subset _ _ hq.2
    obtain ⟨hfin', hle'⟩ := Bubble.finite_and_ncard_preimage_le hV
      (notMem_of_mem_offCurves hqo).1 (notMem_of_mem_offCurves hqo).2 (hW₁V q hq.1)
      ((hφ (σ (ψ n))).symm ▸ (hf _ q hqo (k : ℤ)).2 (by
        rw [(hf _).eq_of_mem_connectedComponentIn hcl.1 hcl.2 (hmarked z hz) hq.2,
          hfg _ z (hmarked z hz), hk]))
      (hW _) rfl ((hscaled _).isHolomorphicIn A hJ)
    exact ⟨hfin', by exact_mod_cast hle'⟩
  have hw : ∀ j l, h j (D.w l) = 0 := fun j l => by
    have h1 := hle _ (A.w_mem l)
    rw [show g (D.w l) = 0 from hw0 m₀ l] at h1
    exact le_antisymm (le_trans (Finset.single_le_sum
      (fun i _ => hh0 i _ (D.w_notMem l)) (Finset.mem_univ j)) h1) (hh0 j _ (D.w_notMem l))
  have hν1 : ∀ j, 1 ≤ ν j := fun j => hh1 j (hw j)
  -- the chain has the domain, so there is no link
  rcases m with _ | m
  · have hxy : x = y := Subtype.ext ((hP0 0).symm.trans (hP1 0))
    subst hxy
    have hzero : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g q = 0 := fun q hq => by
      have h2 := hD (fun a => g a - 0) (D.isPeriodicDomain_sub_const (hf m₀) fun l => hw0 m₀ l)
        (fun a ha => by
          simp only [sub_zero]
          exact hnn m₀ a ha.2) q ⟨mem_univ q, hq⟩
      simpa using h2
    have he0 := henergy 0 0 fun z hz => by rw [hzero z (hmarked z hz)]; simp
    refine hnc (σ₁ 0) fun z => ?_
    have key := eq_of_energy_le_zero G (hscaled (σ 0)).contMDiffOn (he0.trans_eq (by simp))
      (mem_ball_self one_pos)
    have hval : ∀ a : closedBall (0 : ℂ) 1, u (σ 0) a = diskExtension (u (σ 0)) 0 := fun a => by
      have := key a a.2
      rwa [diskExtension, dif_pos a.2] at this
    show u (σ 0) z = x.1
    rw [hval z, ← hval ⟨-Complex.I, by simp⟩, (hW (σ 0)).1 _ rfl]
  · obtain ⟨H, hH⟩ := exists_isDomain
      (GLUA.juxtaposeChain (fun j => ((gen j).1 : SymmetricProductSpace D.Surface D.d)) Φ)
    have hHh : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), H q = ∑ j, h j q :=
      fun q hq => ((hH q hq _).1 (GLUA.isClassMultiplicity_juxtaposeChain hq (fun j => (gen j).2)
        fun j => (hh j q hq _).2 rfl)).symm
    have hx : gen 0 = x := Subtype.ext (hP0 0)
    have hy : gen (Fin.last (m + 1)) = y := Subtype.ext (hP1 0)
    subst hx hy
    have hHg : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g q = H q := fun q hq => by
      have hper := IsDomain.isPeriodicDomain_sub hcl.1 hcl.2 hH (hf m₀) (B := range D.w) <| by
        rintro _ ⟨l, rfl⟩
        simp [hHh _ (D.w_notMem l), hw, hw0 m₀ l]
      refine sub_eq_zero.1 (hD (g - H) hper (fun a ha => sub_nonneg.2 ?_) q ⟨mem_univ q, hq⟩)
      obtain ⟨z, hz, hza⟩ := hregion a ha.2
      have hga : g z = g a := (hf m₀).eq_of_mem_connectedComponentIn hcl.1 hcl.2 ha.2 hza
      rw [← hH.eq_of_mem_connectedComponentIn hcl.1 hcl.2 ha.2 hza, ← hga, hHh z (hmarked z hz)]
      exact hle z hz
    obtain ⟨μ, hμ'⟩ := (TR.existsUnique_isMaslovIndex (φ m₀)).exists
    have hsum : ((∑ j, ν j : ℤ) : ℚ) = (μ : ℚ) :=
      (D.maslovIndex_eq_measures _ _ (GLUA.isMaslovIndex_juxtaposeChain D.isCurveFamily_lower
        D.isCurveFamily_upper D.crosses (fun j => (gen j).2) hν)
        (fun q hq l => (hH q hq l).trans (by rw [hHg q hq]) : IsDomain _ _ _ g)).trans
        (D.maslovIndex_eq_measures _ _ hμ' (hf m₀)).symm
    have := hμ m₀ μ hμ'
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ => hν1 j
    simp at h1
    have h2 : ∑ j, ν j = μ := by exact_mod_cast hsum
    linarith

end FloerTheory.BorderedUniqueness

end
