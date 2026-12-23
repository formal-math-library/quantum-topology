/-
The discs of long necks with bounds are confined.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckBounds
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckSource
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.ConfinedSequence

/-!
# Confinement

For finitely many ends and multiplicities the bounds of long necks apply: without crossings
every disc is split with the sum near the cross, hence in the image of `Θ`, and otherwise a
failure for arbitrarily short parameters would give a sequence of discs of which none is confined.
The multiplicities of the discs of index at most one are bounded by rigid gradings, and with one
basepoint by a finite level, where no grading is needed.

## Main results

* `FloerAnalysis.Stab.StabSetup.hasConfinedDiscs_of_sequences`: confinement from sequences.
* `FloerAnalysis.Stab.StabSetup.hasConfinedDiscs`: confinement with rigid gradings.
* `FloerAnalysis.Stab.StabSetup.hasConfinedDiscs_of_level`: confinement at a level.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- A disc lies in a set when its ends and its strip form do. -/
theorem forall_mem_of_stripForm {X : Type*} [TopologicalSpace X] {T₀ T₁ : Set X} {a b : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk T₀ T₁ a b u) {W : Set X} (ha : a ∈ W)
    (hb : b ∈ W) (h : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z ∈ W)
    (ζ : closedBall (0 : ℂ) 1) : u ζ ∈ W := by
  rcases eq_or_ne (ζ : ℂ) Complex.I with hI | hI
  · rwa [hu.2.1 ζ hI]
  rcases eq_or_ne (ζ : ℂ) (-Complex.I) with hI' | hI'
  · rwa [hu.1 ζ hI']
  have hw := StripDisc.re_stripInv_mem ζ.2
  have := h (Complex.equivRealProdCLM (HeegaardFloer.stripInv ζ))
    ⟨by simpa using hw, mem_univ _⟩
  rw [StripDisc.stripForm_eq, ContinuousLinearEquiv.symm_apply_apply,
    StripDisc.stripMap_stripInv hI hI', diskExtension, dif_pos ζ.2] at this
  exact this

/-- **Confinement from sequences.**  For long necks with bounds the discs of index at most one
whose index and multiplicities have the property `Q` and are bounded by `N` are confined, when
each sequence of such discs on shrinking necks has a confined member. -/
theorem StabSetup.hasConfinedDiscs_of_sequences (S : StabSetup D A J) (hb : S.HasNeckBounds)
    (Q : D.Generator → D.Generator → (Fin D.k → ℕ) → ℤ → Prop) (N : ℕ)
    (hQ : ∀ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper))
        (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1) (μ : ℤ) (n : Fin D.k → ℕ),
      IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) φ μ → μ ≤ 1 →
      (∀ i, IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c (D.w i)) φ (n i)) →
      ((n S.index : ℤ) : WithTop ℤ) ≤ S.level → (∀ i, n i ≤ N) ∧ Q x y n μ)
    (hseq : ∀ (B : ℝ) (K : ℝ≥0) (χ : AngleTorus → ℝ)
      (O : Set (SymmetricProductSpace D.Surface D.d)), (∀ e ∈ crossNbhd (3 / 2), χ e = 1) →
      IsOpen O → (∀ ξ ∈ S.crossings, ξ ∈ O) →
      ∀ (x y : D.Generator) (k : Fin D.k → ℕ) (M : ℕ) (t δ ε : ℕ → ℝ) (μ : ℕ → ℤ),
      1 ≤ k S.index → ((k S.index : ℤ) : WithTop ℤ) ≤ S.level → Tendsto t atTop (𝓝 0) →
      (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) → Tendsto ε atTop (𝓝 0) →
      ∀ U : ∀ n, NeckDisc S B K χ O x y k M (t n) (δ n) (ε n),
      (∀ n, IsMaslovIndex (range ∘ (modelDiagram D (U n).c (U n).target (U n).disjoint).lower)
          (range ∘ (modelDiagram D (U n).c (U n).target (U n).disjoint).upper) (U n).class' (μ n) ∧
        μ n ≤ 1 ∧ Q x y k (μ n)) →
      ∃ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (U n).disc z ∈ (U n).Θ.target) :
    S.HasConfinedDiscs := by
  classical
  have : Finite D.Generator := D.finite_generator
  intro B K χ O hχ hO hξ
  have key : ∀ (x y : D.Generator) (k : Fin D.k → Fin (N + 1)),
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (c : BoundaryCoordinates D.Surface 1)
        (hc : (c.coord 0).target = ball 0 4)
        (hdis : Disjoint (c.coord 0).source
          (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
        (β : ℂ → ℝ) (A' : AnalyticData (modelDiagram D c hc hdis))
        (J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis))
        (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
          (SymmetricProductSpace (ModelSurface c) (D.d + 1))),
        IsNeckModel S B K χ O t c hc hdis β A' J' Θ →
        ∀ (φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
            (torus (range ∘ (modelDiagram D c hc hdis).upper))
            (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1) (μ : ℤ),
          IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
            (range ∘ (modelDiagram D c hc hdis).upper) φ μ → μ ≤ 1 →
          (∀ i, IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
            (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c (D.w i)) φ ((k i : ℕ) : ℤ)) →
          (((k S.index : ℕ) : ℤ) : WithTop ℤ) ≤ S.level →
          Q x y (fun i => k i) μ →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
            (torus (range ∘ (modelDiagram D c hc hdis).lower))
            (torus (range ∘ (modelDiagram D c hc hdis).upper))
            (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 φ,
            ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z ∈ Θ.target := by
    intro x y kf
    set k : Fin D.k → ℕ := fun i => kf i
    obtain ⟨M, hM⟩ := hb B K χ O hχ hO hξ x y k
    rcases Nat.eq_zero_or_pos (k S.index) with h0 | hk
    · filter_upwards [hM 1 one_pos 1 one_pos] with t ht
      intro c hc hdis β A' J' Θ hN φ μ hμ hμ1 hmult _ _ u hu z hz
      obtain ⟨-, -, Z, hZ⟩ := ht c hc hdis β A' J' Θ hN φ μ hμ hμ1 hmult u hu
      obtain ⟨hs, hn⟩ := hZ z hz fun i => absurd i.isLt (by simp [h0])
      exact hN.mem_target_one _ hs (crossNbhd_mono (by norm_num) hn)
    by_contra hbad
    rw [Filter.not_eventually] at hbad
    have hseq' : ∀ n : ℕ, ∃ (t : ℝ) (μ : ℤ), t < 1 / ((n : ℝ) + 1) ∧ 0 < t ∧ μ ≤ 1 ∧
        ((k S.index : ℤ) : WithTop ℤ) ≤ S.level ∧ Q x y k μ ∧
        ∃ U : NeckDisc S B K χ O x y k M t (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)),
          IsMaslovIndex (range ∘ (modelDiagram D U.c U.target U.disjoint).lower)
            (range ∘ (modelDiagram D U.c U.target U.disjoint).upper) U.class' μ ∧
          ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm U.disc z ∉ U.Θ.target := by
      intro n
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      obtain ⟨t, hbt, ⟨ht1, ht0⟩, ht⟩ := (hbad.and_eventually
        ((((eventually_lt_nhds hn).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).and
          (hM _ hn _ hn))).exists
      simp only [not_forall] at hbt
      obtain ⟨c, hc, hdis, β, A', J', Θ, hN, φ, μ, hμ, hμ1, hmult, hlev, hxy, u, hu, z, hz,
        hnot⟩ := hbt
      obtain ⟨harea, ⟨F, E, hFc, -, -, -, hF, -, -, -, hFd⟩, Z, hZ⟩ :=
        ht c hc hdis β A' J' Θ hN φ μ hμ hμ1 hmult u hu
      exact ⟨t, μ, ht1, ht0, hμ1, hlev, hxy,
        ⟨c, hc, hdis, β, A', J', Θ, hN, φ, hmult, u, hu, harea, F, hFc, hF, hFd, Z, hZ⟩,
        hμ, z, hz, hnot⟩
    choose t μ ht1 ht0 hμ1 hlev hxy U hμ z hz hnot using hseq'
    have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n, hn⟩ := hseq B K χ O hχ hO hξ x y k M t _ _ μ hk (hlev 0)
      (squeeze_zero (fun n => (ht0 n).le) (fun n => (ht1 n).le) hlim)
      (fun n => Nat.one_div_pos_of_nat) hlim hlim U fun n => ⟨hμ n, hμ1 n, hxy n⟩
    exact hnot n (hn _ (hz n))
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (x y : D.Generator) (k : Fin D.k → Fin (N + 1)), _ :=
    eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 fun k => key x y k
  filter_upwards [hall] with t ht
  intro c hc hdis β A' J' Θ hN x' y' φ μ hμ hμ1 hlev u hu
  obtain ⟨x, rfl⟩ := (modelGenerator hc hdis).surjective x'
  obtain ⟨y, rfl⟩ := (modelGenerator hc hdis).surjective y'
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A'.exists_isNearlySymmetric
  obtain ⟨g, hg, hg0⟩ := exists_nonneg_isDomain
    (fun i => ((modelDiagram D c hc hdis).isClosed_circles i).1)
    (fun i => ((modelDiagram D c hc hdis).isClosed_circles i).2) A'.meetsEveryRegion hV hBV
    hN.isPath.2.1 hu
  have hwo := (modelDiagram D c hc hdis).w_notMem
  set n : Fin D.k → ℤ := fun i => g (oldMap c (D.w i))
  have hn : ∀ i, IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c (D.w i)) φ (n i) :=
    fun i => (hg _ (hwo i) (n i)).2 rfl
  have hn0 : ∀ i, 0 ≤ n i := fun i => hg0 _ (hwo i)
  have hnn : ∀ i, (((n i).toNat : ℕ) : ℤ) = n i := fun i => Int.toNat_of_nonneg (hn0 i)
  have hnlev : (((n S.index).toNat : ℤ) : WithTop ℤ) ≤ S.level := by
    rw [hnn]
    exact hlev _ (hn S.index)
  obtain ⟨hnN, hxy⟩ := hQ c hc hdis x y φ μ (fun i => (n i).toNat) hμ hμ1
    (fun i => (hnn i).symm ▸ hn i) hnlev
  have hfit : ∀ v : D.Generator, S.IsFit O t v.1 := fun v => Or.inl fun a ha h => by
    obtain ⟨ζ, hζ, rfl⟩ := h
    refine S.notMem_source_of_generator v ha ((S.coord.coord 0).map_target ?_)
    rw [S.target, mem_ball_zero_iff]
    have := pow_le_one₀ (n := 5) hN.pos.le (by linarith [hN.lt_half])
    linarith [mem_closedBall_zero_iff.1 hζ]
  have hend : ∀ v : D.Generator, (modelGenerator hc hdis v).1 ∈ Θ.target := fun v =>
    hN.map_generator v ▸ Θ.map_source (IsNeckModel.sumTuple_mem_source S hN (hfit v))
  exact forall_mem_of_stripForm hu.2.1 (hend x) (hend y)
    (ht x y (fun i => ⟨(n i).toNat, Nat.lt_succ_of_le (hnN i)⟩) c hc hdis β A' J' Θ hN φ μ hμ hμ1
      (fun i => (hnn i).symm ▸ hn i) hnlev hxy u hu)

/-- **Confinement.**  On an admissible diagram with rigid gradings, long necks with bounds confine
their discs of index at most one. -/
theorem StabSetup.hasConfinedDiscs (S : StabSetup D A J) (hadm : D.IsAdmissible)
    {G : D.Generator → ℤ}
    (hG : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
      (n : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (n i)) →
      G x - G y = μ - 2 * ∑ i, n i)
    (hb : S.HasNeckBounds) : S.HasConfinedDiscs := by
  classical
  have : Finite D.Generator := D.finite_generator
  have := Fintype.ofFinite D.Generator
  refine S.hasConfinedDiscs_of_sequences hb (fun x y k μ => G x - G y = μ - 2 * ∑ i, (k i : ℤ))
    (Finset.univ.sup fun p : D.Generator × D.Generator => (1 - (G p.1 - G p.2)).toNat)
    (fun c hc hdis x y φ μ n hμ hμ1 hn _ => ?_)
    fun B K χ O hχ hO hξ x y k M t δ ε μ hk hlev ht hδ0 hδ hε U hU =>
      S.exists_confined_neckDisc hadm hχ hO hξ hG hk hlev (hU 0).2.1 (hU 0).2.2 ht hδ0 hδ hε U
  have hxy : G x - G y = μ - 2 * ∑ i, (n i : ℤ) := by
    obtain ⟨φ₁, ν, nw, hν, hnw, he⟩ :=
      (hasDegreeDifference_modelGenerator_iff (hc := hc) (hdis := hdis) x y _).1
        ⟨φ, μ, fun i => (n i : ℤ), hμ, hn, rfl⟩
    rw [hG x y φ₁ ν nw hν hnw]
    exact he.symm
  refine ⟨fun i => ?_, hxy⟩
  have := Finset.single_le_sum (f := fun j => (n j : ℤ)) (fun j _ => Int.natCast_nonneg _)
    (Finset.mem_univ i)
  have := Finset.le_sup (f := fun p : D.Generator × D.Generator => (1 - (G p.1 - G p.2)).toNat)
    (Finset.mem_univ (x, y))
  simp only at *
  omega

/-- **Confinement at a level.**  On an admissible diagram with one basepoint long necks with
bounds confine their discs of index at most one up to a finite level; no grading is used. -/
theorem StabSetup.hasConfinedDiscs_of_level (S : StabSetup D A J) (hk1 : D.k = 1)
    (hadm : D.IsAdmissible) (hb : S.HasNeckBounds) (L : ℕ)
    (hlevel : S.level ≤ ((L : ℤ) : WithTop ℤ)) : S.HasConfinedDiscs := by
  have : Subsingleton (Fin D.k) := Fin.subsingleton_iff_le_one.2 hk1.le
  refine S.hasConfinedDiscs_of_sequences hb (fun _ _ _ _ => True) L
    (fun c hc hdis x y φ μ n _ _ _ hlev => ⟨fun i => ?_, trivial⟩)
    fun B K χ O hχ hO hξ x y k M t δ ε μ hk hlev ht hδ0 hδ hε U hU =>
      S.exists_confined_neckDisc_of_index hk1 hadm hχ hO hξ hk hlev ht hδ0 hδ hε U μ
        (fun n => (hU n).2.1) fun n => (hU n).1
  rw [Subsingleton.elim i S.index]
  exact_mod_cast WithTop.coe_le_coe.1 (hlev.trans hlevel)

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
