/-
Triangles of converging families of small index do not bubble.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.BoundedCharts
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.TurnIndex
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConvergingBubbles
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConvergingWindows

/-!
# Bounded charts for converging families

Triangles of converging families that bubble leave a composite of a triangle of the limit family
and discs, whose multiplicities at the basepoints sum to less, by at least one, than those of
triangles of the sequence, and along which given maps to the circle turn as along one of these.
With one basepoint its index is then smaller by at least two.  So when the triangles of the limit
family of multiplicities at most `b` have index at least `μ₀`, triangles of the sequence of these
multiplicities, of index at most `μ₀ + 1` and of bounded energy have bounded charts.  For one
family these are
`FloerAnalysis.MultiAnalyticData.exists_deficit_class` and
`FloerAnalysis.MultiAnalyticData.hasBoundedCharts_of_positiveIndex`.

## Main results

* `FurtherProofs.FloerNaturality.exists_deficit_class_of_tendsto`: the composite.
* `FurtherProofs.FloerNaturality.exists_isBoundedChart_of_tendsto`: the bounded charts.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open FamilySpace (Family)
open MultiAnalyticData (MeetsNear)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {T : ℝ} {K : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  (hK : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (K n))
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
  (hKJ : Tendsto K atTop (𝓝 J))
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  (h1ab : D.HasPositiveIndex i j Jab) (h1bc : D.HasPositiveIndex j l Jbc)
  (h1ac : D.HasPositiveIndex i l Jac) {μ₀ : ℤ} {b : ℕ}
  (h0 : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (ψ : D.TriClass x y v) (μ : ℤ), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ).Nonempty →
    (∀ m k, IsTriangleMultiplicity (D.w m) ψ k → k ≤ (b : ℤ)) →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → μ₀ ≤ μ)

include hij hjl hil hab hbc hac hK hfam hKJ he h1ab h1bc h1ac h0 in
/-- **The composite of bubbling.**  Triangles of converging families, of energy at most `A` and
multiplicities at most `b` at the basepoints and without bounded charts, leave a class of their
corners whose index is at least the bound `μ₀` for triangles of the limit family, whose
multiplicities sum to less than those of one of the triangles and along which given maps to the
circle turn as along that triangle. -/
theorem exists_deficit_class_of_tendsto {κ : Type*} [Finite κ]
    (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : ℕ → D.TriClass x y v}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) (ψ n))
    (hb : ∀ n m k, IsTriangleMultiplicity (D.w m) (ψ n) k → k ≤ (b : ℤ)) {A : ℝ≥0}
    (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)
    (hnot : ¬ ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' K J Jab u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' K J Jbc u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' K J Jac u) :
    ∃ k, ∃ c : D.TriClass x y v, D.IndexAtLeast c μ₀ ∧ (∃ n a : Fin D.k → ℤ,
      (∀ m, IsTriangleMultiplicity (D.w m) c (n m)) ∧
      (∀ m, IsTriangleMultiplicity (D.w m) (ψ k) (a m)) ∧ ∑ m, n m + 1 ≤ ∑ m, a m) ∧
      ∃ (uc : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (huc : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x.1 y.1 v.1 uc), Quot.mk _ ⟨uc, huc⟩ = c ∧
        ∀ a (Θc Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θc z) = h a (uc z)) →
          (∀ z, Circle.exp (Θ z) = h a (u k z)) → ∀ z z' : closedBall (0 : ℂ) 1,
          (z : ℂ) ∈ ({-I, -1, I} : Set ℂ) → (z' : ℂ) ∈ ({-I, -1, I} : Set ℂ) →
          Θ z' - Θ z = Θc z' - Θc z := by
  classical
  by_contra hG
  obtain ⟨φ₀, x', y', v', c₀, U, B₀, M₁, M₂, M₃, hφ₀, hU, hK₀, hconc⟩ :=
    exists_bubbling_of_tendsto Δ hij hjl hil hab hbc hac hK hfam hKJ he G hu h hA hnot
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hoff : ∀ m a k, D.w m ∉ (range ∘ D.curve a) k := fun m a => D.w_notMem_circle' m a
  -- along a subsequence the multiplicities of the triangles are constant
  choose a ha _ using fun n m => existsUnique_isTriangleMultiplicity (hoff m i) (hoff m j)
    (hoff m l) (ψ n)
  have hnn : ∀ n m, 0 ≤ a n m := fun n m => (Δ.multiplicity_nonneg_of_triangle (hK n) (hu n)
    (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) (ha n m)).1
  have hfin : (range fun k => a (φ₀ k)).Finite :=
    (Set.Finite.pi' fun _ : Fin D.k => finite_Icc (0 : ℤ) b).subset <| range_subset_iff.2
      fun k m => ⟨hnn _ m, hb _ m _ (ha _ m)⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, ∃ᶠ k in atTop, a (φ₀ k) = a₀ := by
    by_contra hno
    push Not at hno
    obtain ⟨k, hk⟩ := ((eventually_all_finite hfin).2 fun c _ => hno c).exists
    exact hk _ (mem_range_self k) rfl
  obtain ⟨χ, hχ, hχa⟩ := extraction_of_frequently_atTop ha₀
  set φ : ℕ → ℕ := fun k => φ₀ (χ k) with hφ
  let L₁ := M₁.compSubseq hχ
  let L₂ := M₂.compSubseq hχ
  let L₃ := M₃.compSubseq hχ
  have hmeet₀ : ∀ z ∈ B₀, ∃ w₀ ∈ range D.w,
      Δ.MeetsNear w₀ (fun k => cornerForm 1 (diskExtension (u (φ k)))) z := fun z hz =>
    (hK₀.meets z hz).imp fun _ h => ⟨h.1, MeetsNear.comp_tendsto Δ h.2 hχ.tendsto_atTop⟩
  have hlim₀ : TendstoLocallyUniformlyOn (fun k z => e (cornerForm 1 (diskExtension (u (φ k))) z))
      (fun z => e (cornerForm 1 (diskExtension U) z)) atTop
      (Icc (0 : ℝ) 1 ×ˢ univ \ (B₀ ∪ {0})) := fun V hV z hz =>
    (hK₀.tendsto V hV z hz).imp fun _ ht => ⟨ht.1, hχ.tendsto_atTop.eventually ht.2⟩
  choose n₀ hn₀ _ using fun m => existsUnique_isTriangleMultiplicity (hoff m i) (hoff m j)
    (hoff m l) c₀
  choose n₁ hn₁ _ using fun m k => CLS.existsUnique_hasClassMultiplicity (hoff m i) (hoff m j)
    (Quot.mk _ ⟨L₁.disc k, L₁.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (L₁.source k) (L₁.target k))
  choose n₂ hn₂ _ using fun m k => CLS.existsUnique_hasClassMultiplicity (hoff m j) (hoff m l)
    (Quot.mk _ ⟨L₂.disc k, L₂.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (L₂.source k) (L₂.target k))
  choose n₃ hn₃ _ using fun m k => CLS.existsUnique_hasClassMultiplicity (hoff m i) (hoff m l)
    (Quot.mk _ ⟨L₃.disc k, L₃.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) (L₃.source k) (L₃.target k))
  -- the points near which the region of a basepoint is met cover all
  have hcover : ∀ {h : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {B : Set (ℝ × ℝ)},
      B.Finite → (∀ z ∈ B, ∃ w₀ ∈ range D.w, Δ.MeetsNear w₀ h z) →
      (B.ncard : ℤ) ≤ ∑ m, ({z ∈ B | Δ.MeetsNear (D.w m) h z}.ncard : ℤ) := fun {h B} hB hc => by
    refine le_trans (Int.ofNat_le.2 ((ncard_le_ncard (t := ⋃ m ∈ (Finset.univ : Finset (Fin D.k)),
      {z ∈ B | Δ.MeetsNear (D.w m) h z}) (fun z hz => ?_)
      (hB.subset (iUnion₂_subset fun _ _ _ hz => hz.1))).trans
        (Finset.set_ncard_biUnion_le _ _))) (le_of_eq (Nat.cast_sum _ _))
    obtain ⟨-, ⟨m, rfl⟩, hm⟩ := hc z hz
    exact mem_iUnion₂.2 ⟨m, Finset.mem_univ m, hz, hm⟩
  -- the count at each basepoint, summed
  have hcount := fun m => add_sum_le_of_windows_of_tendsto Δ (fun k => hK (φ k)) hfam
    (he i j hij).isClosedEmbedding.isInducing
    (Δ.w_mem m) (fun k => hu (φ k)) (b := (a₀ m).toNat)
    (fun k => ⟨a (φ k) m, by rw [hφ, ← hχa k]; exact Int.self_le_toNat _, ha _ m⟩) hU (hn₀ m)
    hK₀.finite hK₀.subset hlim₀ L₁.windows L₂.windows L₃.windows (hn₁ m) (hn₂ m) (hn₃ m)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun m (_ : m ∈ Finset.univ) => hcount m
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun m k => (({z ∈ L₁.points k | Δ.MeetsNear (D.w m) _ z}).ncard : ℤ)),
    Finset.sum_comm (f := fun m k => (({z ∈ L₂.points k | Δ.MeetsNear (D.w m) _ z}).ncard : ℤ)),
    Finset.sum_comm (f := fun m k => (({z ∈ L₃.points k | Δ.MeetsNear (D.w m) _ z}).ncard : ℤ))]
    at hsum
  have hB₀ := hcover hK₀.finite hmeet₀
  have hB₁ := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    hcover (L₁.windows.finite k) (L₁.windows.meets k)
  have hB₂ := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    hcover (L₂.windows.finite k) (L₂.windows.meets k)
  have hB₃ := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    hcover (L₃.windows.finite k) (L₃.windows.meets k)
  have hone : (1 : ℤ) ≤ B₀.ncard + ∑ k, ((L₁.points k).ncard : ℤ) +
      ∑ k, ((L₂.points k).ncard : ℤ) + ∑ k, ((L₃.points k).ncard : ℤ) := by
    have hpos : ∀ {m : ℕ} {B : Fin m → Set (ℝ × ℝ)}, (∀ k, (B k).Finite) →
        (∃ k, (B k).Nonempty) → (1 : ℤ) ≤ ∑ k, ((B k).ncard : ℤ) := by
      rintro m B hB ⟨k, hk⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun k => ((B k).ncard : ℤ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ k))
      exact_mod_cast (ncard_pos (hB k)).2 hk
    have h0' : ∀ {m : ℕ} (B : Fin m → Set (ℝ × ℝ)), (0 : ℤ) ≤ ∑ k, ((B k).ncard : ℤ) :=
      fun B => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have := h0' L₁.points
    have := h0' L₂.points
    have := h0' L₃.points
    rcases hconc with h | h | h | h
    · have : (1 : ℤ) ≤ B₀.ncard := by exact_mod_cast (ncard_pos hK₀.finite).2 h
      linarith
    all_goals have := Nat.cast_nonneg (α := ℤ) B₀.ncard
    · linarith [hpos L₁.windows.finite h]
    · linarith [hpos L₂.windows.finite h]
    · linarith [hpos L₃.windows.finite h]
  -- the turns of the limit and of the discs of the chains
  have hU' := hU
  obtain ⟨hUW, hUc, -, -⟩ := hU
  let pm : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  have hturn : ∀ (g : C(closedBall (0 : ℂ) 1, Circle)),
      ∃ τ : ℝ × ℝ, ∀ Θ : C(closedBall (0 : ℂ) 1, ℝ), (∀ z, Circle.exp (Θ z) = g z) →
        (Θ pm - Θ StripPath.bottomPoint, Θ StripPath.topPoint - Θ StripPath.bottomPoint) = τ := by
    intro g
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
    obtain ⟨Λ, hΛ⟩ := Bubble.exists_angle_closedBall g
    refine ⟨(Λ pm - Λ StripPath.bottomPoint, Λ StripPath.topPoint - Λ StripPath.bottomPoint),
      fun Θ hΘ => ?_⟩
    have heq := Bubble.sub_eq_sub_of_exp_eq Θ.continuous Λ.continuous
      (fun z => (hΘ z).trans (hΛ z).symm)
    exact Prod.ext
      (show Θ pm - Θ StripPath.bottomPoint = Λ pm - Λ StripPath.bottomPoint by
        linarith [heq pm StripPath.bottomPoint])
      (show _ = Λ StripPath.topPoint - Λ StripPath.bottomPoint by
        linarith [heq StripPath.topPoint StripPath.bottomPoint])
  choose t₀ ht₀ using fun o => hturn ((h o).comp U)
  have hT₀ : HasTurns h c₀ t₀ := ⟨U, hUW, hUc, fun o Θ hΘ z hz => by
    rw [show z = pm from Subtype.ext hz]
    exact ht₀ o Θ hΘ⟩
  choose f₁ hf₁ using fun k o => Bubble.exists_forall_turn_eq ((h o).comp (L₁.disc k))
  choose f₂ hf₂ using fun k o => Bubble.exists_forall_turn_eq ((h o).comp (L₂.disc k))
  choose f₃ hf₃ using fun k o => Bubble.exists_forall_turn_eq ((h o).comp (L₃.disc k))
  -- the multiplicities of the limit triangle are bounded as well
  have hle₀ : ∀ m k, IsTriangleMultiplicity (D.w m) c₀ k → k ≤ (b : ℤ) := fun m k hk => by
    rw [(existsUnique_isTriangleMultiplicity (hoff m i) (hoff m j) (hoff m l) c₀).unique hk (hn₀ m)]
    have hnn' : ∀ {m' : ℕ} (f : Fin m' → ℤ) (g : Fin m' → ℕ), (∀ a, 0 ≤ f a) →
        0 ≤ ∑ a, (f a + (g a : ℤ)) := fun f g hf =>
      Finset.sum_nonneg fun a _ => add_nonneg (hf a) (Nat.cast_nonneg _)
    have ha₀b : ((a₀ m).toNat : ℤ) ≤ b := by
      rw [← hχa 0]
      exact Int.ofNat_le.2 (Int.toNat_le.2 (hb _ m _ (ha _ m)))
    have h₁ := hnn' _ (fun a => {z ∈ L₁.points a | Δ.MeetsNear (D.w m) (fun k => Bubble.shiftTime
        (cornerForm 1 (diskExtension (u (φ k)))) (L₁.time k a)) z}.ncard) fun a =>
      Δ.multiplicity_nonneg_of_holomorphicIn (Δ.w_mem m) (L₁.windows.whitney a)
        (L₁.windows.holo a) (hn₁ m a)
    have h₂ := hnn' _ (fun a => {z ∈ L₂.points a | Δ.MeetsNear (D.w m) (fun k => Bubble.shiftTime
        (cornerForm (-I) (diskExtension (u (φ k)))) (L₂.time k a)) z}.ncard) fun a =>
      Δ.multiplicity_nonneg_of_holomorphicIn (Δ.w_mem m) (L₂.windows.whitney a)
        (L₂.windows.holo a) (hn₂ m a)
    have h₃ := hnn' _ (fun a => {z ∈ L₃.points a | Δ.MeetsNear (D.w m) (fun k => Bubble.shiftTime
        (cornerForm 1 (diskExtension (u (φ k)))) (L₃.time k a)) z}.ncard) fun a =>
      Δ.multiplicity_nonneg_of_holomorphicIn (Δ.w_mem m) (L₃.windows.whitney a)
        (L₃.windows.holo a) (hn₃ m a)
    linarith [hcount m, Nat.cast_nonneg (α := ℤ) {z ∈ B₀ | Δ.MeetsNear (D.w m)
      (fun k => cornerForm 1 (diskExtension (u (φ k)))) z}.ncard]
  have hc₀ : D.IndexAtLeast c₀ μ₀ := by
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) c₀
    exact ⟨ν, hν, h0 _ _ _ _ _ ⟨U, hU'⟩ hle₀ hν⟩
  obtain ⟨c₁, hc₁, hm₁, hT₁⟩ := MultiDiagram.exists_spliceFirst_chain hij hjl hil hoff h1ab
    L₁.chain L₁.windows.whitney hn₁ hc₀ hn₀ hf₁ hT₀
  obtain ⟨c₂, hc₂, hm₂, hT₂⟩ := MultiDiagram.exists_spliceSecond_chain hij hjl hil hoff h1bc
    L₂.chain L₂.windows.whitney hn₂ hc₁ hm₁ hf₂ hT₁
  obtain ⟨c₃, hc₃, hm₃, uc, huc, hcq, hT₃⟩ := MultiDiagram.exists_spliceThird_chain hij hjl hil
    hoff h1ac L₃.chain L₃.windows.whitney hn₃ hc₂ hm₂ hf₃ hT₂
  -- late in the sequence the triangles turn between the vertices as the composite does
  have hvtx : ∀ k, u (φ k) StripPath.bottomPoint = x.1 ∧ u (φ k) pm = y.1 ∧
      u (φ k) StripPath.topPoint = v.1 := fun k => by
    obtain ⟨hw, -, -, -⟩ := hu (φ k)
    exact ⟨hw.1 _ rfl, hw.2.1 _ rfl, hw.2.2.1 _ rfl⟩
  have hlim := Bubble.tendstoLocallyUniformlyOn_ball_of_strip hlim₀
  have hF : ((fun p : ℝ × ℝ => stripMap (p.1 + p.2 * I)) '' B₀).Finite := hK₀.finite.image _
  have hp₁ : ∀ k, (L₁.disc ∘ L₁.place) k StripPath.bottomPoint = (L₁.corner k.castSucc).1 ∧
      (L₁.disc ∘ L₁.place) k StripPath.topPoint = (L₁.corner k.succ).1 := fun k =>
    ⟨((L₁.windows.whitney _).1 _ rfl).trans (L₁.chain.source k),
      ((L₁.windows.whitney _).2.1 _ rfl).trans (L₁.chain.target k)⟩
  have hp₂ : ∀ k, (L₂.disc ∘ L₂.place) k StripPath.bottomPoint = (L₂.corner k.castSucc).1 ∧
      (L₂.disc ∘ L₂.place) k StripPath.topPoint = (L₂.corner k.succ).1 := fun k =>
    ⟨((L₂.windows.whitney _).1 _ rfl).trans (L₂.chain.source k),
      ((L₂.windows.whitney _).2.1 _ rfl).trans (L₂.chain.target k)⟩
  have hp₃ : ∀ k, (L₃.disc ∘ L₃.place) k StripPath.bottomPoint = (L₃.corner k.castSucc).1 ∧
      (L₃.disc ∘ L₃.place) k StripPath.topPoint = (L₃.corner k.succ).1 := fun k =>
    ⟨((L₃.windows.whitney _).1 _ rfl).trans (L₃.chain.source k),
      ((L₃.windows.whitney _).2.1 _ rfl).trans (L₃.chain.target k)⟩
  have hV₁ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = 1 * ((-1 : ℝ) * I) →
      (-1 : ℝ) = 1 ∧ U V = (L₁.corner 0).1 ∧ (∀ n, u (φ n) V = (L₁.corner (Fin.last _)).1) ∨
        (-1 : ℝ) = -1 ∧ U V = (L₁.corner (Fin.last _)).1 ∧
          ∀ n, u (φ n) V = (L₁.corner 0).1 := fun V hV => by
    obtain rfl : V = StripPath.bottomPoint := Subtype.ext (hV.trans (by
      show (1 : ℂ) * ((-1 : ℝ) * I) = -I
      simp))
    refine Or.inr ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₁.chain.last]; exact hUW.1 _ rfl
    · rw [L₁.chain.first]; exact (hvtx n).1
  have hV₂ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = -I * ((-1 : ℝ) * I) →
      (-1 : ℝ) = 1 ∧ U V = (L₂.corner 0).1 ∧ (∀ n, u (φ n) V = (L₂.corner (Fin.last _)).1) ∨
        (-1 : ℝ) = -1 ∧ U V = (L₂.corner (Fin.last _)).1 ∧
          ∀ n, u (φ n) V = (L₂.corner 0).1 := fun V hV => by
    obtain rfl : V = pm := Subtype.ext (hV.trans (by
      show -I * ((-1 : ℝ) * I) = -1
      simp))
    refine Or.inr ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₂.chain.last]; exact hUW.2.1 _ rfl
    · rw [L₂.chain.first]; exact (hvtx n).2.1
  have hV₃ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = 1 * ((1 : ℝ) * I) →
      (1 : ℝ) = 1 ∧ U V = (L₃.corner 0).1 ∧ (∀ n, u (φ n) V = (L₃.corner (Fin.last _)).1) ∨
        (1 : ℝ) = -1 ∧ U V = (L₃.corner (Fin.last _)).1 ∧
          ∀ n, u (φ n) V = (L₃.corner 0).1 := fun V hV => by
    obtain rfl : V = StripPath.topPoint := Subtype.ext (hV.trans (by
      show (1 : ℂ) * ((1 : ℝ) * I) = I
      simp))
    refine Or.inl ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₃.chain.first]; exact hUW.2.2.1 _ rfl
    · rw [L₃.chain.last]; exact (hvtx n).2.2
  have hemb := (he i j hij).isClosedEmbedding.isEmbedding
  have h12 := fun o => L₁.turns.eventually_end_eq hemb L₂.turns norm_one (by simp) (Or.inr rfl)
    (Or.inr rfl) (p := fun k => (L₁.corner k).1) (p' := fun k => (L₂.corner k).1) hp₁ hp₂ hV₁ hV₂
    hF hlim o
  have h13 := fun o => L₁.turns.eventually_end_eq hemb L₃.turns norm_one norm_one (Or.inr rfl)
    (Or.inl rfl) (p := fun k => (L₁.corner k).1) (p' := fun k => (L₃.corner k).1) hp₁ hp₃ hV₁ hV₃
    hF hlim o
  obtain ⟨k, hk⟩ := (eventually_all.2 fun o => (h12 o).and (h13 o)).exists
  have hsum' : ∀ o (Θc Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θc z) = h o (uc z)) →
      (∀ z, Circle.exp (Θ z) = h o (u (φ k) z)) →
      Θ pm - Θc pm = Θ StripPath.bottomPoint - Θc StripPath.bottomPoint ∧
      Θ StripPath.topPoint - Θc StripPath.topPoint =
        Θ StripPath.bottomPoint - Θc StripPath.bottomPoint := by
    intro o Θc Θ hΘc hΘ
    obtain ⟨h12', h13'⟩ := hk o
    obtain ⟨ΘU, hΘU⟩ := Bubble.exists_angle_closedBall ((h o).comp U)
    choose Θ₁ hΘ₁ using fun a => Bubble.exists_angle_closedBall ((h o).comp (L₁.disc (L₁.place a)))
    choose Θ₂ hΘ₂ using fun a => Bubble.exists_angle_closedBall ((h o).comp (L₂.disc (L₂.place a)))
    choose Θ₃ hΘ₃ using fun a => Bubble.exists_angle_closedBall ((h o).comp (L₃.disc (L₃.place a)))
    have e12 := h12' Θ ΘU hΘ hΘU Θ₁ hΘ₁ Θ₂ hΘ₂ StripPath.bottomPoint pm
      (show (-I : ℂ) = 1 * ((-1 : ℝ) * I) by simp) (show (-1 : ℂ) = -I * ((-1 : ℝ) * I) by simp)
    have e13 := h13' Θ ΘU hΘ hΘU Θ₁ hΘ₁ Θ₃ hΘ₃ StripPath.bottomPoint StripPath.topPoint
      (show (-I : ℂ) = 1 * ((-1 : ℝ) * I) by simp) (show (I : ℂ) = 1 * ((1 : ℝ) * I) by simp)
    have hc := Prod.ext_iff.1 (hT₃ o Θc hΘc pm rfl)
    have hU₀ := Prod.ext_iff.1 (ht₀ o ΘU hΘU)
    simp only [hf₁ _ o _ (hΘ₁ _), hf₂ _ o _ (hΘ₂ _)] at e12
    simp only [hf₁ _ o _ (hΘ₁ _), hf₃ _ o _ (hΘ₃ _)] at e13
    constructor <;> linarith [hc.1, hc.2, hU₀.1, hU₀.2]
  refine hG ⟨φ k, c₃, hc₃, ⟨_, a (φ k), hm₃, ha (φ k), ?_⟩, uc, huc, hcq,
    fun o Θc Θ hΘc hΘ z z' hz hz' => ?_⟩
  swap
  · obtain ⟨h₁, h₂⟩ := hsum' o Θc Θ hΘc hΘ
    have hcases : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ({-I, -1, I} : Set ℂ) →
        Θ z - Θc z = Θ StripPath.bottomPoint - Θc StripPath.bottomPoint := fun z hz => by
      rcases hz with hz | hz | hz
      · rw [show z = StripPath.bottomPoint from Subtype.ext hz]
      · rw [show z = pm from Subtype.ext hz, h₁]
      · rw [show z = StripPath.topPoint from Subtype.ext hz, h₂]
    linarith [hcases z hz, hcases z' hz']
  have ha0 : ∀ m, ((a₀ m).toNat : ℤ) = a (φ k) m := fun m => by
    rw [hφ, ← hχa k]
    exact Int.toNat_of_nonneg (hnn _ _)
  simp only [ha0] at hsum
  have hle : ∀ {m' L : ℕ} {ι : Fin L → Fin m'}, Function.Injective ι →
      ∀ {n : Fin D.k → Fin m' → ℤ}, (∀ m k, 0 ≤ n m k) →
      ∑ m, ∑ k, n m (ι k) ≤ ∑ m, ∑ k, n m k := fun {_ _ ι} hι {n} hn =>
    Finset.sum_le_sum fun m _ => by
      rw [← Finset.sum_image (f := n m) (fun a _ b _ h => hι h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hn m k
  simp only [Finset.sum_add_distrib]
  linarith [hle L₁.chain.injective fun m k => Δ.multiplicity_nonneg_of_holomorphicIn (Δ.w_mem m)
      (L₁.windows.whitney k) (L₁.windows.holo k) (hn₁ m k),
    hle L₂.chain.injective fun m k => Δ.multiplicity_nonneg_of_holomorphicIn (Δ.w_mem m)
      (L₂.windows.whitney k) (L₂.windows.holo k) (hn₂ m k),
    hle L₃.chain.injective fun m k => Δ.multiplicity_nonneg_of_holomorphicIn (Δ.w_mem m)
      (L₃.windows.whitney k) (L₃.windows.holo k) (hn₃ m k)]

include hij hjl hil hab hbc hac hK hfam hKJ he h1ab h1bc h1ac h0 in
/-- **Bounded charts for converging families.**  With one basepoint, where discs have positive
index and triangles of the limit family of multiplicity at most `b` have index at least `μ₀`,
triangles of the converging families of multiplicity at most `b`, index at most `μ₀ + 1` and
bounded energy have bounded charts. -/
theorem exists_isBoundedChart_of_tendsto [Subsingleton (Fin D.k)] (m₀ : Fin D.k)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : ℕ → D.TriClass x y v}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) (ψ n))
    (hμ : ∀ n, ∃ μ ≤ μ₀ + 1,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (ψ n) μ)
    (hb : ∀ n m k, IsTriangleMultiplicity (D.w m) (ψ n) k → k ≤ (b : ℤ)) {A : ℝ≥0}
    (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A) :
    ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' K J Jab u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' K J Jbc u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' K J Jac u := by
  obtain ⟨h, hh⟩ := MultiDiagram.exists_turn_maps hij hjl hil m₀
  by_contra hnot
  obtain ⟨k, c, ⟨ν, hν, hν0⟩, ⟨n, a, hn, ha, hlt⟩, uc, huc, rfl, hturn⟩ :=
    exists_deficit_class_of_tendsto Δ hij hjl hil hab hbc hac hK hfam hKJ he h1ab h1bc h1ac h0 h
      G hu hb hA hnot
  obtain ⟨μ, hle, hμk⟩ := hμ k
  obtain ⟨huk, hψk, -, -⟩ := hu k
  rw [← hψk] at hμk ha
  have := hh x y v uc (u k) huc huk ν μ (n m₀) (a m₀) hν hμk (hn m₀) (ha m₀) hturn
  rw [Fintype.sum_subsingleton _ m₀, Fintype.sum_subsingleton _ m₀] at hlt
  omega

end FurtherProofs.FloerNaturality
