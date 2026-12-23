/-
Discs at a vertex of maps that are triangles outside shrinking squares.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.EndWindows
import Canon.Lemmas.FurtherProofs.NeckTriangles.EndWindows

/-!
# Discs at a vertex, outside squares

Maps of the disc that solve the equation of a path near a vertex, outside boundedly many squares
whose sides tend to zero, break there into windows with holomorphic discs as limits.  The
non-constant ones form a chain from the corner of the limit to the corner of the maps.  Maps of the
disc to the circle that are composites outside the squares turn towards the vertex as along the
chain.

## Main definitions

* `FurtherProofs.NeckTriangles.EndLimits`: windows, discs and chain at a vertex.

## Main results

* `FurtherProofs.NeckTriangles.exists_endLimits`: they exist along a subsequence.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

/-! ### Composites with continuous maps -/

section Composites

variable {X W Y : Type*} [TopologicalSpace X] [CompactSpace X] [PseudoMetricSpace W]
  [PseudoMetricSpace Y] {e : X → W} (he : Topology.IsEmbedding e) {H : X → Y} (hH : Continuous H)

include he hH in
/-- A continuous map of a compact space is uniformly continuous for every embedding. -/
theorem exists_forall_dist_lt {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ x y, dist (e x) (e y) < ρ → dist (H x) (H y) < η := by
  have : CompactSpace (range e) := isCompact_iff_compactSpace.1 (isCompact_range he.continuous)
  obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous
    (hH.comp he.toHomeomorph.symm.continuous)) η hη
  exact ⟨ρ, hρ, fun x y hxy => by
    simpa using h (a := he.toHomeomorph x) (b := he.toHomeomorph y) hxy⟩

include he hH in
/-- So composites with it converge locally uniformly. -/
theorem tendstoLocallyUniformlyOn_comp {Q : Type*} [TopologicalSpace Q] {v : ℕ → Q → X} {g : Q → X}
    {s : Set Q} (h : TendstoLocallyUniformlyOn (fun n z => e (v n z)) (fun z => e (g z)) atTop s) :
    TendstoLocallyUniformlyOn (fun n z => H (v n z)) (fun z => H (g z)) atTop s := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro η hη z hz
  obtain ⟨ρ, hρ, hH'⟩ := exists_forall_dist_lt he hH hη
  exact (h ρ hρ z hz).imp fun t ht => ⟨ht.1, ht.2.mono fun n hn w hw => hH' _ _ (hn w hw)⟩

end Composites

/-! ### The discs at a vertex -/

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- **The limits at a vertex.**  In windows of the chart turned by `r` that drift apart and move to
its end `σ` the maps `f n` converge, off finitely many points about which the sets `O n` contain
balls, to discs of the pair `(a, b)`, holomorphic in the set of the data.  Some of them form a chain
of non-constant discs of the path `P` from `x₀` to `x₁`, and the maps `G n` to the circle turn
towards the vertex as the maps `h` along it. -/
structure EndLimits {W : Type*} [NormedAddCommGroup W] (e : SymmetricProductSpace D.Surface D.d → W)
    {a b : Fin N} (P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) (r : ℂ) (σ : ℝ)
    (f : ℕ → ℂ → SymmetricProductSpace D.Surface D.d) (O : ℕ → Set (ℝ × ℝ)) {κ : Type*}
    (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
    (G : ℕ → κ → C(closedBall (0 : ℂ) 1, Circle)) (x₀ x₁ : D.Generator a b) where
  /-- The number of windows. -/
  size : ℕ
  /-- Their times. -/
  time : ℕ → Fin size → ℝ
  /-- Their points of concentration. -/
  points : Fin size → Set (ℝ × ℝ)
  /-- The ends of the limit discs. -/
  node : Fin (size + 1) → SymmetricProductSpace D.Surface D.d
  /-- The limit discs. -/
  disc : Fin size → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
  /-- The length of the chain. -/
  length : ℕ
  /-- The places of the discs of the chain. -/
  place : Fin length → Fin size
  /-- The generators of the chain. -/
  corner : Fin (length + 1) → D.Generator a b
  /-- The windows drift apart. -/
  drift : ∀ i j, i ≠ j → Tendsto (fun n => |time n i - time n j|) atTop atTop
  /-- They move to the end. -/
  moves : ∀ i, Tendsto (fun n => σ * time n i) atTop atTop
  /-- The limits are discs. -/
  whitney : ∀ i, IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
    (node i.castSucc) (node i.succ) (disc i)
  /-- They are holomorphic in the set of the data. -/
  holo : ∀ i, Bubble.IsHolomorphicIn Δ.nearDiagonal (disc i)
  /-- The points of concentration are finitely many. -/
  finite : ∀ i, (points i).Finite
  /-- Off them the maps converge. -/
  tendsto : ∀ i, TendstoLocallyUniformlyOn
    (fun n z => e (Bubble.shiftTime (cornerForm r (f n)) (time n i) z))
    (fun z => e (stripForm (disc i) z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ points i)
  /-- About each other point the sets `O n` contain a ball. -/
  avoids : ∀ i, ∀ z ∉ points i, ∃ s > 0, ∀ᶠ n in atTop, ∀ q ∈ closedBall z s,
    (q.1, q.2 + time n i) ∈ O n
  /-- The discs form a chain. -/
  chain : D.IsDiscChain P x₀ x₁ (fun i => node i.castSucc) (fun i => node i.succ) disc place corner
  /-- The maps `G n` turn towards the vertex as along the chain. -/
  turns : Bubble.HasEndTurns (fun k => ContinuousMap.eval k) r σ
    (fun n => ContinuousMap.pi (G n)) fun i => (ContinuousMap.pi h).comp (disc (place i))

variable {Δ} in
/-- The limits of a subsequence. -/
def EndLimits.compSubseq {W : Type*} [NormedAddCommGroup W]
    {e : SymmetricProductSpace D.Surface D.d → W} {a b : Fin N}
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p} {r : ℂ} {σ : ℝ}
    {f : ℕ → ℂ → SymmetricProductSpace D.Surface D.d} {O : ℕ → Set (ℝ × ℝ)} {κ : Type*}
    {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)}
    {G : ℕ → κ → C(closedBall (0 : ℂ) 1, Circle)} {x₀ x₁ : D.Generator a b}
    (L : EndLimits Δ e P r σ f O h G x₀ x₁) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    EndLimits Δ e P r σ (fun n => f (φ n)) (fun n => O (φ n)) h (fun n => G (φ n)) x₀ x₁ :=
  { L with
    time := fun n => L.time (φ n)
    drift := fun i j hij => (L.drift i j hij).comp hφ.tendsto_atTop
    moves := fun i => (L.moves i).comp hφ.tendsto_atTop
    tendsto := fun i V hV z hz => (L.tendsto i V hV z hz).imp fun _ ht =>
      ⟨ht.1, hφ.tendsto_atTop.eventually ht.2⟩
    avoids := fun i z hz => (L.avoids i z hz).imp fun _ hs =>
      ⟨hs.1, hφ.tendsto_atTop.eventually hs.2⟩
    turns := L.turns.comp_tendsto hφ.tendsto_atTop }

/-- **The discs at a vertex.**  Maps of the disc that solve, beyond `R` in the chart turned by `r`
and outside squares whose sides tend to zero, the equation of the path `P`, with bounded Dirichlet
integral and the corner `x`, and converge there, off finitely many points, to a map with the corner
`x'` have limits at the vertex along a subsequence. -/
theorem exists_endLimits {a b : Fin N} (hne : a ≠ b)
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {r : ℂ} (hr : ‖r‖ = 1) {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) {ι : Type*} [Finite ι]
    {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {f : ℕ → ℂ → SymmetricProductSpace D.Surface D.d}
    (hv : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
      (fun z => P z.1) ({z | R < σ * z.2} ∩ farFrom (Z n) (δ n)) (cornerForm r (f n)))
    {A : ℝ} (hA : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ ({z | R < σ * z.2} ∩ farFrom (Z n) (δ n)),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm r (f n)) z‖ ^ 2) ≤ ENNReal.ofReal A)
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {B₀ : Set (ℝ × ℝ)}
    (hB₀ : B₀.Finite)
    (hval : TendstoLocallyUniformlyOn (fun n => e ∘ cornerForm r (f n))
      (e ∘ cornerForm r (diskExtension U)) atTop
      (({z | R < σ * z.2} ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B₀))
    (hav : ∀ z ∉ B₀, ∃ s > 0, ∀ᶠ n in atTop, closedBall z s ⊆ farFrom (Z n) (δ n))
    {x x' x₀ x₁ : D.Generator a b}
    (hx : ∀ n, ∀ η > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R',
      dist (e (cornerForm r (f n) z)) (e x.1) < η)
    (hx' : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) → U V = x'.1)
    (hord : σ = 1 ∧ x₀ = x' ∧ x₁ = x ∨ σ = -1 ∧ x₀ = x ∧ x₁ = x')
    {κ : Type*} [Fintype κ] (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
    {G : ℕ → κ → C(closedBall (0 : ℂ) 1, Circle)}
    (hG : ∀ n k, ∀ z ∈ ({z | R < σ * z.2} ∩ farFrom (Z n) (δ n)) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      cornerForm r (diskExtension (G n k)) z = h k (cornerForm r (f n) z))
    (hGx : ∀ n k, ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) → G n k V = h k x.1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (EndLimits Δ e P r σ (fun n => f (φ n))
      (fun n => farFrom (Z (φ n)) (δ (φ n))) h (fun n => G (φ n)) x₀ x₁) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set T₀ := torus (range ∘ D.curve b)
  set T₁ := torus (range ∘ D.curve a)
  set H : C(SymmetricProductSpace D.Surface D.d, κ → Circle) := ContinuousMap.pi h with hH
  have hemb := Tg.isClosedEmbedding.isEmbedding
  have hPf : IsStructureFamily T₀ T₁ fun (_ : Unit) (z : ℝ × ℝ) => P z.1 :=
    (Δ.pairData a b hne).toNearlySymmetricData.isStructureFamily_const hP Unit
  obtain ⟨η, hη, hturns⟩ := Bubble.exists_radius_end_turns (X := κ → Circle) (e := id)
    Topology.IsEmbedding.id fun k => ContinuousMap.eval k
  obtain ⟨ρ, hρ, hρη⟩ := exists_forall_dist_lt hemb H.continuous hη
  obtain ⟨ψ, m, c, B, w, pX, R₁, hψ, hdrift, hmoves, hwin, hpQ, hp0, hp1, hpends, hgaps⟩ :=
    exists_end_windows_off_squares Tg hPf hσ hδ hv hA hB₀ hval hav ⟨x.2.2, x.2.1⟩ ⟨x'.2.2, x'.2.1⟩
      hx (fun ε hε => exists_halfLine_dist_lt_of_vertex Tg.isClosedEmbedding.continuous _ hr hσ
        hx' hε) (a := x₀.1) (b := x₁.1)
      (hord.imp (fun h => ⟨h.1, congrArg Subtype.val h.2.1, congrArg Subtype.val h.2.2⟩)
        fun h => ⟨h.1, congrArg Subtype.val h.2.1, congrArg Subtype.val h.2.2⟩) hρ
  -- the limits are discs
  have hdisc : ∀ i, ∃ (d : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (hd : IsWhitneyDisk T₁ T₀ (pX i.castSucc) (pX i.succ) d),
      d ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P T₁ T₀ (pX i.castSucc) (pX i.succ)
          (Quot.mk _ ⟨d, hd⟩) ∧ ∀ z ∈ S, stripForm d z = w i z := by
    intro i
    have hcm := (hwin i).2.1.contMDiffOn
    rw [univ_inter] at hcm
    obtain ⟨d, hd, hds⟩ := exists_whitneyDisk_of_strip Tg.isClosedEmbedding.isInducing
      ⟨(hpQ _).2, (hpQ _).1⟩ ⟨(hpQ _).2, (hpQ _).1⟩ hcm.continuousOn
      (fun t => (hwin i).2.1.edge_zero t trivial) (fun t => (hwin i).2.1.edge_one t trivial)
      (hpends i).1 (hpends i).2
    exact ⟨d, hd, ⟨hP.1, hd, rfl, isHolomorphicDisk_of_strip hP.1.1 hds
      (hcm.mono (prod_mono Ioo_subset_Icc_self subset_rfl))
      fun z hz => (hwin i).2.1.equation z ⟨mem_univ _, hz⟩⟩, hds⟩
  choose d hdW hdmem hdeq using hdisc
  have hlim : ∀ i, TendstoLocallyUniformlyOn
      (fun n z => e (Bubble.shiftTime (cornerForm r (f (ψ n))) (c n i) z))
      (fun z => e (stripForm (d i) z)) atTop (S \ B i) := fun i =>
    (hwin i).2.2.2.1.congr_right fun z hz => by simp only [Function.comp_apply, hdeq i z hz.1]
  -- the non-constant discs form a chain
  choose τ hτ using fun (i : Fin m) (k : κ) => Bubble.exists_forall_turn_eq ((h k).comp (d i))
  obtain ⟨l, ι', p, hι, hp0', hp1', hιp, hsum⟩ := Bubble.exists_subchain
    (fun i => (⟨pX i, (hpQ i).2, (hpQ i).1⟩ : D.Generator a b))
    (fun i => ∃ z z', d i z ≠ d i z') τ fun i hi => by
    push Not at hi
    refine ⟨Subtype.ext (((hdW i).1 StripPath.bottomPoint rfl).symm.trans
      ((hi _ StripPath.topPoint).trans ((hdW i).2.1 _ rfl))), funext fun k => ?_⟩
    rw [← hτ i k (ContinuousMap.const _ (Complex.arg (h k (d i StripPath.bottomPoint))))
      fun z => by simp [hi z StripPath.bottomPoint]]
    simp
  -- the turns
  have hval' : ∀ n, ∀ z ∈ ({z | R < σ * z.2} ∩ farFrom (Z n) (δ n)) ∩ S,
      cornerForm r (diskExtension (ContinuousMap.pi (G n))) z = H (cornerForm r (f n) z) :=
    fun n z hz => funext fun k =>
      (MaslovTransport.diskExtension_comp (ContinuousMap.eval k) _ _).symm.trans (hG n k z hz)
  have hend : Bubble.HasEndTurns (fun k => ContinuousMap.eval k) r σ
      (fun n => ContinuousMap.pi (G (ψ n))) fun i => H.comp (d i) := by
    refine hturns (R₁ := max R₁ (R + 1)) (p := fun i => H (pX i)) hσ hr hdrift hmoves
      (fun i => (hwin i).1) (fun i V hV z hz => ?_) (fun n V hV => ?_) (fun i =>
        ⟨congrArg H ((hdW i).1 _ rfl), congrArg H ((hdW i).2.1 _ rfl)⟩) ?_
    · obtain ⟨t, ht, hev⟩ := tendstoLocallyUniformlyOn_comp hemb H.continuous (hlim i) V hV z hz
      obtain ⟨s, hs, hfar⟩ := (hwin i).2.2.2.2 z hz.2
      refine ⟨t ∩ (closedBall z s ∩ S), inter_mem ht (inter_mem
        (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hs))
        (mem_of_superset self_mem_nhdsWithin fun y hy => hy.1)), ?_⟩
      filter_upwards [hev, hfar, eventually_forall_le_mul_add hσ (hmoves i) z s (R + 1)]
        with n h1 h2 h3 y hy
      have hyR : R + 1 ≤ σ * (y.2 + c n i) := h3 y hy.2.1
      have hg := hval' (ψ n) (y.1, y.2 + c n i) ⟨⟨show R < σ * (y.2 + c n i) from
          (lt_add_of_pos_right _ zero_lt_one).trans_le hyR,
        h2 y hy.2.1⟩, hy.2.2.1, mem_univ _⟩
      have h := h1 y hy.1
      simp only [Bubble.shiftTime, id_eq, stripForm, MaslovTransport.diskExtension_comp] at h ⊢
      rwa [hg]
    · have hu : ContinuousMap.pi (G (ψ n)) V = H x.1 := funext fun k => hGx (ψ n) k V hV
      rw [hp0, hp1, hu]
      exact hord.imp (fun h => ⟨h.1, by rw [h.2.2]⟩) fun h => ⟨h.1, by rw [h.2.1]⟩
    · filter_upwards [hgaps] with n hn j t ht h1 h2 s hs
      obtain ⟨hfar, hdist⟩ := hn j t ((le_max_left _ _).trans ht)
        (fun i hi => (add_le_add_right (le_max_left _ _) _).trans (h1 i hi))
        (fun i hi => (h2 i hi).trans (sub_le_sub_left (le_max_left _ _) _)) s hs
      have hg := hval' (ψ n) (s, t) ⟨⟨show R < σ * t from
          (lt_add_of_pos_right _ zero_lt_one).trans_le ((le_max_right _ _).trans ht),
        hfar⟩, hs, mem_univ _⟩
      rw [id, id, hg]
      exact hρη _ _ hdist
  refine ⟨ψ, hψ, ⟨{
    size := m
    time := c
    points := B
    node := pX
    disc := d
    length := l
    place := ι'
    corner := p
    drift := fun i j hij => ?_
    moves := hmoves
    whitney := hdW
    holo := fun i => Bubble.IsHolomorphicIn.of_mem_moduliSpace
      (fun s hs y hy => hP.2.1 s hs y hy) (hdmem i)
    finite := fun i => (hwin i).1
    tendsto := hlim
    avoids := fun i => (hwin i).2.2.2.2
    chain := ⟨hι, hp0'.trans (Subtype.ext hp0), hp1'.trans (Subtype.ext hp1),
      fun i => congrArg Subtype.val (hιp i).2.1.symm,
      fun i => congrArg Subtype.val (hιp i).2.2.symm, fun i => ?_⟩
    turns := hend.of_subfamily ι' (f := τ) (fun i k Θ hΘ => hτ i k Θ hΘ) hsum }⟩⟩
  · rcases lt_or_gt_of_ne hij with h | h
    · exact (tendsto_abs_atTop_atTop.comp (hdrift i j h)).congr fun n => abs_sub_comm _ _
    · exact tendsto_abs_atTop_atTop.comp (hdrift j i h)
  · rw [(hιp i).2.1, (hιp i).2.2]
    refine ⟨hdW (ι' i), hdmem (ι' i), ?_⟩
    obtain ⟨z, z', hzz⟩ := (hιp i).1
    by_contra hno
    push Not at hno
    exact hzz ((hno z).trans (hno z').symm)

end FurtherProofs.NeckTriangles

end
