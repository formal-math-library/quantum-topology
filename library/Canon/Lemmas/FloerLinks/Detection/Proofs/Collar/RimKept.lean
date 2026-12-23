/-
Lemmas only: a rim in the faces of one sign is kept by small changes of the map.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Extend
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimShape
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SheetClose
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sampled

/-!
# Small changes keep a rim in the faces of one sign

Let the signs, the graph next to the straight vertices and the ascent of a rim hold of a map with
some margin.  A second map near it has such a rim too, if at each point of the closure of a sector
either the differentials of the imaginary parts of the two are positively proportional, or the
point is next to a small value of the first map inside an edge and the second does not rest along
that edge.  The potential of the second is that of the first plus a multiple of its signed
imaginary part.

## Main results

* `FloerLinks.Lattice.IsSectorExtension.eqOn_fderiv`
* `FloerLinks.Lattice.hasOppositeRim_of_near`
-/

noncomputable section

open Set Filter Topology Grid.Cubical
open scoped ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {L : Layout} {c₀ v : Vertex} {o : Octant} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- Two extensions to the closure of a sector of the region share value and differential on it. -/
theorem IsSectorExtension.eqOn_fderiv (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (ho : SameRegion L.sheets c₀ (octantCube v o)) {g G G' : Space → V}
    (hG : IsSectorExtension N L c₀ v o g G) (hG' : IsSectorExtension N L c₀ v o g G') :
    EqOn G G' (sectorBox N L.sheets v o) ∧
      EqOn (fderiv ℝ G) (fderiv ℝ G') (sectorBox N L.sheets v o) := by
  have key : ∀ y ∈ sectorBox N L.sheets v o, G y = G' y ∧ fderiv ℝ G y = fderiv ℝ G' y := by
    intro y hy
    obtain ⟨o', ho', hyo⟩ : ∃ o', SameSector L.sheets v o o' ∧ y ∈ octantBox N v o' := by
      simpa [sectorBox] using hy
    set U : Set Space := latticeCoords N ⁻¹' openCube (octantCube v o')
    have hreg : SameRegion L.sheets c₀ (octantCube v o') :=
      mem_of_sameSector (R := {c | SameRegion L.sheets c₀ c})
        (fun s hs => ⟨fun h => Relation.ReflTransGen.tail h ⟨s, hs, true, rfl, rfl⟩,
          fun h => Relation.ReflTransGen.tail h ⟨s, hs, false, rfl, rfl⟩⟩) ho' ho
    have hsub : U ⊆ sectorBox N L.sheets v o ∩ openRegion N L.sheets c₀ := fun z hz => by
      refine ⟨mem_iUnion₂.2 ⟨o', ho', mem_octantBox_iff.2 ?_⟩, ?_⟩
      · rw [cubesAt_of_mem_openCube hz]
        exact rfl
      · rw [openRegion_eq hac]
        exact openCube_subset_openCells (R := {c | SameRegion L.sheets c₀ c}) hreg hz
    have he : EqOn G G' U := fun z hz => (hG.2 (hsub hz)).trans (hG'.2 (hsub hz)).symm
    have hy' := mem_octantBox_iff.1 hyo
    refine ⟨eq_of_eqOn_openCube hN he hy' hG.1.continuous.continuousAt
      hG'.1.continuous.continuousAt, ?_⟩
    exact eq_of_eqOn_openCube hN (fun z hz =>
        (he.eventuallyEq_of_mem ((isOpen_preimage_openCube _).mem_nhds hz)).fderiv_eq) hy'
      (hG.1.continuous_fderiv (by simp)).continuousAt
      (hG'.1.continuous_fderiv (by simp)).continuousAt
  exact ⟨fun y hy => (key y hy).1, fun y hy => (key y hy).2⟩

/-- The map `g'` is near `g` on the closure of every sector, a value minus one coming from one.
At every point either the differentials of the imaginary parts are positively proportional wherever
that of `g` is not near one or minus one in modulus, or the point is next to a small value of `g`
inside an edge, along which the differential of `g'` is not near zero. -/
def IsRimNear (N : ℕ) (L : Layout) (c₀ : Vertex) (g g' : Space → ℂ) : Prop :=
  ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∃ G' G,
    IsSectorExtension N L c₀ v o₀ g' G' ∧ IsSectorExtension N L c₀ v o₀ g G ∧
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ sectorBox N L.sheets v o₀,
      |(G' y).im - (G y).im| ≤ 1 / 8 ∧
      (G' y = -1 → ∃ z ∈ sectorBox N L.sheets v o₀, G z = -1) ∧
      ((∃ t : ℝ, 0 < t ∧ (|(G y).im| ≤ 3 / 4 →
          fderiv ℝ (fun z => (G' z).im) y = t • fderiv ℝ (fun z => (G z).im) y)) ∨
        ∃ r : Plane, (∀ n : ℤ, y (axisIndex r) * N ≠ n) ∧ |(G' y).im| ≤ 3 / 8 ∧
          c ≤ |fderiv ℝ (fun z => (G' z).im) y (EuclideanSpace.single (axisIndex r) 1)| ∧
          ∃ y₀, |(G y₀).im| ≤ 1 / 4 ∧
            ∀ q : Plane, |y₀ (axisIndex q) * N - y (axisIndex q) * N| ≤ 1 / 16 ∧
              (q ≠ r → ∃ n : ℤ, y₀ (axisIndex q) * N = n))

/-- **An ascent is kept.**  The potential of a near map is that of the first plus a multiple of
an increasing function of its signed imaginary part, at rest above the rim. -/
theorem exists_ascent_of_near (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u) {a : ℝ}
    (ha : a = 1 ∨ a = -1) {g g' : Space → ℂ}
    (hascent : ∃ W : Space → ℝ, ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
      IsSectorExtension N L c₀ v o₀ g G → ∃ W₀, IsSectorExtension N L c₀ v o₀ W W₀ ∧
        ∀ f ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v f.1 f.2 = -a →
          ∀ y ∈ faceBox N v f.1 f.2,
            (∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8) → -(3 / 4) ≤ a * (G y).im →
            (∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
              y ∉ faceBox N v h.1 h.2) →
            ∃ u : Space, u (axisIndex f.2) = 0 ∧
              (∀ q, q ≠ f.2 → y (axisIndex q) * N = normalCoord q v →
                0 ≤ sideSgn (f.1.side q) * u (axisIndex q)) ∧
              0 < fderiv ℝ W₀ y u ∧
              (|(G y).im| ≤ 3 / 4 → 0 < a * fderiv ℝ (fun z => (G z).im) y u))
    (hnear : IsRimNear N L c₀ g g') :
    ∃ W : Space → ℝ, ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
      IsSectorExtension N L c₀ v o₀ g' G → ∃ W₀, IsSectorExtension N L c₀ v o₀ W W₀ ∧
        ∀ f ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v f.1 f.2 = -a →
          ∀ y ∈ faceBox N v f.1 f.2,
            (∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8) → -(1 / 2) ≤ a * (G y).im →
            (∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
              y ∉ faceBox N v h.1 h.2) →
            ∃ u : Space, u (axisIndex f.2) = 0 ∧
              (∀ q, q ≠ f.2 → y (axisIndex q) * N = normalCoord q v →
                0 ≤ sideSgn (f.1.side q) * u (axisIndex q)) ∧
              0 < fderiv ℝ W₀ y u ∧
              (|(G y).im| ≤ 1 / 2 → 0 < a * fderiv ℝ (fun z => (G z).im) y u) := by
  classical
  obtain ⟨W, hW⟩ := hascent
  have ha1 : |a| = 1 := by rcases ha with rfl | rfl <;> simp
  have him : ∀ {v o} {k G : Space → ℂ}, IsSectorExtension N L c₀ v o k G →
      IsSectorExtension N L c₀ v o (fun z => (k z).im) fun z => (G z).im := fun h =>
    ⟨Complex.imCLM.contDiff.comp h.1, fun z hz => congrArg Complex.im (h.2 hz)⟩
  have hface : ∀ {v o₀} {f : Octant × Plane}, f ∈ sectorFaces L.sheets v o₀ →
      ∀ y ∈ faceBox N v f.1 f.2, y ∈ sectorBox N L.sheets v o₀ := fun hf y hy =>
    mem_iUnion₂.2 ⟨_, (mem_sectorFaces.1 hf).1, hy.1⟩
  -- an increasing function at rest above the rim, and its rate
  set χ : ℝ → ℝ := fun x => -expNegInvGlue (5 / 8 - x)
  set χ' : ℝ → ℝ := fun x => ((5 / 8 - x)⁻¹) ^ 2 * expNegInvGlue (5 / 8 - x)
  have hχ : ∀ x, HasDerivAt χ (χ' x) x := fun x => by
    have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (5 / 8 - x)
    simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
      Polynomial.eval_pow, Polynomial.eval_X] at h
    simpa [χ, χ', mul_comm, Function.comp_def, Pi.neg_def] using
      (h.comp x ((hasDerivAt_id x).const_sub (5 / 8))).neg
  have hχs : ContDiff ℝ ∞ χ := (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).neg
  have hχ0 : ∀ x, 5 / 8 ≤ x → χ' x = 0 := fun x hx => by
    simp [χ', expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hx)]
  have hχnn : ∀ x, 0 ≤ χ' x := fun x => mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
  set μ := expNegInvGlue (1 / 4)
  have hμ : 0 < μ := expNegInvGlue.pos_of_pos (by norm_num)
  have hχμ : ∀ x, |x| ≤ 3 / 8 → μ ≤ χ' x := fun x hx => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 hx
    refine (expNegInvGlue.monotone (show (1 / 4 : ℝ) ≤ 5 / 8 - x by linarith)).trans ?_
    exact le_mul_of_one_le_left (expNegInvGlue.nonneg _)
      (one_le_pow₀ ((one_le_inv₀ (by linarith)).2 (by linarith)))
  -- the finitely many sectors with faces
  set S : Finset (Vertex × Octant) :=
    L.squares.biUnion Detection.squareVertices ×ˢ Finset.univ
  have hK : ∀ x : Vertex × Octant, ∃ K : ℝ, SameRegion L.sheets c₀ (octantCube x.1 x.2) →
      ∃ (G' : Space → ℂ) (W₀ : Space → ℝ), IsSectorExtension N L c₀ x.1 x.2 g' G' ∧
        IsSectorExtension N L c₀ x.1 x.2 W W₀ ∧
        ∀ f ∈ sectorFaces L.sheets x.1 x.2, faceUnit L.sheets L.neg x.1 f.1 f.2 = -a →
          ∀ y ∈ faceBox N x.1 f.1 f.2,
            (∀ q, |y (axisIndex q) * N - normalCoord q x.1| ≤ 5 / 8) →
            -(1 / 2) ≤ a * (G' y).im →
            (∀ h ∈ sectorFaces L.sheets x.1 x.2, faceUnit L.sheets L.neg x.1 h.1 h.2 = a →
              y ∉ faceBox N x.1 h.1 h.2) →
            ∀ K' : ℝ, 0 ≤ K' → K ≤ K' → ∃ u : Space, u (axisIndex f.2) = 0 ∧
              (∀ q, q ≠ f.2 → y (axisIndex q) * N = normalCoord q x.1 →
                0 ≤ sideSgn (f.1.side q) * u (axisIndex q)) ∧
              0 < fderiv ℝ W₀ y u +
                K' * (χ' (a * (G' y).im) * (a * fderiv ℝ (fun z => (G' z).im) y u)) ∧
              (|(G' y).im| ≤ 1 / 2 → 0 < a * fderiv ℝ (fun z => (G' z).im) y u) := by
    intro x
    by_cases ho : SameRegion L.sheets c₀ (octantCube x.1 x.2)
    swap
    · exact ⟨0, fun h => absurd h ho⟩
    obtain ⟨v, o₀⟩ := x
    obtain ⟨G', G, hG', hG, c, hc0, hc⟩ := hnear v o₀ ho
    obtain ⟨W₀, hW₀, hasc⟩ := hW v o₀ ho G hG
    have hcpt : IsCompact (sectorBox N L.sheets v o₀) := by
      obtain ⟨T, hT, -⟩ := exists_latticeEquiv hN
      refine (Set.toFinite {o' | SameSector L.sheets v o₀ o'}).isCompact_biUnion fun o' _ => ?_
      have : octantBox N v o' = T.toHomeomorph ⁻¹' closedCube (octantCube v o') := by
        ext z
        rw [mem_octantBox_iff, ContinuousLinearEquiv.coe_toHomeomorph, mem_preimage, hT]
        rfl
      rw [this, Homeomorph.isCompact_preimage]
      exact isCompact_closedCube _
    obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn
      (f := fun y => fderiv ℝ W₀ y) (hW₀.1.continuous_fderiv (by simp)).continuousOn
    refine ⟨(B + 1) / (μ * c), fun _ => ⟨G', W₀, hG', hW₀,
      fun f hf hfa y hy h58 hi hnot K' hK₀ hK' => ?_⟩⟩
    obtain ⟨hd, -, hcase⟩ := hc y (hface hf y hy)
    have hd' : |a * (G' y).im - a * (G y).im| ≤ 1 / 8 := by
      rw [← mul_sub, abs_mul, ha1, one_mul]
      exact hd
    obtain ⟨hd₁, hd₂⟩ := abs_le.1 hd'
    rcases hcase with ⟨t, ht, hdt⟩ | ⟨r, hint, hsmall, hcr, -⟩
    · obtain ⟨u, hu, huq, huW, hus⟩ := hasc f hf hfa y hy h58 (by linarith) hnot
      have hrise : a * (G' y).im < 5 / 8 → 0 < a * fderiv ℝ (fun z => (G' z).im) y u :=
        fun hlt => by
        have hG34 : |(G y).im| ≤ 3 / 4 := by
          rw [show |(G y).im| = |a * (G y).im| by rw [abs_mul, ha1, one_mul]]
          exact abs_le.2 ⟨by linarith, by linarith⟩
        rw [hdt hG34, smul_apply, smul_eq_mul, mul_left_comm]
        exact mul_pos ht (hus hG34)
      refine ⟨u, hu, huq, ?_, fun hsm => hrise ?_⟩
      · rcases lt_or_ge (a * (G' y).im) (5 / 8) with hlt | hle
        · nlinarith [mul_nonneg hK₀ (mul_nonneg (hχnn (a * (G' y).im)) (hrise hlt).le)]
        · rw [hχ0 _ hle]
          simpa using huW
      · have h₁ : |a * (G' y).im| ≤ 1 / 2 := by rwa [abs_mul, ha1, one_mul]
        linarith [(abs_le.1 h₁).2]
    -- along the edge of a straightened crossing
    set d := fderiv ℝ (fun z => (G' z).im) y (EuclideanSpace.single (axisIndex r) 1)
    obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, |σ| = 1 ∧ a * (σ * d) = |d| := by
      rcases le_total 0 (a * d) with hp | hp
      · refine ⟨1, by simp, ?_⟩
        rw [one_mul, ← abs_of_nonneg hp, abs_mul, ha1, one_mul]
      · refine ⟨-1, by simp, ?_⟩
        rw [neg_one_mul, mul_neg, ← abs_of_nonpos hp, abs_mul, ha1, one_mul]
    have hd₀ : a * fderiv ℝ (fun z => (G' z).im) y
        (σ • EuclideanSpace.single (axisIndex r) 1) = |d| := by
      rw [map_smul, smul_eq_mul, hσd]
    refine ⟨σ • EuclideanSpace.single (axisIndex r) 1, ?_, fun q _ hq => ?_, ?_,
      fun _ => hd₀ ▸ hc0.trans_le hcr⟩
    · have hne₀ : axisIndex f.2 ≠ axisIndex r := by
        have : f.2 ≠ r := fun e => hint _ (e ▸ hy.2)
        revert this
        generalize f.2 = p
        cases p <;> cases r <;> simp [axisIndex]
      simp [hne₀]
    · have hne₀ : axisIndex q ≠ axisIndex r := by
        have : q ≠ r := fun e => hint _ (e ▸ hq)
        revert this
        cases q <;> cases r <;> simp [axisIndex]
      simp [hne₀]
    · rw [hd₀]
      have h₁ : |fderiv ℝ W₀ y (σ • EuclideanSpace.single (axisIndex r) 1)| ≤ B := by
        refine le_trans ((fderiv ℝ W₀ y).le_opNorm _) ?_
        rw [norm_smul, Real.norm_eq_abs, hσ, PiLp.norm_single, norm_one, mul_one, mul_one]
        exact hB y (hface hf y hy)
      have h₂ : μ * c ≤ χ' (a * (G' y).im) * |d| :=
        mul_le_mul (hχμ _ (by rwa [abs_mul, ha1, one_mul])) hcr hc0.le (hχnn _)
      have h₃ : B + 1 ≤ K' * (μ * c) := (div_le_iff₀ (mul_pos hμ hc0)).1 hK'
      nlinarith [(abs_le.1 h₁).1, mul_le_mul_of_nonneg_left h₂ hK₀]
  choose K hK using hK
  obtain ⟨M, hM⟩ := (S.image K).bddAbove
  refine ⟨fun y => W y + max M 0 * χ (a * (g' y).im), fun v o₀ ho G' hG' => ?_⟩
  obtain ⟨G₁, W₀, hG₁, hW₀, hprop⟩ := hK (v, o₀) ho
  refine ⟨fun y => W₀ y + max M 0 * χ (a * (G' y).im),
    ⟨hW₀.1.add (contDiff_const.mul (hχs.comp (contDiff_const.mul (him hG').1))), fun z hz => ?_⟩,
    fun f hf hfa y hy h58 hi hnot => ?_⟩
  · show W₀ z + max M 0 * χ (a * (G' z).im) = W z + max M 0 * χ (a * (g' z).im)
    rw [hW₀.2 hz, hG'.2 hz]
  have hbox := hface hf y hy
  have e₀ : G' y = G₁ y := (hG'.eqOn_fderiv hN hac ho hG₁).1 hbox
  have e₁ := ((him hG').eqOn_fderiv hN hac ho (him hG₁)).2 hbox
  rw [e₀] at hi ⊢
  have hKle : K (v, o₀) ≤ max M 0 := by
    refine le_trans (hM (Finset.mem_coe.2 (Finset.mem_image_of_mem K ?_))) (le_max_left _ _)
    exact Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ⟨_, Finset.mem_coe.1 (mem_sectorFaces.1 hf).2,
      Detection.mem_squareVertices.2 (vertex_octantFace v f.1 f.2)⟩, Finset.mem_univ _⟩
  obtain ⟨u, hu, huq, huW, hus⟩ := hprop f hf hfa y hy h58 hi hnot _ (le_max_right M 0) hKle
  refine ⟨u, hu, huq, ?_, fun hsm => e₁ ▸ hus hsm⟩
  have hdi : HasFDerivAt (fun z => (G' z).im) (fderiv ℝ (fun z => (G' z).im) y) y :=
    ((him hG').1.differentiable (by simp) y).hasFDerivAt
  have hdc := ((hχ (a * (G' y).im)).comp_hasFDerivAt y (hdi.const_mul a)).const_mul (max M 0)
  simp only [Function.comp_def] at hdc
  rw [((hW₀.1.differentiable (by simp) y).hasFDerivAt.fun_add hdc).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [e₁, e₀]
  exact huW

/-- **A rim is kept.**  A map that is near one with the facts of a rim with margins, and whose
differential is proportional to that of the first away from the insides of edges near its small
values, along which it does not rest, has an opposite rim. -/
theorem hasOppositeRim_of_near (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u) {a δ : ℝ}
    (ha : a = 1 ∨ a = -1) {g g' : Space → ℂ}
    (hne : ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
      IsSectorExtension N L c₀ v o₀ g G → ∀ y ∈ sectorBox N L.sheets v o₀, G y ≠ -1)
    (hsame : ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
      IsSectorExtension N L c₀ v o₀ g G → ∀ f ∈ sectorFaces L.sheets v o₀,
        faceUnit L.sheets L.neg v f.1 f.2 = a → ∀ y ∈ faceBox N v f.1 f.2,
          3 / 4 ≤ a * (G y).im)
    (hopp : ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
      IsSectorExtension N L c₀ v o₀ g G → ∀ f ∈ sectorFaces L.sheets v o₀,
        faceUnit L.sheets L.neg v f.1 f.2 = -a → ∀ y ∈ faceBox N v f.1 f.2,
          (∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8) →
            (∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
              ∀ z ∈ faceBox N v h.1 h.2, ∃ q, δ < |y (axisIndex q) - z (axisIndex q)| * N) →
            a * (G y).im ≤ -(3 / 4))
    (hgraph : ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
      IsSectorExtension N L c₀ v o₀ g G → ∀ f ∈ sectorFaces L.sheets v o₀,
        faceUnit L.sheets L.neg v f.1 f.2 = -a → ∀ r s : Plane, r ≠ f.2 → s ≠ f.2 → r ≠ s →
          ¬(3 : ℤ) ∣ normalCoord r v →
          ∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a → h.2 ≠ r →
            h.1.side r = f.1.side r → (h.2 = s ∨ (h.2 = f.2 ∧ h.1.side s ≠ f.1.side s)) →
            ∀ y ∈ faceBox N v f.1 f.2,
              |y (axisIndex r) * N - normalCoord r v| ∈ Icc (1 / 8 : ℝ) (3 / 16) →
              |y (axisIndex s) * N - normalCoord s v| ≤ 1 / 4 → |(G y).im| ≤ 1 / 2 →
                a * fderiv ℝ (fun z => (G z).im) y
                  (EuclideanSpace.single (axisIndex s) (sideSgn (f.1.side s))) < 0)
    (hascent : ∃ W : Space → ℝ, ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
      IsSectorExtension N L c₀ v o₀ g G → ∃ W₀, IsSectorExtension N L c₀ v o₀ W W₀ ∧
        ∀ f ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v f.1 f.2 = -a →
          ∀ y ∈ faceBox N v f.1 f.2,
            (∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8) → -(3 / 4) ≤ a * (G y).im →
            (∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
              y ∉ faceBox N v h.1 h.2) →
            ∃ u : Space, u (axisIndex f.2) = 0 ∧
              (∀ q, q ≠ f.2 → y (axisIndex q) * N = normalCoord q v →
                0 ≤ sideSgn (f.1.side q) * u (axisIndex q)) ∧
              0 < fderiv ℝ W₀ y u ∧
              (|(G y).im| ≤ 3 / 4 → 0 < a * fderiv ℝ (fun z => (G z).im) y u))
    (hnear : IsRimNear N L c₀ g g') :
    HasOppositeRim N a δ L c₀ g' := by
  classical
  have ha1 : |a| = 1 := by rcases ha with rfl | rfl <;> simp
  have hclose : ∀ {x x' : ℝ}, |x' - x| ≤ 1 / 8 → |a * x' - a * x| ≤ 1 / 8 := fun h => by
    rw [← mul_sub, abs_mul, ha1, one_mul]
    exact h
  have him : ∀ {v o} {k G : Space → ℂ}, IsSectorExtension N L c₀ v o k G →
      IsSectorExtension N L c₀ v o (fun z => (k z).im) fun z => (G z).im := fun h =>
    ⟨Complex.imCLM.contDiff.comp h.1, fun z hz => congrArg Complex.im (h.2 hz)⟩
  have hface : ∀ {v o₀} {f : Octant × Plane}, f ∈ sectorFaces L.sheets v o₀ →
      ∀ y ∈ faceBox N v f.1 f.2, y ∈ sectorBox N L.sheets v o₀ := fun hf y hy =>
    mem_iUnion₂.2 ⟨_, (mem_sectorFaces.1 hf).1, hy.1⟩
  have hsector : ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G',
      IsSectorExtension N L c₀ v o₀ g' G' → ∀ y ∈ sectorBox N L.sheets v o₀, G' y ≠ -1 := by
    intro v o₀ ho G' hG' y hy hy'
    obtain ⟨G₁, G, hG₁, hG, c, -, hc⟩ := hnear v o₀ ho
    rw [(hG'.eqOn_fderiv hN hac ho hG₁).1 hy] at hy'
    obtain ⟨z, hz, hz'⟩ := (hc y hy).2.1 hy'
    exact hne v o₀ ho G hG z hz hz'
  refine ⟨fun y hy => ?_, hsector, fun v o₀ ho G' hG' f hf hfa y hy => ?_,
    fun v o₀ ho G' hG' f hf hfa y hy h58 hfar => ?_,
    fun v o₀ ho G' hG' f hf hfa r s hr hs hrs hv h hh hha hhr hside hpos y hy hyr hys hyi => ?_, ?_⟩
  · set p := latticeCoords N y
    have hbox : y ∈ octantBox N (nearestVertex p) (nearOctant p) :=
      mem_octantBox_iff.2 (nearOctant_mem p)
    have ho : SameRegion L.sheets c₀ (octantCube (nearestVertex p) (nearOctant p)) :=
      (hy _ _ hbox).1
    have hsec : y ∈ sectorBox N L.sheets (nearestVertex p) (nearOctant p) :=
      mem_iUnion₂.2 ⟨_, Relation.ReflTransGen.refl, hbox⟩
    obtain ⟨G', -, hG', -⟩ := hnear _ _ ho
    rw [← hG'.2 ⟨hsec, hy⟩]
    exact hsector _ _ ho G' hG' y hsec
  · obtain ⟨G₁, G, hG₁, hG, c, -, hc⟩ := hnear v o₀ ho
    rw [(hG'.eqOn_fderiv hN hac ho hG₁).1 (hface hf y hy)]
    have h₁ := abs_le.1 (hclose (hc y (hface hf y hy)).1)
    linarith [hsame v o₀ ho G hG f hf hfa y hy]
  · obtain ⟨G₁, G, hG₁, hG, c, -, hc⟩ := hnear v o₀ ho
    rw [(hG'.eqOn_fderiv hN hac ho hG₁).1 (hface hf y hy)]
    have h₁ := abs_le.1 (hclose (hc y (hface hf y hy)).1)
    linarith [hopp v o₀ ho G hG f hf hfa y hy h58 hfar]
  · obtain ⟨G₁, G, hG₁, hG, c, -, hc⟩ := hnear v o₀ ho
    have hbox := hface hf y hy
    rw [(hG'.eqOn_fderiv hN hac ho hG₁).1 hbox] at hyi
    rw [((him hG').eqOn_fderiv hN hac ho (him hG₁)).2 hbox]
    obtain ⟨hd, -, hcase⟩ := hc y hbox
    have hyi' : |(G y).im| ≤ 3 / 8 := by
      have := abs_sub_abs_le_abs_sub (G y).im (G₁ y).im
      rw [abs_sub_comm] at hd
      linarith
    rcases hcase with ⟨t, ht, hdt⟩ | ⟨r₀, hint, -, -, y₀, hy₀, hy₀q⟩
    · rw [hdt (by linarith), smul_apply, smul_eq_mul, mul_left_comm]
      exact mul_neg_of_pos_of_neg ht (hgraph v o₀ ho G hG f hf hfa r s hr hs hrs hv h hh hha
        hhr hside hpos y hy hyr hys (by linarith))
    exfalso
    have hr₀f : r₀ ≠ f.2 := fun e => hint _ (e ▸ hy.2)
    obtain ⟨hr₁, hr₂⟩ := hyr
    -- next to the vertex the crossing is inside the edge, where the sign is that of the first
    have hr₀ : r₀ = r := by
      by_contra hne₀
      obtain ⟨n, hn⟩ := (hy₀q r).2 (Ne.symm hne₀)
      have hd' := abs_le.1 (hn ▸ (hy₀q r).1)
      rcases abs_choice (y (axisIndex r) * N - normalCoord r v) with e | e <;> rw [e] at hr₁ hr₂
      · have h₃ : (normalCoord r v : ℝ) < n := by linarith
        have h₄ : (n : ℝ) < normalCoord r v + 1 := by linarith
        have h₅ : normalCoord r v < n := by exact_mod_cast h₃
        have h₆ : n < normalCoord r v + 1 := by exact_mod_cast h₄
        omega
      · have h₃ : (normalCoord r v : ℝ) - 1 < n := by linarith
        have h₄ : (n : ℝ) < normalCoord r v := by linarith
        have h₅ : normalCoord r v - 1 < n := by exact_mod_cast h₃
        have h₆ : n < normalCoord r v := by exact_mod_cast h₄
        omega
    subst hr₀
    have h3 : ∀ q, q = f.2 ∨ q = r₀ ∨ q = s :=
      (show ∀ p r s : Plane, r ≠ p → s ≠ p → r ≠ s → ∀ q, q = p ∨ q = r ∨ q = s by
        intro p r s h₁ h₂ h₃ q
        cases p <;> cases q <;> cases r <;> cases s <;> simp at h₁ h₂ h₃ ⊢) f.2 r₀ s hr hs hrs
    -- an integer near a vertex is its coordinate
    have hfix : ∀ q, q ≠ r₀ → y₀ (axisIndex q) * N = normalCoord q v := fun q hq => by
      have hnq : |y (axisIndex q) * N - normalCoord q v| ≤ 1 / 4 := by
        rcases h3 q with rfl | rfl | rfl
        · rw [hy.2, sub_self, abs_zero]
          norm_num
        · exact absurd rfl hq
        · exact hys
      obtain ⟨hd', hn⟩ := hy₀q q
      obtain ⟨n, hn⟩ := hn hq
      rw [hn] at hd' ⊢
      have h₁ := abs_le.1 hd'
      have h₂ := abs_le.1 hnq
      have : n = normalCoord q v := by
        have h₃ : ((n - normalCoord q v : ℤ) : ℝ) < 1 := by push_cast; linarith
        have h₄ : -1 < ((n - normalCoord q v : ℤ) : ℝ) := by push_cast; linarith
        have h₅ : n - normalCoord q v < 1 := by exact_mod_cast h₃
        have h₆ : -1 < n - normalCoord q v := by exact_mod_cast h₄
        omega
      rw [this]
    have hy₀h : y₀ ∈ faceBox N v h.1 h.2 := by
      refine ⟨fun q => ?_, hfix _ hhr⟩
      dsimp only
      by_cases hq : q = r₀
      · subst hq
        rw [hside]
        have h₁ := hy.1 q
        dsimp only at h₁
        have h₂ := abs_le.1 (hy₀q q).1
        cases hb : f.1.side q <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at h₁ ⊢
        · rw [abs_of_nonpos h₁.2] at hr₁ hr₂
          constructor <;> linarith
        · rw [abs_of_nonneg h₁.1] at hr₁ hr₂
          constructor <;> linarith
      · rw [hfix q hq, sub_self]
        split_ifs <;> norm_num
    have h₁ := hsame v o₀ ho G hG h hh hha y₀ hy₀h
    have h₂ : |a * (G y₀).im| ≤ 1 / 4 := by rwa [abs_mul, ha1, one_mul]
    linarith [(abs_le.1 h₂).2]
  exact exists_ascent_of_near hN hac ha hascent hnear

end FloerLinks.Lattice

end
