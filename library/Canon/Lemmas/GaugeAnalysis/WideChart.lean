/-
A chart round a surface that a curve meets oddly leaves no marked connection.
-/
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Lemmas.GaugeAnalysis.Irreducible.SurfaceParity
import Canon.Lemmas.GaugeAnalysis.Irreducible.TransverseBox
import Canon.Lemmas.GaugeAnalysis.Marking.SimplyConnected

/-!
# Charts round a surface that the curve meets oddly

A bundle is framed over the whole domain of each chart.  Over an injective chart whose image
contains a closed surface a lift off a curve therefore differs from the trivial lift by a double
cover of the surface less the crossings, and a marking needs monodromy `-1` round each of them.
As these sum to zero, a curve that crosses the surface oddly has no marked connection for such an
atlas.  So the shape of the chart domains matters.

## Main results

* `GaugeAnalysis.WideChart.exists_transport`: the transport of the difference of two lifts.
* `GaugeAnalysis.WideChart.transport_meridian`: round the curve of a marking it is one.
* `GaugeAnalysis.WideChart.isEmpty_markedConnection`: no marked connection.
-/

noncomputable section

namespace GaugeAnalysis.WideChart

open scoped Manifold ContDiff Topology Real Quaternion
open Set Filter Metric InstantonWeb InstantonFloer.Admissible FloerAnalysis
open GaugeAnalysis.Marking

section Lifts

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)} {P : BifoldBundle A}
  {R R' : Set M}

/-- The lift that is trivial in an injective chart, over an open subset of its image. -/
def chartLift (P : BifoldBundle A) {i : A.Index} (hinj : InjOn (A.chart i) (A.domain i))
    {N : Set M} (hN : IsOpen N) (hNi : N ⊆ A.chart i '' A.domain i) : SpinLift P N where
  pieces := {(i, A.domain i ∩ A.chart i ⁻¹' N)}
  isOpen_piece p hp := by
    rw [mem_singleton_iff.1 hp]
    exact ⟨(A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) hN,
      fun x hx => ⟨⟨hx.1, isFree_of_mem_domain hx.1⟩, hx.2⟩⟩
  exists_piece m hm := by
    obtain ⟨x, hx, e⟩ := hNi hm
    exact ⟨_, rfl, x, ⟨hx, by rwa [mem_preimage, e]⟩, e⟩
  lift _ _ _ _ := 1
  liftsRotation p hp q hq x hx y hy e := by
    rw [mem_singleton_iff] at hp hq
    subst hp hq
    obtain rfl : x = y := hinj hx.1 hy.1 e
    rw [P.transition_self _ _ ⟨hx.1, isFree_of_mem_domain hx.1⟩]
    exact FlatModel.liftsRotation_one
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Over open parts of the image the trivial lifts of a chart compare with a lift alike. -/
theorem exists_isComparison_chartLift {i : A.Index} (hinj : InjOn (A.chart i) (A.domain i))
    {N N' : Set M} (hN : IsOpen N) (hNi : N ⊆ A.chart i '' A.domain i) (hN' : IsOpen N')
    (hNi' : N' ⊆ A.chart i '' A.domain i) (hsub : N' ⊆ N) {L : SpinLift P R} {T : Set M}
    {u : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}
    (h : IsComparison L (chartLift P hinj hN hNi) T u) :
    ∃ v, IsComparison L (chartLift P hinj hN' hNi') T v := by
  have hq₀ : (i, A.domain i ∩ A.chart i ⁻¹' N) ∈ (chartLift P hinj hN hNi).pieces := rfl
  refine ⟨fun p _ x y => u p (i, A.domain i ∩ A.chart i ⁻¹' N) x y,
    fun p hp q hq x hx y hy e hT => ?_,
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hT => ?_,
    fun p hp q hq U ψ hψ => ?_⟩
  · obtain rfl := mem_singleton_iff.1 hq
    exact h.liftsRotation p hp _ hq₀ x hx y ⟨hy.1, hsub hy.2⟩ e hT
  · obtain rfl := mem_singleton_iff.1 hq
    obtain rfl := mem_singleton_iff.1 hq'
    exact h.comp_lift p hp p' hp' _ hq₀ _ hq₀ x hx x' hx' y ⟨hy.1, hsub hy.2⟩ y'
      ⟨hy'.1, hsub hy'.2⟩ e e' e'' hT
  · obtain rfl := mem_singleton_iff.1 hq
    exact (h.continuousOn p hp _ hq₀ U ψ hψ).mono fun r hr =>
      ⟨hr.1, ⟨hr.2.1.1, hsub hr.2.1.2⟩, hr.2.2⟩

/-- **The transport of the difference of two lifts.**  Over an open set two lifts of one bundle
differ by a double cover: there is an invariant of paths modulo two with a potential for each
comparison over an open part, and two comparisons differ by the sign of their potentials. -/
theorem exists_transport (L : SpinLift P R) (L' : SpinLift P R') {O : Set M} (hO : IsOpen O)
    (hR : O ⊆ R) (hR' : O ⊆ R') :
    ∃ Θ : ∀ ⦃x y : O⦄, Path x y → ZMod 2, IsPathInvariant Θ ∧ ∀ W W' : Set M, IsOpen W →
      W ⊆ O → IsOpen W' → W' ⊆ O → ∀ u u', IsComparison L L' W u → IsComparison L L' W' u' →
      ∃ χ χ' : O → ZMod 2,
        (∀ (x y : O) (p : Path x y), (∀ t, (p t : M) ∈ W) → Θ p = χ y - χ x) ∧
        (∀ (x y : O) (p : Path x y), (∀ t, (p t : M) ∈ W') → Θ p = χ' y - χ' x) ∧
        ∀ z : O, (z : M) ∈ W ∩ W' → ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
          A.chart p.1 x = A.chart q.1 y → A.chart p.1 x = z →
            u' p q x y = paritySign (χ' z - χ z) • u p q x y := by
  classical
  let ι : Type _ := {a : Set M × (A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n →
    Coord n → ℍ[ℝ]) // IsOpen a.1 ∧ a.1 ⊆ O ∧ IsComparison L L' a.1 a.2}
  choose ε hεc hε' hε using fun a b : ι =>
    (a.2.2.2.mono (inter_subset_left : a.1.1 ∩ b.1.1 ⊆ _)).exists_relSign
      (b.2.2.2.mono inter_subset_right) (fun z hz => hR (a.2.2.1 hz.1))
      (fun z hz => hR' (a.2.2.1 hz.1))
  have hcoc : ∀ a b c : ι, ∀ z ∈ a.1.1 ∩ b.1.1 ∩ c.1.1,
      signParity (ε b c z) + signParity (ε a b z) = signParity (ε a c z) := by
    intro a b c z hz
    obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece z (hR (a.2.2.1 hz.1.1))
    obtain ⟨q, hq, y, hy, e⟩ := L'.exists_piece _ (hR' (a.2.2.1 hz.1.1))
    have kab := hε a b p hp q hq x hx y hy e.symm hz.1
    have kac := hε a c p hp q hq x hx y hy e.symm ⟨hz.1.1, hz.2⟩
    have kbc := hε b c p hp q hq x hx y hy e.symm ⟨hz.1.2, hz.2⟩
    rw [kab, smul_smul, kac] at kbc
    have hne : a.1.2 p q x y ≠ 0 := fun h0 => by
      simpa [h0] using (a.2.2.2.liftsRotation p hp q hq x hx y hy e.symm hz.1.1).1
    rw [smul_left_injective ℝ hne kbc, signParity_mul (hε' b c _ ⟨hz.1.2, hz.2⟩)
      (hε' a b _ hz.1)]
  obtain ⟨Θ, χ, hΘ, hχ, hpot⟩ := exists_pathInvariant_of_cocycle (X := O)
    (V := fun a : ι => ((↑) : O → M) ⁻¹' a.1.1) (g := fun a b (z : O) => signParity (ε a b z))
    (fun a => a.2.1.preimage continuous_subtype_val)
    (fun z => by
      obtain ⟨N, u, hN, hzN, hu⟩ := exists_isComparison_nhds L L' (hR z.2) (hR' z.2)
      exact ⟨⟨(N ∩ O, u), hN.inter hO, inter_subset_right, hu.mono inter_subset_left⟩, hzN, z.2⟩)
    (fun a b => (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
      have hev := eventually_eq_of_continuousOn_sign (hεc a b) (hε' a b)
        (show (z.1 : M) ∈ a.1.1 ∩ b.1.1 from z.2)
      rw [(a.2.1.inter b.2.1).nhdsWithin_eq z.2] at hev
      filter_upwards [((continuous_subtype_val.comp continuous_subtype_val).tendsto z).eventually
        hev] with y hy
      simp only [Function.comp_apply] at hy
      simp only [Set.domRestrict_apply, hy])
    (fun a b c z hz => hcoc a b c z hz)
  refine ⟨Θ, hΘ, fun W W' hW hWO hW' hWO' u u' hu hu' => ?_⟩
  let a : ι := ⟨(W, u), hW, hWO, hu⟩
  let b : ι := ⟨(W', u'), hW', hWO', hu'⟩
  refine ⟨χ a, χ b, hpot a, hpot b, fun z hz p hp q hq x hx y hy e ez => ?_⟩
  have k := hε b a p hp q hq x hx y hy e (ez.symm ▸ ⟨hz.2, hz.1⟩)
  rw [ez] at k
  rw [hχ a b z hz, add_sub_cancel_left, paritySign_signParity (hε' b a _ ⟨hz.2, hz.1⟩)]
  rw [show u p q x y = ε b a z • u' p q x y from k, smul_smul]
  rcases hε' b a _ ⟨hz.2, hz.1⟩ with h | h <;> simp [h]

end Lifts

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {w : Set M}

/-- **Round the curve of a marking the transport is one.**  In a product neighbourhood of a point
of the curve inside an injective chart, the difference of the marking from the trivial lift of the
chart changes sign round a small circle, since otherwise the marking would extend. -/
theorem transport_meridian (c : MarkedConnection A univ w) {i : A.Index}
    (hinj : InjOn (A.chart i) (A.domain i))
    {Θ : ∀ ⦃x y : ↥(A.chart i '' A.domain i \ w)⦄, Path x y → ZMod 2} (hΘ : IsPathInvariant Θ)
    (hp : ∀ W W' : Set M, IsOpen W → W ⊆ A.chart i '' A.domain i \ w → IsOpen W' →
      W' ⊆ A.chart i '' A.domain i \ w → ∀ u u',
      IsComparison c.spin (chartLift c.bundle hinj
        (A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl) Subset.rfl) W u →
      IsComparison c.spin (chartLift c.bundle hinj
        (A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl) Subset.rfl) W' u' →
      ∃ χ χ' : ↥(A.chart i '' A.domain i \ w) → ZMod 2,
        (∀ (x y : ↥(A.chart i '' A.domain i \ w)) (p : Path x y),
          (∀ t, (p t : M) ∈ W) → Θ p = χ y - χ x) ∧
        (∀ (x y : ↥(A.chart i '' A.domain i \ w)) (p : Path x y),
          (∀ t, (p t : M) ∈ W') → Θ p = χ' y - χ' x) ∧
        ∀ z : ↥(A.chart i '' A.domain i \ w), (z : M) ∈ W ∩ W' → ∀ p ∈ c.spin.pieces,
          ∀ q ∈ (chartLift c.bundle hinj (A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl)
            Subset.rfl).pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
          A.chart p.1 x = A.chart q.1 y → A.chart p.1 x = z →
            u' p q x y = paritySign (χ' z - χ z) • u p q x y)
    (Ψ : OpenPartialHomeomorph M (ℝ × ℂ)) {δ : ℝ} (hδ : modelBox δ ⊆ Ψ.target)
    (himg : Ψ.symm '' modelBox δ ⊆ A.chart i '' A.domain i)
    (haxis : ∀ p ∈ modelBox δ, Ψ.symm p ∈ w ↔ p.2 = 0) {r : ℝ} (hr : 0 < r) (hrδ : r < δ)
    {cv : Circle → ↥(A.chart i '' A.domain i \ w)} (hcv : Continuous cv)
    (hcvΨ : ∀ z : Circle, (cv z : M) = Ψ.symm (0, r * (z : ℂ))) :
    Θ (curvePath cv hcv 0 (2 * π)) = 1 := by
  classical
  have hi : IsOpen (A.chart i '' A.domain i) := A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl
  set L₀ := chartLift c.bundle hinj hi Subset.rfl
  have hOR : A.chart i '' A.domain i \ w ⊆ univ \ (∅ ∪ w) := fun z hz =>
    ⟨trivial, by simpa using hz.2⟩
  set W : ℝ → Set M := fun s => Ψ.symm '' slitBox δ s with hW
  have hWo : ∀ s, IsOpen (W s) := fun s =>
    Ψ.isOpen_image_symm_of_subset_target (isOpen_slitBox δ s) fun p hp => hδ hp.1
  have hWO : ∀ s, W s ⊆ A.chart i '' A.domain i \ w := by
    rintro s _ ⟨p, hp, rfl⟩
    exact ⟨himg (mem_image_of_mem _ hp.1),
      fun h => snd_ne_zero_of_mem_slitBox hp ((haxis p hp.1).1 h)⟩
  have hcomp : ∀ s, s = 1 ∨ s = -1 → ∃ u, IsComparison c.spin L₀ (W s) u := by
    intro s hs
    obtain ⟨hstar, hmem⟩ := starConvex_slitBox hr hrδ hs
    have : ContractibleSpace (slitBox δ s) := hstar.contractibleSpace ⟨_, hmem⟩
    have : LocallyPathConnectedSpace (slitBox δ s) := (isOpen_slitBox δ s).locallyPathConnectedSpace
    let e : slitBox δ s ≃ₜ W s :=
      { toFun := fun p => ⟨Ψ.symm p.1, p.1, p.2, rfl⟩
        invFun := fun m => ⟨Ψ m.1, by
          obtain ⟨p, hp, e⟩ := m.2
          rw [← e, Ψ.right_inv (hδ hp.1)]
          exact hp⟩
        left_inv := fun p => Subtype.ext (Ψ.right_inv (hδ p.2.1))
        right_inv := fun m => by
          obtain ⟨p, hp, e⟩ := m.2
          refine Subtype.ext ?_
          show Ψ.symm (Ψ m.1) = m.1
          rw [← e, Ψ.right_inv (hδ hp.1)]
        continuous_toFun := Continuous.subtype_mk
          (Ψ.continuousOn_symm.comp_continuous continuous_subtype_val fun p => hδ p.2.1) _
        continuous_invFun := by
          refine Continuous.subtype_mk (Ψ.continuousOn.comp_continuous continuous_subtype_val
            fun m => ?_) _
          obtain ⟨p, hp, e⟩ := m.2
          rw [← e]
          exact Ψ.map_target (hδ hp.1) }
    have : ContractibleSpace (W s) := e.symm.contractibleSpace
    have : LocallyPathConnectedSpace (W s) := e.symm.isOpenEmbedding.locallyPathConnectedSpace
    exact exists_isComparison_of_simplyConnected c.spin L₀ (hWo s)
      (fun z hz => hOR (hWO s hz)) fun z hz => (hWO s hz).1
  obtain ⟨u₁, hu₁⟩ := hcomp 1 (Or.inl rfl)
  obtain ⟨u₂, hu₂⟩ := hcomp (-1) (Or.inr rfl)
  obtain ⟨χ₁, χ₂, h₁, h₂, hsign⟩ := hp _ _ (hWo 1) (hWO 1) (hWo (-1)) (hWO (-1)) u₁ u₂ hu₁ hu₂
  -- the three arcs of the circle
  have hmem : ∀ θ : ℝ, ((0 : ℝ), (r : ℂ) * Circle.exp θ) ∈ modelBox δ := fun θ => by
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_eq_abs, abs_of_pos hr]
    exact hrδ
  have hcoord : ∀ θ : ℝ, ((r : ℂ) * Circle.exp θ).im = r * Real.sin θ ∧
      ((r : ℂ) * Circle.exp θ).re = r * Real.cos θ := fun θ => by
    constructor <;> simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  have hside : ∀ (s : ℝ) (θ : ℝ), (Real.sin θ ≠ 0 ∨ 0 < s * Real.cos θ) →
      (cv (Circle.exp θ) : M) ∈ W s := fun s θ hθ => by
    refine ⟨_, ⟨hmem θ, ?_⟩, (hcvΨ _).symm⟩
    dsimp only
    rw [(hcoord _).1, (hcoord _).2]
    rcases hθ with h | h
    · exact Or.inl (mul_ne_zero hr.ne' h)
    · right
      rw [mul_left_comm]
      exact mul_pos hr h
  have harc : ∀ (s : ℝ) (a : ↥(A.chart i '' A.domain i \ w) → ZMod 2),
      (∀ (x y : ↥(A.chart i '' A.domain i \ w)) (p : Path x y),
        (∀ t, (p t : M) ∈ W s) → Θ p = a y - a x) →
      ∀ α β : ℝ, (∀ θ ∈ uIcc α β, Real.sin θ ≠ 0 ∨ 0 < s * Real.cos θ) →
        Θ (curvePath cv hcv α β) = a (cv (Circle.exp β)) - a (cv (Circle.exp α)) := by
    intro s a ha α β hαβ
    refine ha _ _ _ fun t => hside s _ (hαβ _ ?_)
    exact (convex_uIcc α β) left_mem_uIcc right_mem_uIcc (by linarith [t.2.2]) t.2.1 (by ring)
  have hsin : ∀ θ : ℝ, (0 < θ ∧ θ < π) ∨ (π < θ ∧ θ < 2 * π) → Real.sin θ ≠ 0 := by
    rintro θ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    · rw [← Real.sin_sub_two_pi]
      exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
  have hpi := Real.pi_pos
  have A1 := harc 1 χ₁ h₁ 0 (π / 2) fun θ hθ => by
    rw [uIcc_of_le (by linarith)] at hθ
    rcases eq_or_lt_of_le hθ.1 with h | h
    · right; simp [← h]
    · exact Or.inl (hsin θ (Or.inl ⟨h, by linarith [hθ.2]⟩))
  have A2 := harc (-1) χ₂ h₂ (π / 2) (3 * π / 2) fun θ hθ => by
    rw [uIcc_of_le (by linarith)] at hθ
    rcases eq_or_ne θ π with rfl | h
    · right; simp
    · rcases lt_or_gt_of_ne h with h | h
      · exact Or.inl (hsin θ (Or.inl ⟨by linarith [hθ.1], h⟩))
      · exact Or.inl (hsin θ (Or.inr ⟨h, by linarith [hθ.2]⟩))
  have A3 := harc 1 χ₁ h₁ (3 * π / 2) (2 * π) fun θ hθ => by
    rw [uIcc_of_le (by linarith)] at hθ
    rcases eq_or_lt_of_le hθ.2 with h | h
    · right; simp [h]
    · exact Or.inl (hsin θ (Or.inr ⟨by linarith [hθ.1], h⟩))
  set top := cv (Circle.exp (π / 2)) with htop
  set bot := cv (Circle.exp (3 * π / 2)) with hbot
  rw [← hΘ.curvePath_trans hcv 0 (3 * π / 2) (2 * π), ← hΘ.curvePath_trans hcv 0 (π / 2)
    (3 * π / 2), A1, A2, A3, Circle.exp_zero, Circle.exp_two_pi, arcs_sum]
  refine (show ∀ d : ZMod 2, d ≠ 0 → d = 1 by decide) _ fun h0 => ?_
  rw [sub_eq_zero] at h0
  -- equal signs on the two sides would extend the marking
  obtain ⟨ε, hεc, hε', hε⟩ := (hu₁.mono (inter_subset_left : W 1 ∩ W (-1) ⊆ _)).exists_relSign
    (hu₂.mono inter_subset_right) (fun z hz => hOR (hWO 1 hz.1)) (fun z hz => (hWO 1 hz.1).1)
  have hεχ : ∀ z : ↥(A.chart i '' A.domain i \ w), (z : M) ∈ W 1 ∩ W (-1) →
      ε z = paritySign (χ₂ z - χ₁ z) := by
    intro z hz
    obtain ⟨p, hp', x, hx, e⟩ := c.spin.exists_piece z (hOR z.2)
    obtain ⟨q, hq, y, hy, e'⟩ := L₀.exists_piece z z.2.1
    have k₁ := hε p hp' q hq x hx y hy (e.trans e'.symm) (e.symm ▸ hz)
    rw [hsign z hz p hp' q hq x hx y hy (e.trans e'.symm) e, e] at k₁
    have hne : u₁ p q x y ≠ 0 := fun h0 => by
      simpa [h0] using (hu₁.liftsRotation p hp' q hq x hx y hy (e.trans e'.symm)
        (e.symm ▸ hz.1)).1
    exact (smul_left_injective ℝ hne k₁).symm
  have hbox : Convex ℝ (modelBox δ) := (convex_Ioo (-δ) δ).prod (convex_ball (0 : ℂ) δ)
  have himl : IsLinearMap ℝ fun q : ℝ × ℂ => q.2.im := ⟨by simp, by simp⟩
  have hconst : ∀ S : Set (ℝ × ℂ), Convex ℝ S → (∀ q ∈ S, q ∈ modelBox δ ∧ q.2.im ≠ 0) →
      ∀ a ∈ S, ∀ b ∈ S, ε (Ψ.symm a) = ε (Ψ.symm b) := by
    intro S hS hSb a ha b hb
    have hmaps : MapsTo Ψ.symm S (W 1 ∩ W (-1)) := fun q hq =>
      ⟨⟨q, ⟨(hSb q hq).1, Or.inl (hSb q hq).2⟩, rfl⟩, ⟨q, ⟨(hSb q hq).1, Or.inl (hSb q hq).2⟩, rfl⟩⟩
    have hcont : ContinuousOn (fun q => ε (Ψ.symm q)) S :=
      hεc.comp (Ψ.continuousOn_symm.mono fun q hq => hδ (hSb q hq).1) hmaps
    have hno : ∀ a ∈ S, ∀ b ∈ S, ε (Ψ.symm a) = -1 → ε (Ψ.symm b) = 1 → False := by
      intro a ha b hb ea eb
      obtain ⟨q, hq, e⟩ := hS.isPreconnected.intermediate_value ha hb hcont
        (show (0 : ℝ) ∈ Icc (ε (Ψ.symm a)) (ε (Ψ.symm b)) by rw [ea, eb]; norm_num)
      rcases hε' _ (hmaps hq) with h | h <;> norm_num [h] at e
    rcases hε' _ (hmaps ha) with e | e <;> rcases hε' _ (hmaps hb) with e' | e'
    · rw [e, e']
    · exact absurd (hno b hb a ha e' e) id
    · exact absurd (hno a ha b hb e e') id
    · rw [e, e']
  have htop' : ∀ θ : ℝ, Real.sin θ ≠ 0 → (cv (Circle.exp θ) : M) ∈ W 1 ∩ W (-1) := fun θ hθ =>
    ⟨hside 1 θ (Or.inl hθ), hside (-1) θ (Or.inl hθ)⟩
  have hs1 : (0 : ℝ) < Real.sin (π / 2) := by simp
  have hs2 : Real.sin (3 * π / 2) < 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi]
    simp
  set k : ℝ := ε (top : M) with hk
  have hbk : ε (bot : M) = k := by
    rw [hεχ _ (htop' _ hs2.ne), h0, ← hεχ _ (htop' _ hs1.ne')]
  have hall : ∀ z ∈ W 1 ∩ W (-1), ε z = k := by
    rintro _ ⟨⟨p, hp₁, rfl⟩, p', hp₂, e⟩
    obtain rfl : p' = p := Ψ.symm.injOn (hδ hp₂.1) (hδ hp₁.1) e
    have hi' : p'.2.im ≠ 0 := fun hi' => by
      have h1 := hp₁.2.resolve_left (not_not_intro hi')
      have h2 := hp₂.2.resolve_left (not_not_intro hi')
      linarith
    rcases lt_or_gt_of_ne hi' with h | h
    · rw [← hbk, hbot, hcvΨ]
      exact hconst {q | q ∈ modelBox δ ∧ q.2.im < 0}
        (hbox.inter (convex_halfSpace_lt himl 0)) (fun q hq => ⟨hq.1, hq.2.ne⟩) _ ⟨hp₁.1, h⟩ _
        ⟨hmem _, by dsimp only; rw [(hcoord _).1]; exact mul_neg_of_pos_of_neg hr hs2⟩
    · rw [hk, htop, hcvΨ]
      exact hconst {q | q ∈ modelBox δ ∧ 0 < q.2.im}
        (hbox.inter (convex_halfSpace_gt himl 0)) (fun q hq => ⟨hq.1, hq.2.ne'⟩) _ ⟨hp₁.1, h⟩ _
        ⟨hmem _, by dsimp only; rw [(hcoord _).1]; exact mul_pos hr hs1⟩
  have hk1 : k = 1 ∨ k = -1 := hε' _ (htop' _ hs1.ne')
  set N : Set M := Ψ.symm '' modelBox δ
  have hNo : IsOpen N := Ψ.isOpen_image_symm_of_subset_target (isOpen_modelBox δ) hδ
  let U : Bool → Set M := fun b => cond b (W 1) (W (-1))
  have hglue : ∃ v, IsComparison c.spin L₀ (N \ w) v := by
    refine exists_isComparison_glue (O := U) (fun b => by cases b <;> exact hWo _) ?_
      (v := fun b => cond b u₁ fun p q x y => k • u₂ p q x y) (fun b => ?_) ?_
    · rintro _ ⟨⟨p, hp', rfl⟩, hzw⟩
      rcases mem_slitBox_or hp' fun h => hzw ((haxis p hp').2 h) with h | h
      · exact mem_iUnion.2 ⟨true, p, h, rfl⟩
      · exact mem_iUnion.2 ⟨false, p, h, rfl⟩
    · cases b
      · exact ((hu₂.smul (ε := fun _ => k) continuousOn_const fun _ _ => hk1)).mono
          inter_subset_right
      · exact hu₁.mono inter_subset_right
    · intro a b p hp' q hq x hx y hy e hz
      have key : A.chart p.1 x ∈ W 1 → A.chart p.1 x ∈ W (-1) →
          k • u₂ p q x y = u₁ p q x y := fun m1 m2 => by
        rw [hε p hp' q hq x hx y hy e ⟨m1, m2⟩, hall _ ⟨m1, m2⟩, smul_smul]
        rcases hk1 with h | h <;> simp [h]
      cases a <;> cases b
      · rfl
      · exact key hz.2 hz.1.2
      · exact (key hz.1.2 hz.2).symm
      · rfl
  obtain ⟨v, hv⟩ := hglue
  obtain ⟨v', hv'⟩ := exists_isComparison_chartLift hinj hi Subset.rfl hNo himg himg hv
  have h00 : ((0 : ℝ), (0 : ℂ)) ∈ modelBox δ :=
    ⟨⟨by linarith, by linarith⟩, mem_ball_self (by linarith)⟩
  exact (c.isMarking.2 (Ψ.symm (0, 0)) ⟨⟨(haxis _ h00).2 rfl, trivial⟩, notMem_empty _⟩).2 N hNo
    (mem_image_of_mem _ h00) (fun z _ => ⟨trivial, notMem_empty z⟩)
    (chartLift c.bundle hinj hNo himg) (isCompatible_one_iff.2 ⟨v', hv'⟩)

/-- **A chart round a fibre that the curve meets oddly leaves no marked connection.**  If an
injective chart of an oriented atlas of a closed three-manifold contains the regular fibre over
`1` of a map to the circle, and a closed curve crosses this fibre an odd number of times, then no
connection is marked by the curve. -/
theorem isEmpty_markedConnection [T2Space M] [CompactSpace M] {θ : M → ℂ} (hA : A.IsOriented)
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ m, ‖θ m‖ = 1)
    (hreg : ∀ m, θ m = 1 → Manifold.angularForm I θ m ≠ 0) (hw : IsTransverseCurve I θ w)
    (hodd : Odd (w ∩ {m | θ m = 1}).ncard) {i : A.Index}
    (hinj : InjOn (A.chart i) (A.domain i)) (hR : {m | θ m = 1} ⊆ A.chart i '' A.domain i) :
    IsEmpty (MarkedConnection A univ w) := by
  classical
  refine ⟨fun c => ?_⟩
  obtain ⟨cs, hS⟩ := exists_riemannSurface_fibre hA hθ hθ1 hreg
  have : CompactSpace {m // θ m = 1} :=
    isCompact_iff_compactSpace.1 (isClosed_eq hθ.continuous continuous_const).isCompact
  have hfin := finite_crossings (A := A) (fun p hp => exists_levelChart hθ hreg hp) hθ hθ1 hw
  have hfin' : {q : {m // θ m = 1} | q.1 ∈ w}.Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun q hq => ⟨hq, q.2⟩
  set P : Finset {m // θ m = 1} := hfin'.toFinset with hP
  set U : TopologicalSpace.Opens {m // θ m = 1} :=
    ⟨(P : Set {m // θ m = 1})ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩ with hU
  have hi : IsOpen (A.chart i '' A.domain i) := A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl
  have hwc : IsClosed w := by
    obtain ⟨n, cw, -, -, hweq, -⟩ := hw
    rw [hweq]
    exact isClosed_iUnion_of_finite fun k => (isCompact_range (cw k).2.continuous).isClosed
  have hO : IsOpen (A.chart i '' A.domain i \ w) := hi.sdiff hwc
  obtain ⟨Θ, hΘ, hp⟩ := exists_transport c.spin (chartLift c.bundle hinj hi Subset.rfl) hO
    (fun z hz => ⟨trivial, by simpa using hz.2⟩) fun z hz => hz.1
  have hoff : ∀ q : U, q.1.1 ∈ A.chart i '' A.domain i \ w := fun q =>
    ⟨hR q.1.2, fun h => q.2 (by simpa [hP] using h)⟩
  set f : U → ↥(A.chart i '' A.domain i \ w) := fun q => ⟨q.1.1, hoff q⟩
  have hfc : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  set Θ' : ∀ ⦃x y : U⦄, Path x y → ZMod 2 := fun _ _ p => Θ (p.map hfc) with hΘ'
  have hΘ'i : IsPathInvariant Θ' :=
    { trans := fun {x y z} p q => by
        simp only [hΘ', Path.map_trans, hΘ.trans]
      homotopic := fun {x y p q} h => hΘ.homotopic (h.map ⟨f, hfc⟩) }
  have hsum := sum_circle_eq_zero (P := P) (U := U) rfl hΘ'i
    (a := fun _ => (1 : ZMod 2)) fun q hq => by
    have hqw : q.1 ∈ w := by simpa [hP] using hq
    obtain ⟨Φ, hΦ⟩ := exists_levelChart (A := A) hθ hreg q.2
    obtain ⟨Ψ, δ, hδ, hbox, hsub, haxis, hslice⟩ := exists_box hθ hθ1 hw Φ hqw hΦ
      (chartAt ℂ q) (mem_chart_source ℂ q) (hi.mem_nhds (hR q.2))
    refine ⟨(chartAt ℂ q).source ∩ chartAt ℂ q ⁻¹' ball (chartAt ℂ q q) δ,
      ((chartAt ℂ q).isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨mem_chart_source ℂ q, mem_ball_self hδ⟩, fun r hr htgt hdisc cv hcv hcvr => ?_⟩
    have hrδ : r < δ := by
      have hmem : chartAt ℂ q q + (r : ℂ) ∈ closedBall (chartAt ℂ q q) r := by
        simp [dist_eq_norm, abs_of_pos hr]
      have h := (hdisc (mem_image_of_mem _ hmem)).2
      rw [mem_preimage, (chartAt ℂ q).right_inv (htgt hmem), mem_ball, dist_eq_norm] at h
      simpa [abs_of_pos hr] using h
    have hcvΨ : ∀ z : Circle, ((f ∘ cv) z : M) = Ψ.symm (0, r * (z : ℂ)) := fun z => by
      rw [hslice _ (by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe,
        mul_one, Real.norm_eq_abs, abs_of_pos hr]; exact hrδ)]
      exact congrArg Subtype.val (hcvr z)
    rw [← transport_meridian c hinj hΘ hp Ψ hbox hsub haxis hr hrδ (hfc.comp hcv) hcvΨ]
    exact IsPathInvariant.congr Θ _ _ fun t => rfl
  rw [Finset.sum_const, nsmul_one, ZMod.natCast_eq_zero_iff_even] at hsum
  refine Nat.not_even_iff_odd.2 hodd ?_
  convert hsum using 1
  rw [← Set.ncard_coe_finset, hP, hfin'.coe_toFinset,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext m
  exact ⟨fun h => ⟨⟨m, h.2⟩, h.1, rfl⟩, by rintro ⟨q, hq, rfl⟩; exact ⟨hq, q.2⟩⟩

end GaugeAnalysis.WideChart

end
