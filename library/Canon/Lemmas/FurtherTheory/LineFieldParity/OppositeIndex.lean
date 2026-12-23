/-
Indices of line fields that are given by opposite points.
-/
import Canon.Lemmas.FurtherTheory.LineFieldParity.PolarPairs
import Canon.Lemmas.FurtherTheory.LineFieldParity.Pushes
import Canon.Lemmas.Topology.LogPieces
import Canon.Lemmas.Topology.PiecewiseLinear.GleamIndexUnique

/-!
# Line fields given by opposite points

If in a chart at a singular point the two points of each pair are opposite, the pairs have an
index there.  It is a half-integer, and an integer exactly when the two points over a circle about
the singular point can be told apart continuously.

## Main results

* `LineFieldParity.exists_hasIndexAt_of_opposite`: the index.
-/

open Set Topology Filter Metric Geometry Geometry.SimplicialComplex
  Geometry.SimplicialComplex.GleamIndex HandleCalculus.LineField
open scoped Real

namespace LineFieldParity

/-- The complex number with given norm and number of turns. -/
noncomputable def polar (ρ t : ℝ) : ℂ :=
  ρ * Complex.exp ((2 * π * t : ℝ) * Complex.I)

theorem continuous_polar : Continuous fun p : ℝ × ℝ => polar p.1 p.2 := by
  unfold polar
  fun_prop

theorem norm_polar {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) : ‖polar ρ t‖ = ρ := by
  rw [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ]

theorem polar_add_one (ρ t : ℝ) : polar ρ (t + 1) = polar ρ t := by
  rw [polar, polar, show ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
    (2 * π * t : ℝ) * Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

theorem exists_eq_add_of_polar_eq {ρ t t' : ℝ} (hρ : 0 < ρ) (h : polar ρ t = polar ρ t') :
    ∃ n : ℤ, t' = t + n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') h.symm)
  refine ⟨n, ?_⟩
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h3 : (t' : ℂ) = t + n := mul_right_cancel₀ h2 (by push_cast at hn; linear_combination hn)
  exact_mod_cast h3

theorem exists_polar_eq {q : ℂ} : ∃ t, polar ‖q‖ t = q :=
  ⟨q.arg / (2 * π), by
    rw [polar, mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.norm_mul_exp_arg_mul_I]⟩

theorem planePoint_polar (ρ t : ℝ) :
    planePoint (polar ρ t) = ![ρ * Real.cos (2 * π * t), ρ * Real.sin (2 * π * t), 0, 0] := by
  rw [planePoint_eq, polar, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
  {C N : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {g : (Fin 4 → ℝ) → E} {r : ℝ}

theorem continuous_planePoint : Continuous planePoint := by
  simp only [funext planePoint_eq]
  fun_prop

theorem planePoint_mem_cube {w : ℂ} (hw : ‖w‖ ≤ 1) : planePoint w ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  rw [planePoint_eq]
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith

omit [NormedSpace ℝ E] in
/-- The sheet is parametrised by a disc of its plane in a chart. -/
theorem exists_sheet_param (hC : IsCompact C) (hf : ContinuousOn f C) (hNC : N ⊆ C)
    (honly : ∀ y ∈ N, ∀ z ∈ C, f z = f y → z = y) (hg : ContinuousOn g (Icc (-1) 1)) (hr : r ≤ 1)
    (hdisc : ∀ q ∈ closedBall (0 : ℂ) r, ∃ y ∈ N, f y = g ![q.re, q.im, 0, 0]) :
    ∃ Z : ℂ → Fin k → ℝ, ContinuousOn Z (closedBall 0 r) ∧
      ∀ w ∈ closedBall (0 : ℂ) r, Z w ∈ N ∧ f (Z w) = g (planePoint w) := by
  have hgp : ContinuousOn (fun w => g (planePoint w)) (closedBall 0 r) :=
    hg.comp continuous_planePoint.continuousOn fun w hw =>
      planePoint_mem_cube ((mem_closedBall_zero_iff.1 hw).trans hr)
  have hA : IsCompact (C ∩ f ⁻¹' ((fun w => g (planePoint w)) '' closedBall 0 r)) :=
    hC.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hC.isClosed
      ((isCompact_closedBall _ _).image_of_continuousOn hgp).isClosed) inter_subset_left
  have hAN : ∀ z ∈ C ∩ f ⁻¹' ((fun w => g (planePoint w)) '' closedBall 0 r), z ∈ N := by
    rintro z ⟨hz, w, hw, e⟩
    obtain ⟨y, hy, hyw⟩ := hdisc w hw
    exact honly y hy z hz (e.symm.trans (hyw.trans rfl).symm) ▸ hy
  obtain ⟨F, hF, hFf⟩ := hA.exists_continuousOn_comp_eq (hf.mono inter_subset_left)
    (fun z hz z' hz' e => honly z' (hAN z' hz') z hz.1 e) continuousOn_id
  have hm : ∀ w ∈ closedBall (0 : ℂ) r, ∃ y ∈ C ∩ f ⁻¹' ((fun w => g (planePoint w)) ''
      closedBall 0 r), f y = g (planePoint w) := fun w hw => by
    obtain ⟨y, hy, hyw⟩ := hdisc w hw
    exact ⟨y, ⟨hNC hy, w, hw, hyw.symm⟩, hyw⟩
  refine ⟨fun w => F (g (planePoint w)), hF.comp hgp fun w hw => hm w hw, fun w hw => ?_⟩
  obtain ⟨y, hy, hyw⟩ := hm w hw
  have e : F (g (planePoint w)) = y := hyw ▸ hFf y hy
  exact (congrArg (fun z => z ∈ N ∧ f z = g (planePoint w)) e).mpr ⟨hAN y hy, hyw⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Logarithms of the normal coordinates of points of the same opposite pair. -/
theorem exp_two_mul_eq (hg : InjOn g (Icc (-1) 1)) {a b a' b' : Fin 4 → ℝ} (ha : a ∈ Icc (-1) 1)
    (hb : b ∈ Icc (-1) 1) (ha' : a' ∈ Icc (-1) 1) (h : s(g a, g b) = s(g a', g b')) {l l' : ℂ}
    (hl : normalCoord a = Complex.exp l) (hb0 : normalCoord b = -Complex.exp l)
    (hl' : normalCoord a' = Complex.exp l') : Complex.exp (2 * l') = Complex.exp (2 * l) := by
  rw [two_mul, two_mul, Complex.exp_add, Complex.exp_add, ← hl']
  rcases Sym2.eq_iff.1 h with ⟨e, -⟩ | ⟨-, e⟩
  · rw [← hg ha ha' e, hl]
  · rw [← hg hb ha' e, hb0, neg_mul_neg]

/-- Opposite pairs over polar coordinates have, in the chart, two continuous points, and a
logarithm of the normal coordinate of the first changes by a constant in each turn. -/
theorem exists_turn_log {δ ρ ε : ℝ} (hδ : δ ≤ ρ) (hε : 0 < ε) {R : ℝ × ℝ × ℝ → Sym2 E}
    (hg : IsPLEmbeddingOn (Icc (-1) 1) g)
    (hR : IsPairFamilyOn R (Icc δ ρ ×ˢ univ ×ˢ Ioc 0 ε))
    (hturn : ∀ p : ℝ × ℝ × ℝ, R (p.1, p.2.1 + 1, p.2.2) = R p)
    (hcube : ∀ p ∈ Icc δ ρ ×ˢ univ ×ˢ Ioc 0 ε, ∀ e ∈ R p, ∃ q ∈ Icc (-1) 1,
      g q = e ∧ normalCoord q ≠ 0)
    (hopp : ∀ p ∈ Icc δ ρ ×ˢ univ ×ˢ Ioc 0 ε, ∀ a ∈ Icc (-1) 1, ∀ b ∈ Icc (-1) 1,
      R p = s(g a, g b) → normalCoord b = -normalCoord a) :
    ∃ (a b : ℝ × ℝ × ℝ → Fin 4 → ℝ) (l : ℝ × ℝ × ℝ → ℂ) (h : ℂ),
      ContinuousOn a (Icc δ ρ ×ˢ univ ×ˢ Ioc 0 ε) ∧ ContinuousOn b (Icc δ ρ ×ˢ univ ×ˢ Ioc 0 ε) ∧
      ContinuousOn l (Icc δ ρ ×ˢ univ ×ˢ Ioc 0 ε) ∧ ∀ p ∈ Icc δ ρ ×ˢ univ ×ˢ Ioc 0 ε,
        a p ∈ Icc (-1) 1 ∧ b p ∈ Icc (-1) 1 ∧ R p = s(g (a p), g (b p)) ∧
        normalCoord (a p) = Complex.exp (l p) ∧ normalCoord (b p) = -Complex.exp (l p) ∧
        l (p.1, p.2.1 + 1, p.2.2) = l p + h := by
  set D : Set (ℝ × ℝ × ℝ) := Icc δ ρ ×ˢ univ ×ˢ Ioc 0 ε
  have hD : Convex ℝ D := (convex_Icc δ ρ).prod (convex_univ.prod (convex_Ioc 0 ε))
  have hp₀ : (δ, (0 : ℝ), ε) ∈ D := ⟨⟨le_rfl, hδ⟩, trivial, hε, le_rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e ∈ R (δ, 0, ε) := ⟨_, Sym2.out_fst_mem _⟩
  obtain ⟨e', he', hne⟩ := hR.exists_ne hp₀ he
  obtain ⟨α, hα, hα₀⟩ := hR.exists_isPointOf hD hp₀ he
  obtain ⟨β, hβ, hβ₀⟩ := hR.exists_isPointOf hD hp₀ he'
  have hαβ : ∀ p ∈ D, α p ≠ β p := fun p hp h =>
    hne (hβ₀.symm.trans ((hR.eqOn hD.isPreconnected hα hβ hp h hp₀).symm.trans hα₀))
  have hRp : ∀ p ∈ D, R p = s(α p, β p) := fun p hp =>
    (Sym2.mem_and_mem_iff (hαβ p hp)).1 ⟨hα.2 p hp, hβ.2 p hp⟩
  have key : ∀ {γ : ℝ × ℝ × ℝ → E}, IsPointOf R D γ → ∃ a : ℝ × ℝ × ℝ → Fin 4 → ℝ,
      ContinuousOn a D ∧ ∀ p ∈ D, a p ∈ Icc (-1) 1 ∧ g (a p) = γ p ∧ normalCoord (a p) ≠ 0 := by
    intro γ hγ
    refine ⟨fun p => Function.invFunOn g (Icc (-1) 1) (γ p),
      (hg.continuousOn_invFunOn isCompact_Icc).comp hγ.1 fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨q, hq, e, -⟩ := hcube p hp _ (hγ.2 p hp)
      exact ⟨q, hq, e⟩
    · obtain ⟨q, hq, e, h0⟩ := hcube p hp _ (hγ.2 p hp)
      have e' := hg.1.leftInvOn_invFunOn hq
      rw [e] at e'
      exact (congrArg (fun z => z ∈ Icc (-1) 1 ∧ g z = γ p ∧ normalCoord z ≠ 0) e').mpr ⟨hq, e, h0⟩
  obtain ⟨a, ha, ha'⟩ := key hα
  obtain ⟨b, hb, hb'⟩ := key hβ
  have hab : ∀ p ∈ D, R p = s(g (a p), g (b p)) := fun p hp => by
    rw [hRp p hp, (ha' p hp).2.1, (hb' p hp).2.1]
  have hn : ∀ p ∈ D, normalCoord (b p) = -normalCoord (a p) := fun p hp =>
    hopp p hp _ (ha' p hp).1 _ (hb' p hp).1 (hab p hp)
  obtain ⟨l, hl, hla : ∀ p ∈ D, Complex.exp (l p) = normalCoord (a p)⟩ :=
    Complex.exists_continuousOn_log_of_starConvex (hD.starConvex hp₀) hp₀
      (continuous_normalCoord.comp_continuousOn ha) fun p hp => (ha' p hp).2.2
  have hσ : MapsTo (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 + 1, p.2.2)) D D :=
    fun p hp => ⟨hp.1, trivial, hp.2.2⟩
  have hsq : ∀ p ∈ D, Complex.exp (2 * l (p.1, p.2.1 + 1, p.2.2)) = Complex.exp (2 * l p) :=
    fun p hp => by
      have h := hab _ (hσ hp)
      rw [hturn, hab p hp] at h
      exact exp_two_mul_eq hg.1 (ha' p hp).1 (hb' p hp).1 (ha' _ (hσ hp)).1 h (hla p hp).symm
        (by rw [hn p hp, hla p hp]) (hla _ (hσ hp)).symm
  refine ⟨a, b, l, l (δ, 0 + 1, ε) - l (δ, 0, ε), ha, hb, hl, fun p hp => ⟨(ha' p hp).1,
    (hb' p hp).1, hab p hp, (hla p hp).symm, by rw [hla p hp]; exact hn p hp, ?_⟩⟩
  have h := Complex.log_sub_log_eq_of_isPreconnected hD.isPreconnected
    (continuousOn_const.mul (hl.comp (by fun_prop) hσ)) (continuousOn_const.mul hl) hsq hp₀ hp
  simp only [Pi.mul_apply, Function.comp_apply] at h
  linear_combination h / 2

theorem mul_neg_exp_eq (l : ℂ) : Complex.exp l * -Complex.exp l =
    (‖Complex.exp l * -Complex.exp l‖ : ℝ) *
      Complex.exp ((2 * l.im + π : ℝ) * Complex.I) := by
  have h : ‖Complex.exp l * -Complex.exp l‖ = Real.exp (2 * l.re) := by
    rw [norm_mul, norm_neg, Complex.norm_exp, ← Real.exp_add, two_mul]
  rw [h, Complex.ofReal_exp, ← Complex.exp_add, mul_neg, ← Complex.exp_add,
    show ((2 * l.re : ℝ) : ℂ) + (2 * l.im + π : ℝ) * Complex.I = l + l + π * Complex.I by
      conv_rhs => rw [← Complex.re_add_im l]
      push_cast
      ring, Complex.exp_add (l + l), Complex.exp_pi_mul_I, mul_neg_one]

variable [DecidableEq E] {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E}
  {B : Set (Fin k → ℝ)} {P : (Fin k → ℝ) → ℝ → Sym2 E} {S : Finset (Fin k → ℝ)} {x : Fin k → ℝ}

/-- **The index of opposite pairs.**  If in a chart the two points of each pair near `x` are
opposite, the pairs have an index at `x`, and it is an integer exactly when over a circle about
`x` a point of the pairs can be chosen continuously. -/
theorem exists_hasIndexAt_of_opposite (hC : IsCompact C) (hf : ContinuousOn f C)
    (hX : MapsTo f C X) (honly : ∀ y ∈ N, ∀ z ∈ C, f z = f y → z = y)
    (hg : IsAdaptedChart W.space X C f x g N) (hpos : ω.IsPositiveCube g) (hr : r ∈ Ioc (0 : ℝ) 1)
    (hfree : ∀ y ∈ N, y ∉ B ∧ (y ∈ S → y = x))
    (hdisc : ∀ q ∈ closedBall (0 : ℂ) r, ∃ y ∈ N, f y = g ![q.re, q.im, 0, 0])
    (hP : ∀ y ∈ C, y ∉ S → IsPushOffAt W.space X C B f P y)
    (hopp : ∀ y ∈ N, y ≠ x → ∀ s > 0, ∀ a ∈ Icc (-1) 1, ∀ b ∈ Icc (-1) 1,
      P y s = s(g a, g b) → normalCoord b = -normalCoord a) :
    ∃ c : ℝ, HasIndexAt ω X C B f P S x c ∧ ((∃ n : ℤ, c = n) ↔
      ∃ ε > (0 : ℝ), ∃ a : (Fin k → ℝ) × ℝ → E, IsPointOf (fun z => P z.1 z.2)
        ({y | y ∈ N ∧ ∃ q : ℂ, ‖q‖ = r ∧ f y = g ![q.re, q.im, 0, 0]} ×ˢ Ioc 0 ε) a) := by
  obtain ⟨hgE, -, hgn, hg0, hNC, -, hinjN, -, -⟩ := id hg
  have hcube0 : Icc (-1 : Fin 4 → ℝ) 1 ∈ 𝓝 0 :=
    mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube 4)
  have hz0 := mem_of_mem_nhds hcube0
  have hpp0 : planePoint 0 = 0 := map_zero sheetCoord.symm
  have hppi : Function.Injective planePoint := fun w w' h =>
    congrArg Prod.fst (sheetCoord.symm.injective h)
  have hcube : ∀ w ∈ closedBall (0 : ℂ) r, planePoint w ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun w hw =>
    planePoint_mem_cube ((mem_closedBall_zero_iff.1 hw).trans hr.2)
  obtain ⟨Z, hZ, hZf⟩ := exists_sheet_param hC hf hNC honly hgE.continuousOn hr.2 hdisc
  have hZi : InjOn Z (closedBall 0 r) := fun w hw w' hw' e => hppi <| hgE.1 (hcube w hw)
    (hcube w' hw') ((hZf w hw).2.symm.trans ((congrArg f e).trans (hZf w' hw').2))
  have hZx : ∀ w ∈ closedBall (0 : ℂ) r, w ≠ 0 → Z w ≠ x := fun w hw hw0 e => hw0 <| hppi <|
    (hgE.1 (hcube w hw) hz0 ((hZf w hw).2.symm.trans ((congrArg f e).trans hg0.symm))).trans
      hpp0.symm
  -- the surface over annuli
  let A : ℝ → ℝ → Set (Fin k → ℝ) := fun δ ρ => Z '' {w | δ ≤ ‖w‖ ∧ ‖w‖ ≤ ρ}
  have hA : ∀ δ, ∀ ρ ≤ r, IsCompact (A δ ρ) := fun δ ρ hρ =>
    ((isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun w hw => mem_closedBall_zero_iff.2 hw.2).image_of_continuousOn
      (hZ.mono fun w hw => mem_closedBall_zero_iff.2 (hw.2.trans hρ))
  have hAN : ∀ δ > 0, ∀ ρ ≤ r, ∀ y ∈ A δ ρ, y ∈ N ∧ y ≠ x := by
    rintro δ hδ ρ hρ _ ⟨w, hw, rfl⟩
    have hwr := mem_closedBall_zero_iff.2 (hw.2.trans hρ)
    exact ⟨(hZf w hwr).1, hZx w hwr (norm_pos_iff.1 (hδ.trans_le hw.1))⟩
  have hAP : ∀ δ > 0, ∀ ρ ≤ r, ∀ y ∈ A δ ρ, IsPushOffAt W.space X C B f P y :=
    fun δ hδ ρ hρ y hy => by
      obtain ⟨h1, h2⟩ := hAN δ hδ ρ hρ y hy
      exact hP y (hNC h1) fun h => h2 ((hfree y h1).2 h)
  have hpol : ∀ {δ ρ ε : ℝ}, 0 < δ → MapsTo (fun p : ℝ × ℝ × ℝ => (Z (polar p.1 p.2.1), p.2.2))
      (Icc δ ρ ×ˢ univ ×ˢ Ioc 0 ε) (A δ ρ ×ˢ Ioc 0 ε) := fun hδ p hp =>
    have h := norm_polar (hδ.le.trans hp.1.1) p.2.1
    ⟨⟨_, ⟨hp.1.1.trans_eq h.symm, h.trans_le hp.1.2⟩, rfl⟩, hp.2.2⟩
  -- the pairs in polar coordinates
  let R : ℝ × ℝ × ℝ → Sym2 E := fun p => P (Z (polar p.1 p.2.1)) p.2.2
  have hturn : ∀ p : ℝ × ℝ × ℝ, R (p.1, p.2.1 + 1, p.2.2) = R p := fun p => by
    simp only [R, polar_add_one]
  have hfam : ∀ δ > 0, ∃ ε > 0, IsPairFamilyOn R (Icc δ r ×ˢ univ ×ˢ Ioc 0 ε) := fun δ hδ => by
    obtain ⟨ε, hε, h⟩ := exists_isPairFamilyOn (hA δ r le_rfl)
      (fun y hy => hNC (hAN δ hδ r le_rfl y hy).1) (hAP δ hδ r le_rfl)
    refine ⟨ε, hε, h.comp (ContinuousOn.prodMk (hZ.comp (f := fun p : ℝ × ℝ × ℝ =>
      polar p.1 p.2.1) (continuous_polar.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).continuousOn fun p hp => ?_) (by fun_prop))
          (hpol hδ)⟩
    exact mem_closedBall_zero_iff.2 ((norm_polar (hδ.le.trans hp.1.1) _).trans_le hp.1.2)
  -- close to the singular point the pairs lie in the chart
  obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.1 (show ∀ᶠ e in 𝓝[W.space] f x,
      e ∈ g '' Icc (-1) 1 ∧ ‖sheetCoord (Function.invFunOn g (Icc (-1) 1) e)‖ < r by
    refine (eventually_mem_set.2 hgn).and ?_
    have hc := (sheetCoord.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn
      (hgE.continuousOn_invFunOn isCompact_Icc)).norm (f x) ⟨0, hz0, hg0⟩
    refine (hc.eventually (Iio_mem_nhds ?_)).filter_mono (nhdsWithin_le_iff.2 hgn)
    rw [← hg0]
    simpa [hgE.1.leftInvOn_invFunOn hz0] using hr.1)
  obtain ⟨r₀, hr₀, hr₀r, hr₀O⟩ : ∃ r₀ > 0, r₀ ≤ r ∧ ∀ w : ℂ, ‖w‖ ≤ r₀ → g (planePoint w) ∈ O := by
    obtain ⟨R₀, hR₀, h⟩ := Metric.eventually_nhds_iff_ball.1
      (((hgE.continuousOn.continuousAt hcube0).tendsto.comp
        (continuous_planePoint.tendsto' 0 0 hpp0)).eventually (hO.mem_nhds (hg0.symm ▸ hxO)))
    exact ⟨min r (R₀ / 2), lt_min hr.1 (half_pos hR₀), min_le_left _ _, fun w hw =>
      h w (mem_ball_zero_iff.2 (hw.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hR₀))))⟩
  have hpush : ∀ δ > 0, ∃ ε > 0, ∀ p ∈ Icc δ r₀ ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 ε, ∀ e ∈ R p,
      ∃ q ∈ Icc (-1) 1, g q = e ∧ normalCoord q ≠ 0 := fun δ hδ => by
    obtain ⟨ε, hε, h, -⟩ := exists_joint_pushes (hA δ r₀ hr₀r)
      (fun y hy => hNC (hAN δ hδ r₀ hr₀r y hy).1)
      (fun y hy => (hfree y (hAN δ hδ r₀ hr₀r y hy).1).1) (hAP δ hδ r₀ hr₀r) hO (by
        rintro _ ⟨w, hw, rfl⟩
        rw [(hZf w (mem_closedBall_zero_iff.2 (hw.2.trans hr₀r))).2]
        exact hr₀O w hw.2)
    refine ⟨ε, hε, fun p hp e he => ?_⟩
    obtain ⟨heO, heX⟩ := h _ (hpol hδ hp).1 _ hp.2.2 e he
    obtain ⟨⟨q, hq, rfl⟩, hqr⟩ := hOsub heO
    refine ⟨q, hq, rfl, fun h0 => heX ?_⟩
    rw [hgE.1.leftInvOn_invFunOn hq] at hqr
    have hu : (sheetCoord q).1 ∈ closedBall (0 : ℂ) r :=
      mem_closedBall_zero_iff.2 ((norm_fst_le _).trans hqr.le)
    rw [eq_planePoint h0, ← (hZf _ hu).2]
    exact hX (hNC (hZf _ hu).1)
  -- the change of the logarithm of the normal coordinate
  let G : ℝ → ℂ → Prop := fun δ h => ∃ ε > 0, ∃ (a b : ℝ × ℝ × ℝ → Fin 4 → ℝ)
    (l : ℝ × ℝ × ℝ → ℂ), ContinuousOn a (Icc δ r₀ ×ˢ univ ×ˢ Ioc 0 ε) ∧
      ContinuousOn b (Icc δ r₀ ×ˢ univ ×ˢ Ioc 0 ε) ∧
      ContinuousOn l (Icc δ r₀ ×ˢ univ ×ˢ Ioc 0 ε) ∧ ∀ p ∈ Icc δ r₀ ×ˢ univ ×ˢ Ioc 0 ε,
        a p ∈ Icc (-1) 1 ∧ b p ∈ Icc (-1) 1 ∧ R p = s(g (a p), g (b p)) ∧
        normalCoord (a p) = Complex.exp (l p) ∧ normalCoord (b p) = -Complex.exp (l p) ∧
        l (p.1, p.2.1 + 1, p.2.2) = l p + h
  have hG : ∀ δ ∈ Ioc 0 r₀, ∃ h, G δ h := fun δ hδ => by
    obtain ⟨ε₁, hε₁, h₁⟩ := hfam δ hδ.1
    obtain ⟨ε₂, hε₂, h₂⟩ := hpush δ hδ.1
    have hs₁ : Icc δ r₀ ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 (min ε₁ ε₂) ⊆ Icc δ r ×ˢ univ ×ˢ Ioc 0 ε₁ :=
      prod_mono (Icc_subset_Icc_right hr₀r)
        (prod_mono_right (Ioc_subset_Ioc_right (min_le_left _ _)))
    have hs₂ : Icc δ r₀ ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 (min ε₁ ε₂) ⊆ Icc δ r₀ ×ˢ univ ×ˢ Ioc 0 ε₂ :=
      prod_mono_right (prod_mono_right (Ioc_subset_Ioc_right (min_le_right _ _)))
    obtain ⟨a, b, l, h, H⟩ := exists_turn_log hδ.2 (lt_min hε₁ hε₂) hgE (h₁.mono hs₁) hturn
      (fun p hp => h₂ p (hs₂ hp)) fun p hp => by
        obtain ⟨h1, h2⟩ := hAN δ hδ.1 r le_rfl _ (hpol hδ.1 (hs₁ hp)).1
        exact hopp _ h1 h2 _ hp.2.2.1
    exact ⟨h, _, lt_min hε₁ hε₂, a, b, l, H⟩
  have hGu : ∀ δ ∈ Ioc 0 r₀, ∀ δ' ∈ Ioc 0 r₀, ∀ h h', G δ h → G δ' h' → h' = h := by
    rintro δ hδ δ' hδ' h h' ⟨ε, hε, a, b, l, -, -, hl, H⟩ ⟨ε', hε', a', b', l', -, -, hl', H'⟩
    have hm : ∀ t : ℝ, (r₀, t, min ε ε') ∈ Icc δ r₀ ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 ε := fun t =>
      ⟨⟨hδ.2, le_rfl⟩, trivial, lt_min hε hε', min_le_left _ _⟩
    have hm' : ∀ t : ℝ, (r₀, t, min ε ε') ∈ Icc δ' r₀ ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 ε' := fun t =>
      ⟨⟨hδ'.2, le_rfl⟩, trivial, lt_min hε hε', min_le_right _ _⟩
    have hc : ∀ {l : ℝ × ℝ × ℝ → ℂ} {D : Set (ℝ × ℝ × ℝ)}, ContinuousOn l D →
        (∀ t, (r₀, t, min ε ε') ∈ D) → ContinuousOn (fun t => 2 * l (r₀, t, min ε ε')) univ :=
      fun hl hD => (continuous_const.mul (hl.comp_continuous (by fun_prop) hD)).continuousOn
    have e := Complex.log_sub_log_eq_of_isPreconnected isPreconnected_univ (hc hl' hm')
      (hc hl hm) (fun t _ => by
        obtain ⟨h1, h2, h3, h4, h5, -⟩ := H _ (hm t)
        obtain ⟨k1, k2, k3, k4, k5, -⟩ := H' _ (hm' t)
        exact exp_two_mul_eq hgE.1 h1 h2 k1 (h3.symm.trans k3) h4 h5 k4)
      (mem_univ 0) (mem_univ (0 + 1))
    have e1 := (H _ (hm 0)).2.2.2.2.2
    have e2 := (H' _ (hm' 0)).2.2.2.2.2
    simp only at e e1 e2
    rw [e1, e2] at e
    linear_combination e / 2
  obtain ⟨h, hh⟩ := hG r₀ ⟨hr₀, le_rfl⟩
  have hGh : ∀ δ ∈ Ioc 0 r₀, G δ h := fun δ hδ => by
    obtain ⟨h', hh'⟩ := hG δ hδ
    rwa [hGu δ hδ r₀ ⟨hr₀, le_rfl⟩ h' h hh' hh]
  obtain ⟨ε, hε, a, b, l, ha, hb, hl, H⟩ := hh
  have hp₀ : ∀ t : ℝ, ∀ s ∈ Ioc 0 ε, (r₀, t, s) ∈ Icc r₀ r₀ ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 ε :=
    fun t s hs => ⟨⟨le_rfl, le_rfl⟩, trivial, hs⟩
  -- the change is a multiple of `π i`
  obtain ⟨n, hn⟩ : ∃ n : ℤ, h = n * (π * Complex.I) := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H _ (hp₀ 0 ε ⟨hε, le_rfl⟩)
    obtain ⟨k1, k2, k3, k4, k5, -⟩ := H _ (hp₀ (0 + 1) ε ⟨hε, le_rfl⟩)
    have e := exp_two_mul_eq hgE.1 h1 h2 k1 ((h3.symm.trans (hturn (r₀, 0, ε)).symm).trans k3)
      h4 h5 k4
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    refine ⟨n, ?_⟩
    simp only at h6
    rw [h6] at hn
    linear_combination hn / 2
  refine ⟨n / 2, ⟨g, N, r₀, hg, hpos, ⟨hr₀, hr₀r.trans hr.2⟩, hfree, fun q hq =>
    hdisc q (closedBall_subset_closedBall hr₀r hq), fun r' hr' => ?_⟩, ?_⟩
  · obtain ⟨ε, hε, a, b, l, ha, hb, hl, H⟩ := hGh r' hr'
    filter_upwards [Ioc_mem_nhdsGT hε] with s hs
    have hm : ∀ t : ℝ, (r', t, s) ∈ Icc r' r₀ ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 ε := fun t =>
      ⟨⟨le_rfl, hr'.2⟩, trivial, hs⟩
    refine ⟨fun t => Z (polar r' t), fun t => a (r', t, s), fun t => b (r', t, s),
      fun t => 2 * (l (r', t, s)).im + π, (ha.comp_continuous (by fun_prop) hm).continuousOn,
      (hb.comp_continuous (by fun_prop) hm).continuousOn,
      ((continuous_const.mul (Complex.continuous_im.comp (hl.comp_continuous (by fun_prop) hm))).add
        continuous_const).continuousOn, ?_, fun t _ => ?_⟩
    · have e := (H _ (hm 0)).2.2.2.2.2
      simp only [zero_add] at e
      show 2 * (l (r', 1, s)).im + π - (2 * (l (r', 0, s)).im + π) = _
      rw [e, hn]
      simp
      ring
    · obtain ⟨h1, h2, h3, h4, h5, -⟩ := H _ (hm t)
      have hw : polar r' t ∈ closedBall (0 : ℂ) r :=
        mem_closedBall_zero_iff.2 ((norm_polar hr'.1.le t).trans_le (hr'.2.trans hr₀r))
      refine ⟨(hZf _ hw).1, by rw [(hZf _ hw).2, planePoint_polar], h1, h2, h3, ?_, ?_⟩
      · rw [h4, h5]
        exact mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.2 (Complex.exp_ne_zero _))
      · rw [h4, h5]
        exact mul_neg_exp_eq _
  · obtain ⟨ε', hε', hD⟩ := hfam r₀ hr₀
    have hs : min ε ε' ∈ Ioc 0 (min ε ε') := ⟨lt_min hε hε', le_rfl⟩
    replace hD := hD.mono (s := Icc r₀ r ×ˢ univ ×ˢ Ioc 0 (min ε ε'))
      (prod_mono_right (prod_mono_right (Ioc_subset_Ioc_right (min_le_right _ _))))
    have hsub : Icc r₀ r₀ ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 (min ε ε') ⊆
        Icc r₀ r ×ˢ univ ×ˢ Ioc 0 (min ε ε') := prod_mono_left (Icc_subset_Icc_right hr₀r)
    have hsub' : Icc r₀ r₀ ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 (min ε ε') ⊆
        Icc r₀ r₀ ×ˢ univ ×ˢ Ioc 0 ε :=
      prod_mono_right (prod_mono_right (Ioc_subset_Ioc_right (min_le_left _ _)))
    have hq : ∀ t : ℝ, (r₀, t, min ε ε') ∈ Icc r₀ r₀ ×ˢ (univ : Set ℝ) ×ˢ Ioc 0 (min ε ε') :=
      fun t => ⟨⟨le_rfl, le_rfl⟩, trivial, hs⟩
    have hga : IsPointOf R (Icc r₀ r₀ ×ˢ univ ×ˢ Ioc 0 (min ε ε')) fun p => g (a p) :=
      ⟨hgE.continuousOn.comp (ha.mono hsub') fun p hp => (H p (hsub' hp)).1, fun p hp => by
        rw [(H p (hsub' hp)).2.2.1]
        exact Sym2.mem_mk_left _ _⟩
    obtain ⟨α, hα, hα₀⟩ := hD.exists_isPointOf
      ((convex_Icc r₀ r).prod (convex_univ.prod (convex_Ioc 0 (min ε ε')))) (hsub (hq 0))
      (hga.2 _ (hq 0))
    have hαa := (hD.mono hsub).eqOn
      ((convex_Icc r₀ r₀).prod (convex_univ.prod (convex_Ioc 0 (min ε ε')))).isPreconnected
      (hα.mono hsub) hga (hq 0) hα₀
    have hpr : ∀ t, polar r t ∈ closedBall (0 : ℂ) r := fun t =>
      mem_closedBall_zero_iff.2 (norm_polar hr.1.le t).le
    have key := hα.exists_circle_iff (Q := fun z => P z.1 z.2) (φ := fun p => Z (polar p.1 p.2))
      (hZ.comp_continuous (continuous_polar.comp (by fun_prop)) hpr)
      (fun ρ t => by simp only [polar_add_one])
      (fun t t' e => exists_eq_add_of_polar_eq hr.1 (hZi (hpr t) (hpr t') e)) hr₀r hD (hsub (hq 0))
    have hK : {y | y ∈ N ∧ ∃ q : ℂ, ‖q‖ = r ∧ f y = g ![q.re, q.im, 0, 0]} =
        range fun t => Z (polar r t) := by
      ext y
      constructor
      · rintro ⟨hy, q, hqr, e⟩
        obtain ⟨t, ht⟩ := exists_polar_eq (q := q)
        rw [hqr] at ht
        refine ⟨t, hinjN (hZf _ (hpr t)).1 hy ?_⟩
        rw [(hZf _ (hpr t)).2, ht, e, planePoint_eq]
      · rintro ⟨t, rfl⟩
        exact ⟨(hZf _ (hpr t)).1, _, norm_polar hr.1.le t, (hZf _ (hpr t)).2⟩
    rw [hK, key, hαa (hq (0 + 1)), hαa (hq 0)]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H _ (hsub' (hq 0))
    obtain ⟨k1, k2, k3, k4, k5, -⟩ := H _ (hsub' (hq (0 + 1)))
    simp only at h6
    rw [h6, Complex.exp_add] at k4
    have hpi : (π * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
    constructor
    · rintro ⟨m, hm⟩
      have hnm : n = m * 2 := by
        have : (n : ℝ) = m * 2 := by linarith
        exact_mod_cast this
      have hexp : Complex.exp h = 1 :=
        Complex.exp_eq_one_iff.2 ⟨m, by rw [hn, hnm]; push_cast; ring⟩
      rcases Sym2.eq_iff.1 ((h3.symm.trans (hturn (r₀, 0, min ε ε')).symm).trans k3) with
        ⟨e, -⟩ | ⟨-, e⟩
      · exact e.symm
      · rw [← hgE.1 h2 k1 e, h5, hexp, mul_one, neg_eq_self] at k4
        exact absurd k4 (Complex.exp_ne_zero _)
    · intro e
      rw [hgE.1 k1 h1 e, h4, left_eq_mul₀ (Complex.exp_ne_zero _), Complex.exp_eq_one_iff] at k4
      obtain ⟨m, hm⟩ := k4
      have hnm : (n : ℂ) = m * 2 := mul_right_cancel₀ hpi (by rw [← hn, hm]; ring)
      refine ⟨m, ?_⟩
      have : (n : ℝ) = m * 2 := by exact_mod_cast hnm
      linarith

end LineFieldParity
