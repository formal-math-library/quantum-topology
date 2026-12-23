/-
The double of a context, cut along two sheets of opposite classes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.ConnectedDouble
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.CopySheet
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.CutCopies
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.DoubleSheet
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.DualCurve
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.LinkedDouble
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.OddFibre
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SheetExtension
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SideMap

/-!
# The double of a context

Let `E` turn outside a side with copies of a piece that has two sheets of opposite classes.  On the
double of the complement of the fibre of `E` each copy gives two of opposite signs; those of
positive sign are cut along the first sheet and the others along the conjugate of the second.

## Main definition and result

* `FurtherProofs.PropertyP.HasDoubles`
* `FurtherProofs.PropertyP.IsContext.hasDoubles`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

/-- The double of the complement of a fibre of `E` has contexts with copies of pieces in the class
`C`.  Next to the two seams their maps are crossing maps times a large odd power of the angle, and
up to homotopy they are one map from below times this power where they do not lie over `B`. -/
def HasDoubles (C : Set PlacedPiece) {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] (B : Set N) (a b E : N → ℂ) :
    Prop :=
  ∃ (R : Type) (_ : TopologicalSpace R) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) R)
    (_ : IsManifold (𝓡 2) ∞ R) (_ : T2Space R) (_ : CompactSpace R) (_ : ConnectedSpace R)
    (J : R × ℝ → N) (ρ r : ℝ) (g g' : R → ℂ) (F : IsFold 3 E r) (Φ : N → ℂ), IsCollar E J ρ ∧
      IsCrossing g (fun s => b (J (s, 0))) ∧ IsCrossing g' (fun s => b (J (s, 0))) ∧
      Real.pi - ρ < r ∧ ConnectedSpace F.Double ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (Φ ∘ F.proj) ∧ (∀ y, ‖Φ (F.proj y)‖ = 1) ∧ ∃ K : ℕ, ∀ k ≥ K,
        ∃ (h : F.Double → ℝ) (G : F.Double → ℂ) (u : F.Double → ℝ),
          IsContext h (a ∘ F.proj) (b ∘ F.proj) G ∧ HasCopiesOf C h G ∧
          (∀ y s, ∀ t ∈ Ioo 0 ρ, F.proj y = J (s, t) → G y = g s * F.angle y ^ (2 * k + 1)) ∧
          (∀ y s, ∀ t ∈ Ioo (-ρ) 0, F.proj y = J (s, t) → G y = g' s * F.angle y ^ (2 * k + 1)) ∧
          Continuous u ∧ ∀ y, F.proj y ∉ B →
            G y = Φ (F.proj y) * F.angle y ^ (2 * k + 1) * exp (u y * I)

/-- **The step of the induction.**  In a context with copies of the piece `P`, which has two sheets
of opposite classes on its edge, the double of the complement of the fibre is one with copies of the
children instead; next to the two seams its map is a crossing map times a large odd power of the
angle.  If the classes are opposite on the whole piece, the map comes from below everywhere. -/
theorem IsContext.hasDoubles {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] (o : Manifold.Orientation (𝓡 3) N) {h : N → ℝ} {a b E : N → ℂ}
    (H : IsContext h a b E) {S : Set PlacedPiece} {P : PlacedPiece}
    (hc : HasCopiesOf (insert P S) h E)
    (hS : ∀ Q ∈ insert P S, Q.piece.HasEdgeSutures ∧ Q.piece.sutures.Nonempty)
    {φ ψ : P.space → ℂ} (hφ : P.piece.IsSheet φ ∧ P.piece.HasReachingRim φ)
    (hψ : P.piece.IsSheet ψ ∧ P.piece.HasReachingRim ψ) {K : Set P.space} (hK : IsClosed K)
    (hEK : P.piece.edge ⊆ K)
    (hnull : ∃ θ : P.space → ℝ, ContinuousOn θ K ∧ ∀ x ∈ K, exp (θ x * I) = φ x * ψ x) {B : Set N}
    (hB : P.piece.side ⊆ K ∨ {x | 0 < h x} ⊆ B) {w w' : ℝ} (hw : P.piece.IsAdmissibleWidth φ w)
    (hw' : P.piece.IsAdmissibleWidth ψ w')
    (hS' : ∀ Q ∈ P.children φ w ∪ P.children ψ w', Q.piece.HasEdgeSutures) :
    HasDoubles (S ∪ P.children φ w ∪ P.children ψ w') B a b E := by
  have T := H.toTurnsOutside
  have hh := T.isCompactSide.contMDiff
  have hpi := Real.pi_pos
  -- the sheet next to the side and its extension
  let A : Set (Σ P : PlacedPiece, P.space → ℂ) := insert ⟨P, φ⟩ ((fun P' => ⟨P', fun _ => 1⟩) '' S)
  have hA : Sigma.fst '' A = insert P S := by
    simp only [A, image_insert_eq, image_image, image_id']
  obtain ⟨U, χ, hU, hhU, hχ, hχ1, hcop⟩ := HasCopiesOf.exists_map (A := A) (hA ▸ hc) T (by
    rintro p (rfl | ⟨Q, -, rfl⟩)
    exacts [⟨hφ.1.contMDiff, hφ.1.norm_eq_one⟩, ⟨contMDiff_const, fun _ _ => norm_one⟩])
  obtain ⟨R, _, _, _, _, _, _, J, ρ₀, hJ₀, -⟩ := exists_isCollar T.contMDiff T.norm_eq_one
    (fun x hx => H.toIsOddFibre.mfderiv_ne_zero x hx) H.toIsOddFibre.isConnected
  obtain ⟨Φ, g, g', ρ₁, c₀, n, hΦ, hΦ1, hg, hg', hρ₁, hΦg, hΦg', hΦχ, hc₀, hn, hcn⟩ :=
    exists_sheetExtension o H hJ₀ hU hhU hχ hχ1
  replace hcop : HasMapsOf A h E Φ := fun y hy => by
    obtain ⟨p, hp, W, j, a, hj, hyj, h1⟩ := hcop y hy
    exact ⟨p, hp, W, j, a, hj, hyj, fun x hx =>
      (hΦχ _ ((hj.nonneg_iff x).2 hx)).self_of_nhds.trans (h1 x hx)⟩
  -- the collar and the fold
  obtain ⟨ρ, hρ, hρρ₁, hρ2⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ ρ ≤ Real.pi / 2 :=
    ⟨min ρ₁ (Real.pi / 2), lt_min hρ₁.1 (by positivity), min_le_left _ _, min_le_right _ _⟩
  have hJ := hJ₀.mono hρ (hρρ₁.trans hρ₁.2)
  set r := Real.pi - ρ / 2 with hr
  have hr2 : Real.pi ≤ √2 * r := by
    have h1 : (4 / 3 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith
  have hre0 : ∀ x, 0 ≤ h x → (E x).re < 0 := T.re_neg
  have F : IsFold 3 E r := by
    refine ⟨T.contMDiff, T.norm_eq_one, ⟨by linarith, by linarith⟩, fun x hx =>
      T.mfderiv_ne_zero (T.nonpos_of_re ?_)⟩
    by_contra! h1
    have h2 := abs_arg_lt_pi_div_two_iff.2 (.inl (show 0 < (-E x).re by rwa [neg_re, neg_pos]))
    linarith
  have hrρ : Real.pi - ρ < r := by linarith
  obtain ⟨-, hconn⟩ := T.connectedSpace_double H.isPreconnected_level
    (fun Q hQ => (hS Q hQ).2) hc F hr2 H.toIsOddFibre.isConnected.nonempty
  -- the side and the sheet on the double
  have hD : ContMDiff (𝓡 3) (𝓡 3) ∞ F.proj := F.regularZero.contMDiff_proj
  have TD := T.double F hr2
  have hne : ∀ y : F.Double, E (F.proj y) ≠ 1 := fun y => F.ne_one (F.abs_arg_le y)
  have hΦD : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => Φ (F.proj y) :=
    contMDiffOn_univ.1 (hΦ.comp hD.contMDiffOn fun y _ => hne y)
  set O : Set F.Double := {y | (E (F.proj y)).re < 0 ∧ 0 < (a (F.proj y)).re}
  have ha := H.toIsOddFibre.contMDiff_left
  have hac : Continuous fun y => (a (F.proj y)).re :=
    continuous_re.comp (ha.continuous.comp hD.continuous)
  have hO : IsOpen O :=
    (isOpen_lt (continuous_re.comp (T.contMDiff.continuous.comp hD.continuous))
      continuous_const).inter (isOpen_lt continuous_const hac)
  have hhO : {y | 0 ≤ h (F.proj y)} ⊆ O := fun y hy => by
    refine ⟨hre0 _ hy, ?_⟩
    show 0 < (a (F.proj y)).re
    rw [(H.eventually_eq_one _ hy).self_of_nhds.1]
    norm_num
  obtain ⟨κ, η, hκ, hκ1, hκh, hκK, hη, hηO, hcD⟩ :=
    T.exists_double_sheet F hr2 hφ.1 hψ.1 hK hEK hnull hcop (hO.mem_nhdsSet.2 hhO)
  have hκO : ∀ y, y ∉ O → κ y = 1 := fun y hy => hκh y (not_lt.1 fun h1 => hy (hhO h1.le))
  set Ψ : F.Double → ℂ := fun y => Φ (F.proj y) * κ y * F.angle y * exp (η y * I)
  have hexp : ∀ {f : F.Double → ℂ} {t : F.Double → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t → ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => f y * exp (t y * I) :=
    fun hf ht => by
      have h4 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1 * exp (q.2 * I) :=
        contDiff_fst.mul ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
      exact h4.contMDiff.comp (hf.prodMk_space ht)
  have hmul : ∀ {f g : F.Double → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => f y * g y :=
    fun hf hg => (contDiff_fst.mul contDiff_snd).contMDiff.comp (hf.prodMk_space hg)
  have hΨ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Ψ := hexp (hmul (hmul hΦD hκ) F.contMDiff_angle) hη
  have hΨ1 : ∀ y, ‖Ψ y‖ = 1 := fun y => by
    simp only [Ψ, norm_mul, norm_exp_ofReal_mul_I, F.norm_angle, hΦ1 _ (hne y), hκ1, mul_one]
  have hsheets : ∀ p ∈ ({⟨P, φ⟩, ⟨P, ψ⟩} ∪ (fun P' => ⟨P', fun _ => -1⟩) '' S :
      Set (Σ P : PlacedPiece, P.space → ℂ)), p.1.piece.IsSheet p.2 := by
    rintro p ((rfl | rfl) | ⟨Q, hQ, rfl⟩)
    exacts [hφ.1, hψ.1, (isSheet_neg_one Q.piece).1]
  obtain ⟨E₁, X, Z, c, d, β, hβ, hβO, RD, hdO, hΨc, hE₁O, hE₁i, hE₁s⟩ :=
    (hcD.isSideSheet hsheets TD hΨ fun _ _ => Eventually.of_forall hΨ1).exists_isReady_mul TD hO hhO
  set Φ' : F.Double → ℂ := fun y => Ψ y * exp (β y * I)
  have hΦ'1 : ∀ y, ‖Φ' y‖ = 1 := fun y => by
    simp only [Φ', norm_mul, norm_exp_ofReal_mul_I, hΨ1, mul_one]
  have TD₁ := RD.turnsOutside
  have hhD : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => h (F.proj y) := TD.isCompactSide.contMDiff
  -- the lines on the double
  obtain ⟨Θ, L, hL⟩ := exists_hasLines RD.pos hhD TD₁.contMDiff TD₁.norm_eq_one
    (fun x hx => TD₁.re_neg x hx.ge) RD.contMDiff_along RD.turn_along RD.height_along
  -- the new map far from the side
  have hfar : ∀ m > 0, ∀ δ > 0, ∀ k : ℕ, ∀ y, y ∉ O →
      sheetTurn (fun y => h (F.proj y)) E₁ Φ' d m δ y * edgePower (fun y => h (F.proj y)) E₁ d k y =
        Φ (F.proj y) * F.angle y ^ (2 * k + 1) := fun m _ δ _ k y hy => by
    have h1 : h (F.proj y) < -d := not_le.1 fun h2 => hy (hdO y h2)
    have h2 := RD.pos
    rw [sheetTurn_of_le RD.pos (hΦ'1 y) (by linarith), edgePower_of_le (by linarith),
      (hE₁O y (.inl hy)).self_of_nhds, neg_neg]
    simp only [Φ', Ψ, hηO y hy, hβO y hy, hκO y hy, ofReal_zero, zero_mul, exp_zero, mul_one]
    ring
  have hseam : ∀ y s, ∀ t ∈ Ioo (-ρ) ρ, F.proj y = J (s, t) → y ∉ O := fun y s t ht hy hyO => by
    have h1 : (E (F.proj y)).re < 0 := hyO.1
    rw [hy, hJ.apply_eq s t ht, exp_ofReal_mul_I_re] at h1
    exact h1.not_ge (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1])
      (by linarith [ht.2]))
  have hg1 : ∀ m > 0, ∀ δ > 0, ∀ k : ℕ, ∀ y s, ∀ t ∈ Ioo 0 ρ, F.proj y = J (s, t) →
      sheetTurn (fun y => h (F.proj y)) E₁ Φ' d m δ y * edgePower (fun y => h (F.proj y)) E₁ d k y =
        g s * F.angle y ^ (2 * k + 1) := fun m hm δ hδ k y s t ht hy => by
    rw [hfar m hm δ hδ k y (hseam y s t ⟨by linarith [ht.1], ht.2⟩ hy), hy,
      hΦg s t ⟨ht.1, ht.2.trans_le hρρ₁⟩]
  have hg2 : ∀ m > 0, ∀ δ > 0, ∀ k : ℕ, ∀ y s, ∀ t ∈ Ioo (-ρ) 0, F.proj y = J (s, t) →
      sheetTurn (fun y => h (F.proj y)) E₁ Φ' d m δ y * edgePower (fun y => h (F.proj y)) E₁ d k y =
        g' s * F.angle y ^ (2 * k + 1) := fun m hm δ hδ k y s t ht hy => by
    rw [hfar m hm δ hδ k y (hseam y s t ⟨ht.1, by linarith [ht.2]⟩ hy), hy,
      hΦg' s t ⟨by linarith [ht.1], ht.2⟩]
  -- the linked level
  obtain ⟨K₁, hK₁⟩ := exists_isLinked_double F hrρ hr2 hJ hre0 H.isPreconnected_level hc₀ hn hcn
    hg hg' TD₁.contMDiff.continuous TD₁.norm_eq_one
    (fun y hy => (hE₁O y (.inr hy)).self_of_nhds) hE₁i hE₁s L
  have hlink : ∀ k ≥ K₁, ∀ m > 0, ∀ δ > 0, ∃ v, IsLinked (fun y => h (F.proj y)) E₁ (fun y =>
      sheetTurn (fun y => h (F.proj y)) E₁ Φ' d m δ y *
        edgePower (fun y => h (F.proj y)) E₁ d k y) Θ v := fun k hk m hm δ hδ => by
    refine hK₁ k hk _ (hg1 m hm δ hδ k) (hg2 m hm δ hδ k) ?_
    obtain ⟨α, hα, h1⟩ := exists_sheetTurn_eq (d := d) hhD.continuous TD₁.contMDiff.continuous
      RD.contMDiff_sheet.continuous hΦ'1 hm hδ
    refine ⟨fun y => α y + β y + η y, (hα.add hβ.continuous).add hη.continuous, fun y hy hF => ?_⟩
    have h2 : E₁ y = -1 := (hE₁i y).2 (by rw [hF])
    rw [h1, edgePower_eq RD.pos (TD₁.norm_eq_one y), h2, neg_neg, arg_one]
    simp only [Φ', Ψ, hκh y hy.le, ofReal_add, add_mul, exp_add, mul_zero, ofReal_zero, zero_mul,
      exp_zero]
    ring
  obtain ⟨ε, hε, m, hm, K₂, hK₂⟩ := RD.exists_cut hΦ'1 hΨ.continuous hΨ1 (hcD.congr hE₁s) hφ hψ
    hw hw' (fun Q hQ => (hS Q hQ).1) hS' hΨc L hL hlink
  have hε4 : 0 < ε / 4 := by positivity
  -- what the new context needs besides
  obtain ⟨K₃, hK₃⟩ := exists_dual_double F hrρ hJ H.toIsOddFibre.contMDiff_right.continuous
    H.toIsOddFibre.norm_right hg
  obtain ⟨K₄, hK₄⟩ := H.exists_isOddFibre_double F hJ hrρ hΦ hΦ1 hg
  obtain ⟨K₅, hK₅⟩ := (H.turnsAlongLevel.double F).exists_mul_pow hΦD fun y => hΦ1 _ (hne y)
  refine ⟨R, _, _, ‹_›, ‹_›, ‹_›, ‹_›, J, ρ, r, g, g', F, Φ, hJ, hg, hg', hrρ, hconn, hΦD,
    fun y => hΦ1 _ (hne y), max K₂ (max K₃ (max K₄ K₅)), fun k hk => ?_⟩
  obtain ⟨hk2, hk3, hk4, hk5⟩ := max_le_iff.1 hk |>.imp_right fun h => max_le_iff.1 h |>.imp_right
    max_le_iff.1
  set G : F.Double → ℂ := fun y => sheetTurn (fun y => h (F.proj y)) E₁ Φ' d m (ε / 4) y *
    edgePower (fun y => h (F.proj y)) E₁ d k y
  obtain ⟨TG, hlevel, hcopies, hfib⟩ := hK₂ k hk2 G rfl
  have hG1 := hg1 m hm _ hε4 k
  have hG2 := hg2 m hm _ hε4 k
  have hGa : ∀ y, a (F.proj y) = -1 → b (F.proj y) = -1 →
      G =ᶠ[𝓝 y] fun z => Φ (F.proj z) * F.angle z ^ (2 * k + 1) := fun y hya _ => by
    filter_upwards [hac.continuousAt.eventually_lt_const
      (show (a (F.proj y)).re < 0 by rw [hya]; norm_num)] with z hz
    exact hfar m hm _ hε4 k z fun hzO => hzO.2.not_gt hz
  have hside : ∀ y, 0 ≤ cutSide (fun y => h (F.proj y)) Φ' ε y → 0 ≤ h (F.proj y) := fun y hy => by
    by_contra! h1
    have h2 := mul_nonpos_of_nonneg_of_nonpos (normSq_nonneg (Φ' y - 1)) h1.le
    rw [cutSide] at hy
    linarith
  obtain ⟨c', γ, hc', hc'1, hc'2, hc'3, hγ, hγi, hγr, hγd⟩ :=
    hK₃ k hk3 G TG.contMDiff TG.norm_eq_one hG1
  have hc'4 : ∀ y, 0 ≤ cutSide (fun y => h (F.proj y)) Φ' ε y → ∀ᶠ z in 𝓝 y, c' z = 1 :=
    fun y hy => hc'2 y (by
      by_contra! h1
      have h2 : |arg (E (F.proj y))| < Real.pi / 2 := h1.trans_le hρ2
      rcases abs_arg_lt_pi_div_two_iff.1 h2 with h3 | h3
      · exact h3.not_gt (hre0 _ (hside y hy))
      · have := hre0 _ (hside y hy)
        rw [h3] at this
        exact lt_irrefl _ this)
  have hne' : {y | cutSide (fun y => h (F.proj y)) Φ' ε y < 0 ∧ G y = -1}.Nonempty := by
    refine ⟨γ 0, not_le.1 fun h1 => ?_, (hγ.mem 0).1⟩
    have h2 := (hc'4 _ h1).self_of_nhds
    rw [(hγ.mem 0).2] at h2
    norm_num at h2
  have hodd := hK₄ k hk4 _ G TG (hfib hne') hGa hG1
  have hturn := hK₅ (2 * k + 1) (by omega) G TG.contMDiff TG.norm_eq_one hGa
  -- the new map is the product of the powers up to homotopy
  obtain ⟨α, hα, hα1⟩ := exists_sheetTurn_eq (d := d) hhD.continuous TD₁.contMDiff.continuous
    RD.contMDiff_sheet.continuous hΦ'1 hm hε4
  have hE₁1 : ∀ y, E₁ y = 1 ∨ -F.angle y ^ 2 = 1 → 0 ≤ (E₁ y).re := fun y hy => by
    by_contra! h1
    have h2 : E₁ y ≠ 1 := fun h2 => by
      rw [h2] at h1
      norm_num at h1
    obtain ⟨s, -, h3⟩ := hE₁s y
    rw [hy.resolve_left h2, one_im, mul_zero] at h3
    have h4 := (hE₁i y).1 (eq_neg_one_of_im_eq_zero (TD₁.norm_eq_one y) h1 h3)
    rw [hy.resolve_left h2] at h4
    norm_num at h4
  obtain ⟨v, hv, hv1⟩ := exists_edgePower_eq RD.pos hhD.continuous TD₁.contMDiff.continuous
    TD.contMDiff.continuous TD₁.norm_eq_one TD.norm_eq_one RD.re_map
    (fun y hy => hE₁O y (.inr (hE₁1 y hy))) k
  exact ⟨cutSide (fun y => h (F.proj y)) Φ' ε, G, fun y => α y + β y + η y + v y, { TG, hodd with
    isPreconnected_level := hlevel
    eventually_eq_one := fun y hy =>
      hD.continuous.continuousAt.eventually (H.eventually_eq_one _ (hside y hy))
    surjective_turn := hturn.surjective
    exists_dual := ⟨c', γ, hc', hc'1, hc'4, hc'3, hγ, hγi, hγr, hγd⟩ }, hcopies, hG1, hG2,
    ((hα.add hβ.continuous).add hη.continuous).add hv, fun y hy => by
      have hy1 : κ y = 1 :=
        hB.elim (fun h1 => hκK h1 y) fun h1 => hκh y (not_lt.1 fun h2 => hy (h1 h2))
      simp only [G, hα1, hv1, Φ', Ψ, hy1, ofReal_add, add_mul, exp_add]
      ring⟩

end FurtherProofs.PropertyP

end
