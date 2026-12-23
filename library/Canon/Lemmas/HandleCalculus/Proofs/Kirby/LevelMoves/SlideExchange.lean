/-
Banded components as exchanges of arcs, component by component.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.NormalForm

/-!
# Banded components as exchanges of arcs

The two links of a band slide are the two links of an exchange of arcs in coordinates about the
component slid over, by isotopies which keep track of the numbers of the components, only their
directions being forgotten.

## Main results

* `HandleCalculus.exists_isTubeExchangeVia_of_isBandedAlong`
-/

noncomputable section

open Set Function
open scoped ContDiff
open Canon (SpatialFramedLink IsBandChart IsRaised bandPlane bandCube bandSquare bandSide
  bandSideEnd point_mem_bandSquare)
open Canon.UnknotTube (point horiz)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3}

/-- Links on the same points, framed alike up to positive factors or both above the plane of a
band in which they run, are isotopic component by component up to directions. -/
private theorem exists_isIsotopicVia_of_band {F G : SpatialFramedLink} (hφ : IsBandChart φ)
    (T : Fin F.numComponents ≃ Fin G.numComponents)
    (hc : ∀ k, range (F.curve k) ⊆ range (G.curve (T k)))
    (hv : ∀ k s t, F.curve k s = G.curve (T k) t →
      (∃ c : ℝ, 0 < c ∧ F.framing k s = c • G.framing (T k) t) ∨
      ∃ z v, deriv (G.curve (T k)) t = fderiv ℝ φ (point z 0) (point v 0) ∧
        IsRaised φ z (G.framing (T k) t) ∧ IsRaised φ z (F.framing k s)) :
    ∃ r, (G.reverseComponents r).IsIsotopicVia F T.symm := by
  obtain ⟨r, h, -⟩ := SpatialFramedLink.exists_isIsotopicVia_of_range_eq_of_ne_smul T hc
    fun k s t e u hu d => by
      rw [show (1 - u) • F.framing k s + u • G.framing (T k) t =
        (1 - (1 - u)) • G.framing (T k) t + (1 - u) • F.framing k s by
          rw [sub_sub_cancel, add_comm]]
      exact hφ.combination_ne_smul ((G.isFraming (T k)).ne_smul_deriv t) (hv k s t e)
        ⟨by linarith [hu.2], by linarith [hu.1]⟩ d
  exact ⟨_, h.symm_reverseComponents⟩

/-- A function of period one read at the fractional part. -/
private theorem periodic_fract {α : Type*} {f : ℝ → α} (hf : Periodic f 1) (u : ℝ) :
    f u = f (Int.fract u) := by
  rw [show Int.fract u = u - ⌊u⌋ * (1 : ℝ) by rw [mul_one]; rfl]
  exact (hf.sub_int_mul_eq ⌊u⌋).symm

/-- A link with some components reversed is isotopic to its stage, reversed alike. -/
private theorem isIsotopicVia_stage_reverse (F : SpatialFramedLink) (θ : Canon.AmbientIsotopy)
    (r : Fin F.numComponents → Bool) :
    (F.reverseComponents r).IsIsotopicVia ((F.stage θ 1).reverseComponents r) (Equiv.refl _) :=
  SpatialFramedLink.IsIsotopicVia.reverseComponents (F := F) (G := F.stage θ 1)
    (e := Equiv.refl _)
    ⟨θ, fun _ => .id, fun _ _ => rfl, fun i => ((F.stage θ 1).isFraming i).homotopic_refl⟩ r

variable {A B : SpatialFramedLink} {e : Fin A.numComponents ≃ Fin B.numComponents}
  {i j : Fin A.numComponents} {ε : ℝ}

/-- **A banded component and the band sum are the two sides of an exchange** in coordinates about
the component slid over, the numbers of the components being kept. -/
theorem exists_isTubeExchangeVia_of_isBandedAlong {φ₀ : E3 → E3}
    (h₀ : A.IsBandedAlong B e i j ε φ₀) :
    ∃ (G : ℝ → ℂ → E3) (L L' : SpatialFramedLink)
      (E₁ : Fin A.numComponents ≃ Fin L.numComponents)
      (E₂ : Fin L.numComponents ≃ Fin L'.numComponents) (σ : ℝ)
      (r : Fin A.numComponents → Bool) (r' : Fin B.numComponents → Bool),
      SpatialFramedLink.IsTubeExchangeVia G L L' E₂ (E₁ i) (E₁ j) σ ∧
      (A.reverseComponents r).IsIsotopicVia L E₁ ∧
      (B.reverseComponents r').IsIsotopicVia L' ((e.symm.trans E₁).trans E₂) := by
  have H₀ := h₀.isBandSum
  obtain ⟨g, s₀, hs₀, hg⟩ := H₀.chart.exists_circleReparam_side H₀.loop₂.simple H₀.loop₂.smooth
    H₀.loop₂.deriv_ne_zero H₀.side₂
  obtain ⟨φ, h, hup⟩ : ∃ φ, A.IsBandedAlong B e i j ε φ ∧ ∀ x ∈ Icc (-(9 / 20) : ℝ) (9 / 20),
      A.pushOff j ε (g.toFun x) = φ (bandSideEnd 1 (40 / 9 * x)) := by
    rcases hs₀ with rfl | rfl
    · exact ⟨φ₀, h₀, fun x hx => by simpa using hg x hx⟩
    · refine ⟨φ₀ ∘ Canon.bandTurn, h₀.flip, fun x hx => (hg x hx).trans ?_⟩
      simp [Canon.bandTurn_apply, bandSideEnd]
  obtain ⟨G, d, σ, hd, hd', hσ, hG, hemb, haxis, hhom, hclear, hnear, hfar, hfar', hmid⟩ :=
    h.exists_fingerTube g hup
  obtain ⟨L, L', E₁, E₂, -, hex, hLk, hLj, hLj', hLout⟩ :=
    h.exists_fingerLink g hd hd' hσ hG hemb haxis hhom hclear hnear
  obtain ⟨θ, hBk, hBi, htail, hrest⟩ := h.exists_tailMotion hd hd'
  have H := h.isBandSum
  obtain ⟨hij, -, -, -, -, -, havoid, h1, -, -, -, -, v1, -, -, k1, k2⟩ := h
  have hφ := H.chart
  have hsquare : ∀ {z : ℂ}, point z 0 ∈ bandSquare → bandPlane φ z ∈ φ '' bandCube :=
    fun hz => ⟨_, hz.1, rfl⟩
  have hfinger : ∀ {y : ℝ}, |y| ≤ 13 / 2 → point (Canon.fingerArc d y) 0 ∈ bandSquare :=
    fun hy => point_mem_bandSquare.2 (Canon.fingerArc_mem_square hd hd' hy)
  -- the components which stay
  have hρ : ∀ k, k ≠ i → ∃ ρ : ℝ → ℝ, ∀ t,
      L.curve (E₁ k) t = A.curve k (ρ t) ∧ L.framing (E₁ k) t = A.framing k (ρ t) := fun k hk => by
    rcases eq_or_ne k j with rfl | hk'
    · exact ⟨g.toFun, fun t => ⟨by rw [hLj], by rw [hLj']⟩⟩
    · exact ⟨id, fun t => ⟨by rw [(hLk k hk hk').1, id], by rw [(hLk k hk hk').2, id]⟩⟩
  have hsame : ∀ {k : Fin A.numComponents} {s t : ℝ}, A.curve k s = A.curve k t →
      A.framing k s = A.framing k t := fun {k s t} e' => by
    obtain ⟨-, n, rfl⟩ := A.eq_imp k k s t e'
    simpa using ((A.isFraming k).periodic.int_mul n s).symm
  -- the banded component pushed into the finger
  obtain ⟨M, K, hK, hKb, hM, hMside⟩ := Canon.exists_motion_fingerArc hd hd'
  obtain ⟨θA, hθ, hθr, hθfix⟩ := hφ.exists_bandMotion M hK hM (show (0 : ℝ) < 1 from one_pos)
  have hfix : ∀ x ∉ φ '' bandCube,
      θA.toFun 1 x = x ∧ fderiv ℝ (θA.toFun 1) x = ContinuousLinearMap.id ℝ E3 := fun x hx =>
    hθfix x fun ⟨q, ⟨hqK, hq2⟩, e'⟩ => hx ⟨q, fun k => by
      have hn : ‖horiz q‖ < 2 := mem_ball_zero_iff.1 (hKb hqK)
      fin_cases k
      · exact (Complex.abs_re_le_norm (horiz q)).trans hn.le
      · exact (Complex.abs_im_le_norm (horiz q)).trans hn.le
      · exact hq2.trans one_le_two, e'⟩
  set A₁ := A.stage θA 1
  have hkeep : ∀ k t, A.curve k t ∉ φ '' bandCube →
      A₁.curve k t = A.curve k t ∧ A₁.framing k t = A.framing k t := fun k t ht =>
    ⟨(hfix _ ht).1, by
      show fderiv ℝ (θA.toFun 1) (A.curve k t) (A.framing k t) = _
      rw [(hfix _ ht).2, ContinuousLinearMap.id_apply]⟩
  have honto : ∀ y, |y| ≤ 13 / 2 →
      bandPlane φ (Canon.fingerArc d y) ∈ range (A₁.curve i) := fun y hy => by
    obtain ⟨_, ⟨Y, hY, rfl⟩, e'⟩ := (hMside.symm ▸ mem_image_of_mem _ (abs_le.1 hy) :
      Canon.fingerArc d y ∈ M.toFun 1 '' Canon.bandLeftSide)
    obtain ⟨⟨t, ht⟩, -⟩ := (h1.symm ▸
      (by simp [bandSideEnd, bandSide, abs_le.2 hY] : bandSideEnd (-1) Y ∈ bandSide (-1)) :
      bandSideEnd (-1) Y ∈ φ ⁻¹' range (A.curve i) ∩ bandCube)
    refine ⟨t, ?_⟩
    show θA.toFun 1 (A.curve i t) = _
    rw [ht, Canon.bandSideEnd_eq_point, show φ (point ⟨-1, Y⟩ 0) = bandPlane φ ⟨-1, Y⟩ from rfl,
      hθ, e']
  have hspot : ∀ t y, |y| ≤ 13 / 2 → A₁.curve i t = bandPlane φ (Canon.fingerArc d y) →
      IsRaised φ (Canon.fingerArc d y) (A₁.framing i t) ∧
        ∃ v, deriv (A₁.curve i) t =
          fderiv ℝ φ (point (Canon.fingerArc d y) 0) (point v 0) := fun t y hy e' => by
    constructor
    · obtain ⟨q, hq, hqe⟩ : A.curve i t ∈ φ '' bandCube := by
        by_contra hn
        exact hn ((hkeep i t hn).1.symm.trans e' ▸ hsquare (hfinger hy))
      obtain ⟨hq0, hq1, hq2⟩ : q ∈ bandSide (-1) := h1 ▸ ⟨⟨t, hqe.symm⟩, hq⟩
      have hqz : point ⟨-1, q 1⟩ 0 = q := by ext k; fin_cases k <;> simp [point, hq0, hq2]
      have hPz : bandPlane φ ⟨-1, q 1⟩ = A.curve i t := by rw [bandPlane, hqz, hqe]
      have hz := hθr _ _ (v1.isRaised (by rw [hqz]; exact ⟨hq, hq2⟩) hPz)
      rw [hφ.injective_bandPlane ((hθ _).symm.trans ((congrArg _ hPz).trans e')), hPz] at hz
      exact hz
    · have hν : ∀ u, HasDerivAt (fun u => bandPlane φ (Canon.fingerArc d u))
          (fderiv ℝ φ (point (Canon.fingerArc d u) 0) (point (deriv (Canon.fingerArc d) u) 0)) u :=
        fun u => hφ.hasDerivAt_bandPlane
          ((Canon.contDiff_fingerArc d).differentiable (by simp) _).hasDerivAt
      obtain ⟨τ, hτ, hτd, hτν, -⟩ := Canon.exists_param_of_mem_range (A₁.smooth i) (A₁.periodic i)
        (A₁.deriv_ne_zero i) (fun s t e'' => (A₁.eq_imp i i s t e'').2)
        (hφ.contDiff_bandPlane.comp (Canon.contDiff_fingerArc d))
        (show (-(13 / 2) : ℝ) < 13 / 2 by norm_num)
        (fun u _ e'' => by
          rw [show bandPlane φ ∘ Canon.fingerArc d =
            fun u => bandPlane φ (Canon.fingerArc d u) from rfl, (hν u).deriv] at e''
          have h0 := congrArg horiz (hφ.deriv_injective _ (e''.trans (map_zero _).symm))
          rw [Canon.UnknotTube.horiz_point] at h0
          exact Canon.deriv_fingerArc_ne_zero hd _
            (h0.trans (Complex.ext (by simp [horiz]) (by simp [horiz]))))
        (fun u _ u' _ e'' => Canon.injective_fingerArc hd (hφ.injective_bandPlane e''))
        (fun u hu => honto u (abs_le.2 hu))
      have hy' : y ∈ Icc (-(13 / 2) : ℝ) (13 / 2) := abs_le.1 hy
      obtain ⟨-, n, rfl⟩ := A₁.eq_imp i i (τ y) t ((hτν y hy').trans e'.symm)
      have hper : deriv (A₁.curve i) (τ y + n) = deriv (A₁.curve i) (τ y) := by
        rw [← deriv_comp_add_const]
        exact congrArg (fun f => deriv f (τ y))
          (funext fun x => by simpa using (A₁.periodic i).int_mul n x)
      have hd₁ := (((A₁.smooth i).differentiable (by simp) _).hasDerivAt.scomp y
        (hτ.differentiable (by simp) y).hasDerivAt).hasDerivWithinAt
        (s := Icc (-(13 / 2) : ℝ) (13 / 2))
      have hd₂ := (uniqueDiffOn_Icc (by norm_num : (-(13 / 2) : ℝ) < 13 / 2) y hy').eq_deriv _
        (hd₁.congr_of_mem (fun u hu => (hτν u hu).symm) hy') (hν y).hasDerivWithinAt
      have hτ0 : deriv τ y ≠ 0 := hτd.elim (fun p => (p y).ne') fun p => (p y).ne
      refine ⟨(deriv τ y)⁻¹ • deriv (Canon.fingerArc d) y, ?_⟩
      rw [hper, show point ((deriv τ y)⁻¹ • deriv (Canon.fingerArc d) y) 0 =
        (deriv τ y)⁻¹ • point (deriv (Canon.fingerArc d) y) 0 by
          ext k; fin_cases k <;> simp [point], map_smul, ← hd₂, inv_smul_smul₀ hτ0]
  -- a point of the component before the exchange
  have hL : ∀ u, (∃ y, |y| ≤ 13 / 2 ∧ L.curve (E₁ i) u = bandPlane φ (Canon.fingerArc d y) ∧
        IsRaised φ (Canon.fingerArc d y) (L.framing (E₁ i) u)) ∨
      ∃ t, L.curve (E₁ i) u = A.curve i t ∧ A.curve i t ∉ φ '' bandCube ∧
        L.framing (E₁ i) u = A.framing i t := fun u => by
    rw [periodic_fract (L.periodic (E₁ i)) u, periodic_fract (L.isFraming (E₁ i)).periodic u]
    rcases le_or_gt (Int.fract u) (1 / 2) with hr | hr
    · obtain ⟨hc, hf⟩ := hex.inside _ ⟨Int.fract_nonneg u, hr⟩
      have hy : |8 * Int.fract u - 2| ≤ 2 :=
        abs_le.2 ⟨by linarith [Int.fract_nonneg u], by linarith⟩
      obtain ⟨n1, n2⟩ := hnear (8 * Int.fract u - 2) (hy.trans (by norm_num))
      exact Or.inl ⟨_, hy.trans (by norm_num), hc.trans n1, hf ▸ n2⟩
    · exact (hLout _ ⟨hr.le, (Int.fract_lt_one u).le⟩).imp
        (fun ⟨y, _, hy, p⟩ => ⟨y, hy, p⟩) id
  obtain ⟨r, hA⟩ := exists_isIsotopicVia_of_band (F := L) (G := A₁) hφ E₁.symm
    (fun K => by
      obtain ⟨k, rfl⟩ := E₁.surjective K
      erw [E₁.symm_apply_apply]
      rintro _ ⟨s, rfl⟩
      rcases eq_or_ne k i with rfl | hk
      · rcases hL s with ⟨y, hy, p, -⟩ | ⟨t, p, hn, -⟩
        · exact p ▸ honto y hy
        · exact ⟨t, (hkeep _ t hn).1.trans p.symm⟩
      · obtain ⟨ρ, hρ⟩ := hρ k hk
        exact ⟨ρ s, (hkeep k _ (disjoint_left.1 (havoid k hk) (mem_range_self _))).1.trans
          (hρ s).1.symm⟩)
    fun K s t e' => by
      obtain ⟨k, rfl⟩ := E₁.surjective K
      erw [E₁.symm_apply_apply] at e' ⊢
      rcases eq_or_ne k i with rfl | hk
      · rcases hL s with ⟨y, hy, p, q⟩ | ⟨t', p, hn, q⟩
        · obtain ⟨hR, v, hv⟩ := hspot t y hy (e'.symm.trans p)
          exact Or.inr ⟨_, v, hv, hR, q⟩
        · have he : A.curve k t' = A.curve k t := θA.injective_at 1
            ((hkeep _ t' hn).1.trans (p.symm.trans e'))
          refine Or.inl ⟨1, one_pos, ?_⟩
          rw [q, one_smul, (hkeep _ t (he ▸ hn)).2]
          exact hsame he
      · obtain ⟨ρ, hρ⟩ := hρ k hk
        have hn := fun x => disjoint_left.1 (havoid k hk) (mem_range_self x)
        refine Or.inl ⟨1, one_pos, ?_⟩
        rw [(hρ s).2, one_smul, (hkeep k t (hn t)).2]
        exact hsame ((hρ s).1.symm.trans (e'.trans (hkeep k t (hn t)).1))
  -- a point of the component after the exchange
  set B₁ := B.stage θ 1
  set γ' := L'.curve (E₂ (E₁ i))
  set u' := L'.framing (E₂ (E₁ i))
  have hkeeps : ∀ {γ v : ℝ → E3},
      SpatialFramedLink.KeepsFraming (φ '' bandCube) γ v (B.curve (e i)) (B.framing (e i)) →
      ∀ {p w : E3} {c t : ℝ}, 0 < c → p = γ t → w = c • v t → p ∉ φ '' bandCube →
      ∀ t', B.curve (e i) t' = p → ∃ c : ℝ, 0 < c ∧ w = c • B.framing (e i) t' := by
    intro γ v hk p w c t hc hp hw hn t' ht'
    obtain ⟨c', hc', h2⟩ := hk t' t (ht' ▸ hn) (ht'.trans hp)
    exact ⟨c / c', div_pos hc hc', by rw [h2, smul_smul, div_mul_cancel₀ c hc'.ne', hw]⟩
  have hL' : ∀ u, (∃ ζ, point ζ 0 ∈ bandSquare ∧ γ' u = bandPlane φ ζ ∧ IsRaised φ ζ (u' u) ∧
        bandPlane φ ζ ∈ range (B₁.curve (e i))) ∨
      γ' u ∉ φ '' bandCube ∧ γ' u ∈ range (B₁.curve (e i)) ∧
        ∀ t, B.curve (e i) t = γ' u → ∃ c : ℝ, 0 < c ∧ u' u = c • B.framing (e i) t := fun u => by
    rw [periodic_fract (f := γ') (L'.periodic _) u,
      periodic_fract (f := u') (L'.isFraming _).periodic u]
    set x := Int.fract u
    have hx0 : 0 ≤ x := Int.fract_nonneg u
    have hx1 : x ≤ 1 := (Int.fract_lt_one u).le
    rcases le_or_gt x (1 / 2) with hx | hx
    · obtain ⟨hc, hf⟩ := hex.inside' x ⟨hx0, hx⟩
      change γ' x = _ at hc
      change u' x = _ at hf
      set y := 8 * x - 2 with hy
      have hy2 : |y| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      obtain ⟨hyl, hyu⟩ := abs_le.1 hy2
      rcases le_or_gt Canon.tailFoot y with hp | hp
      · obtain ⟨n1, n2⟩ := hfar y ⟨hp, by linarith⟩
        obtain ⟨s1, s2, s3⟩ := Canon.tailArc_mem_square hd hd' (y := y) ⟨hp, by linarith⟩
        exact Or.inl ⟨_, point_mem_bandSquare.2 ⟨s1, abs_le.2 ⟨by linarith, s3⟩⟩, hc.trans n1,
          hf ▸ n2, by simpa [Canon.flipHalf] using htail y ⟨hp, by linarith⟩ 1 (Or.inl rfl)⟩
      rcases le_or_gt y (-Canon.tailFoot) with hm | hm
      · obtain ⟨n1, n2⟩ := hfar' (-y) ⟨by linarith, by linarith⟩
        rw [neg_neg] at n1 n2
        obtain ⟨s1, s2, s3⟩ :=
          Canon.tailArc_mem_square hd hd' (y := -y) ⟨by linarith, by linarith⟩
        exact Or.inl ⟨_, point_mem_bandSquare.2 ⟨by simpa [Canon.flipHalf] using s1,
          by simp [Canon.flipHalf, abs_le]; constructor <;> linarith⟩, hc.trans n1, hf ▸ n2,
          htail (-y) ⟨by linarith, by linarith⟩ (-1) (Or.inr rfl)⟩
      -- strictly between the feet the further arc is off the band
      obtain ⟨n1, c, hc', n2⟩ := hmid y (abs_le.2 ⟨hm.le, hp.le⟩)
      have hn : γ' x ∉ φ '' bandCube := by
        rintro ⟨q, hq, hqe⟩
        have hq' : q ∈ bandSide 1 := H.side₂ ▸ ⟨⟨_, (hqe.trans (hc.trans n1)).symm⟩, hq⟩
        obtain ⟨Y1, Y2⟩ := abs_le.1 hq'.2.1
        have he := hup (9 / 40 * q 1) ⟨by linarith, by linarith⟩
        rw [show 40 / 9 * (9 / 40 * q 1) = q 1 by ring,
          ← Canon.eq_bandSideEnd_of_mem_bandSide hq', hqe, hc, n1] at he
        obtain ⟨n, hn⟩ := H.loop₂.simple.eq_imp _ _ he
        rw [← g.map_add_int] at hn
        have hn' := g.strictMono.injective hn
        obtain ⟨h3, h4⟩ := abs_lt.1 (Canon.abs_arcTurn_lt_twentieth (abs_lt.2 ⟨hm, hp⟩))
        have : (0 : ℝ) < n := by linarith
        have : (n : ℝ) < 1 := by linarith
        norm_cast at *
        omega
      exact Or.inr ⟨hn, hrest _ ⟨Or.inr ⟨_, (hc.trans n1).symm⟩, hn⟩,
        hkeeps k2 hc' (hc.trans n1) (hf.trans n2) hn⟩
    · obtain ⟨hc, hf⟩ := hex.outside x ⟨hx.le, hx1⟩
      change γ' x = _ at hc
      change u' x = _ at hf
      rcases hLout x ⟨hx.le, hx1⟩ with ⟨y, hy, hy', p, q⟩ | ⟨t, p, hn, q⟩
      · obtain ⟨hyl, hyu⟩ := abs_le.1 hy'
        have hfoot : Canon.tailFoot < 2 := by
          nlinarith [Canon.two_mul_sq_tailFoot_lt, Canon.tailFoot_pos]
        refine Or.inl ⟨_, hfinger hy', hc.trans p, hf ▸ q, ?_⟩
        rcases le_abs.1 hy with hp | hp
        · rw [← Canon.tailArc_eq_fingerArc d (by linarith)]
          simpa [Canon.flipHalf] using htail y ⟨by linarith, hyu⟩ 1 (Or.inl rfl)
        · have he : Canon.fingerArc d y = Canon.flipHalf (-1) (Canon.tailArc d (-y)) := by
            rw [Canon.tailArc_eq_fingerArc d (by linarith), Canon.fingerArc_neg]
            apply Complex.ext <;> simp [Canon.flipHalf]
          rw [he]
          exact htail (-y) ⟨by linarith, by linarith⟩ (-1) (Or.inr rfl)
      · have hn' : γ' x ∉ φ '' bandCube := by rw [hc, p]; exact hn
        exact Or.inr ⟨hn', hrest _ ⟨Or.inl ⟨t, (hc.trans p).symm⟩, hn'⟩,
          hkeeps k1 one_pos (hc.trans p) (by rw [one_smul]; exact hf.trans q) hn'⟩
  obtain ⟨r', hB⟩ := exists_isIsotopicVia_of_band (F := L') (G := B₁) hφ
    ((e.symm.trans E₁).trans E₂).symm
    (fun K => by
      obtain ⟨l, rfl⟩ := ((e.symm.trans E₁).trans E₂).surjective K
      erw [Equiv.symm_apply_apply]
      obtain ⟨k, rfl⟩ := e.surjective l
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rintro _ ⟨s, rfl⟩
      rcases eq_or_ne k i with rfl | hk
      · rcases hL' s with ⟨ζ, -, p, -, q⟩ | ⟨-, q, -⟩
        · show γ' s ∈ _
          rw [p]
          exact q
        · exact q
      · obtain ⟨ρ, hρ⟩ := hρ k hk
        exact ⟨ρ s, by rw [(hex.others _ (E₁.injective.ne hk)).1, (hρ s).1, (hBk k hk).1]⟩)
    fun K s t e' => by
      obtain ⟨l, rfl⟩ := ((e.symm.trans E₁).trans E₂).surjective K
      erw [Equiv.symm_apply_apply] at e' ⊢
      obtain ⟨k, rfl⟩ := e.surjective l
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at e' ⊢
      rcases eq_or_ne k i with rfl | hk
      · rcases hBi t with ⟨ζ, v, hζ, p, p', p''⟩ | ⟨hn, p, p'⟩
        · rcases hL' s with ⟨η, -, q, q', -⟩ | ⟨qn, -⟩
          · rw [hφ.injective_bandPlane (q.symm.trans (e'.trans p))] at q'
            exact Or.inr ⟨ζ, v, p', p'', q'⟩
          · exact absurd ((p.symm.trans e'.symm : bandPlane φ ζ = γ' s) ▸ hsquare hζ) qn
        · rcases hL' s with ⟨η, hη, q, -⟩ | ⟨-, -, q⟩
          · exact absurd (q.symm.trans (e'.trans p) ▸ hsquare hη) hn
          · obtain ⟨c, hc, q'⟩ := q t (p.symm.trans e'.symm)
            exact Or.inl ⟨c, hc, by rw [p']; exact q'⟩
      · obtain ⟨ρ, hρ⟩ := hρ k hk
        obtain ⟨p, p'⟩ := hex.others _ (E₁.injective.ne hk)
        refine Or.inl ⟨1, one_pos, ?_⟩
        rw [p', (hρ s).2, one_smul, (hBk k hk).2]
        exact hsame (((hρ s).1.symm.trans (congrFun p s).symm).trans
          (e'.trans (congrFun (hBk k hk).1 t)))
  exact ⟨G, L, L', E₁, E₂, σ, r, r', hex, (isIsotopicVia_stage_reverse A θA r).trans hA,
    (isIsotopicVia_stage_reverse B θ r').trans hB⟩

end HandleCalculus

end
