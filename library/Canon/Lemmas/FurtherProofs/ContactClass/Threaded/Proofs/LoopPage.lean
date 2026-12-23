/-
Half twists along the last chords of loops.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.ChordCurve
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.LoopStrips
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Proofs.ChordTwist
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Proofs.LoopField

/-!
# Loops on a page

Loops at a point that lie in two opposite pages of an open book, with one arc each in the second
page, are put on one page by half twists along these arcs.  Then each of them crosses the strip of
its half twist.

## Main definitions

* `ContactClass.HasLoopBook`: after half twists and an isotopy the loops lie on a page.

## Main results

* `ContactClass.IsLoopStage.hasLoopBook`: the half twists along the last chords.
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis HeegaardFloer
open FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- A crossing of an arc is a crossing of the curve. -/
theorem exists_crossing_of_arc {X : Type*} {γ : ℝ → X} {F : ℝ × ℝ → X} {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) (h : ∃ u₀ ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ → ℝ,
      (∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ θ u) ∧ θ u₀ = 0 ∧ 0 < deriv θ u₀ ∧
        ∀ᶠ u in 𝓝 u₀, γ (a + u * (b - a)) = F (1 / 2, θ u)) :
    ∃ u₀ ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ → ℝ, (∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ θ u) ∧ θ u₀ = 0 ∧
      0 < deriv θ u₀ ∧ ∀ᶠ u in 𝓝 u₀, γ u = F (1 / 2, θ u) := by
  obtain ⟨u₀, hu₀, θ, hθ, hθ0, hθ', he⟩ := h
  have hl : 0 < b - a := sub_pos.2 hab
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ = a + u₀ * (b - a) := ⟨_, rfl⟩
  have h1 : (v₀ - a) / (b - a) = u₀ := by
    rw [hv₀, add_sub_cancel_left, mul_div_cancel_right₀ _ hl.ne']
  have h2 : HasDerivAt (fun v => (v - a) / (b - a)) (1 / (b - a)) v₀ :=
    ((hasDerivAt_id v₀).sub_const _).div_const _
  have h3 : Tendsto (fun v => (v - a) / (b - a)) (𝓝 v₀) (𝓝 u₀) := by
    simpa only [h1] using h2.continuousAt.tendsto
  refine ⟨v₀, ⟨by nlinarith [hu₀.1], by nlinarith [hu₀.2]⟩, fun v => θ ((v - a) / (b - a)), ?_,
    (congrArg θ h1).trans hθ0, ?_, ?_⟩
  · filter_upwards [h3.eventually hθ] with v hv
    exact hv.comp v ((contDiffAt_id.sub contDiffAt_const).div_const _)
  · have h4 : HasDerivAt θ (deriv θ u₀) ((v₀ - a) / (b - a)) := by
      rw [h1]
      exact (hθ.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    exact (mul_pos hθ' (one_div_pos.2 hl)).trans_eq (h4.comp v₀ h2).deriv.symm
  · filter_upwards [h3.eventually he] with v hv
    rw [← hv, div_mul_cancel₀ _ hl.ne', add_sub_cancel]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M} {w : M} {κ : Type*}
  {γ : κ → ℝ → M} {a b : κ → ℝ} {J : Finset κ} {f : M → ℝ}

/-- The loops `γ k` at `w` lie in two opposite pages of the open book with the strips `F`.  For
`k ∈ J` the arc from `a k` to `b k` is a chord in the second page.  The other loops lie in the page
of the strips, and each of them crosses one strip. -/
structure IsLoopStage (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (ρ : M → ℂ) (δ : ℝ)
    (F : Fin d → ℝ × ℝ → M) (w : M) (γ : κ → ℝ → M) (a b : κ → ℝ) (J : Finset κ) : Prop where
  /-- The open book has strips. -/
  isStripBook : IsStripBook o T ρ δ F
  /-- The angle is normalised on the binding. -/
  apply_eq_zero : ∀ x ∈ L.carrier, ρ x = 0
  /-- The point lies in the page of the strips. -/
  mem_openPage : w ∈ openPage L ρ
  /-- The point does not lie in the strips. -/
  notMem_strip : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- The chords are chords. -/
  isChord : ∀ k ∈ J, IsChord L.carrier ρ (fun _ => Real.pi) (⋃ l, γ l '' Icc 0 1)
    (fun s => γ k (a k + s * (b k - a k))) Real.pi
  /-- The rest lies in the page of the strips. -/
  mem_page : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, k ∈ J ∧ u ∈ Icc (a k) (b k) ∨ γ k u ∈ openPage L ρ
  /-- The loops without a chord cross the strips. -/
  crossesStrips : CrossesStrips F γ J
  /-- The loops are transverse to the binding. -/
  transverse : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, γ k u ∈ L.carrier → ∃ f, IsAcross ρ f (γ k u) ∧
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (γ k u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ k) u (1 : ℝ))) ≠ 0

/-- **Loops on a page.**  Half twists lead from the open book with the strips `F` to one on whose
page the loops `γ k` at `w` lie after an isotopy that fixes `w`.  Each loop crosses one strip of
this open book, forward and in the middle; if it meets one of the strips `F`, then this is the strip
with the same number.  At every point of the moved loops there is a vector that turns the pages
forward and along which the moved function `f` increases. -/
def HasLoopBook (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (ρ : M → ℂ) (δ : ℝ)
    (F : Fin d → ℝ × ℝ → M) (w : M) (γ : κ → ℝ → M) (f : M → ℝ) : Prop :=
  ∃ (ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (n' d' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L')
    (ρ' : M → ℂ) (δ' : ℝ) (F' : Fin d' → ℝ × ℝ → M) (j : κ → Fin d'),
    Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ (∀ t, ψ t w = w) ∧ IsStripBook o T' ρ' δ' F' ∧
    w ∈ openPage L' ρ' ∧ (∀ i, w ∉ F' i '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
    HalfTwists o w T ρ δ F T' ρ' δ' F' ∧ Injective j ∧
    (∀ k i, ∀ u ∈ Icc (0 : ℝ) 1, γ k u ∈ F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) →
      (j k : ℕ) = i) ∧
    (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ψ 1 (γ k u) ∈ openPage L' ρ') ∧
    (∀ k i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      ψ 1 (γ k u) = F' i p → i = j k ∧ p.1 = 1 / 2) ∧
    (∀ k, ∃ u₀ ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ → ℝ, (∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ θ u) ∧ θ u₀ = 0 ∧
      0 < deriv θ u₀ ∧ ∀ᶠ u in 𝓝 u₀, ψ 1 (γ k u) = F' (j k) (1 / 2, θ u)) ∧
    ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∃ y : TangentSpace (𝓡 3) (ψ 1 (γ k u)),
      0 < rate (f ∘ (ψ 1).symm) (ψ 1 (γ k u)) y ∧
      0 < (conj (ρ' (ψ 1 (γ k u))) *
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ' (ψ 1 (γ k u)) y)).im

/-- There may be one strip less. -/
theorem HasLoopBook.of_addsStrip {n' : ℕ} {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'}
    {ρ' : M → ℂ} {δ' : ℝ} {F' : Fin (d + 1) → ℝ × ℝ → M} (h : HasLoopBook o T' ρ' δ' F' w γ f)
    (hadd : AddsStrip o w T ρ F T' ρ' F') (hB' : IsStripBook o T' ρ' δ' F')
    (hw' : w ∈ openPage L' ρ') (hwF' : ∀ i, w ∉ F' i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    HasLoopBook o T ρ δ F w γ f := by
  obtain ⟨ψ, n₁, d₁, L₁, T₁, ρ₁, δ₁, F₁, j, hψ, hψw, hB₁, hw₁, hwF₁, ht, hj, hnum, h⟩ := h
  exact ⟨ψ, n₁, d₁, L₁, T₁, ρ₁, δ₁, F₁, j, hψ, hψw, hB₁, hw₁, hwF₁, .head hadd hB' hw' hwF' ht, hj,
    fun k i u hu hi => hnum k i.castSucc u hu ((hadd.image_castSucc i _).superset hi), h⟩

/-- The loops and the function may be moved by an isotopy that fixes `w`. -/
theorem HasLoopBook.of_isotopy [CompactSpace M] {γ' : κ → ℝ → M} {g : M → ℝ}
    (h : HasLoopBook o T ρ δ F w γ' g) {ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ)
    (hψw : ∀ t, ψ t w = w) (hγ : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, γ' k u = ψ 1 (γ k u))
    (hγF : ∀ k i, ∀ u ∈ Icc (0 : ℝ) 1, γ k u ∈ F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) →
      γ' k u = γ k u)
    (hg : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ x in 𝓝 (γ k u), g (ψ 1 x) = f x) :
    HasLoopBook o T ρ δ F w γ f := by
  obtain ⟨χ, n', d', L', T', ρ', δ', F', j, hχ, hχw, hB', hw', hwF', ht, hj, hnum, hpage, hstrip,
    hcross, hv⟩ := h
  have hx : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, (ψ 1).trans (χ 1) (γ k u) = χ 1 (γ' k u) := fun k u hu =>
    congrArg (χ 1) (hγ k u hu).symm
  refine ⟨fun t => (ψ t).trans (χ t), n', d', L', T', ρ', δ', F', j, isotopy_trans hψ hχ,
    fun t => (congrArg (χ t) (hψw t)).trans (hχw t), hB', hw', hwF', ht, hj,
    fun k i u hu h => hnum k i u hu (hγF k i u hu h ▸ h), fun k u hu => ?_,
    fun k i u hu p hp he => hstrip k i u hu p hp ((hx k u hu).symm.trans he), fun k => ?_,
    fun k u hu => ?_⟩
  · rw [hx k u hu]
    exact hpage k u hu
  · obtain ⟨u₀, hu₀, θ, hθ, hθ0, hθ', he⟩ := hcross k
    refine ⟨u₀, hu₀, θ, hθ, hθ0, hθ', ?_⟩
    filter_upwards [he, Icc_mem_nhds hu₀.1 hu₀.2] with u h1 h2
    exact (hx k u h2).trans h1
  · rw [hx k u hu]
    obtain ⟨y, h1, h2⟩ := hv k u hu
    refine ⟨y, lt_of_lt_of_eq h1 ?_, h2⟩
    have h3 : g ∘ (χ 1).symm =ᶠ[𝓝 (χ 1 (γ' k u))] f ∘ ((ψ 1).trans (χ 1)).symm := by
      have h4 : Tendsto ((ψ 1).trans (χ 1)).symm (𝓝 (χ 1 (γ' k u))) (𝓝 (γ k u)) := by
        have h5 := ((ψ 1).trans (χ 1)).symm.continuous.tendsto ((ψ 1).trans (χ 1) (γ k u))
        rwa [((ψ 1).trans (χ 1)).symm_apply_apply, hx k u hu] at h5
      filter_upwards [h4.eventually (hg k u hu)] with z hz
      exact (congrArg g ((ψ 1).apply_symm_apply ((χ 1).symm z))).symm.trans hz
    rw [rate, rate, h3.mfderiv_eq]
    rfl

/-- **The last half twists** put the loops on a page. -/
theorem IsLoopStage.hasLoopBook [T2Space M] [CompactSpace M] [ConnectedSpace M] [Finite κ]
    (hγ : IsBouquet w γ) (hab : ∀ k ∈ J, 0 < a k ∧ a k < b k ∧ b k < 1)
    (h : IsLoopStage o T ρ δ F w γ a b J)
    {N : (x : M) → TangentSpace (𝓡 3) x}
    (hN : IsForward o L.carrier ρ (⋃ k, γ k '' Icc 0 1) (fun _ => Real.pi) N)
    (hf : ∀ᶠ x in 𝓝ˢ (⋃ k, γ k '' Icc 0 1), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x)
    (hf0 : ∀ x ∈ ⋃ k, γ k '' Icc 0 1, f x = 0)
    (hfN : ∀ x ∈ ⋃ k, γ k '' Icc 0 1, 0 < rate f x (N x)) : HasLoopBook o T ρ δ F w γ f := by
  classical
  have hΓ : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, γ k u ∈ ⋃ k, γ k '' Icc 0 1 := fun k u hu =>
    mem_iUnion.2 ⟨k, u, hu, rfl⟩
  have hI : ∀ k ∈ J, Icc (a k) (b k) ⊆ Ioo 0 1 := fun k hk u hu =>
    ⟨(hab k hk).1.trans_le hu.1, hu.2.trans_lt (hab k hk).2.2⟩
  induction J using Finset.induction generalizing n d L T ρ δ F N f with
  | empty =>
    choose j u₀ hu₀ θ hθ hθ0 hθ' hcross using
      fun k : κ => h.crossesStrips.exists_crossing k (by simp)
    have hbox : ((1 / 2 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
    have hj : ∀ k, γ k (u₀ k) = F (j k) (1 / 2, 0) := fun k => by
      rw [← hθ0 k]
      exact (hcross k).self_of_nhds
    have h0 : ∀ k, k ∉ ((∅ : Finset κ) : Set κ) := by simp
    have hji : ∀ k i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
        γ k u = F i p → i = j k := fun k i u hu p hp he => (h.crossesStrips.eq_iff k (h0 k) k (h0 k)
      _ _ u hu _ (Ioo_subset_Icc_self (hu₀ k)) p hp _ hbox he (hj k)).1 rfl
    refine ⟨fun _ => Diffeomorph.refl _ M ∞, n, d, L, T, ρ, δ, F, j,
      ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩, fun _ => rfl, h.isStripBook,
      h.mem_openPage, h.notMem_strip, .refl T ρ δ F, fun k l hkl => ?_,
      fun k i u hu ⟨p, hp, he⟩ => congrArg Fin.val (hji k i u hu p hp he.symm).symm,
      fun k u hu => (h.mem_page k u hu).resolve_left fun h1 => Finset.notMem_empty k h1.1,
      fun k i u hu p hp he => ⟨hji k i u hu p hp he,
        h.crossesStrips.eq_half k (h0 k) i u hu p hp he⟩,
      fun k => ⟨u₀ k, hu₀ k, θ k, hθ k, hθ0 k, hθ' k, hcross k⟩, fun k u hu =>
        ⟨N (γ k u), hfN _ (hΓ k u hu), ?_⟩⟩
    · exact (h.crossesStrips.eq_iff k (h0 k) l (h0 l) _ _ _ (Ioo_subset_Icc_self (hu₀ k)) _
        (Ioo_subset_Icc_self (hu₀ l)) _ hbox _ hbox (hj k) (hj l)).2 hkl
    · have h1 := hN.phase_lt _ (hΓ k u hu)
        ((h.mem_page k u hu).resolve_left fun h1 => Finset.notMem_empty k h1.1).2
      rwa [mfderiv_const] at h1
  | insert k J hk ih =>
    have hkJ := Finset.mem_insert_self k J
    have hck := h.isChord k hkJ
    have himage := image_affine_arc (γ k) (hab k hkJ).2.1
    -- a neighbourhood of the chord that misses the other loops
    let W : Set M := (⋃ l : {l // l ≠ k}, γ l '' Icc 0 1)ᶜ
    have hW : IsOpen W := (isCompact_iUnion fun l : {l // l ≠ k} =>
      isCompact_Icc.image (hγ.contMDiff l).continuous).isClosed.isOpen_compl
    have hWk : ∀ l, ∀ u ∈ Icc (0 : ℝ) 1, γ l u ∈ W → l = k := fun l u hu h =>
      by_contra fun hl => h (mem_iUnion.2 ⟨⟨l, hl⟩, u, hu, rfl⟩)
    have hcW : (fun s => γ k (a k + s * (b k - a k))) '' Icc 0 1 ⊆ W := by
      rw [himage]
      rintro _ ⟨u, hu, rfl⟩ hx
      obtain ⟨l, v, hv, he⟩ := mem_iUnion.1 hx
      exact l.2 (hγ.eq_of_eq k l u (hI k hkJ hu) v hv he.symm).1.symm
    have hcF : ∀ i, Disjoint ((fun s => γ k (a k + s * (b k - a k))) '' Icc 0 1)
        (F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) := fun i => by
      rw [himage]
      exact (h.crossesStrips.disjoint k hkJ i).mono_left
        (image_mono fun u hu => Ioo_subset_Icc_self (hI k hkJ hu))
    obtain ⟨n', L', T', ρ', δ', F', C, hB', hρ', hw', hwF', hadd, hlastW, hlast, hcross, hC, hCW,
      hpage, hoff, hfwd⟩ := h.isStripBook.exists_lastTwist h.apply_eq_zero h.mem_openPage
        h.notMem_strip hck hcF hW hcW
    rw [himage] at hpage
    have hCk : ∀ l ≠ k, ∀ u ∈ Icc (0 : ℝ) 1, γ l u ∉ C := fun l hl u hu h =>
      hl (hWk l u hu (hCW h))
    have hbook := fun x hx => (h.isStripBook.isOpenBook.1 x hx).1
    -- the field and the function
    obtain ⟨N', hN₁, hN₂, hNw⟩ := hfwd N hN
    have hΓπ : ∀ x ∈ ⋃ k, γ k '' Icc 0 1, x ∉ L.carrier →
        ρ x = Complex.exp (Real.pi * Complex.I) ∨ ρ x = -Complex.exp (Real.pi * Complex.I) :=
      fun x hx hxL => by
        obtain ⟨l, u, hu, rfl⟩ := mem_iUnion.1 hx
        rcases h.mem_page l u hu with ⟨hl, h1⟩ | h1
        · have hcl := h.isChord l hl
          obtain ⟨s, hs, hsu⟩ := (image_affine_arc (γ l) (hab l hl).2.1).symm.subset ⟨u, h1, rfl⟩
          rw [← hsu] at hxL ⊢
          exact Or.inr (hcl.page s ⟨hs.1.lt_of_ne' fun h0 => hxL (h0 ▸ hcl.apply_zero_mem),
            hs.2.lt_of_ne fun h0 => hxL (h0 ▸ hcl.apply_one_mem)⟩).2
        · exact Or.inl (h1.1.trans Complex.exp_pi_mul_I.symm)
    obtain ⟨g, ψ, hg, hg0, hgN, hψ, hψΓ, hψg⟩ := hγ.exists_isotopy_of_isForward L.isClosed_carrier
      hbook (fun _ _ => contMDiffAt_const) hΓπ h.transverse hN hN₁ hNw hf hf0 hfN
    have hdiff : ((insert k J : Finset κ) : Set κ) \ J = {k} := by
      rw [Finset.coe_insert, insert_sdiff_of_notMem _ (by simpa using hk), sdiff_self]
      exact insert_empty_eq k
    have h' : IsLoopStage o T' ρ' δ' F' w γ a b J := by
      refine ⟨hB', hρ', hw', hwF', fun l hl => ?_, fun l u hu => ?_,
        h.crossesStrips.of_addsStrip hadd (by simp) (hdiff ▸ subsingleton_singleton)
          (fun l u hu p hp he => ⟨hdiff ▸ hWk l u hu (he ▸ hlastW ⟨p, hp, rfl⟩),
            (hlast p hp).1 (he ▸ hΓ l u hu)⟩) fun l hl => ?_, fun l u hu hL => ?_⟩
      · refine (h.isChord l (Finset.mem_insert_of_mem hl)).of_agree hC hoff ?_
        have hl' : l ∈ insert k J := Finset.mem_insert_of_mem hl
        rw [image_affine_arc (γ l) (hab l hl').2.1]
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨u, hu, rfl⟩
        exact hCk l (fun h0 => hk (h0 ▸ hl)) u (Ioo_subset_Icc_self (hI l hl' hu))
      · by_cases h1 : γ l u ∈ C ∪ γ k '' Icc (a k) (b k)
        · exact Or.inr (hpage _ (hΓ l u hu) h1)
        obtain ⟨hC', hk'⟩ := not_or.1 h1
        rcases h.mem_page l u hu with ⟨hl, h2⟩ | h2
        · rcases Finset.mem_insert.1 hl with rfl | hl
          · exact absurd ⟨u, h2, rfl⟩ hk'
          · exact Or.inl ⟨hl, h2⟩
        · exact Or.inr ⟨(hoff _ hC').2.trans h2.1, fun h3 => h2.2 ((hoff _ hC').1.1 h3)⟩
      · obtain rfl : l = k := by rwa [hdiff] at hl
        exact exists_crossing_of_arc (hab l hkJ).1 (hab l hkJ).2.1 (hab l hkJ).2.2 hcross
      · have h1 : γ l u ∉ C := fun h1 => (hpage _ (hΓ l u hu) (Or.inl h1)).2 hL
        obtain ⟨f, hf, hfd⟩ := h.transverse l u hu ((hoff _ h1).1.1 hL)
        exact ⟨f, hf.congr (eventually_of_mem (hC.isOpen_compl.mem_nhds h1) fun x hx =>
          (hoff x hx).2), hfd⟩
    exact ((ih (fun l hl => hab l (Finset.mem_insert_of_mem hl)) h' hN₂ hg hg0 hgN
      fun l hl => hI l (Finset.mem_insert_of_mem hl)).of_addsStrip hadd hB' hw' hwF').of_isotopy hψ
      (fun t => hψΓ t w (hγ.apply_zero k ▸ hΓ k 0 ⟨le_rfl, zero_le_one⟩))
      (fun l u hu => (hψΓ 1 _ (hΓ l u hu)).symm) (fun _ _ _ _ _ => rfl)
      fun l u hu => hψg.filter_mono (nhds_le_nhdsSet (hΓ l u hu))

end FurtherProofs.ContactClass
