/-
Manifolds represented by homeomorphic bordered diagrams.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.GluedSplitting
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.CutExtension

/-!
# Represented manifolds with homeomorphic diagrams

A homeomorphism of two diagrams which is the identity in the charts at the punctures carries the
embedded surfaces, run out to the marked circles along their turns, to one another.  With the
parametrisations this is a bijection of the surfaces of the bodies which carries curves to curves,
so it extends over the bodies: the manifolds are homeomorphic over the parametrisations, body to
body.

## Main definitions

* `FloerTheory.BorderedSides.IsDiagramHomeomorph`: such homeomorphisms of diagrams.

## Main results

* `FloerTheory.BorderedSides.exists_homeomorph_of_represents`: **the homeomorphism**.
-/

noncomputable section

open scoped Manifold Real
open Set Metric Function Topology BorderedFloer BorderedFloer.Gluing
  BorderedFloer.PointedMatchedCircle

namespace FloerTheory.BorderedSides

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- A homeomorphism of the closed surfaces of two diagrams, the identity in the charts at the
punctures, carrying circles to circles and each arc to that of its number. -/
structure IsDiagramHomeomorph (g : H.Surface ≃ₜ H'.Surface) : Prop where
  /-- The ends are in the same directions. -/
  angle_eq : H'.angle = H.angle
  /-- The charts agree. -/
  apply_chart : ∀ z ∈ ball (0 : ℂ) 1, g (H.endChart.symm z) = H'.endChart.symm z
  /-- The β-circles. -/
  beta : ∃ σ : Fin H.genus ≃ Fin H'.genus, ∀ j, g '' range (H.beta j) = range (H'.beta (σ j))
  /-- The α-circles. -/
  alpha : ∃ σ : Fin H.alphaCount ≃ Fin H'.alphaCount,
    ∀ i, g '' range (H.alpha i) = range (H'.alpha (σ i))
  /-- The arcs. -/
  arc : ∀ i, g '' range (H.arc i) = range (H'.arc i)

variable {g : H.Surface ≃ₜ H'.Surface}

theorem IsDiagramHomeomorph.apply_puncture (hg : IsDiagramHomeomorph g) :
    g H.puncture = H'.puncture := by
  have h0 := hg.apply_chart 0 (mem_ball_self one_pos)
  rwa [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1, H.endChart_spec.2.1,
    ← H'.endChart_spec.2.1, H'.endChart.left_inv H'.endChart_spec.1] at h0

theorem IsDiagramHomeomorph.image_ball (hg : IsDiagramHomeomorph g) {ρ : ℝ} (hρ : ρ ≤ 1) :
    g '' (H.endChart.symm '' ball 0 ρ) = H'.endChart.symm '' ball 0 ρ := by
  rw [image_image]
  exact image_congr fun z hz => hg.apply_chart z (ball_subset_ball hρ hz)

theorem IsDiagramHomeomorph.apply_chartPolar (hg : IsDiagramHomeomorph g) {r θ : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : g (chartPolar H r θ) = chartPolar H' r θ :=
  hg.apply_chart _ (mem_ball_zero_iff.2 ((norm_polar hr.1).trans_lt hr.2))

variable {Y Y' : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) Y] [TopologicalSpace Y'] [T2Space Y']
  [ChartedSpace (EuclideanHalfSpace 3) Y'] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) Y']
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}
  {o' : Manifold.Orientation (𝓡∂ 3) Y'} {φ' : Z.Surface → Y'}
  {e : H.Surface → Y} {Hα Hβ : Set Y} {turn : ℝ → ℝ}
  {e' : H'.Surface → Y'} {Hα' Hβ' : Set Y'} {turn' : ℝ → ℝ}

omit [T2Space Y'] in
/-- The part of a surface outside the end at `q`. -/
theorem ne_puncture_of_notMem {x : H.Surface} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∉ H.endChart.symm '' ball 0 ρ) : x ≠ H.puncture :=
  fun h => hx (h ▸ puncture_mem H hρ)

/-- **The surfaces of the two splittings correspond.** -/
theorem exists_surfaceMap (hg : IsDiagramHomeomorph g)
    (P : IsPiece H o φ e Hα Hβ turn) (P' : IsPiece H' o' φ' e' Hα' Hβ' turn') :
    ∃ f : Y → Y', ContinuousOn f (e '' {H.puncture}ᶜ ∪ range φ) ∧
      InjOn f (e '' {H.puncture}ᶜ ∪ range φ) ∧ (∀ z, f (φ z) = φ' z) ∧
      f '' (e '' {H.puncture}ᶜ) = e' '' {H'.puncture}ᶜ ∧
      (∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), f (e x) = e' (g x)) ∧
      ∀ q, ∀ r ∈ Ioo (0 : ℝ) (1 / 2),
        f (e (chartPolar H r (H.angle q))) = e' (g (chartPolar H r (H.angle q))) := by
  classical
  obtain ⟨htc, hta, ht0, ht1, htm⟩ := P.isTurn
  obtain ⟨htc', hta', ht0', ht1', htm'⟩ := P'.isTurn
  have hφ := P.bordered.isEmbedding_boundary.1
  have hφ' := P'.bordered.isEmbedding_boundary.1
  -- from the radius one quarter to one half the angles move from the one turn to the other
  set s : ℝ → ℝ := fun r => max 0 (min 1 (4 * r - 1)) with hs
  have hs01 : ∀ r, s r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  set Θ : ℝ → ℝ → ℝ := fun r t => s r * turn' t + (1 - s r) * turn t with hΘ
  obtain ⟨f₁, hf₁, hf₁K, hf₁x, hf₁n⟩ := exists_pieceEmbedding H P.isEmbedding
    (bd := fun t => φ (Surface.markedCircle Z t)) (fun t ht t' ht' => hφ.injective.eq_iff.trans (markedCircle_eq_iff Z ht ht'))
    (fun x hx t _ => P.ne_boundary hx _) P.isTurn P.continuousOn_end (Θ := fun _ t => turn t)
    (htc.comp continuousOn_snd fun p hp => hp.2) (fun _ _ => hta) (fun _ => ht0) (fun _ => ht1)
    fun _ _ => rfl
  obtain ⟨f₂, hf₂, hf₂K, hf₂x, hf₂n⟩ := exists_pieceEmbedding H' P'.isEmbedding
    (bd := fun t => φ' (Surface.markedCircle Z t)) (fun t ht t' ht' => hφ'.injective.eq_iff.trans (markedCircle_eq_iff Z ht ht'))
    (fun x hx t _ => P'.ne_boundary hx _) P'.isTurn P'.continuousOn_end (Θ := Θ)
    (by
      have hsc : ContinuousOn (fun p : ℝ × ℝ => s p.1) (Icc (1 / 4) (1 / 2) ×ˢ Icc 0 1) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ => s p.1).continuousOn
      exact (hsc.mul (htc'.comp continuousOn_snd fun p hp => hp.2)).add
        ((continuousOn_const.sub hsc).mul (htc.comp continuousOn_snd fun p hp => hp.2)))
    (fun r _ a ha b hb hab => by
      have h1 := hta ha hb hab
      have h2 := hta' ha hb hab
      have h3 := hs01 r
      simp only [hΘ]
      rcases h3.1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [mul_lt_mul_of_pos_left h2 h,
          mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 h3.2)])
    (fun r => by simp only [hΘ, ht0, ht0']; ring) (fun r => by simp only [hΘ, ht1, ht1']; ring)
    fun t _ => by simp only [hΘ, hs]; norm_num
  set B : Set H.Surface := H.endChart.symm '' ball 0 (1 / 4)
  set B' : Set H'.Surface := H'.endChart.symm '' ball 0 (1 / 4)
  have hgB : g '' Bᶜ = B'ᶜ := by
    rw [image_compl_eq g.bijective, hg.image_ball (by norm_num)]
  set T : Set Y := e '' {H.puncture}ᶜ ∪
    (fun t => φ (Surface.markedCircle Z t)) '' Icc (0 : ℝ) 1 with hT
  have : Nonempty H.Surface := ⟨H.puncture⟩
  have hfi : InjOn f₁ Bᶜ := fun x hx y hy h => congrArg Subtype.val
    (hf₁.injective (show Bᶜ.domRestrict f₁ ⟨x, hx⟩ = Bᶜ.domRestrict f₁ ⟨y, hy⟩ from h))
  have hfi' : InjOn f₂ B'ᶜ := fun x hx y hy h => congrArg Subtype.val
    (hf₂.injective (show B'ᶜ.domRestrict f₂ ⟨x, hx⟩ = B'ᶜ.domRestrict f₂ ⟨y, hy⟩ from h))
  -- the map on the embedded piece
  set h : Y → Y' := fun y => f₂ (g (invFunOn f₁ Bᶜ y))
  have hh : ∀ x ∈ Bᶜ, h (f₁ x) = f₂ (g x) := fun x hx =>
    congrArg (fun a => f₂ (g a)) (hfi.leftInvOn_invFunOn hx)
  have hhc : ContinuousOn h T := by
    rw [← hf₁K, continuousOn_iff_continuous_domRestrict]
    have hmem : ∀ y : ↥(f₁ '' Bᶜ), invFunOn f₁ Bᶜ y ∈ Bᶜ := fun y => invFunOn_mem y.2
    have hinv : Continuous fun y : ↥(f₁ '' Bᶜ) => (⟨invFunOn f₁ Bᶜ y, hmem y⟩ : ↥(Bᶜ)) := by
      rw [hf₁.continuous_iff]
      exact continuous_subtype_val.congr fun y => (invFunOn_eq y.2).symm
    exact hf₂.continuous.comp ((g.continuous.comp (continuous_subtype_val.comp hinv)).subtype_mk
      fun y => hgB ▸ mem_image_of_mem g (hmem y))
  have hhT : h '' T =
      e' '' {H'.puncture}ᶜ ∪ (fun t => φ' (Surface.markedCircle Z t)) '' Icc (0 : ℝ) 1 := by
    rw [← hf₁K, ← hf₂K, ← hgB, image_image, image_image]
    exact image_congr hh
  have hhi : InjOn h T := by
    rw [← hf₁K]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    rw [hh x hx, hh y hy] at he
    rw [g.injective (hfi' (hgB ▸ mem_image_of_mem g hx) (hgB ▸ mem_image_of_mem g hy) he)]
  have hhbd : ∀ t ∈ Icc (0 : ℝ) 1,
      h (φ (Surface.markedCircle Z t)) = φ' (Surface.markedCircle Z t) := fun t ht => by
    have h1 := hf₁n (1 / 4) ⟨le_rfl, by norm_num⟩ t ht
    have h2 := hf₂n (1 / 4) ⟨le_rfl, by norm_num⟩ t ht
    rw [if_pos rfl] at h1 h2
    rw [← h1, hh _ fun hm => (lt_irrefl (1 / 4 : ℝ))
      ((chartPolar_mem_ball_iff H ⟨by norm_num, by norm_num⟩ (by norm_num)).1 hm),
      hg.apply_chartPolar ⟨by norm_num, by norm_num⟩, ← h2]
    simp only [hΘ, hs]
    norm_num
  -- with the parametrisation
  have : Nonempty Z.Surface := ⟨Surface.markedCircle Z 0⟩
  set f : Y → Y' := fun y => if y ∈ range φ then φ' (invFun φ y) else h y
  have hfφ : ∀ z, f (φ z) = φ' z := fun z => by
    simp only [f, if_pos (mem_range_self z)]
    rw [leftInverse_invFun hφ.injective z]
  have hfT : EqOn f h T := by
    intro y hy
    by_cases hm : y ∈ range φ
    · obtain ⟨z, rfl⟩ := hm
      rcases hy with ⟨x, hx, he⟩ | ⟨t, ht, he⟩
      · exact absurd he (P.ne_boundary hx z)
      · rw [hfφ, ← he, hhbd t ht, hφ.injective he]
    · simp only [f, if_neg hm]
  have hcirc : (fun t => φ (Surface.markedCircle Z t)) '' Icc (0 : ℝ) 1 ⊆ range φ :=
    image_subset_iff.2 fun t _ => mem_range_self _
  have hK : e '' {H.puncture}ᶜ ∪ range φ = T ∪ range φ := by
    rw [hT, union_assoc, union_eq_right.2 hcirc]
  have : CompactSpace ↥(Bᶜ) := isCompact_iff_compactSpace.1
    ((H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
      mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans (by norm_num))).isClosed_compl.isCompact)
  have hTc : IsClosed T := by
    rw [← hf₁K, ← range_domRestrict]
    exact (isCompact_range hf₁.continuous).isClosed
  have := P.bordered.compactSpace
  have hrc : IsClosed (range φ) :=
    P.bordered.isEmbedding_boundary.2 ▸ ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (n := (⊤ : ℕ∞)) (by simp)
  have heT : e '' {H.puncture}ᶜ ⊆ T := subset_union_left
  have hfe : ∀ x, x ≠ H.puncture → f (e x) ∈ e' '' {H'.puncture}ᶜ := fun x hx => by
    have hm : e x ∈ T := heT (mem_image_of_mem e hx)
    rw [hfT hm]
    rcases hhT.le (mem_image_of_mem h hm) with hu | ⟨t, ht, he⟩
    · exact hu
    · simp only at he
      rw [← hhbd t ht] at he
      exact absurd (hhi (.inr ⟨t, ht, rfl⟩) hm he) (P.ne_boundary hx _).symm
  refine ⟨f, ?_, ?_, hfφ, subset_antisymm ?_ ?_, fun x hx => ?_, fun q r hr => ?_⟩
  · rw [hK]
    refine (hhc.congr hfT).union_of_isClosed ?_ hTc hrc
    rw [continuousOn_iff_continuous_domRestrict, ← Homeomorph.comp_continuous_iff'
      hφ.toHomeomorph]
    exact hφ'.continuous.congr fun z => (hfφ z).symm
  · rintro y (⟨x, hx, rfl⟩ | ⟨z, rfl⟩) y' (⟨x', hx', rfl⟩ | ⟨z', rfl⟩) he
    · rw [hfT (heT (mem_image_of_mem e hx)), hfT (heT (mem_image_of_mem e hx'))] at he
      exact hhi (heT (mem_image_of_mem e hx)) (heT (mem_image_of_mem e hx')) he
    · obtain ⟨w, hw, hw'⟩ := hfe x hx
      exact absurd (hw'.trans (he.trans (hfφ z'))) (P'.ne_boundary hw z')
    · obtain ⟨w, hw, hw'⟩ := hfe x' hx'
      exact absurd (hw'.trans (he.symm.trans (hfφ z))) (P'.ne_boundary hw z)
    · rw [hfφ, hfφ] at he
      rw [hφ'.injective he]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hfe x hx
  · rintro _ ⟨x', hx', rfl⟩
    obtain ⟨y, hy, he⟩ := hhT.ge (.inl (mem_image_of_mem e' hx'))
    rcases hy with hy | ⟨t, ht, rfl⟩
    · exact ⟨y, hy, by rw [hfT (heT hy), he]⟩
    · rw [hhbd t ht] at he
      exact absurd he.symm (P'.ne_boundary hx' _)
  · have hxB : x ∈ Bᶜ := fun hm => hx (image_mono (ball_subset_ball (by norm_num)) hm)
    have hgx : g x ∉ H'.endChart.symm '' ball 0 (1 / 2) := by
      rw [← hg.image_ball (by norm_num)]
      exact fun hm => hx (g.injective.mem_set_image.1 hm)
    rw [hfT (heT (mem_image_of_mem e (ne_puncture_of_notMem (by norm_num) hx))), ← hf₁x x hx,
      hh x hxB, hf₂x _ hgx]
  · have hm : ((q : ℝ) + 1 / 2) / (4 * k) ∈ Icc (0 : ℝ) 1 := middle_mem q
    set m := ((q : ℝ) + 1 / 2) / (4 * k)
    have ht : turn m = H.angle q := turn_middle P.isTurn q
    have ht' : turn' m = H.angle q := by
      rw [← hg.angle_eq]; exact turn_middle P'.isTurn q
    have hr' : 1 / 4 + r / 2 ∈ Icc (1 / 4 : ℝ) (1 / 2) :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h1 := hf₁n _ hr' m hm
    have h2 := hf₂n _ hr' m hm
    have hne : ¬(1 / 4 + r / 2 = 1 / 4) := by linarith [hr.1]
    rw [if_neg hne, show 2 * (1 / 4 + r / 2 - 1 / 4) = r by ring] at h1 h2
    rw [ht] at h1
    rw [show Θ (1 / 4 + r / 2) m = H.angle q by simp only [hΘ, ht, ht']; ring, ht'] at h2
    have hrI : 1 / 4 + r / 2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hB : chartPolar H (1 / 4 + r / 2) (H.angle q) ∈ Bᶜ := fun hm' => by
      have := (chartPolar_mem_ball_iff H hrI (by norm_num)).1 hm'
      linarith [hr.1]
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
    have hp : chartPolar H r (H.angle q) ≠ H.puncture := fun hh' => by
      have := (chartPolar_mem_ball_iff H (θ := H.angle q) (ρ := r) ⟨hr1.1.le, hr1.2⟩ hr1.2.le).1
        (hh' ▸ puncture_mem H hr1.1)
      exact lt_irrefl _ this
    rw [hfT (heT (mem_image_of_mem e hp)), ← h1, hh _ hB, hg.apply_chartPolar hrI, h2,
      hg.apply_chartPolar ⟨hr1.1.le, hr1.2⟩]

/-- The identity is a homeomorphism of a diagram. -/
theorem isDiagramHomeomorph_refl :
    IsDiagramHomeomorph (H := H) (H' := H) (Homeomorph.refl H.Surface) :=
  ⟨rfl, fun _ _ => rfl, ⟨Equiv.refl _, fun _ => image_id _⟩, ⟨Equiv.refl _, fun _ => image_id _⟩,
    fun _ => image_id _⟩

/-- The splitting of a represented manifold with its cut balls, and with its bodies as
handlebodies. -/
theorem exists_isPiece_handlebodies (h : H.Represents o φ) :
    ∃ (e : H.Surface → Y) (Hα Hβ : Set Y) (turn : ℝ → ℝ), IsPiece H o φ e Hα Hβ turn ∧
      (∃ Φ : Hα ≃ₜ Manifold3.handlebody (H.genus + k), ∀ y : Hα,
        (y : Y) ∈ e '' {H.puncture}ᶜ ∪ φ '' Surface.markedComplement Z ↔
          (Φ y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (H.genus + k))) ∧
      (∃ Φ : Hβ ≃ₜ Manifold3.handlebody H.genus, ∀ y : Hβ,
        (y : Y) ∈ e '' {H.puncture}ᶜ ∪ φ '' Surface.markedDisc Z ↔
          (Φ y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody H.genus)) ∧
      (∃ G d, IsBallCut Hα (e '' {H.puncture}ᶜ ∪ φ '' Surface.markedComplement Z)
        (alphaCurve H e φ) G d) ∧
      ∃ G d, IsBallCut Hβ (e '' {H.puncture}ᶜ ∪ φ '' Surface.markedDisc Z)
        (betaCurve H e) G d := by
  obtain ⟨κ, ed, hκs, hκi, hκf, hκc⟩ := exists_outsideSeamDisc Z
  obtain ⟨μ, hμs, hμi, hμf⟩ := exists_markedSeamDisc Z
  obtain ⟨e, Hα, Hβ, turn, P, ⟨GA, dA, -, hA, -⟩, GB, dB, -, hB, -⟩ :=
    exists_isCutPiece h (κ := κ) (ed := ed) ⟨hκs, hκi, hκf, hκc⟩ (μ := μ) ⟨hμs, hμi, hμf⟩
  obtain ⟨hbd, e', Hα', Hβ', turn', hreg, hemb, hturn, hend, hun, hint, ⟨hbα, hbβ⟩, ⟨Φβ, hΦβ⟩,
    ⟨Φα, hΦα⟩, -, -, -, hco⟩ := h
  have hcpt : ∀ {g : ℕ} {A : Set Y}, (A ≃ₜ Manifold3.handlebody g) → IsCompact A :=
    fun {g} {A} Φ =>
      have := isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody g)
      isCompact_iff_compactSpace.2 Φ.symm.compactSpace
  have P' : IsPiece H o φ e' Hα' Hβ' turn' :=
    ⟨hbd, hreg, hemb, hturn, hend, hun, hint, hbα, hbβ, hcpt Φα, hcpt Φβ, hco⟩
  obtain ⟨f, hfc, hfi, hfφ, hfe, -, -⟩ := exists_surfaceMap isDiagramHomeomorph_refl P' P
  have := hbd.compactSpace
  -- the surface of a body of the one splitting is that of the other
  have htransfer : ∀ {m : ℕ} {A : Set Z.Surface} {U : Set Y} (Φ : U ≃ₜ Manifold3.handlebody m),
      U ∩ range φ = φ '' A → Hα' ∩ Hβ' ⊆ U →
      range (Surface.markedCircle Z) ⊆ A →
      (∀ y : U, (y : Y) ∈ (e' '' {H.puncture}ᶜ ∪ range fun t => φ (Surface.markedCircle Z t)) ∪
        φ '' A ↔ (Φ y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody m)) →
      Surface.IsOfType ↥(e '' {H.puncture}ᶜ ∪ φ '' A) m 0 0 ∧
        IsClosed (e '' {H.puncture}ᶜ ∪ φ '' A) := by
    intro m A U Φ hUA hU hA' hΦ
    rw [union_assoc, union_eq_right.2 (show (range fun t => φ (Surface.markedCircle Z t)) ⊆ φ '' A
      from range_subset_iff.2 fun t => mem_image_of_mem φ (hA' (mem_range_self t)))] at hΦ
    have hsub : e' '' {H.puncture}ᶜ ∪ φ '' A ⊆ e' '' {H.puncture}ᶜ ∪ range φ :=
      union_subset_union_right _ (image_subset_range _ _)
    obtain ⟨htype, hcl⟩ := isOfType_and_isClosed_of_handlebody
      (union_subset ((subset_union_left.trans hint.ge).trans hU) (hUA.ge.trans inter_subset_left))
      Φ hΦ
    have him : f '' (e' '' {H.puncture}ᶜ ∪ φ '' A) = e '' {H.puncture}ᶜ ∪ φ '' A := by
      rw [image_union, hfe, image_image]
      simp only [hfφ]
    have := isCompact_iff_compactSpace.1 hcl.isCompact
    have hb : BijOn f (e' '' {H.puncture}ᶜ ∪ φ '' A) (e '' {H.puncture}ᶜ ∪ φ '' A) :=
      ⟨fun y hy => him ▸ mem_image_of_mem f hy, hfi.mono hsub, him.ge⟩
    exact ⟨htype.of_homeomorph (Continuous.homeoOfEquivCompactToT2 (f := hb.equiv)
        (((hfc.mono hsub).comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _)),
      him ▸ (hcl.isCompact.image_of_continuousOn (hfc.mono hsub)).isClosed⟩
  obtain ⟨hαt, hαc⟩ := htransfer Φα hbα inter_subset_left
    (range_subset_iff.2 fun t => (markedCircle_mem t).2) hΦα
  obtain ⟨hβt, hβc⟩ := htransfer Φβ hbβ inter_subset_right
    (range_subset_iff.2 fun t => (markedCircle_mem t).1) hΦβ
  refine ⟨e, Hα, Hβ, turn, P, ?_, ?_, ⟨GA, dA, hA⟩, GB, dB, hB⟩
  · exact hA.exists_homeomorph_handlebody
      ((finCongr (show H.genus + k = H.alphaCount + 2 * k by
        simp only [AnalyticBorderedDiagram.genus]; omega)).trans finSumFinEquiv.symm) hαc hαt
      (isSimpleClosedCurve_of_isBallCut hA)
      (fun _ _ hij => FarFloer.LensSpace.disjoint_curves_of_isBallCut hA hij)
      (FarFloer.LensSpace.isConnected_sdiff_curves hA)
  · exact hB.exists_homeomorph_handlebody (Equiv.sumEmpty (Fin H.genus) Empty).symm hβc hβt
      (isSimpleClosedCurve_of_isBallCut hB)
      (fun _ _ hij => FarFloer.LensSpace.disjoint_curves_of_isBallCut hB hij)
      (FarFloer.LensSpace.isConnected_sdiff_curves hB)

/-- **Homeomorphic diagrams represent homeomorphic manifolds**: some homeomorphism is over the
parametrisations, carries body to body and is the given one on the surface away from the
puncture. -/
theorem exists_homeomorph_of_represents (hg : IsDiagramHomeomorph g) (h : H.Represents o φ)
    (h' : H'.Represents o' φ') :
    ∃ (e : H.Surface → Y) (Hα Hβ : Set Y) (turn : ℝ → ℝ) (e' : H'.Surface → Y')
      (Hα' Hβ' : Set Y') (turn' : ℝ → ℝ) (F : Y ≃ₜ Y'),
      IsPiece H o φ e Hα Hβ turn ∧ IsPiece H' o' φ' e' Hα' Hβ' turn' ∧
        (∀ z, F (φ z) = φ' z) ∧ F '' Hα = Hα' ∧ F '' Hβ = Hβ' ∧
        ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), F (e x) = e' (g x) := by
  classical
  obtain ⟨e, Hα, Hβ, turn, P, ⟨Φα, hΦα⟩, ⟨Φβ, hΦβ⟩, ⟨GA, dA, hA⟩, GB, dB, hB⟩ :=
    exists_isPiece_handlebodies h
  obtain ⟨e', Hα', Hβ', turn', P', -, -, ⟨GA', dA', hA'⟩, GB', dB', hB'⟩ :=
    exists_isPiece_handlebodies h'
  obtain ⟨f, hfc, hfi, hfφ, hfe, hfx, hfray⟩ := exists_surfaceMap hg P P'
  obtain ⟨σβ, hσβ⟩ := hg.beta
  obtain ⟨σα, hσα⟩ := hg.alpha
  have := P.bordered.compactSpace
  have hKe : ∀ {x}, x ≠ H.puncture → e x ∈ e '' {H.puncture}ᶜ ∪ range φ := fun hx =>
    .inl (mem_image_of_mem e hx)
  -- the surfaces of the bodies
  have hsub : ∀ A : Set Z.Surface,
      e '' {H.puncture}ᶜ ∪ φ '' A ⊆ e '' {H.puncture}ᶜ ∪ range φ := fun A =>
    union_subset_union_right _ (image_subset_range _ _)
  have hsurf : ∀ A : Set Z.Surface, BijOn f (e '' {H.puncture}ᶜ ∪ φ '' A)
      (e' '' {H'.puncture}ᶜ ∪ φ' '' A) := fun A => by
    have him : f '' (e '' {H.puncture}ᶜ ∪ φ '' A) = e' '' {H'.puncture}ᶜ ∪ φ' '' A := by
      rw [image_union, hfe, image_image]
      simp only [hfφ]
    exact ⟨fun y hy => him ▸ mem_image_of_mem f hy, hfi.mono (hsub A), him.ge⟩
  -- the curves
  have hcα : ∀ a, f '' alphaCurve H e φ a =
      (alphaCurve H' e' φ' ∘ σα.sumCongr (Equiv.refl (Fin (2 * k)))) a := by
    rintro (i | i) <;>
      simp only [alphaCurve, comp_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        Sum.elim_inl, Sum.elim_inr, Equiv.refl_apply]
    · rw [← hσα i, image_image, image_image]
      refine image_congr ?_
      rintro _ ⟨u, rfl⟩
      exact hfx _ (notMem_disc H (alpha_notMem H i u) (ball_subset_ball (by norm_num)))
    · have hpt : g '' (range (H.arc i) \ {H.puncture}) =
          range (H'.arc i) \ {H'.puncture} := by
        rw [image_sdiff g.injective, hg.arc, image_singleton, hg.apply_puncture]
      rw [← hpt, image_union, image_image, image_image, image_image]
      simp only [hfφ]
      refine congrArg (· ∪ _) (image_congr fun x hx => ?_)
      by_cases hxb : x ∈ H.endChart.symm '' ball 0 (1 / 2)
      · obtain ⟨z, hz, rfl⟩ := hxb
        have hz' : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
        rcases (H.arc_rays i z hz').1 hx.1 with h0 | ⟨q, -, hq⟩
        · refine absurd ?_ hx.2
          rw [h0, mem_singleton_iff, ← H.endChart_spec.2.1,
            H.endChart.left_inv H.endChart_spec.1]
        · have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h0 => hx.2 <| by
            rw [h0, mem_singleton_iff, ← H.endChart_spec.2.1,
              H.endChart.left_inv H.endChart_spec.1]
          have := hfray q ‖z‖ ⟨hz0, mem_ball_zero_iff.1 hz⟩
          rwa [chartPolar, ← hq] at this
      · exact hfx x hxb
  have hcβ : ∀ a, f '' betaCurve H e a =
      (betaCurve H' e' ∘ σβ.sumCongr (Equiv.refl Empty)) a := by
    rintro (j | j)
    · simp only [betaCurve, comp_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
      rw [← hσβ j, image_image, image_image]
      refine image_congr ?_
      rintro _ ⟨u, rfl⟩
      exact hfx _ (notMem_disc H (beta_notMem H j u) (ball_subset_ball (by norm_num)))
    · exact j.elim
  -- the bodies
  have hext : ∀ {ι : Type} {m : ℕ} {A : Set Z.Surface} {U : Set Y} {U' : Set Y'}
      {c : ι → Set Y} {c' : ι → Set Y'} {G : E3 → Y} {d : ι × Bool → E2 → E3} {G' : E3 → Y'}
      {d' : ι × Bool → E2 → E3}, IsBallCut U (e '' {H.puncture}ᶜ ∪ φ '' A) c G d →
      IsBallCut U' (e' '' {H'.puncture}ᶜ ∪ φ' '' A) c' G' d' → ∀ (_ : Fin m ≃ ι)
        (Φ : U ≃ₜ Manifold3.handlebody m),
      (∀ y : U, (y : Y) ∈ e '' {H.puncture}ᶜ ∪ φ '' A ↔
        (Φ y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody m)) → (∀ a, f '' c a = c' a) →
      ∃ Ψ : Y → Y', ContinuousOn Ψ U ∧ BijOn Ψ U U' ∧
        EqOn Ψ f (e '' {H.puncture}ᶜ ∪ φ '' A) := by
    intro ι m A U U' c c' G d G' d' hc hc' σ Φ hΦ hcc
    refine exists_extend_isBallCut hc' hc σ ?_ Φ hΦ (hfc.mono (hsub A)) (hsurf A) hcc
    rw [← (hsurf A).image_eq]
    exact ((isOfType_and_isClosed_of_handlebody hc.subset Φ hΦ).2.isCompact.image_of_continuousOn
      (hfc.mono (hsub A))).isClosed
  obtain ⟨ΨA, hAc, hAb, hAf⟩ := hext hA (hA'.reindex (σα.sumCongr (Equiv.refl _)))
    ((finCongr (show H.genus + k = H.alphaCount + 2 * k by
      simp only [AnalyticBorderedDiagram.genus]; omega)).trans finSumFinEquiv.symm) Φα hΦα hcα
  obtain ⟨ΨB, hBc, hBb, hBf⟩ := hext hB (hB'.reindex (σβ.sumCongr (Equiv.refl _)))
    (Equiv.sumEmpty (Fin H.genus) Empty).symm Φβ hΦβ hcβ
  -- they agree where the bodies meet
  have hcirc : ∀ t, Surface.markedCircle Z t ∈
      Surface.markedDisc Z ∩ Surface.markedComplement Z := fun t => markedCircle_mem t
  have hS : ∀ y ∈ Hα ∩ Hβ, y ∈ e '' {H.puncture}ᶜ ∪ φ '' Surface.markedComplement Z ∧
      y ∈ e '' {H.puncture}ᶜ ∪ φ '' Surface.markedDisc Z := by
    rw [P.inter_eq]
    rintro _ (hy | ⟨t, rfl⟩)
    · exact ⟨.inl hy, .inl hy⟩
    · exact ⟨.inr (mem_image_of_mem φ (hcirc t).2), .inr (mem_image_of_mem φ (hcirc t).1)⟩
  have hagree : EqOn ΨA ΨB (Hα ∩ Hβ) := fun y hy =>
    (hAf (hS y hy).1).trans (hBf (hS y hy).2).symm
  set Ψ : Y → Y' := fun y => if y ∈ Hα then ΨA y else ΨB y
  have hΨA : EqOn Ψ ΨA Hα := fun y hy => if_pos hy
  have hΨB : EqOn Ψ ΨB Hβ := fun y hy => by
    by_cases hyA : y ∈ Hα
    · exact (hΨA hyA).trans (hagree ⟨hyA, hy⟩)
    · exact if_neg hyA
  have hΨc : Continuous Ψ := by
    rw [← continuousOn_univ, ← P.union_eq]
    exact (hAc.congr hΨA).union_of_isClosed (hBc.congr hΨB) P.isCompact_fst.isClosed
      P.isCompact_snd.isClosed
  have hmeet : ∀ {y y'}, y ∈ Hα → y' ∈ Hβ → ΨA y = ΨB y' → y = y' := by
    intro y y' hy hy' he
    have hm : ΨA y ∈ Hα' ∩ Hβ' := ⟨hAb.mapsTo hy, he ▸ hBb.mapsTo hy'⟩
    obtain ⟨s, hs, hse⟩ : ∃ s ∈ Hα ∩ Hβ, f s = ΨA y := by
      rw [P'.inter_eq] at hm
      rw [P.inter_eq]
      rcases hm with hm | ⟨t, ht⟩
      · obtain ⟨s, hs, hse⟩ := hfe.ge hm
        exact ⟨s, .inl hs, hse⟩
      · exact ⟨_, .inr ⟨t, rfl⟩, (hfφ _).trans ht⟩
    rw [← hAb.injOn hs.1 hy ((hAf (hS s hs).1).trans hse),
      ← hBb.injOn hs.2 hy' (((hBf (hS s hs).2).trans hse).trans he)]
  have hΨi : Injective Ψ := by
    intro y y' he
    rcases P.union_eq.ge (mem_univ y) with hy | hy <;>
      rcases P.union_eq.ge (mem_univ y') with hy' | hy'
    · exact hAb.injOn hy hy' (by rwa [hΨA hy, hΨA hy'] at he)
    · exact hmeet hy hy' (by rwa [hΨA hy, hΨB hy'] at he)
    · exact (hmeet hy' hy (by rw [← hΨA hy', ← hΨB hy, he])).symm
    · exact hBb.injOn hy hy' (by rwa [hΨB hy, hΨB hy'] at he)
  have hΨs : Surjective Ψ := fun z => by
    rcases P'.union_eq.ge (mem_univ z) with hz | hz
    · obtain ⟨y, hy, rfl⟩ := hAb.surjOn hz
      exact ⟨y, hΨA hy⟩
    · obtain ⟨y, hy, rfl⟩ := hBb.surjOn hz
      exact ⟨y, hΨB hy⟩
  refine ⟨e, Hα, Hβ, turn, e', Hα', Hβ', turn',
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨hΨi, hΨs⟩) hΨc, P, P',
    fun z => ?_, (image_congr hΨA).trans hAb.image_eq, (image_congr hΨB).trans hBb.image_eq,
    fun x hx => ?_⟩
  · show Ψ (φ z) = φ' z
    rcases P.union_eq.ge (mem_univ (φ z)) with hz | hz
    · rw [hΨA hz, hAf (.inr (P.fst_boundary.le ⟨hz, mem_range_self z⟩)), hfφ]
    · rw [hΨB hz, hBf (.inr (P.snd_boundary.le ⟨hz, mem_range_self z⟩)), hfφ]
  · show Ψ (e x) = e' (g x)
    have hm : e x ∈ e '' {H.puncture}ᶜ :=
      mem_image_of_mem e (ne_puncture_of_notMem (by norm_num) hx)
    rw [hΨA (P.inter_eq.ge (.inl hm)).1, hAf (.inl hm), hfx x hx]

end FloerTheory.BorderedSides
