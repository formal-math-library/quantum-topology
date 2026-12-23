/-
Every web drawn with straight segments is a 1-morphism.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.BoundedBricks
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.CarriedBricks
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.CarriedViews
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.SlidEnds
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.StripGraphs
import Canon.Lemmas.Skein.Spider.PlaneGraph.StripWeb

/-!
# Webs in the plane are 1-morphisms

The webs of the source are oriented plane graphs with edges labelled `1` and `2`, drawn between two
sequences of labels. Each of them is a 1-morphism of `FoamCat.Sl2.AllWebs`, up to a homeomorphism of
the plane that keeps the ends. For it is a labelled plane graph, so it is drawn layer by layer, and
the layers are drawn by rows of heights.

* `FoamCat.Sl2.exists_isCarried_webSegments`: a web that is a labelled plane graph is drawn by
  layers.
* `FoamCat.Sl2.ThickSegments.IsWebBetween.exists_isCarried_hom`: **every web drawn with straight
  segments is a 1-morphism.**
-/

open CategoryTheory Set Filter Topology GlFoam.Brick PresentedBicategory Skein Skein.WebDrawing
  Skein.PlanarWebSignature

noncomputable section

namespace FoamCat.Sl2

open AllWebs

variable {S : ThickSegments} {s t : List webSignature.Colour}
  {ν : ℂ → ℂ → Set (webSignature.Colour ⊕ webSignature.Vertex)} {Λ : (ℝ × ℝ) ≃ₜ ℂ}

/-- **A web drawn with segments is carried onto a web drawn by layers** if it is a labelled plane
graph and one sees the thickness of every segment, read in its direction. -/
theorem exists_isCarried_webSegments (hS : S.IsEmbedded)
    (h : IsStripGraph s t (Λ '' S.support) ν)
    (hν : ∀ e u v, 0 ≤ u → u < v → v ≤ 1 → ∃ c : webSignature.Colour, c.1 = -S.thickness e ∧
      .inl c ∈ ν (Λ (S.point e u)) (Λ (S.point e v))) :
    ∃ (d : webSignature.Web s t) (φ : ℂ ≃ₜ ℂ), (∀ z, 0 ≤ z.im → φ z = z) ∧
      (∃ b c : ℝ, ∀ z, z.im ≤ b → φ z = ⟨z.re, z.im + c⟩) ∧
      IsCarried ((Λ.trans φ).trans Complex.equivRealProdCLM.toHomeomorph) S
        (webSegments s d.1) := by
  obtain ⟨d, φ, h₁, h₂, h₃, h₄, h₅⟩ := h.exists_web
  have hmem (z : ℂ) : φ z ∈ planeDrawing s t d.1 ↔ z ∈ Λ '' S.support := by
    rw [← h₃, φ.injective.mem_set_image]
  -- the colours that one sees at a straight end
  have ray {z : ℂ} {A : Set ℝ} (hA : IsOpen A) (hz : (φ z).im ∈ A) {l : List webSignature.Colour}
      (hl : ∀ w : ℂ, w.im ∈ A → (w ∈ planeDrawing s t d.1 ↔ ∃ k < l.length, w.re = k) ∧
        ∀ (k : ℕ) (c : webSignature.Colour), l[k]? = some c →
          0 < w.im ∧ t[k]? = some c ∨ w.im < -(2 * d.1.length) ∧ s[k]? = some c)
      (hz' : z ∈ Λ '' S.support)
      (hc : ∀ (k : ℕ) (c : webSignature.Colour), l[k]? = some c → (φ z).re = k →
        ∀ᶠ w in 𝓝[Λ '' S.support] z, ν z w = {a | (φ z).im < (φ w).im ∧ a = .inl c ∨
          (φ w).im < (φ z).im ∧ a = .inl (webSignature.dual c)}) :
      ∀ᶠ w in 𝓝[Λ '' S.support] z, ∀ c : webSignature.Colour, .inl c ∈ ν z w →
        Sees s d.1 (φ z) (φ w) c.1 := by
    obtain ⟨k, hk, hre⟩ := (hl _ hz).1.1 ((hmem z).2 hz')
    have hk' : l[k]? = some l[k] := List.getElem?_eq_getElem hk
    filter_upwards [hc k _ hk' hre, self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((Complex.continuous_im.comp φ.continuous).continuousAt.preimage_mem_nhds (hA.mem_nhds hz)),
      nhdsWithin_le_nhds ((Complex.continuous_re.comp φ.continuous).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _)))] with w hw hwG hwA hwk c hc
    obtain ⟨k', -, hre'⟩ := (hl _ hwA).1.1 ((hmem w).2 hwG)
    obtain rfl : k' = k := by
      simp only [mem_preimage, Function.comp_apply, hre, hre', mem_Ioo] at hwk
      have h₆ : k < k' + 1 := by exact_mod_cast (by linarith : (k : ℝ) < k' + 1)
      have h₇ : k' < k + 1 := by exact_mod_cast hwk.2
      omega
    obtain ⟨g, hg, hg'⟩ := exists_carrier_of_ray d.2 hre' ((hl _ hwA).2 k' _ hk')
    rw [hw] at hc
    refine ⟨g, hg, hc.imp (And.imp_right fun h => ?_) (And.imp_right fun h => ?_)⟩
    · rw [hg', Sum.inl_injective h]
    · rw [hg', Sum.inl_injective h]
      exact (neg_neg _).symm
  have key (z : ℂ) (hz : z ∈ Λ '' S.support) (hN : ∀ N : ℤ, (φ z).im ≠ N) :
      ∀ᶠ w in 𝓝[Λ '' S.support] z, ∀ c : webSignature.Colour, .inl c ∈ ν z w →
        Sees s d.1 (φ z) (φ w) c.1 := by
    rcases (hN (-(2 * d.1.length))).lt_or_gt with h₆ | h₆
    · have h₆ : (φ z).im < -(2 * d.1.length) := by exact_mod_cast h₆
      exact ray isOpen_Iio h₆ (fun w hw => ⟨mem_planeDrawing_of_le d.2 (le_of_lt hw),
        fun k c hc => .inr ⟨hw, hc⟩⟩) hz fun k c => h₅ z hz h₆ k c
    rcases (hN 0).lt_or_gt with h₇ | h₇
    · filter_upwards [h₄ z hz ⟨by exact_mod_cast h₆, by exact_mod_cast h₇⟩] with w hw c hc
      exact sees_of_mem_view d.2 (hw ▸ hc)
    · have h₇ : 0 < (φ z).im := by exact_mod_cast h₇
      have hφ : φ z = z := φ.injective (h₁ _ h₇.le)
      refine ray isOpen_Ioi h₇ (fun w hw => ⟨mem_planeDrawing_of_ge d.2 (le_of_lt hw),
        fun k c hc => .inl ⟨hw, hc⟩⟩) hz fun k c hc hk => ?_
      rw [hφ] at hk h₇ ⊢
      filter_upwards [h.upper.colour k c hc z hk (mem_Ici.2 (by linarith)), nhdsWithin_le_nhds
        (Complex.continuous_im.continuousAt.eventually_const_lt h₇)] with w hw hw'
      rw [hw, h₁ w hw'.le]
  refine ⟨d, φ, h₁, h₂, isCarried_of_sees (ψ := Λ.trans φ) hS d.2 (fun z => ?_)
    fun e u hu hN => ?_⟩
  · exact (hmem _).trans Λ.injective.mem_set_image
  · have hpt {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : Λ (S.point e v) ∈ Λ '' S.support :=
      mem_image_of_mem Λ (mem_iUnion.2 ⟨e, ThickSegments.mem_carrier.2 ⟨v, hv, rfl⟩⟩)
    have ht : Tendsto (fun v => Λ (S.point e v)) (𝓝[>] u)
        (𝓝[Λ '' S.support] (Λ (S.point e u))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((Λ.continuous.comp
        AffineMap.lineMap_continuous).tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hu.2] with v hv
      exact hpt ⟨hu.1.le.trans hv.1.le, hv.2.le⟩
    refine Eventually.frequently ?_
    filter_upwards [ht.eventually (key _ (hpt (Ioo_subset_Icc_self hu)) hN),
      Ioo_mem_nhdsGT hu.2] with v hv hv'
    obtain ⟨c, hc, hc'⟩ := hν e u v hu.1.le hv'.1 hv'.2.le
    rw [← hc]
    exact hv c hc'

/-- The rows of a brick web may be moved. -/
theorem isCarried_addRight (W : ℤ × ℤ → ℤ) (n : ℤ) :
    IsCarried (Homeomorph.addRight ((0, 2 * n) : ℝ × ℝ)) (brickSegments fun p => W (p.1, p.2 + n))
      (brickSegments W) := by
  let σ : Segment ≃ Segment :=
    (Equiv.prodCongr (.refl ℤ) (Equiv.addRight n)).prodCongr (.refl (Fin 3))
  have h (s : Segment) : leftBrick (σ s) = ((leftBrick s).1, (leftBrick s).2 + n) ∧
      rightBrick (σ s) = ((rightBrick s).1, (rightBrick s).2 + n) ∧
      point (start (σ s)) = point (start s) + ((0, 2 * n) : ℝ × ℝ) ∧
      point (finish (σ s)) = point (finish s) + ((0, 2 * n) : ℝ × ℝ) := by
    obtain ⟨⟨i, j⟩, k⟩ := s
    fin_cases k <;> simp [σ, leftBrick, rightBrick, start, finish, point] <;> and_intros <;> ring
  refine isCarried_of_point (σ.subtypeEquiv fun s => by rw [(h s).1, (h s).2.1]) ?_ ?_
  · rintro ⟨s, hs⟩
    change (W (leftBrick (σ s)) - W (rightBrick (σ s))).natAbs = _
    rw [(h _).1, (h _).2.1]
    rfl
  · rintro ⟨s, hs⟩ r -
    change AffineMap.lineMap _ _ r + ((0, 2 * n) : ℝ × ℝ) = AffineMap.lineMap
      (point (if W (rightBrick (σ s)) < W (leftBrick (σ s)) then start (σ s) else finish (σ s)))
      (point (if W (rightBrick (σ s)) < W (leftBrick (σ s)) then finish (σ s) else start (σ s))) r
    rw [(h _).1, (h _).2.1, apply_ite point, apply_ite point, (h _).2.2.1, (h _).2.2.2]
    simp only [brickSegments, AffineMap.lineMap_apply_module]
    split_ifs <;> module

variable {m : ℕ} {ℓ ℓ₁ : Labels m}

/-- A web drawn with straight segments is carried onto the brick web of a word. The homeomorphism is
explicit far above and below. -/
theorem ThickSegments.IsWebBetween.exists_isCarried (h : S.IsWebBetween ℓ ℓ₁) :
    ∃ u : List Row, wordAct Row.act u (some (labelLevel ℓ)) = some (labelLevel ℓ₁) ∧
      ∃ (Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (a b c R : ℝ), 0 < a ∧
        (∀ z, R ≤ z.2 → Φ z = (z.1, a * z.2 + b + z.1)) ∧
        (∀ z, z.2 ≤ -R → Φ z = (z.1, a * z.2 + c + z.1)) ∧
        IsCarried Φ S (brickSegments (height (labelLevel ℓ) u)) := by
  obtain ⟨X, hX, hℓ⟩ := exists_level_ladderWord ℓ
  obtain ⟨Y, hY, hℓ₁⟩ := exists_level_ladderWord ℓ₁
  obtain ⟨θ, hθ⟩ := exists_orderIso hX
  obtain ⟨η, hη⟩ := exists_orderIso hY
  obtain ⟨Λ, a, b, ν, ha, him, htop, hbot, hG, hν⟩ := h.exists_isStripGraph hX hY hℓ hℓ₁ hθ hη
  obtain ⟨d, φ, h₁, ⟨B, c, h₂⟩, h₃⟩ := exists_isCarried_webSegments h.isEmbedded hG
    fun e u v h0 huv h1 => ⟨h.colour e, rfl, hν e u v h0 huv h1⟩
  obtain ⟨u, n, φ', hu, h₄⟩ := exists_word d hY hX hη hθ
  rw [hℓ, hℓ₁] at hu
  rw [hℓ] at h₄
  obtain ⟨B', c', h₅⟩ := h₄.of_le
  let Φ := ((Λ.trans φ).trans Complex.equivRealProdCLM.toHomeomorph).trans
    ((toBricks φ').trans (Homeomorph.addRight ((0, 2 * n) : ℝ × ℝ)))
  have hΦ (z q : ℝ × ℝ) (h : φ' (tilt q) = φ (Λ z)) : Φ z = q + ((0, 2 * n) : ℝ × ℝ) :=
    congrArg (· + ((0, 2 * n) : ℝ × ℝ)) (toBricks_eq_iff.2 h)
  let M := min (-3 / 2) (min B (B' - c + c'))
  refine ⟨u, hu, Φ, a, b - 1 / 2 + 2 * n, b + c - c' - 1 / 2 + 2 * n, max (-b / a) ((b - M) / a),
    ha, fun z hz => ?_, fun z hz => ?_,
    h₃.trans ((h₄.isCarried d.2 hX hθ).trans (isCarried_addRight _ n))⟩
  · have hz' : 0 ≤ (Λ z).im := by
      have := (div_le_iff₀ ha).1 ((le_max_left _ _).trans hz)
      linarith [him z]
    rw [hΦ z (z.1, a * z.2 + b + z.1 - 1 / 2)]
    · exact Prod.ext (add_zero _) (by simp only [Prod.mk_add_mk]; ring)
    · have e : tilt (z.1, a * z.2 + b + z.1 - 1 / 2) = ⟨z.1, (Λ z).im⟩ :=
        Complex.ext rfl (by rw [tilt_apply, him]; ring)
      rw [h₁ _ hz', e, h₄.of_ge _ (by exact hz')]
      exact Complex.ext (htop z (by linarith)).symm rfl
  · have hz' : (Λ z).im ≤ M := by
      have := (div_le_iff₀ ha).1 ((le_max_right _ _).trans (le_neg.1 hz))
      linarith [him z]
    simp only [M, le_min_iff] at hz'
    rw [hΦ z (z.1, a * z.2 + b + c - c' + z.1 - 1 / 2)]
    · exact Prod.ext (add_zero _) (by simp only [Prod.mk_add_mk]; ring)
    · have e : tilt (z.1, a * z.2 + b + c - c' + z.1 - 1 / 2) = ⟨z.1, (Λ z).im + c - c'⟩ :=
        Complex.ext rfl (by rw [tilt_apply, him]; ring)
      rw [h₂ _ hz'.2.1, e, h₅ _ (by simp only; linarith [hz'.2.2])]
      exact Complex.ext (hbot z hz'.1).symm (sub_add_cancel _ _)

/-- **Every web drawn with straight segments between two sequences of labels is a 1-morphism**: a
homeomorphism of the plane that fixes all points far above and far below carries it onto the web of
a word of rows. -/
theorem ThickSegments.IsWebBetween.exists_isCarried_hom (h : S.IsWebBetween ℓ ℓ₁) {Z : Prop}
    {k : Type} [CommRing k] {x y : AllWebs m Z k} (hx : x = some ℓ) (hy : y = some ℓ₁) :
    ∃ (f : x ⟶ y) (Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), (∃ R, ∀ z, R ≤ |z.2| → Φ z = z) ∧
      IsCarried Φ S (brickSegments (height (labelLevel ℓ) f.hom.1)) := by
  subst hx hy
  obtain ⟨u, hu, Φ, a, b, c, R, ha, h₁, h₂, h₃⟩ := h.exists_isCarried
  obtain ⟨f, C, T, hf, hC, hT, h₄⟩ := exists_isCarried_shear ℓ u
  have hC' (b' : ℝ) (hb : |b'| ≤ max |b| |c|) (x : ℝ) : |b' + f x| ≤ max |b| |c| + C :=
    (abs_add_le _ _).trans (add_le_add hb (hC x))
  obtain ⟨H, R', h₅, h₆, h₇⟩ := h.exists_slide ha (f := fun x => b + f x) (g := fun x => c + f x)
    (by fun_prop) (by fun_prop) (hC' b (le_max_left _ _)) (hC' c (le_max_right _ _)) R
  refine ⟨Bicategory.InducedBicategory.mkHom ⟨u, hu⟩, (H.trans Φ).trans T,
    ⟨max R' 0, fun z hz => ?_⟩, (h₅.trans h₃).trans h₄⟩
  rcases le_abs.1 hz with hz | hz
  · obtain ⟨h₈, h₉⟩ := h₆ z ((le_max_left _ _).trans hz)
    refine Eq.trans ?_ h₉
    change T (Φ (H z)) = _
    rw [h₁ _ h₈, hT, add_assoc]
  · obtain ⟨h₈, h₉⟩ := h₇ z (le_neg.1 ((le_max_left _ _).trans hz))
    refine Eq.trans ?_ h₉
    change T (Φ (H z)) = _
    rw [h₂ _ h₈, hT, add_assoc]

end FoamCat.Sl2
