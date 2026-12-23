/-
A saddle surface is contractible.
-/
import Canon.Lemmas.FurtherNotions.HaydenSundberg.SaddleZeros

/-!
# A saddle surface is contractible

The surface `p² = γ (q, t)` of a saddle is two copies of the region `0 ≤ γ`, glued along the zeros.
The region deforms onto the zeros with the zeros at rest, so the surface deforms onto the curve
`p = 0`, which is an arc: down one edge of the cut, across, and up the other edge.

## Main results

* `FurtherNotions.HaydenSundberg.IsSaddleSurface.contractibleSpace`.
-/

noncomputable section

open Set Topology

namespace FurtherNotions.HaydenSundberg.IsSaddleSurface

variable {γ : ℝ × ℝ → ℝ} {τ : ℝ} (h : IsSaddleSurface γ τ)
include h

/-- **The saddle surface is contractible.**  It deforms onto the curve `p = 0`, which is an arc. -/
theorem contractibleSpace : ContractibleSpace (saddlePiece γ) := by
  obtain ⟨u, v, hu, hv, huv, hγ, hτ⟩ := h.exists_edges
  have hT : ∀ t ∈ Icc (0 : ℝ) 1, max t τ ∈ Icc τ 1 := fun t ht =>
    ⟨le_max_right _ _, max_le ht.2 h.mem.2.le⟩
  let r : ℝ × ℝ → ℝ × ℝ := fun y =>
    (max (u (max y.2 τ)) (min (v (max y.2 τ)) y.1), max y.2 τ)
  have hr : ContinuousOn r (saddleBase γ) := by
    have hT' : ContinuousOn (fun y : ℝ × ℝ => max y.2 τ) (saddleBase γ) := by fun_prop
    have hm : MapsTo (fun y : ℝ × ℝ => max y.2 τ) (saddleBase γ) (Icc τ 1) := fun y hy =>
      hT y.2 hy.1.2
    exact ((hu.comp hT' hm).sup ((hv.comp hT' hm).inf continuousOn_fst)).prodMk hT'
  have key : ∀ y ∈ saddleBase γ, (∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap y (r y) s ∈ saddleBase γ) ∧
      γ (r y) = 0 ∧ (γ y = 0 → r y = y) := by
    rintro ⟨q, t⟩ ⟨⟨hq, ht⟩, h0⟩
    rcases le_or_gt t τ with htτ | htτ
    · have hm : max t τ = τ := max_eq_right htτ
      obtain ⟨h1, h2, h3⟩ := huv τ ⟨le_rfl, h.mem.2.le⟩
      have hc : max (u τ) (min (v τ) q) ∈ Icc (-1 : ℝ) 1 :=
        ⟨h1.le.trans (le_max_left _ _), max_le (h2.trans h3.le) ((min_le_left _ _).trans h3.le)⟩
      have hrq : r (q, t) = (max (u τ) (min (v τ) q), τ) := by simp only [r, hm]
      refine ⟨fun s hs => ?_, ?_, fun hz => ?_⟩
      · rw [hrq]
        have h1 := (convex_Icc (-1 : ℝ) 1).lineMap_mem hq hc hs
        have h2 := (convex_Icc 0 τ).lineMap_mem ⟨ht.1, htτ⟩ (right_mem_Icc.2 h.mem.1.le) hs
        have := h.mem_base h1 h2
        rwa [show AffineMap.lineMap (q, t) (max (u τ) (min (v τ) q), τ) s = (_, _) from
          Prod.ext (AffineMap.fst_lineMap _ _ _) (AffineMap.snd_lineMap _ _ _)]
      · rw [hrq]
        exact (hτ _ hc).2 ⟨le_max_left _ _, max_le h2 (min_le_left _ _)⟩
      · obtain rfl : t = τ := htτ.eq_of_not_lt fun h' => (h.through t ⟨ht.1, h'⟩ q hq).ne' hz
        obtain ⟨h4, h5⟩ := (hτ q hq).1 hz
        rw [hrq, min_eq_right h5, max_eq_right h4]
    · have hm : max t τ = t := max_eq_left htτ.le
      obtain ⟨h1, -, h3⟩ := huv t ⟨htτ.le, ht.2⟩
      obtain ⟨h2, hγ⟩ := hγ t ⟨htτ, ht.2⟩
      have main : ∀ w ∈ Icc (-1 : ℝ) 1, w = u t ∨ w = v t → max (u t) (min (v t) q) = w →
          (∀ x ∈ segment ℝ q w, ¬(u t < x ∧ x < v t)) → (q = u t ∨ q = v t → w = q) →
          (∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (q, t) (r (q, t)) s ∈ saddleBase γ) ∧
            γ (r (q, t)) = 0 ∧ (γ (q, t) = 0 → r (q, t) = (q, t)) := by
        intro w hw hwe hcw hseg hqw
        have hrq : r (q, t) = (w, t) := by simp only [r, hm, hcw]
        rw [hrq]
        refine ⟨fun s hs => ?_, (hγ w hw).2.2 hwe, fun hz => by rw [hqw ((hγ q hq).2.1 hz)]⟩
        have h4 := (convex_Icc (-1 : ℝ) 1).lineMap_mem hq hw hs
        rw [show AffineMap.lineMap (q, t) (w, t) s = (AffineMap.lineMap q w s, t) from
          Prod.ext (AffineMap.fst_lineMap _ _ _) ((AffineMap.snd_lineMap _ _ _).trans (by simp))]
        exact ⟨⟨h4, ht⟩, not_lt.1 fun h' =>
          hseg _ (segment_eq_image_lineMap ℝ q w ▸ mem_image_of_mem _ hs) ((hγ _ h4).1.1 h')⟩
      rcases le_or_gt q (u t) with hqu | hqu
      · refine main (u t) ⟨h1.le, (h2.trans h3).le⟩ (.inl rfl)
          (max_eq_left ((min_le_right _ _).trans hqu)) (fun x hx hx' => ?_) fun hz => ?_
        · rw [segment_eq_Icc hqu] at hx
          exact hx.2.not_gt hx'.1
        · rcases hz with rfl | rfl
          · rfl
          · exact absurd h2 hqu.not_gt
      · have hqv : v t ≤ q := not_lt.1 fun h' => h0.not_gt ((hγ q hq).1.2 ⟨hqu, h'⟩)
        refine main (v t) ⟨(h1.trans h2).le, h3.le⟩ (.inr rfl)
          (by rw [min_eq_left hqv, max_eq_right h2.le]) (fun x hx hx' => ?_) fun hz => ?_
        · rw [segment_symm, segment_eq_Icc hqv] at hx
          exact hx.1.not_gt hx'.2
        · rcases hz with rfl | rfl
          · exact absurd hqu (lt_irrefl _)
          · rfl
  have hM : ∀ m : saddlePiece γ, m.1.2 ∈ saddleBase γ := fun m =>
    snd_image_saddlePiece ▸ mem_image_of_mem _ m.2
  -- the deformation of the surface to the curve
  let H : unitInterval × saddlePiece γ → ℝ × ℝ := fun p =>
    AffineMap.lineMap p.2.1.2 (r p.2.1.2) (p.1 : ℝ)
  have hH : Continuous H := by
    have : Continuous fun m : saddlePiece γ => r m.1.2 := hr.comp_continuous (by fun_prop) hM
    simp only [H, AffineMap.lineMap_apply_module]
    have h1 : Continuous fun p : unitInterval × saddlePiece γ => (p.1 : ℝ) := by fun_prop
    have h2 : Continuous fun p : unitInterval × saddlePiece γ => p.2.1.2 := by fun_prop
    exact ((continuous_const.sub h1).smul h2).add (h1.smul (this.comp continuous_snd))
  have hHm : ∀ p, H p ∈ saddleBase γ := fun p => (key _ (hM p.2)).1 _ p.1.2
  have hγH : Continuous fun p => √(γ (H p)) :=
    Real.continuous_sqrt.comp (h.continuousOn_base.comp_continuous hH hHm)
  let K : unitInterval × saddlePiece γ → ℝ × ℝ × ℝ := fun p =>
    (if 0 ≤ p.2.1.1 then √(γ (H p)) else -√(γ (H p)), H p)
  have hK : Continuous K := by
    refine (Continuous.if_le hγH hγH.neg continuous_const (by fun_prop) fun p hp => ?_).prodMk hH
    have h0 : γ p.2.1.2 = 0 := by rw [← p.2.2.2, ← hp]; simp
    have : H p = p.2.1.2 := by simp only [H, (key _ (hM p.2)).2.2 h0, AffineMap.lineMap_same_apply]
    show √(γ (H p)) = -√(γ (H p))
    rw [this, h0, Real.sqrt_zero, neg_zero]
  have hKm : ∀ p, K p ∈ saddlePiece γ := fun p => ⟨(hHm p).1, by
    show (if _ then _ else _) ^ 2 = γ (H p)
    split_ifs
    · exact Real.sq_sqrt (hHm p).2
    · rw [neg_sq, Real.sq_sqrt (hHm p).2]⟩
  let G : C(saddlePiece γ, saddlePiece γ) :=
    ⟨fun m => ⟨K (1, m), hKm _⟩, (hK.comp (by fun_prop)).subtype_mk _⟩
  let D : (ContinuousMap.id (saddlePiece γ)).Homotopy G :=
    { toFun := fun p => ⟨K p, hKm p⟩
      continuous_toFun := hK.subtype_mk _
      map_zero_left := fun m => Subtype.ext (by
        have h1 : H (0, m) = m.1.2 := by simp [H]
        refine Prod.ext ?_ h1
        show (if 0 ≤ m.1.1 then _ else _) = m.1.1
        rw [h1, ← m.2.2, Real.sqrt_sq_eq_abs]
        split_ifs with hm
        · exact abs_of_nonneg hm
        · rw [abs_of_neg (not_le.1 hm), neg_neg])
      map_one_left := fun _ => rfl }
  have hG : ∀ m, (G m).1.1 = 0 := fun m => by
    have h1 : γ (H (1, m)) = 0 := by
      simp only [H, Icc.coe_one, AffineMap.lineMap_apply_one]
      exact (key _ (hM m)).2.1
    show (if _ then _ else _) = _
    rw [h1, Real.sqrt_zero, neg_zero, ite_self]
  -- the curve is an arc
  have hτ1 : τ ∈ Icc τ 1 := ⟨le_rfl, h.mem.2.le⟩
  have huvτ := (huv τ hτ1).2.1
  let J := Icc (u τ - (1 - τ)) (v τ + (1 - τ))
  let a : ℝ → ℝ := fun x => τ + max 0 (u τ - x)
  let b : ℝ → ℝ := fun x => τ + max 0 (x - v τ)
  let f : ℝ → ℝ × ℝ := fun x =>
    (max (u τ) (min (v τ) x) + (u (a x) - u τ) + (v (b x) - v τ), max (a x) (b x))
  have hf : ContinuousOn f J := by
    have ha : MapsTo a J (Icc τ 1) := fun x hx =>
      ⟨le_add_of_nonneg_right (le_max_left _ _), by
        have : max 0 (u τ - x) ≤ 1 - τ := max_le (by linarith [h.mem.2]) (by linarith [hx.1])
        simp only [a]; linarith⟩
    have hb : MapsTo b J (Icc τ 1) := fun x hx =>
      ⟨le_add_of_nonneg_right (le_max_left _ _), by
        have : max 0 (x - v τ) ≤ 1 - τ := max_le (by linarith [h.mem.2]) (by linarith [hx.2])
        simp only [b]; linarith⟩
    have ha' : ContinuousOn a J := by fun_prop
    have hb' : ContinuousOn b J := by fun_prop
    exact ((Continuous.continuousOn (by fun_prop)).add ((hu.comp ha' ha).sub continuousOn_const)
      |>.add ((hv.comp hb' hb).sub continuousOn_const)).prodMk (ha'.sup hb')
  have hf1 : ∀ t ∈ Ioc τ 1, f (u τ - (t - τ)) = (u t, t) := fun t ht => by
    have h1 : u τ - (t - τ) ≤ u τ := by linarith [ht.1]
    have ha : a (u τ - (t - τ)) = t := by
      simp only [a, sub_sub_cancel]; rw [max_eq_right (by linarith [ht.1])]; ring
    have hb : b (u τ - (t - τ)) = τ := by
      simp only [b]; rw [max_eq_left (by linarith)]; ring
    simp only [f, ha, hb]
    rw [max_eq_left ((min_le_right _ _).trans h1), max_eq_left ht.1.le]
    exact Prod.ext (by ring) rfl
  have hf2 : ∀ x ∈ Icc (u τ) (v τ), f x = (x, τ) := fun x hx => by
    have ha : a x = τ := by simp only [a]; rw [max_eq_left (by linarith [hx.1])]; ring
    have hb : b x = τ := by simp only [b]; rw [max_eq_left (by linarith [hx.2])]; ring
    simp only [f, ha, hb, min_eq_right hx.2, max_eq_right hx.1, max_self, sub_self, add_zero]
  have hf3 : ∀ t ∈ Ioc τ 1, f (v τ + (t - τ)) = (v t, t) := fun t ht => by
    have h1 : v τ ≤ v τ + (t - τ) := by linarith [ht.1]
    have ha : a (v τ + (t - τ)) = τ := by
      simp only [a]; rw [max_eq_left (by linarith)]; ring
    have hb : b (v τ + (t - τ)) = t := by
      simp only [b, add_sub_cancel_left]; rw [max_eq_right (by linarith [ht.1])]; ring
    simp only [f, ha, hb]
    rw [min_eq_left h1, max_eq_right huvτ, max_eq_right ht.1.le]
    exact Prod.ext (by ring) rfl
  have hJ : ∀ x ∈ J, (∃ t ∈ Ioc τ 1, x = u τ - (t - τ)) ∨ x ∈ Icc (u τ) (v τ) ∨
      ∃ t ∈ Ioc τ 1, x = v τ + (t - τ) := fun x hx => by
    rcases lt_or_ge x (u τ) with h1 | h1
    · exact .inl ⟨τ + (u τ - x), ⟨by linarith, by linarith [hx.1]⟩, by ring⟩
    rcases le_or_gt x (v τ) with h2 | h2
    · exact .inr (.inl ⟨h1, h2⟩)
    · exact .inr (.inr ⟨τ + (x - v τ), ⟨by linarith, by linarith [hx.2]⟩, by ring⟩)
  have hinj : InjOn f J := by
    refine LeftInvOn.injOn (f₁' := fun y => if y.2 ≤ τ then y.1 else
      if y.1 = u y.2 then u τ - (y.2 - τ) else v τ + (y.2 - τ)) fun x hx => ?_
    rcases hJ x hx with ⟨t, ht, rfl⟩ | hx | ⟨t, ht, rfl⟩
    · simp only [hf1 t ht, if_neg ht.1.not_ge, if_true]
    · simp only [hf2 x hx, le_refl, if_true]
    · simp only [hf3 t ht, if_neg ht.1.not_ge, if_neg (hγ t ht).1.ne']
  have hfM : ∀ x ∈ J, ((0 : ℝ), f x) ∈ saddlePiece γ := fun x hx => by
    have hz : ∀ w ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc τ 1, γ (w, t) = 0 →
        ((0 : ℝ), (w, t)) ∈ saddlePiece γ := fun w hw t ht h0 =>
      ⟨⟨hw, h.mem.1.le.trans ht.1, ht.2⟩, by rw [h0]; exact zero_pow two_ne_zero⟩
    rcases hJ x hx with ⟨t, ht, rfl⟩ | hx | ⟨t, ht, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := huv t ⟨ht.1.le, ht.2⟩
      have hw : u t ∈ Icc (-1 : ℝ) 1 := ⟨h1.le, h2.trans h3.le⟩
      exact hf1 t ht ▸ hz _ hw t ⟨ht.1.le, ht.2⟩ (((hγ t ht).2 _ hw).2.2 (.inl rfl))
    · obtain ⟨h1, h2, h3⟩ := huv τ hτ1
      have hw : x ∈ Icc (-1 : ℝ) 1 := ⟨h1.le.trans hx.1, hx.2.trans h3.le⟩
      exact hf2 x hx ▸ hz _ hw τ hτ1 ((hτ x hw).2 hx)
    · obtain ⟨h1, h2, h3⟩ := huv t ⟨ht.1.le, ht.2⟩
      have hw : v t ∈ Icc (-1 : ℝ) 1 := ⟨h1.le.trans h2, h3.le⟩
      exact hf3 t ht ▸ hz _ hw t ⟨ht.1.le, ht.2⟩ (((hγ t ht).2 _ hw).2.2 (.inr rfl))
  let F : J → saddlePiece γ := fun x => ⟨(0, f x), hfM x x.2⟩
  have hF : Continuous F :=
    (continuous_const.prodMk (continuousOn_iff_continuous_domRestrict.1 hf)).subtype_mk _
  have hFe : IsEmbedding F := (hF.isClosedEmbedding fun x y hxy =>
    Subtype.ext (hinj x.2 y.2 (congrArg (fun m : saddlePiece γ => m.1.2) hxy))).isEmbedding
  have hGF : ∀ m, G m ∈ range F := fun m => by
    obtain ⟨hm1, hm2⟩ := (G m).2
    rw [hG m, zero_pow two_ne_zero] at hm2
    obtain ⟨x, hx, hfx⟩ : ∃ x ∈ J, f x = (G m).1.2 := by
      generalize (G m).1.2 = y at hm1 hm2
      obtain ⟨q, t⟩ := y
      obtain ⟨hq, ht⟩ : q ∈ Icc (-1 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 := hm1
      rcases lt_trichotomy t τ with h' | rfl | h'
      · exact absurd hm2 (h.through t ⟨ht.1, h'⟩ q hq).ne
      · obtain ⟨h1, h2⟩ := (hτ q hq).1 hm2.symm
        exact ⟨q, ⟨by linarith [ht.2], by linarith [ht.2]⟩, hf2 q ⟨h1, h2⟩⟩
      · rcases ((hγ t ⟨h', ht.2⟩).2 q hq).2.1 hm2.symm with rfl | rfl
        · exact ⟨_, ⟨by linarith [ht.2], by linarith [ht.2]⟩, hf1 t ⟨h', ht.2⟩⟩
        · exact ⟨_, ⟨by linarith [ht.2], by linarith [ht.2]⟩, hf3 t ⟨h', ht.2⟩⟩
    exact ⟨⟨x, hx⟩, Subtype.ext (Prod.ext (hG m).symm hfx)⟩
  have : ContractibleSpace J := (convex_Icc _ _).contractibleSpace
    ⟨u τ, by linarith [h.mem.2], by linarith [h.mem.2]⟩
  have : ContractibleSpace (range F) := hFe.toHomeomorph.symm.contractibleSpace
  obtain ⟨m₀, hm₀⟩ := ((id_nullhomotopic (range F)).comp_left
    ⟨fun m => ⟨G m, hGF m⟩, G.continuous.subtype_mk _⟩).comp_right
      ⟨Subtype.val, continuous_subtype_val⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨m₀, ContinuousMap.Homotopic.trans ⟨D⟩ hm₀⟩

end FurtherNotions.HaydenSundberg.IsSaddleSurface

end
