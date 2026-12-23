/-
Copies of the surface at late times are moved into the sheets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.SheetPlane

/-!
# Copies of the surface are moved into the sheets

A covering with a plug contains copies of the surface of higher genus at late times.  They are moved
past the end at the time `1`, where odd tori are left, to the slices near time zero.

## Main definitions

* `FurtherProofs.PropertyP.BandedSurface.IsLatePlace`: a copy of the surface at a late time.

## Main results

* `FurtherProofs.PropertyP.BandedSurface.number_late`: copies at late times give the same number
  as the surface of the covering.
-/

open scoped Manifold ContDiff ComplexConjugate Quaternion Topology
open Complex Filter Set Metric Manifold

noncomputable section

namespace FurtherProofs.PropertyP.BandedSurface

/-- The place is a copy of the surface at a late time. -/
def IsLatePlace {B : BandedSurface} {V : ℂ → ℂ} {hV : IsPlaneFun V} {k : ℕ} [NeZero k]
    {Y : TwistedSpace} (κ : B.piece hV k → Y.toPiece) (p : Place Y.toPiece) : Prop :=
  ∃ r : ℝ, (3 / 2 < r ^ 2 ∧ 0 < r ∧ r < Real.exp 1) ∧
    p.IsPoint (Function.extend κ (B.ratio hV k) 0) (κ '' {x | 4 < B.time hV k x}) (-r : ℝ)

variable {B : BandedSurface} {U : ℂ → ℂ} {hU : IsPlug U} {k : ℕ} [NeZero k]
  {β : ContDiffBump (0 : ℂ)} {j : torusPiece 0 isLocalFrameOn_planeFrame → B.piece hU.isPlaneFun k}
  (h : B.IsEndBump hU β j) {n : Counting} (hn : IsInvariant n) (hv : VanishesOnTori n)
  {Y : TwistedSpace} (hY : Y.IsConnected) {κ : B.piece hU.isPlaneFun k → Y.toPiece}
  (hκ : Piece.IsPart κ)

include h hn hv hY hκ

/-- **One copy of the surface** is moved into the sheets. -/
theorem IsEndBump.number_cons {r s : ℝ} (hr : 3 / 2 < r ^ 2 ∧ 0 < r ∧ r < Real.exp 1)
    (hs : 15 / 16 < s ^ 2 ∧ 0 < s ∧ s ^ 2 < 17 / 16) {p p' : Place Y.toPiece}
    (hp : p.IsPoint (Function.extend κ (B.ratio hU.isPlaneFun k) 0)
      (κ '' {x | 4 < B.time hU.isPlaneFun k x}) (-r : ℝ))
    (hp' : p'.IsPoint (Function.extend κ (B.sheetPlane hU k β) 0)
      (κ '' {x | -(1 / 2) < B.time hU.isPlaneFun k x}) (-s : ℝ))
    {l : List (Place Y.toPiece)} (hl : IsSeparated (p :: l)) (hl' : IsSeparated (p' :: l))
    (hlκ : ∀ q ∈ l, Disjoint q.zeros (κ '' {x | 1 / 2 < B.time hU.isPlaneFun k x ∧
      B.time hU.isPlaneFun k x < 4})) : n Y (p :: l) = n Y (p' :: l) := by
  have ht := (B.contMDiff_time (k := k) hU.isPlaneFun).continuous
  have hc := h.isPlaneMap.map hκ
  set c := Function.extend κ (B.sheetPlane hU k β) 0 with hcdef
  have hcκ (x) : c (κ x) = B.sheetPlane hU k β x := hκ.injective.extend_apply _ _ x
  have htn (x : B.piece hU.isPlaneFun k) : ‖(B.base hU.isPlaneFun k x).proj.1‖ ^ 2 =
      1 + B.time hU.isPlaneFun k x / 8 := by
    show _ = 1 + 8 * (‖(B.base hU.isPlaneFun k x).proj.1‖ ^ 2 - 1) / 8
    ring
  set V : Set Y.toPiece := κ '' {x | -(1 / 2) < B.time hU.isPlaneFun k x}
  set W₁ : Set Y.toPiece := κ '' {x | 4 < B.time hU.isPlaneFun k x}
  set W₂ : Set Y.toPiece := κ '' {x | -(1 / 2) < B.time hU.isPlaneFun k x ∧
    B.time hU.isPlaneFun k x < 4}
  have hW₁ : IsOpen W₁ := hκ.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const ht)
  have hW₂ : IsOpen W₂ := hκ.isOpenEmbedding.isOpenMap _
    ((isOpen_lt continuous_const ht).inter (isOpen_lt ht continuous_const))
  have hg₁ : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W₁, g • x ∈ W₁ := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨g • x, by rwa [mem_ofPred, B.time_smul], hκ.map_smul g x⟩
  have hg₂ : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W₂, g • x ∈ W₂ := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨g • x, by rwa [mem_ofPred, B.time_smul], hκ.map_smul g x⟩
  have hV₁ : W₁ ⊆ V := image_mono fun x hx => lt_trans (by norm_num) (mem_ofPred.1 hx)
  have hV₂ : W₂ ⊆ V := image_mono fun x hx => hx.1
  have hd : Disjoint W₁ W₂ := (disjoint_image_iff hκ.injective).2
    (disjoint_left.2 fun x hx hx' => lt_asymm hx hx'.2)
  let D : Set ℂ := {z | 3 / 2 < ‖z‖ ^ 2 ∧ ‖z‖ < Real.exp 1}
  have hD : D ⊆ {z | 15 / 16 < ‖z‖ ^ 2 ∧ ‖z‖ < Real.exp 1} := fun z hz =>
    ⟨lt_trans (by norm_num) hz.1, hz.2⟩
  have hW : ∀ x ∈ V, c x ∈ D → x ∈ W₁ ∪ W₂ := by
    rintro _ ⟨x, hx, rfl⟩ hxD
    rcases lt_trichotomy 4 (B.time hU.isPlaneFun k x) with h1 | h1 | h1
    · exact .inl ⟨x, h1, rfl⟩
    · have h2 := hxD.1
      rw [hcκ, norm_eq (h.rOut_le (le_of_lt hx) (.inr h1.le)), htn, ← h1] at h2
      norm_num at h2
    · exact .inr ⟨x, ⟨hx, h1⟩, rfl⟩
  have hc₁ : IsPlaneMap c W₁ D := hc.of_disjoint hW₁ hW₂ hg₁ hV₁ hd hD hW
  have hc₂ : IsPlaneMap c W₂ D := hc.of_disjoint hW₂ hW₁ hg₂ hV₂ hd.symm hD fun x hx hxD =>
    (hW x hx hxD).symm
  have hnr {r : ℝ} (hr : 0 < r) : ‖((-r : ℝ) : ℂ)‖ = r := by
    rw [norm_real, norm_neg, Real.norm_of_nonneg hr.le]
  have hz : ((-r : ℝ) : ℂ) ∈ D := by
    show _ < ‖((-r : ℝ) : ℂ)‖ ^ 2 ∧ ‖((-r : ℝ) : ℂ)‖ < _
    rw [hnr hr.2.1]
    exact ⟨hr.1, hr.2.2⟩
  have hp1 : p.IsPoint c W₁ (-r : ℝ) := hp.congr hW₁ (by
    rintro _ ⟨x, hx, rfl⟩
    rw [hκ.injective.extend_apply, hcκ,
      h.sheetPlane_eq (le_abs.2 (.inl (by linarith [mem_ofPred.1 hx])))])
  -- the fibre consists of the surface and of a torus next to the end
  have hz2 : (hc₂.place hz).zeros ⊆ κ '' {x | 1 / 2 < B.time hU.isPlaneFun k x ∧
      B.time hU.isPlaneFun k x < 4} ∩ range (κ ∘ j) := by
    rw [hc₂.zeros_place]
    rintro _ ⟨⟨x, hx, rfl⟩, hx0⟩
    rw [hcκ] at hx0
    have h1 : ‖(B.base hU.isPlaneFun k x).root‖ < β.rOut := by
      by_contra! h1
      have h2 := norm_eq (hU := hU) h1
      rw [hx0, hnr hr.2.1] at h2
      have h3 := htn x
      rw [← h2] at h3
      linarith [hx.2, hr.1]
    refine ⟨⟨x, h.time_of_lt hx.1.le h1, rfl⟩, ?_⟩
    obtain ⟨y, hy⟩ := h.mem_range hx.1.le (not_le.1 fun h2 => (h.exp_lt_norm hx.1.le h2).not_gt
      (by rw [hx0, hnr hr.2.1]; exact hr.2.2)) h1 hr.2.1.le hx0
    exact ⟨y, congrArg κ hy⟩
  have hl0 := (List.pairwise_cons.1 hl).2
  have hs₁ : IsSeparated (hc₁.place hz :: l) := by
    refine List.pairwise_cons.2 ⟨?_, hl0⟩
    rw [hc₁.zeros_place, ← hp1.zeros_eq]
    exact (List.pairwise_cons.1 hl).1
  have hs₂ : IsSeparated (hc₂.place hz :: l) := List.pairwise_cons.2 ⟨fun q hq =>
    (hlκ q hq).symm.mono_left fun x hx => (hz2 hx).1, hl0⟩
  have hzz : (hc.place (hD hz)).zeros ⊆ (hc₁.place hz).zeros ∪ (hc₂.place hz).zeros := by
    intro x hx
    have h1 := hx
    rw [hc.zeros_place] at h1
    exact (hW x h1.1 (h1.2.symm ▸ hz)).imp (fun h2 => ⟨h2, hx.2⟩) fun h2 => ⟨h2, hx.2⟩
  have hs₀ : IsSeparated (hc.place (hD hz) :: l) := List.pairwise_cons.2 ⟨fun q hq =>
    (disjoint_union_left.2 ⟨(List.pairwise_cons.1 hs₁).1 q hq,
      (List.pairwise_cons.1 hs₂).1 q hq⟩).mono_left hzz, hl0⟩
  have h1 : n Y (hc.place (hD hz) :: l) = n Y (hc₁.place hz :: l) + n Y (hc₂.place hz :: l) :=
    hn.partition hY hs₀ ⟨hd, hV₁, hV₂, fun _ _ => rfl, fun _ _ => rfl,
      fun x hx => (hzz hx).imp (fun h => h.1) fun h => h.1⟩
  have h2 : n Y (hc₂.place hz :: l) = 0 := hv.eq_zero hn hY (hκ.comp h.isPart) hs₂
    (fun x hx => (hz2 hx).2) fun q hq => (hlκ q hq).mono_right (by
      rintro _ ⟨y, rfl⟩
      exact ⟨j y, h.time_of_mem ⟨y, rfl⟩, rfl⟩)
  rw [hn.move hY hl hs₁ (hp1.isMove hc₁ hz), ← add_zero (n Y (hc₁.place hz :: l)), ← h2, ← h1]
  -- the fibre is moved
  refine hn.eq_of_isPoint hY hc ?_ (hc.isPoint_place (hD hz)) hp' hs₀ hl'
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have h3 : a • ((-r : ℝ) : ℂ) + b • ((-s : ℝ) : ℂ) = (-(a * r + b * s) : ℝ) := by
    simp only [real_smul]
    push_cast
    ring
  have h4 : s < r := lt_of_pow_lt_pow_left₀ 2 hr.2.1.le (by linarith)
  have h5 : s ≤ a * r + b * s := by
    obtain rfl := eq_sub_of_add_eq hab
    nlinarith
  have h6 : a * r + b * s ≤ r := by
    obtain rfl := eq_sub_of_add_eq' hab
    nlinarith
  rw [h3, mem_ofPred, hnr (hs.2.1.trans_le h5)]
  exact ⟨hs.1.trans_le (pow_le_pow_left₀ hs.2.1.le h5 2), h6.trans_lt hr.2.2⟩

/-- **Copies of the surface** are moved into the sheets, one after the other. -/
theorem IsEndBump.number_append {P Q : List (Place Y.toPiece)} (hPQ : P.length = Q.length)
    (hP : ∀ p ∈ P, IsLatePlace κ p)
    (hQ : ∀ q ∈ Q, ∃ s : ℝ, (15 / 16 < s ^ 2 ∧ 0 < s ∧ s ^ 2 < 17 / 16) ∧
      q.IsPoint (Function.extend κ (B.sheetPlane hU k β) 0)
        (κ '' {x | -(1 / 2) < B.time hU.isPlaneFun k x}) (-s : ℝ))
    {l : List (Place Y.toPiece)} (hl : IsSeparated (P ++ l)) (hl' : IsSeparated (Q ++ l))
    (hlκ : ∀ q ∈ l, Disjoint q.zeros (κ '' {x | 1 / 2 < B.time hU.isPlaneFun k x ∧
      B.time hU.isPlaneFun k x < 4})) : n Y (P ++ l) = n Y (Q ++ l) := by
  induction P generalizing Q l with
  | nil => rw [List.length_eq_zero_iff.1 hPQ.symm]
  | cons p P ih =>
    obtain ⟨q, Q, rfl⟩ := List.exists_cons_of_length_eq_add_one hPQ.symm
    obtain ⟨⟨r, hr, hp⟩, hP⟩ := List.forall_mem_cons.1 hP
    obtain ⟨⟨s, hs, hq⟩, hQ⟩ := List.forall_mem_cons.1 hQ
    have hqz : q.zeros ⊆ κ '' {x | B.time hU.isPlaneFun k x < 1 / 2} := by
      rw [hq.zeros_eq]
      rintro _ ⟨⟨x, hx, rfl⟩, h0⟩
      refine ⟨x, ?_, rfl⟩
      rw [hκ.injective.extend_apply] at h0
      have h1 : ‖B.sheetPlane hU k β x‖ ^ 2 = s ^ 2 := by
        rw [h0, norm_real, norm_neg, Real.norm_of_nonneg hs.2.1.le]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_proj_le (hU := hU) (β := β) x) 2
      rw [h1] at h2
      show 8 * (‖(B.base hU.isPlaneFun k x).proj.1‖ ^ 2 - 1) < 1 / 2
      linarith [hs.2.2]
    have hPz : ∀ p ∈ P, p.zeros ⊆ κ '' {x | 4 < B.time hU.isPlaneFun k x} := fun p hp => by
      obtain ⟨r, -, hr⟩ := hP p hp
      rw [hr.zeros_eq]
      exact fun x hx => hx.1
    have hdis {A A' : Set (B.piece hU.isPlaneFun k)} (h : Disjoint A A') :
        Disjoint (κ '' A) (κ '' A') := (disjoint_image_iff hκ.injective).2 h
    have hsep (R : List (Place Y.toPiece)) : IsSeparated (R ++ q :: l) ↔
        IsSeparated (q :: (R ++ l)) :=
      List.Perm.pairwise_iff (fun h => h.symm) List.perm_middle
    have h1 : IsSeparated (q :: (P ++ l)) := List.pairwise_cons.2 ⟨fun r hr => by
      rcases List.mem_append.1 hr with hr | hr
      · exact (hdis (disjoint_left.2 fun x hx hx' => by
          linarith [mem_ofPred.1 hx, mem_ofPred.1 hx'])).mono hqz (hPz r hr)
      · exact (List.pairwise_cons.1 hl').1 r (List.mem_append_right _ hr),
          (List.pairwise_cons.1 hl).2⟩
    have h2 := ih (Q := Q) (by simpa using hPQ) hP hQ ((hsep P).2 h1) ((hsep Q).2 hl') (l := q :: l)
      (List.forall_mem_cons.2 ⟨.mono_left hqz (hdis (disjoint_left.2 fun x hx hx' =>
        lt_asymm (mem_ofPred.1 hx) hx'.1)), hlκ⟩)
    rw [hn.perm hY ((hsep P).2 h1) List.perm_middle,
      hn.perm hY ((hsep Q).2 hl') List.perm_middle] at h2
    refine (h.number_cons hn hv hY hκ hr hs hp hq hl h1 fun r hr => ?_).trans h2
    rcases List.mem_append.1 hr with hr | hr
    · exact .mono_left (hPz r hr) (hdis (disjoint_left.2 fun x hx hx' =>
        lt_asymm (mem_ofPred.1 hx) hx'.2))
    · exact hlκ r hr

omit hn hv hY in
/-- The copies of the surface in the slices near time zero are fibres of the map to the plane. -/
theorem IsEndBump.exists_isPoint {F : ((B.slab hU k).map hκ).angles}
    (hF : ∀ y ∈ (B.slab hU k).region, ∃ r : ℝ, 0 < r ∧
      (B.base hU.isPlaneFun k y).proj.1 / (B.base hU.isPlaneFun k y).root = r * F.1 (κ y))
    {i m : ℕ} {p : Place Y.toPiece}
    (hp : p ∈ ((B.slab hU k).map hκ).places i (List.replicate m F)) :
    ∃ s : ℝ, (15 / 16 < s ^ 2 ∧ 0 < s ∧ s ^ 2 < 17 / 16) ∧
      p.IsPoint (Function.extend κ (B.sheetPlane hU k β) 0)
        (κ '' {x | -(1 / 2) < B.time hU.isPlaneFun k x}) (-s : ℝ) := by
  have hS (x : B.piece hU.isPlaneFun k) :
      ((B.slab hU k).map hκ).time (κ x) = B.time hU.isPlaneFun k x + 1 / 2 :=
    hκ.injective.extend_apply _ _ x
  have hr {x : B.piece hU.isPlaneFun k} (hx : B.time hU.isPlaneFun k x + 1 / 2 ∈ Ioo 0 1) :
      κ x ∈ ((B.slab hU k).map hκ).region := ⟨x, hx, rfl⟩
  let g : ℝ → ℝ := fun t => Real.log (1 + (t - 1 / 2) / 8) / 2
  have hg {t : ℝ} (ht : 0 < t) : Real.exp (g t) ^ 2 = 1 + (t - 1 / 2) / 8 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      Real.exp_log (by linarith)]
  have hF1 {x : B.piece hU.isPlaneFun k} (hx : B.time hU.isPlaneFun k x + 1 / 2 ∈ Ioo 0 1) :
      ‖F.1 (κ x)‖ = 1 := F.2.norm_eq_one _ (hr hx)
  have key {x : B.piece hU.isPlaneFun k} (hx : B.time hU.isPlaneFun k x + 1 / 2 ∈ Ioo 0 1) :
      B.sheetPlane hU k β x =
        Real.exp (g (B.time hU.isPlaneFun k x + 1 / 2)) * conj (F.1 (κ x)) := by
    obtain ⟨r, hr, hrF⟩ := hF x hx
    have h1 := h.rOut_le (x := x) (by linarith [hx.1]) (.inl (by linarith [hx.2]))
    have h2 := norm_pos_iff.2 (RootSpace.root_ne_zero (B.base hU.isPlaneFun k x))
    have h3 := congrArg norm hrF
    rw [norm_div, norm_mul, hF1 hx, mul_one, norm_real, Real.norm_of_nonneg hr.le,
      div_eq_iff h2.ne'] at h3
    have h4 : Real.exp (g (B.time hU.isPlaneFun k x + 1 / 2)) =
        ‖(B.base hU.isPlaneFun k x).proj.1‖ := by
      refine (pow_left_inj₀ (Real.exp_pos _).le (norm_nonneg _) two_ne_zero).1 ?_
      rw [hg hx.1]
      show 1 + (8 * (‖(B.base hU.isPlaneFun k x).proj.1‖ ^ 2 - 1) + 1 / 2 - 1 / 2) / 8 = _
      ring
    rw [h4, h3, sheetPlane, ratio, hrF, β.zero_of_le_dist (by rwa [dist_zero_right]), mul_zero,
      Real.exp_zero, mul_one, map_mul, conj_ofReal]
    push_cast
    ring
  obtain ⟨t, ht, h1⟩ := Slab.exists_isPoint_of_mem_places
    (c := Function.extend κ (B.sheetPlane hU k β) 0)
    (V := κ '' {x | -(1 / 2) < B.time hU.isPlaneFun k x})
    (κ := fun u => -Complex.exp (g u.re + u.im * I)) (fun t ht => by
      have h0 : 0 < 1 + (t - 1 / 2) / 8 := by linarith [ht.1]
      obtain ⟨d, hd, h1⟩ : ∃ d > 0, HasStrictDerivAt g d t := by
        have h1 : ContDiffAt ℝ 1 g t :=
          ((contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).div_const 8)).log
            h0.ne').div_const 2
        have h2 : HasDerivAt g (1 / 8 / (1 + (t - 1 / 2) / 8) / 2) t :=
          (((((hasDerivAt_id t).sub_const (1 / 2)).div_const 8).const_add 1).log h0.ne').div_const 2
        exact ⟨_, by positivity, h2.deriv ▸ h1.hasStrictDerivAt one_ne_zero⟩
      have h2 : HasStrictFDerivAt (fun u : ℂ => g u.re) (d • reCLM) (t : ℂ) :=
        HasStrictDerivAt.comp_hasStrictFDerivAt (h₂ := g) (t : ℂ) h1 reCLM.hasStrictFDerivAt
      refine ⟨_, ((ofRealCLM.hasStrictFDerivAt.comp (t : ℂ) h2).add
        ((ofRealCLM.comp imCLM).hasStrictFDerivAt.mul_const I)).cexp.neg, ?_⟩
      simp [exp_ofReal_re]
      positivity) (by
      rintro _ ⟨x, hx, rfl⟩ hx1
      refine ⟨⟨x, show -(1 / 2) < B.time hU.isPlaneFun k x by linarith [hx.1], rfl⟩, ?_⟩
      filter_upwards [((B.slab hU k).map hκ).isOpen_region.mem_nhds (hr hx)]
      rintro _ ⟨y, hy, rfl⟩
      have h1 := Complex.norm_mul_exp_arg_mul_I (-F.1 (κ y))
      rw [norm_neg, hF1 hy, ofReal_one, one_mul] at h1
      have h2 : Complex.exp (-((-F.1 (κ y)).arg * I)) = -conj (F.1 (κ y)) := by
        have h2 := congrArg conj h1
        rw [← exp_conj, map_neg] at h2
        simpa using h2
      rw [hκ.injective.extend_apply, key hy, hS]
      simp [exp_add, h2, -ofReal_add]) (by
      rintro _ ⟨x, hx, rfl⟩ t ht hxt
      rw [hκ.injective.extend_apply] at hxt
      have h1 : ‖B.sheetPlane hU k β x‖ ^ 2 = 1 + (t - 1 / 2) / 8 := by
        rw [hxt, ← hg ht.1]
        simp [norm_exp]
      have h2 := h.rOut_le_of_norm (le_of_lt hx) (by linarith [ht.2])
      rw [norm_eq (hU := hU) h2] at h1
      have h3 : B.time hU.isPlaneFun k x + 1 / 2 = t := by
        show 8 * (‖(B.base hU.isPlaneFun k x).proj.1‖ ^ 2 - 1) + 1 / 2 = t
        linarith
      have h4 : B.time hU.isPlaneFun k x + 1 / 2 ∈ Ioo 0 1 := h3.symm ▸ ht
      refine ⟨hr h4, (hS x).trans h3, ?_⟩
      rw [key h4, h3] at hxt
      have h5 : (Real.exp (g t) : ℂ) * conj (F.1 (κ x)) = Real.exp (g t) * conj (-1) := by
        rw [hxt]
        simp
      exact (starRingEnd ℂ).injective (mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') h5))
        hp
  have h2 : -Complex.exp (g (t : ℂ).re + (t : ℂ).im * I) = (-Real.exp (g t) : ℝ) := by
    simp
  rw [h2] at h1
  refine ⟨_, ⟨?_, Real.exp_pos _, ?_⟩, h1⟩ <;> rw [hg ht.1] <;> linarith [ht.1, ht.2]

omit h in
/-- **Late copies of the surface** become copies in the slices near time zero. -/
theorem number_late {F : ((B.slab hU k).map hκ).angles}
    (hF : ∀ y ∈ (B.slab hU k).region, ∃ r : ℝ, 0 < r ∧
      (B.base hU.isPlaneFun k y).proj.1 / (B.base hU.isPlaneFun k y).root = r * F.1 (κ y))
    {P l : List (Place Y.toPiece)} (hP : ∀ p ∈ P, IsLatePlace κ p) (hl : IsSeparated (P ++ l))
    (hlκ : ∀ q ∈ l, Disjoint q.zeros (range κ)) : n Y (P ++ l) =
      n Y (((B.slab hU k).map hκ).places 0 (List.replicate P.length F) ++ l) := by
  obtain ⟨β, j, h⟩ := B.exists_isEndBump hU k
  refine h.number_append hn hv hY hκ (by simp [Slab.length_places]) hP
    (fun q hq => h.exists_isPoint hκ hF hq) hl (Slab.isSeparated_places
      (List.pairwise_append.1 hl).2.1 fun q hq x hx hxS _ =>
        disjoint_left.1 (hlκ q hq) hx (image_subset_range _ _ hxS)) fun q hq =>
          (hlκ q hq).mono_right (image_subset_range _ _)

omit h hn hv hY in
variable (hU k) in
/-- The quotient of the coordinates is an angle on the slices near time zero. -/
theorem exists_angle : ∃ F : ((B.slab hU k).map hκ).angles, ∀ y ∈ (B.slab hU k).region,
    ∃ r : ℝ, 0 < r ∧
      (B.base hU.isPlaneFun k y).proj.1 / (B.base hU.isPlaneFun k y).root = r * F.1 (κ y) := by
  let b (x : B.piece hU.isPlaneFun k) := (B.base hU.isPlaneFun k x).proj.1
  let r (x : B.piece hU.isPlaneFun k) := (B.base hU.isPlaneFun k x).root
  have h0 (x) : 0 < ‖b x / r x‖ := by
    have h1 : 0 < ‖b x‖ := (Real.exp_pos _).trans (IsLabelling.base_mem x).1
    exact norm_pos_iff.2 (div_ne_zero (norm_pos_iff.1 h1) (RootSpace.root_ne_zero _))
  have h1 : (B.slab hU k).IsAngle fun x => b x / r x / ‖b x / r x‖ :=
    { contMDiffOn := fun x _ => by
        have h1 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ (fun x => (b x, r x)) x :=
          ((contMDiff_fst.comp (RootSpace.contMDiff_proj.comp contMDiff_base)).prodMk_space
            ((RootSpace.contMDiff_root (B.contMDiff_bandExtend_plane hU.isPlaneFun)).comp
              contMDiff_base)) x
        have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.1 / p.2) (b x, r x) :=
          contDiffAt_fst.mul (contDiffAt_snd.inv (RootSpace.root_ne_zero _))
        have h3 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.1 / p.2 / ‖p.1 / p.2‖) (b x, r x) :=
          h2.mul ((ofRealCLM.contDiff.contDiffAt.comp _ (h2.norm ℝ (norm_pos_iff.1 (h0 x)))).inv
            (ofReal_ne_zero.2 (h0 x).ne'))
        exact (h3.contMDiffAt.comp x h1).contMDiffWithinAt
      norm_eq_one := fun x _ => by
        rw [norm_div, norm_real, norm_norm, div_self (h0 x).ne']
      apply_smul := fun g x _ => by simp only [b, r, base_smul] }
  refine ⟨⟨_, h1.map hκ⟩, fun y _ => ⟨‖b y / r y‖, h0 y, ?_⟩⟩
  refine Eq.trans ?_ (congrArg (fun z => (‖b y / r y‖ : ℂ) * z)
    (hκ.injective.extend_apply (fun x => b x / r x / ‖b x / r x‖) 0 y)).symm
  exact (mul_div_cancel₀ _ (ofReal_ne_zero.2 (h0 y).ne')).symm

end FurtherProofs.PropertyP.BandedSurface
