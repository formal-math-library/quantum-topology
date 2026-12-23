import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.SideBySide
import Canon.Models.TangleStacking.JuxtapositionExists
import Canon.Models.TangleStacking.JuxtapositionUnique

/-!
# Braids side by side and the tensor product of ribbon tangles

Strands in a box are thickened to flat ribbons that face the front. The ribbon tangle over two
families of strands put side by side is the juxtaposition of the ribbon tangles over the two
families. The strands of every braid word can be thickened in this way.
-/

noncomputable section

open Set Function Canon Canon.BraidWord
open Real (smoothTransition)
open scoped ContDiff unitInterval

namespace Published3.Links

universe w

variable {Lab : Type w} {m n : ℕ}

/-- `P` consists of smooth strands that run from position `τ p` at the bottom to position `p` at
the top, and flat ribbons of width `1 / 2` along them are disjoint.  The parameter is the height, so
the third coordinates of the strands are not used. -/
structure IsFlatBraid (τ : Equiv.Perm (Fin m)) (P : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Prop where
  smooth : ∀ p, ContDiff ℝ ∞ (P p)
  bottom : ∀ p, P p 0 0 = (τ p : ℝ) + 1 ∧ P p 0 1 = 0
  top : ∀ p, P p 1 0 = (p : ℝ) + 1 ∧ P p 1 1 = 0
  apart : ∀ z ∈ Icc (0 : ℝ) 1, ∀ p q, p ≠ q → P p z 1 = P q z 1 → 1 / 2 < |P p z 0 - P q z 0|

namespace FlatBraid

theorem one_le_abs_sub {p q : Fin m} (h : p ≠ q) : (1 : ℝ) ≤ |(p : ℝ) - q| := by
  have h' : (p : ℤ) - q ≠ 0 := fun e => h (Fin.ext (by omega))
  exact_mod_cast Int.one_le_abs h'

theorem strandXY_apart (w : BraidWord m) {p q : Fin m} {u : ℝ} (hne : p ≠ q)
    (hy : strandY w p u = strandY w q u) : 1 ≤ |strandX w p u - strandX w q u| := by
  induction w generalizing p q u with
  | nil => simpa [strandX] using one_le_abs_sub hne
  | cons l w ih =>
    set τ := Equiv.swap (BraidGroup.left l.1) (BraidGroup.right l.1) with hτ
    by_cases h₁ : 1 ≤ u
    · simp only [strandX, strandY, smoothTransition.one_of_one_le h₁,
        layerBump_outside (Or.inr h₁), sub_self, zero_div, mul_zero, add_zero] at hy ⊢
      exact ih (τ.injective.ne hne) hy
    by_cases h₀ : u ≤ 0
    · rw [strandX_above _ _ h₀, strandX_above _ _ h₀]
      simpa using one_le_abs_sub hne
    simp only [not_le] at h₀ h₁
    have hB := layerBump_pos h₀ h₁
    simp only [strandX, strandY, strandX_above w _ (by linarith : u - 1 ≤ 0),
      strandY_above w _ (by linarith : u - 1 ≤ 0), zero_add, ← hτ] at hy ⊢
    set a := BraidGroup.left l.1 with ha
    set b := BraidGroup.right l.1 with hb
    have hba : b ≠ a := fun h => by
      have := congrArg Fin.val h
      simp [ha, hb, BraidGroup.left, BraidGroup.right] at this
    have side : ∀ r : Fin m, r = a ∨ r = b ∨ r ≠ a ∧ r ≠ b := fun r => by tauto
    rcases side p with rfl | rfl | ⟨hpa, hpb⟩ <;> rcases side q with rfl | rfl | ⟨hqa, hqb⟩
    · exact absurd rfl hne
    · exfalso; by_cases hl : l.2 = true <;> simp [hl, hba] at hy <;> linarith
    · exfalso; by_cases hl : l.2 = true <;> simp [hl, hqa, hqb] at hy <;> linarith
    · exfalso; by_cases hl : l.2 = true <;> simp [hl, hba] at hy <;> linarith
    · exact absurd rfl hne
    · exfalso; by_cases hl : l.2 = true <;> simp [hl, hba, hqa, hqb] at hy <;> linarith
    · exfalso; by_cases hl : l.2 = true <;> simp [hl, hpa, hpb] at hy <;> linarith
    · exfalso; by_cases hl : l.2 = true <;> simp [hl, hba, hpa, hpb] at hy <;> linarith
    · simpa [hτ, Equiv.swap_apply_of_ne_of_ne hpa hpb, Equiv.swap_apply_of_ne_of_ne hqa hqb]
        using one_le_abs_sub hne

end FlatBraid

open FlatBraid

/-- The strands of a braid word are smooth and stay far enough apart for flat ribbons. -/
theorem isFlatBraid_strand (w : BraidWord m) :
    IsFlatBraid (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ (strand w) where
  smooth := contDiff_strand w
  bottom p := by simp [(strand_ends w p).2]
  top p := by simp [(strand_ends w p).1]
  apart z _ p q hne h :=
    lt_of_lt_of_le (by norm_num) (strandXY_apart w hne (by simpa [strand] using h))

namespace FlatBraid

/-- The height on the strand that is seen at height `t` of the ribbon: constant near the two
levels. -/
def wait (t : ℝ) : ℝ := smoothTransition (3 * t - 1)

theorem wait_mem (t : ℝ) : wait t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem wait_low {t : ℝ} (h : t ≤ 1 / 3) : wait t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem wait_high {t : ℝ} (h : 2 / 3 ≤ t) : wait t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem contDiff_wait : ContDiff ℝ ∞ wait :=
  smoothTransition.contDiff.comp (by fun_prop)

/-- The flat ribbon along the strand `c`, as a map of the plane. -/
def ribbon (c : ℝ → EuclideanSpace ℝ (Fin 3)) (x : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (c (wait x.1) 0 - 1 + (x.2 - 1 / 2) / 2, c (wait x.1) 1, x.1)

theorem contDiff_ribbon {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (ribbon c) := by
  have h (j : Fin 3) : ContDiff ℝ ∞ fun x : ℝ × ℝ => c (wait x.1) j :=
    (contDiff_euclidean.1 hc j).comp (contDiff_wait.comp contDiff_fst)
  exact (((h 0).sub contDiff_const).add ((contDiff_snd.sub contDiff_const).div_const 2)).prodMk
    ((h 1).prodMk contDiff_fst)

theorem fderiv_ribbon_injective {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (x : ℝ × ℝ) : Injective (fderiv ℝ (ribbon c) x) := by
  let r : ℝ × ℝ × ℝ → ℝ × ℝ := fun y => (y.2.2, 2 * (y.1 - c (wait y.2.2) 0 + 1) + 1 / 2)
  have hr : Differentiable ℝ r := by
    have h : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => c (wait y.2.2) 0 :=
      (contDiff_euclidean.1 hc 0).comp (contDiff_wait.comp (contDiff_snd.comp contDiff_snd))
    have h' := h.differentiable (by simp)
    fun_prop
  have hg := (contDiff_ribbon hc).differentiable (by simp)
  have e : r ∘ ribbon c = id := by
    funext y
    refine Prod.ext rfl ?_
    simp only [r, ribbon, comp_apply, id_eq]
    ring
  have h := fderiv_comp x (hr _) (hg x)
  rw [e, fderiv_id] at h
  exact LeftInverse.injective fun v => (DFunLike.congr_fun h v).symm

/-- The flat ribbons along the strands `P`. -/
def ribbons (P : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) :
    (Fin m × I × I) ⊕ (Fin 0 × Circle × I) → ℝ × ℝ × ℝ :=
  Sum.elim (fun x => ribbon (P x.1) (x.2.1, x.2.2)) fun x => x.1.elim0

variable {τ : Equiv.Perm (Fin m)} {P : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}

theorem continuous_ribbons (h : IsFlatBraid τ P) : Continuous (ribbons P) := by
  refine continuous_sumElim.2 ⟨continuous_prod_of_discrete_left.2 fun k => ?_,
    (Topology.IsEmbedding.of_subsingleton _).continuous⟩
  exact (contDiff_ribbon (h.smooth k)).continuous.comp (by fun_prop)

theorem ribbons_injective (h : IsFlatBraid τ P) : Injective (ribbons P) := by
  rintro (⟨p, t, s⟩ | ⟨j, -⟩) (⟨q, t', s'⟩ | ⟨j', -⟩) e
  · simp only [ribbons, Sum.elim_inl, ribbon, Prod.mk.injEq] at e
    obtain ⟨e₀, e₁, e₂⟩ := e
    obtain rfl : t = t' := Subtype.ext e₂
    have hs := s.2
    have hs' := s'.2
    rw [mem_Icc] at hs hs'
    obtain rfl : p = q := by
      by_contra hne
      have := h.apart _ (wait_mem t) p q hne e₁
      rw [lt_abs] at this
      rcases this with this | this <;> linarith
    obtain rfl : s = s' := Subtype.ext (by linarith)
    rfl
  all_goals first | exact j.elim0 | exact j'.elim0

theorem ribbon_low (h : IsFlatBraid τ P) (p : Fin m) {t : ℝ} (ht : t ≤ 1 / 3) (s : I) :
    ribbon (P p) (t, s) = ribbonEnd (τ p) true t s := by
  simp [ribbon, ribbonEnd, wait_low ht, (h.bottom p).1, (h.bottom p).2]

theorem ribbon_high (h : IsFlatBraid τ P) (p : Fin m) {t : ℝ} (ht : 2 / 3 ≤ t) (s : I) :
    ribbon (P p) (t, s) = ribbonEnd p true t s := by
  simp [ribbon, ribbonEnd, wait_high ht, (h.top p).1, (h.top p).2]

/-- The slots of the ends: strand `p` starts at the bottom slot `τ p` and ends at the top
slot `p`. -/
def slots (τ : Equiv.Perm (Fin m)) (c d : Fin m → Lab × Bool) :
    Fin m × Bool ≃ Fin (List.ofFn c).length ⊕ Fin (List.ofFn d).length :=
  ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)).trans
    (Equiv.sumCongr (τ.trans (finCongr List.length_ofFn.symm)) (finCongr List.length_ofFn.symm))

end FlatBraid

/-- The ribbon tangle of flat upward ribbons along the strands `P`, the strand `p` coloured
`c p`. -/
def thicken {τ : Equiv.Perm (Fin m)} {P : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsFlatBraid τ P) (c : Fin m → Lab) : RibbonTangle Lab where
  source := List.ofFn fun k => (c (τ.symm k), true)
  target := List.ofFn fun k => (c k, true)
  bands := m
  annuli := 0
  toFun := ⟨ribbons P, continuous_ribbons h⟩
  isEmbedding := ((continuous_ribbons h).isClosedEmbedding (ribbons_injective h)).isEmbedding
  smooth_band b := ⟨ribbon (P b), contDiff_ribbon (h.smooth b), fun _ _ => rfl,
    fun _ _ => fderiv_ribbon_injective (h.smooth b) _⟩
  smooth_annulus j := j.elim0
  label := Sum.elim c fun j => j.elim0
  slot := slots τ _ _
  slot_spec b e := by
    cases e
    · exact ⟨by simp, fun s => ribbon_low h b (by norm_num) s⟩
    · exact ⟨by simp, fun s => ribbon_high h b (by norm_num) s⟩
  mem_Icc x := by
    rcases x with ⟨b, t, s⟩ | ⟨j, -⟩
    · exact t.2
    · exact j.elim0
  mem_Ioo x := by
    rcases x with ⟨b, t, s⟩ | ⟨j, -⟩
    · rcases eq_or_ne t 0 with rfl | h₀
      · exact .inr ⟨b, false, s, rfl⟩
      rcases eq_or_ne t 1 with rfl | h₁
      · exact .inr ⟨b, true, s, rfl⟩
      exact .inl ⟨lt_of_le_of_ne t.2.1 fun e => h₀ (Subtype.ext e.symm),
        lt_of_le_of_ne t.2.2 fun e => h₁ (Subtype.ext e)⟩
    · exact j.elim0
  straight := by
    refine ⟨1 / 3, by norm_num, fun b e t s ht => ?_, fun x hx => ?_⟩
    · have h₀ := t.2.1
      have h₁ := t.2.2
      cases e
      · have e₀ : |(t : ℝ) - 0| = t := by rw [sub_zero, abs_of_nonneg h₀]
        replace ht : |(t : ℝ) - 0| < 1 / 3 := ht
        rw [e₀] at ht
        exact (ribbon_low h b ht.le s).trans (congrArg (ribbonEnd (τ b) true · s) e₀.symm)
      · have e₀ : 1 - |(t : ℝ) - 1| = t := by rw [abs_of_nonpos (by linarith)]; ring
        replace ht : |(t : ℝ) - 1| < 1 / 3 := ht
        exact (ribbon_high h b (by linarith) s).trans
          (congrArg (ribbonEnd b true · s) e₀.symm)
    · rcases x with ⟨b, t, s⟩ | ⟨j, -⟩
      · have h₀ := t.2.1
        have h₁ := t.2.2
        rcases hx with hx | hx
        · refine ⟨b, false, t, s, ?_, rfl⟩
          change |(t : ℝ) - 0| < 1 / 3
          rw [sub_zero, abs_of_nonneg h₀]
          exact hx
        · refine ⟨b, true, t, s, ?_, rfl⟩
          change |(t : ℝ) - 1| < 1 / 3
          rw [abs_of_nonpos (by linarith)]
          have : 1 - 1 / 3 < (t : ℝ) := hx
          linarith
      · exact j.elim0

/-- The coloured forward paths of a thickened family of strands. -/
theorem FlatBraid.flags_thicken {τ : Equiv.Perm (Fin m)} {P : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsFlatBraid τ P) (c : Fin m → Lab) :
    ⋃ k, (thicken h c).flagsOf k = {q | ∃ (p : Fin m) (t s : C(I, I)), Monotone t ∧ Monotone s ∧
      q = (fun u => ribbon (P p) (t u, s u), c p)} := by
  ext q
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨p | j, γ, hγ, rfl⟩
    · obtain ⟨t, s, ht, hs, rfl⟩ := hγ
      exact ⟨p, t, s, ht, hs, rfl⟩
    · exact j.elim0
  · rintro ⟨p, t, s, ht, hs, rfl⟩
    exact ⟨.inl p, _, ⟨t, s, ht, hs, rfl⟩, rfl⟩

variable {τ₁ : Equiv.Perm (Fin m)} {τ₂ : Equiv.Perm (Fin n)}
  {P : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)} {Q : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Narrow families of strands put side by side can be thickened together. -/
theorem isFlatBraid_sideBySide (hP : IsFlatBraid τ₁ P) (hQ : IsFlatBraid τ₂ Q) (nP : IsNarrow P)
    (nQ : IsNarrow Q) :
    IsFlatBraid (finSumFinEquiv.permCongr (τ₁.sumCongr τ₂)) (sideBySide P Q) where
  smooth p := by
    refine p.addCases (fun p => ?_) fun q => ?_
    · simpa [sideBySide] using hP.smooth p
    · simpa [sideBySide] using (hQ.smooth q).add contDiff_const
  bottom p := by
    refine p.addCases (fun p => ?_) fun q => ?_
    · simp [sideBySide, hP.bottom p, Equiv.permCongr_apply]
    · simp [sideBySide, hQ.bottom q, Equiv.permCongr_apply]
      ring
  top p := by
    refine p.addCases (fun p => ?_) fun q => ?_
    · simp [sideBySide, hP.top p]
    · simp [sideBySide, hQ.top q]
      ring
  apart z hz p q := by
    have far (p : Fin m) (q : Fin n) : 1 / 2 < |P p z 0 - (Q q z 0 + m)| := by
      have h₁ := (nP p z hz).2
      have h₂ := (nQ q z hz).1
      rw [lt_abs]
      exact .inr (by linarith)
    refine p.addCases (fun p => ?_) (fun p => ?_) <;> refine q.addCases (fun q => ?_) fun q => ?_
    · intro hne e
      simp only [sideBySide, Fin.append_left] at e ⊢
      exact hP.apart z hz p q (fun h => hne (by rw [h])) e
    · intro _ _
      simpa [sideBySide] using far p q
    · intro _ _
      rw [abs_sub_comm]
      simpa [sideBySide] using far q p
    · intro hne e
      simp only [sideBySide, Fin.append_right] at e ⊢
      simpa using hQ.apart z hz p q (fun h => hne (by rw [h])) (by simpa using e)

theorem FlatBraid.juxtaposition_thicken (hP : IsFlatBraid τ₁ P) (hQ : IsFlatBraid τ₂ Q)
    (nP : IsNarrow P) (nQ : IsNarrow Q) {ρ : Equiv.Perm (Fin (m + n))}
    (h : IsFlatBraid ρ (sideBySide P Q)) (c : Fin m → Lab) (d : Fin n → Lab) :
    (thicken hP c).IsJuxtaposition (thicken hQ d) (thicken h (Fin.append c d)) := by
  refine ⟨Prod.fst, fun x => x.1 + m, .const _ (m - 1 / 2), contDiff_fst,
    contDiff_fst.add contDiff_const, fun p => ?_, fun p => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · simp [fderiv_fst]
  · simp [fderiv_add_const, fderiv_fst]
  · rcases x with ⟨p, t, s⟩ | ⟨j, -⟩
    · have h₁ := (nP p _ (wait_mem t)).2
      have h₂ := s.2.2
      change P p (wait t) 0 - 1 + ((s : ℝ) - 1 / 2) / 2 < m - 1 / 2
      linarith
    · exact j.elim0
  · rcases x with ⟨p, t, s⟩ | ⟨j, -⟩
    · have h₁ := (nQ p _ (wait_mem t)).1
      have h₂ := s.2.1
      change m - 1 / 2 < Q p (wait t) 0 - 1 + ((s : ℝ) - 1 / 2) / 2 + m
      linarith
    · exact j.elim0
  · have e : ⋃ k, (thicken h (Fin.append c d)).flagsOf k =
        (RibbonTangle.flagMap (fun p => (p.1, p.2.1, p.2.2)) '' ⋃ k, (thicken hP c).flagsOf k) ∪
        RibbonTangle.flagMap (fun p => (p.1 + m, p.2.1, p.2.2)) ''
          ⋃ k, (thicken hQ d).flagsOf k := by
      simp only [flags_thicken]
      ext q
      constructor
      · rintro ⟨p, t, s, ht, hs, rfl⟩
        refine p.addCases (fun p => ?_) fun p => ?_
        · refine .inl ⟨_, ⟨p, t, s, ht, hs, rfl⟩, ?_⟩
          simp [RibbonTangle.flagMap, sideBySide, ribbon, comp_def]
        · refine .inr ⟨_, ⟨p, t, s, ht, hs, rfl⟩, ?_⟩
          simp [RibbonTangle.flagMap, sideBySide, ribbon, comp_def]
          funext u
          simp
          ring
      · rintro (⟨_, ⟨p, t, s, ht, hs, rfl⟩, rfl⟩ | ⟨_, ⟨p, t, s, ht, hs, rfl⟩, rfl⟩)
        · refine ⟨p.castAdd n, t, s, ht, hs, ?_⟩
          simp [RibbonTangle.flagMap, sideBySide, ribbon, comp_def]
        · refine ⟨p.natAdd m, t, s, ht, hs, ?_⟩
          simp [RibbonTangle.flagMap, sideBySide, ribbon, comp_def]
          funext u
          simp
          ring
    exact TangleStacking.isAssembledFrom_of_subset' e.ge e.le

/-- The ribbon tangle along strands put side by side is the juxtaposition of the ribbon tangles
along the two families of strands, and every juxtaposition of these, with the ends in the same
order, is isotopic to it. -/
theorem isJuxtaposition_sideBySide (hP : IsFlatBraid τ₁ P) (hQ : IsFlatBraid τ₂ Q)
    (nP : IsNarrow P) (nQ : IsNarrow Q) (c : Fin m → Lab) (d : Fin n → Lab) :
    (thicken hP c).IsJuxtaposition (thicken hQ d)
        (thicken (isFlatBraid_sideBySide hP hQ nP nQ) (Fin.append c d)) ∧
      ∀ T : RibbonTangle Lab, T.source = (thicken hP c).source ++ (thicken hQ d).source →
        T.target = (thicken hP c).target ++ (thicken hQ d).target →
        (thicken hP c).IsJuxtaposition (thicken hQ d) T →
        T.Isotopic (thicken (isFlatBraid_sideBySide hP hQ nP nQ) (Fin.append c d)) := by
  have h := juxtaposition_thicken hP hQ nP nQ (isFlatBraid_sideBySide hP hQ nP nQ) c d
  refine ⟨h, fun T hs ht hT =>
    TangleStacking.IsJuxtaposition.isotopic hs ht ?_ ?_ hT h⟩ <;>
  · refine (congrArg List.ofFn (funext fun k => ?_)).trans (List.ofFn_fin_append _ _)
    refine k.addCases (fun k => ?_) fun k => ?_ <;> simp [Equiv.permCongr_def]

/-- For two braid words: the ribbon tangle along the geometric braids put side by side is the
juxtaposition of the ribbon tangles along the two braids. -/
theorem isJuxtaposition_strand (v : BraidWord m) (w : BraidWord n) (c : Fin m → Lab)
    (d : Fin n → Lab) :
    (thicken (isFlatBraid_strand v) c).IsJuxtaposition (thicken (isFlatBraid_strand w) d)
      (thicken (isFlatBraid_sideBySide (isFlatBraid_strand v) (isFlatBraid_strand w)
        (isNarrow_strand v) (isNarrow_strand w)) (Fin.append c d)) :=
  (isJuxtaposition_sideBySide _ _ (isNarrow_strand v) (isNarrow_strand w) c d).1

end Published3.Links
