/-
Smooth arcs joined into the components of a Temperley–Lieb diagram.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PictureWebs
import Canon.Lemmas.Port.Knot.SkeinRealisation.Loops
import Canon.TemperleyLieb.SmoothDiagram

/-!
# The diagram filled by a web

The proofs on flat pictures cut a crossingless diagram of a strip into smooth arcs with upright
ends, a web.  Here such arcs are run through at unit speed near their ends and joined where they run
on into one another, until they close up or end at the boundary.

## Main results

* `Published2.Links.TemperleyLieb.isEmbeddedDiagram_of_hasWeb`: a web between the chosen points of
  the edges of the square fills an official Temperley–Lieb diagram.
-/

open Set Function Filter TemperleyLieb GilmerMasbaum
open scoped ContDiff Topology

namespace Published2.Links.TemperleyLieb

/-- Smooth arcs, the arc `i` run through on `[0, ℓ i]`, which meet only where one runs on into
another; their other ends are the points of `D`. -/
private structure IsChain {I : Type} (η : ℝ) (D : Set (ℝ × ℝ)) (ℓ : I → ℝ)
    (α : I → ℝ → ℝ × ℝ) : Prop where
  /-- The arcs are not too short. -/
  length : ∀ i, η ≤ ℓ i
  /-- The arcs are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (α i)
  /-- The arcs have no stationary point. -/
  immersed : ∀ i, ∀ t ∈ Icc 0 (ℓ i), deriv (α i) t ≠ 0
  /-- The arcs without their last points are simple and disjoint. -/
  left : ∀ i j, ∀ s ∈ Ico 0 (ℓ i), ∀ t ∈ Ico 0 (ℓ j), α i s = α j t → i = j ∧ s = t
  /-- The arcs without their first points are simple and disjoint. -/
  right : ∀ i j, ∀ s ∈ Ioc 0 (ℓ i), ∀ t ∈ Ioc 0 (ℓ j), α i s = α j t → i = j ∧ s = t
  /-- An arc which ends where one starts runs on into it, at no point of `D`. -/
  joint : ∀ i j, α i (ℓ i) = α j 0 → α j 0 ∉ D ∧ ∀ τ, |τ| < η → α i (ℓ i + τ) = α j τ
  /-- An arc starts at a point of `D` or at the end of an arc. -/
  start : ∀ i, α i 0 ∈ D ∨ ∃ j, α j (ℓ j) = α i 0
  /-- An arc ends at a point of `D` or at the start of an arc. -/
  stop : ∀ i, α i (ℓ i) ∈ D ∨ ∃ j, α j 0 = α i (ℓ i)
  /-- Every point of `D` is the start or the end of an arc. -/
  ends : ∀ p ∈ D, ∃ i, α i 0 = p ∨ α i (ℓ i) = p

variable {I : Type} {η : ℝ} {D : Set (ℝ × ℝ)} {ℓ : I → ℝ} {α : I → ℝ → ℝ × ℝ}

/-- An arc which runs on into another one makes one arc with it. -/
private theorem IsChain.merge (h : IsChain η D ℓ α) (hη : 0 < η) {i j : I} (hij : i ≠ j)
    (e : α i (ℓ i) = α j 0) :
    ∃ (ℓ' : {k // k ≠ j} → ℝ) (α' : {k // k ≠ j} → ℝ → ℝ × ℝ), IsChain η D ℓ' α' ∧
      ⋃ k, α' k '' Icc 0 (ℓ' k) = ⋃ k, α k '' Icc 0 (ℓ k) := by
  classical
  obtain ⟨hD, hτ⟩ := h.joint i j e
  have hl : ∀ k, 0 < ℓ k := fun k => hη.trans_le (h.length k)
  set M : ℝ → ℝ × ℝ := fun t => if t < ℓ i then α i t else α j (t - ℓ i) with hM
  have hnear : ∀ t, |t - ℓ i| < η → α i t = α j (t - ℓ i) := fun t ht => by
    simpa using hτ (t - ℓ i) ht
  have hMc : ContDiff ℝ ∞ M := Port.contDiff_ite_lt hη (h.contDiff i)
    ((h.contDiff j).comp (contDiff_id.sub contDiff_const)) hnear
  have hM₁ : ∀ t, t ≤ ℓ i → M t = α i t := fun t ht => by
    rcases ht.lt_or_eq with ht | rfl
    · exact if_pos ht
    · simp [hM, e]
  have hM₂ : ∀ t, ℓ i - η < t → M t = α j (t - ℓ i) := fun t ht => by
    by_cases ht' : t < ℓ i
    · exact (if_pos ht').trans (hnear t (abs_lt.2 ⟨by linarith, by linarith⟩))
    · exact if_neg ht'
  let ℓ' : {k // k ≠ j} → ℝ := fun k => if k.1 = i then ℓ i + ℓ j else ℓ k
  let α' : {k // k ≠ j} → ℝ → ℝ × ℝ := fun k => if k.1 = i then M else α k
  -- the arc at the end of a new arc
  let σ : {k // k ≠ j} → I := fun k => if k.1 = i then j else k
  have hσ : ∀ k, σ k ≠ i := fun k => by
    simp only [σ]
    split_ifs with hk
    exacts [hij.symm, hk]
  have hσ' : ∀ l, l ≠ i → ∃ k, σ k = l := fun l hl => by
    by_cases hlj : l = j
    · exact ⟨⟨i, hij⟩, by simp [σ, hlj]⟩
    · exact ⟨⟨l, hlj⟩, by simp [σ, hl]⟩
  have hstart : ∀ k τ, τ < η → α' k τ = α k τ := fun k τ hτ => by
    simp only [α']
    split_ifs with hk
    · rw [hk, hM₁ τ (hτ.le.trans (h.length i))]
    · rfl
  have hstop : ∀ k τ, |τ| < η → α' k (ℓ' k + τ) = α (σ k) (ℓ (σ k) + τ) := fun k τ hτ => by
    simp only [α', ℓ', σ]
    split_ifs with hk
    · rw [hM₂ _ (by linarith [(abs_lt.1 hτ).1, hl j])]
      congr 1
      ring
    · rfl
  have hstop' : ∀ k, α' k (ℓ' k) = α (σ k) (ℓ (σ k)) := fun k => by
    simpa using hstop k 0 (by simpa using hη)
  refine ⟨ℓ', α', ?_, ?_⟩
  · refine
      { length := fun k => ?_, contDiff := fun k => ?_, immersed := fun k t ht => ?_
        left := ?_, right := ?_, joint := fun k l hkl => ?_, start := fun k => ?_
        stop := fun k => ?_, ends := fun p hp => ?_ }
    · simp only [ℓ']
      split_ifs
      exacts [by linarith [h.length i, hl j], h.length k]
    · simp only [α']
      split_ifs
      exacts [hMc, h.contDiff k]
    · simp only [α', ℓ'] at ht ⊢
      split_ifs at ht ⊢ with hk
      · rcases lt_or_ge t (ℓ i) with hti | hti
        · have : M =ᶠ[𝓝 t] α i := (eventually_lt_nhds hti).mono fun s hs => hM₁ s hs.le
          rw [this.deriv_eq]
          exact h.immersed i t ⟨ht.1, hti.le⟩
        · have : M =ᶠ[𝓝 t] fun s => α j (s - ℓ i) :=
            (eventually_gt_nhds (show ℓ i - η < t by linarith)).mono fun s hs => hM₂ s hs
          rw [this.deriv_eq, deriv_comp_sub_const]
          exact h.immersed j _ ⟨by linarith, by linarith [ht.2]⟩
      · exact h.immersed k t ht
    · have key : ∀ k, ∀ t ∈ Ico 0 (ℓ' k), ∃ l, ∃ s ∈ Ico 0 (ℓ l), α' k t = α l s ∧
          (l = k ∧ s = t ∨ l = j ∧ k.1 = i ∧ s = t - ℓ i) := fun k t ht => by
        simp only [α', ℓ'] at ht ⊢
        split_ifs at ht ⊢ with hk
        · rcases lt_or_ge t (ℓ i) with hti | hti
          · exact ⟨i, t, ⟨ht.1, hti⟩, hM₁ t hti.le, .inl ⟨hk.symm, rfl⟩⟩
          · exact ⟨j, t - ℓ i, ⟨by linarith, by linarith [ht.2]⟩, hM₂ t (by linarith),
              .inr ⟨rfl, hk, rfl⟩⟩
        · exact ⟨k, t, ht, rfl, .inl ⟨rfl, rfl⟩⟩
      intro k k' s hs t ht est
      obtain ⟨l, u, hu, e₁, c⟩ := key k s hs
      obtain ⟨l', u', hu', e₂, c'⟩ := key k' t ht
      obtain ⟨rfl, rfl⟩ := h.left l l' u hu u' hu' (e₁.symm.trans (est.trans e₂))
      rcases c with ⟨rfl, rfl⟩ | ⟨rfl, c₁, c₂⟩ <;> rcases c' with ⟨c₃, c₄⟩ | ⟨c₃, c₄, c₅⟩
      · exact ⟨Subtype.ext c₃, c₄⟩
      · exact absurd c₃ k.2
      · exact absurd c₃.symm k'.2
      · exact ⟨Subtype.ext (c₁.trans c₄.symm), by linarith⟩
    · have key : ∀ k, ∀ t ∈ Ioc 0 (ℓ' k), ∃ l, ∃ s ∈ Ioc 0 (ℓ l), α' k t = α l s ∧
          (l = k ∧ s = t ∨ l = j ∧ k.1 = i ∧ s = t - ℓ i) := fun k t ht => by
        simp only [α', ℓ'] at ht ⊢
        split_ifs at ht ⊢ with hk
        · rcases le_or_gt t (ℓ i) with hti | hti
          · exact ⟨i, t, ⟨ht.1, hti⟩, hM₁ t hti, .inl ⟨hk.symm, rfl⟩⟩
          · exact ⟨j, t - ℓ i, ⟨by linarith, by linarith [ht.2]⟩, hM₂ t (by linarith),
              .inr ⟨rfl, hk, rfl⟩⟩
        · exact ⟨k, t, ht, rfl, .inl ⟨rfl, rfl⟩⟩
      intro k k' s hs t ht est
      obtain ⟨l, u, hu, e₁, c⟩ := key k s hs
      obtain ⟨l', u', hu', e₂, c'⟩ := key k' t ht
      obtain ⟨rfl, rfl⟩ := h.right l l' u hu u' hu' (e₁.symm.trans (est.trans e₂))
      rcases c with ⟨rfl, rfl⟩ | ⟨rfl, c₁, c₂⟩ <;> rcases c' with ⟨c₃, c₄⟩ | ⟨c₃, c₄, c₅⟩
      · exact ⟨Subtype.ext c₃, c₄⟩
      · exact absurd c₃ k.2
      · exact absurd c₃.symm k'.2
      · exact ⟨Subtype.ext (c₁.trans c₄.symm), by linarith⟩
    · rw [hstop', hstart l 0 hη] at hkl
      rw [hstart l 0 hη]
      refine (h.joint _ _ hkl).imp_right fun k' τ hτ => ?_
      rw [hstop k τ hτ, hstart l τ (abs_lt.1 hτ).2]
      exact k' τ hτ
    · rw [hstart k 0 hη]
      refine (h.start k).imp_right fun ⟨l, hl'⟩ => ?_
      obtain ⟨k', rfl⟩ := hσ' l fun hli => k.2 <| by
        subst hli
        exact (h.left k j 0 ⟨le_rfl, hl _⟩ 0 ⟨le_rfl, hl _⟩ (hl'.symm.trans e)).1
      exact ⟨k', (hstop' k').trans hl'⟩
    · rw [hstop']
      refine (h.stop (σ k)).imp_right fun ⟨l, hl'⟩ => ⟨⟨l, fun hlj => hσ k ?_⟩, ?_⟩
      · subst hlj
        exact (h.right (σ k) i _ ⟨hl _, le_rfl⟩ _ ⟨hl _, le_rfl⟩ (hl'.symm.trans e.symm)).1
      · exact (hstart _ 0 hη).trans hl'
    · obtain ⟨l, rfl | rfl⟩ := h.ends p hp
      · exact ⟨⟨l, fun hlj => hD (hlj ▸ hp)⟩, .inl (hstart _ 0 hη)⟩
      · obtain ⟨k, rfl⟩ := hσ' l fun hli => hD (e ▸ hli ▸ hp)
        exact ⟨k, .inr (hstop' k)⟩
  · refine subset_antisymm (iUnion_subset fun k => ?_) (iUnion_subset fun k => ?_)
    · rintro _ ⟨t, ht, rfl⟩
      simp only [α', ℓ'] at ht ⊢
      split_ifs at ht ⊢ with hk
      · rcases le_or_gt t (ℓ i) with hti | hti
        · exact mem_iUnion.2 ⟨i, t, ⟨ht.1, hti⟩, (hM₁ t hti).symm⟩
        · exact mem_iUnion.2 ⟨j, t - ℓ i, ⟨by linarith, by linarith [ht.2]⟩,
            (hM₂ t (by linarith)).symm⟩
      · exact mem_iUnion.2 ⟨k, t, ht, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      have hi : ∀ t ∈ Icc 0 (ℓ i + ℓ j), M t ∈ ⋃ k, α' k '' Icc 0 (ℓ' k) := fun t ht =>
        mem_iUnion.2 ⟨⟨i, hij⟩, t, by simpa [ℓ'] using ht, by simp [α']⟩
      by_cases hk : k = i
      · subst hk
        rw [← hM₁ t ht.2]
        exact hi t ⟨ht.1, by linarith [ht.2, hl j]⟩
      by_cases hk' : k = j
      · subst hk'
        have := hi (ℓ i + t) ⟨by linarith [ht.1, hl i], by linarith [ht.2]⟩
        rwa [hM₂ _ (by linarith [ht.1]), add_sub_cancel_left] at this
      · exact mem_iUnion.2 ⟨⟨k, hk'⟩, t, by simpa [ℓ', hk] using ht, by simp [α', hk]⟩

/-- Arcs can be joined until none runs on into another one. -/
private theorem IsChain.exists_joined [Finite I] (h : IsChain η D ℓ α) (hη : 0 < η) :
    ∃ (J : Type) (_ : Finite J) (ℓ' : J → ℝ) (α' : J → ℝ → ℝ × ℝ), IsChain η D ℓ' α' ∧
      ⋃ k, α' k '' Icc 0 (ℓ' k) = ⋃ k, α k '' Icc 0 (ℓ k) ∧
      ∀ i j, α' i (ℓ' i) = α' j 0 → i = j := by
  induction hn : Nat.card I using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    by_cases hj : ∀ i j, α i (ℓ i) = α j 0 → i = j
    · exact ⟨I, inferInstance, ℓ, α, h, rfl, hj⟩
    push Not at hj
    obtain ⟨i, j, e, hij⟩ := hj
    obtain ⟨ℓ', α', h', hU⟩ := h.merge hη hij e
    obtain ⟨J, fJ, ℓ'', α'', h'', hU', hJ⟩ := ih _ (hn ▸ Finite.card_subtype_lt (x := j) (by simp))
      h' rfl
    exact ⟨J, fJ, ℓ'', α'', h'', hU'.trans hU, hJ⟩

/-- Joined arcs in the square are the picture of an official diagram. -/
private theorem IsChain.isEmbeddedDiagram [Finite I] {m n : ℕ} (hη : 0 < η)
    (h : IsChain η (diagramBoundary m n) ℓ α) (hj : ∀ i j, α i (ℓ i) = α j 0 → i = j)
    (hin : ∀ i, ∀ t ∈ Icc 0 (ℓ i), α i t ∉ diagramBoundary m n →
      α i t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    IsEmbeddedDiagram m n (⋃ k, α k '' Icc 0 (ℓ k)) := by
  have hl : ∀ k, 0 < ℓ k := fun k => hη.trans_le (h.length k)
  obtain ⟨a, ⟨e⟩⟩ := Finite.exists_equiv_fin {i // α i (ℓ i) ≠ α i 0}
  obtain ⟨c, ⟨f⟩⟩ := Finite.exists_equiv_fin {i // α i (ℓ i) = α i 0}
  let arc : Fin a → ℝ → ℝ × ℝ := fun i t => α (e.symm i) (ℓ (e.symm i) * t)
  let circle : Fin c → ℝ → ℝ × ℝ := fun j t => α (f.symm j) (ℓ (f.symm j) * Int.fract t)
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ℓ i * t ∈ Icc 0 (ℓ i) := fun i t ht =>
    ⟨mul_nonneg (hl i).le ht.1, mul_le_of_le_one_right (hl i).le ht.2⟩
  have hmem' : ∀ i t, ℓ i * Int.fract t ∈ Ico 0 (ℓ i) := fun i t =>
    ⟨mul_nonneg (hl i).le (Int.fract_nonneg t), mul_lt_of_lt_one_right (hl i) (Int.fract_lt_one t)⟩
  have hder : ∀ i t, deriv (fun t => α i (ℓ i * t)) t = ℓ i • deriv (α i) (ℓ i * t) := fun i t =>
    deriv_comp_mul_left _ _ _
  -- two arcs of the chain meet at their starts and ends only if they are one circle
  have hmeet : ∀ i j, ∀ s ∈ Icc 0 (ℓ i), ∀ t ∈ Icc 0 (ℓ j), α i s = α j t →
      i = j ∧ (s = t ∨ α i (ℓ i) = α i 0) := fun i j s hs t ht est => by
    rcases hs.1.eq_or_lt with rfl | s0
    · rcases ht.2.eq_or_lt with rfl | t1
      · obtain rfl := hj j i est.symm
        exact ⟨rfl, .inr est.symm⟩
      · exact (h.left i j _ ⟨le_rfl, hl i⟩ t ⟨ht.1, t1⟩ est).imp_right .inl
    · rcases ht.1.eq_or_lt with rfl | t0
      · rcases hs.2.eq_or_lt with rfl | s1
        · obtain rfl := hj i j est
          exact ⟨rfl, .inr est⟩
        · exact (h.left i j s ⟨hs.1, s1⟩ _ ⟨le_rfl, hl j⟩ est).imp_right .inl
      · exact (h.right i j s ⟨s0, hs.2⟩ t ⟨t0, ht.2⟩ est).imp_right .inl
  have hop : ∀ i, α i (ℓ i) ≠ α i 0 → ∀ t ∈ Ioo 0 (ℓ i), α i t ∉ diagramBoundary m n :=
    fun i hi t ht hD => by
      obtain ⟨k, e | e⟩ := h.ends _ hD
      · obtain ⟨rfl, e'⟩ := hmeet k i 0 ⟨le_rfl, (hl _).le⟩ t (Ioo_subset_Icc_self ht) e
        exact ht.1.ne (e'.resolve_right hi)
      · obtain ⟨rfl, e'⟩ := hmeet k i _ ⟨(hl _).le, le_rfl⟩ t (Ioo_subset_Icc_self ht) e
        exact ht.2.ne' (e'.resolve_right hi)
  have hcl : ∀ i, α i (ℓ i) = α i 0 → ∀ t ∈ Icc 0 (ℓ i), α i t ∉ diagramBoundary m n :=
    fun i hi t ht hD => by
      obtain ⟨k, e | e⟩ := h.ends _ hD
      · obtain ⟨rfl, -⟩ := hmeet k i 0 ⟨le_rfl, (hl _).le⟩ t ht e
        exact (h.joint k k hi).1 (e ▸ hD)
      · obtain ⟨rfl, -⟩ := hmeet k i _ ⟨(hl _).le, le_rfl⟩ t ht e
        exact (h.joint k k hi).1 (hi ▸ e ▸ hD)
  refine ⟨a, c, arc, circle, ⟨fun i => ⟨(h.contDiff _).comp (contDiff_const.mul contDiff_id),
    fun t ht => ?_, fun t ht => ?_⟩, fun j => ⟨?_, fun t => by simp [circle], fun t => ?_,
    fun t => ?_⟩, fun i i' s hs t ht est => ?_, fun j j' s t est => ?_, fun i j s hs t est => ?_,
    ?_⟩, ?_⟩
  · rw [hder]
    exact smul_ne_zero (hl _).ne' (h.immersed _ _ (hmem _ t ht))
  · exact hin _ _ (hmem _ t (Ioo_subset_Icc_self ht)) (hop _ (e.symm i).2 _
      ⟨mul_pos (hl _) ht.1, mul_lt_of_lt_one_right (hl _) ht.2⟩)
  · exact Port.contDiff_mul_fract (η := η) (fun x hx => by
      rw [add_comm]; exact (h.joint _ _ (f.symm j).2).2 x hx) hη (h.contDiff _)
  · have hn : circle j =ᶠ[𝓝 t] fun s => α (f.symm j) (ℓ (f.symm j) * (s - ⌊t⌋)) := by
      filter_upwards [eventually_lt_nhds (Int.lt_floor_add_one t), eventually_gt_nhds
        (show ⌊t⌋ - η / ℓ (f.symm j) < t by
          linarith [Int.floor_le t, div_pos hη (hl (f.symm j))])] with s h₁ h₂
      have := Port.mul_fract_div_eq (H := α (f.symm j)) (η := η) (hl _) (fun x hx => by
        rw [add_comm]; exact (h.joint _ _ (f.symm j).2).2 x hx) (h.length _)
        (x := ℓ (f.symm j) * (s - ⌊t⌋)) ⟨?_, ?_⟩
      · rw [← this, mul_div_cancel_left₀ _ (hl _).ne', Int.fract_sub_intCast]
      · have := mul_lt_mul_of_pos_left (show -(η / ℓ (f.symm j)) < s - ⌊t⌋ by linarith)
          (hl (f.symm j))
        rwa [mul_neg, mul_div_cancel₀ _ (hl _).ne'] at this
      · exact mul_lt_of_lt_one_right (hl _) (by linarith)
    rw [hn.deriv_eq, deriv_comp_sub_const (f := fun u => α (f.symm j) (ℓ (f.symm j) * u)), hder]
    exact smul_ne_zero (hl _).ne' (h.immersed _ _ (Ico_subset_Icc_self (hmem' _ t)))
  · exact hin _ _ (Ico_subset_Icc_self (hmem' _ t)) (hcl _ (f.symm j).2 _
      (Ico_subset_Icc_self (hmem' _ t)))
  · obtain ⟨e₁, e₂⟩ := hmeet _ _ _ (hmem _ s hs) _ (hmem _ t ht) est
    obtain rfl := e.symm.injective (Subtype.ext e₁)
    exact ⟨rfl, mul_left_cancel₀ (hl _).ne' (e₂.resolve_right (e.symm i).2)⟩
  · obtain ⟨e₁, e₂⟩ := h.left _ _ _ (hmem' _ s) _ (hmem' _ t) est
    obtain rfl := f.symm.injective (Subtype.ext e₁)
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (mul_left_cancel₀ (hl _).ne' e₂.symm)
    exact ⟨rfl, z, by linarith⟩
  · have e₁ := (hmeet _ _ _ (hmem _ s hs) _ (Ico_subset_Icc_self (hmem' _ t)) est).1
    have := (f.symm j).2
    rw [← e₁] at this
    exact (e.symm i).2 this
  · have hstart : ∀ i, α i (ℓ i) ≠ α i 0 → α i 0 ∈ diagramBoundary m n := fun i hi =>
      (h.start i).resolve_right fun ⟨k, hk⟩ => hi (hj k i hk ▸ hk)
    have hstop : ∀ i, α i (ℓ i) ≠ α i 0 → α i (ℓ i) ∈ diagramBoundary m n := fun i hi =>
      (h.stop i).resolve_right fun ⟨k, hk⟩ => hi (hj i k hk.symm ▸ hk.symm)
    refine subset_antisymm (iUnion_subset fun i => ?_) fun p hp => ?_
    · rintro _ (rfl | rfl)
      · simpa [arc] using hstart _ (e.symm i).2
      · simpa [arc] using hstop _ (e.symm i).2
    · obtain ⟨k, hk⟩ := h.ends p hp
      have hk' : α k (ℓ k) ≠ α k 0 := fun hk' => (h.joint k k hk').1 (by
        rcases hk with rfl | rfl
        exacts [hp, hk' ▸ hp])
      refine mem_iUnion.2 ⟨e ⟨k, hk'⟩, ?_⟩
      simpa [arc, eq_comm] using hk
  · refine subset_antisymm (union_subset (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_))
      (iUnion_subset fun k => ?_)
    · rintro _ ⟨t, ht, rfl⟩
      exact mem_iUnion.2 ⟨_, _, hmem _ t ht, rfl⟩
    · rintro _ ⟨t, rfl⟩
      exact mem_iUnion.2 ⟨_, _, Ico_subset_Icc_self (hmem' _ t), rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      by_cases hk : α k (ℓ k) = α k 0
      · refine .inr (mem_iUnion.2 ⟨f ⟨k, hk⟩, t / ℓ k, ?_⟩)
        have := (hl k).ne'
        rcases ht.2.eq_or_lt with rfl | h1
        · simp [circle, this, hk]
        · simp [circle, Int.fract_eq_self.2 ⟨div_nonneg ht.1 (hl k).le, (div_lt_one (hl k)).2 h1⟩,
            mul_div_cancel₀ _ this]
      · refine .inl (mem_iUnion.2 ⟨e ⟨k, hk⟩, t / ℓ k,
          ⟨div_nonneg ht.1 (hl k).le, (div_le_one (hl k)).2 ht.2⟩, ?_⟩)
        simp [arc, mul_div_cancel₀ _ (hl k).ne']


/-- An arc which starts upright can be run through at unit speed near its start. -/
private theorem exists_unitSpeed {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hup : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).1 = (γ 0).1) (h0 : startSlope γ ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧ g 0 = 0 ∧
      ∀ᶠ y in 𝓝 (0 : ℝ), γ (g y) = γ 0 + (0, SignType.sign (startSlope γ) * y) := by
  set σ : ℝ := (SignType.sign (startSlope γ) :) with hσ
  have hσσ : σ * σ = 1 := by
    rcases lt_or_gt_of_ne h0 with h | h <;> simp [hσ, h]
  set f : ℝ → ℝ := fun t => σ * ((γ t).2 - (γ 0).2)
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (hγ.snd.sub contDiff_const)
  have hd : HasDerivAt f (σ * startSlope γ) 0 :=
    ((hγ.snd.differentiable (by simp) 0).hasDerivAt.sub_const _).const_mul _
  obtain ⟨F, hF, hF', hFf⟩ := Canon.exists_increasing_of_germ
    (Eventually.of_forall fun _ => hf.contDiffAt)
    (by rw [hd.deriv, hσ, sign_mul_self]; exact abs_pos.2 h0)
  obtain ⟨g, hg, hg', hg0, -, hgF⟩ := Canon.exists_increasing_inverse hF hF' 0
  have hF0 : F 0 = 0 := by rw [hFf.self_of_nhds]; simp [f]
  rw [hF0] at hg0 hgF
  refine ⟨g, hg, hg', hg0, ?_⟩
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by
    have := hg.continuous.tendsto 0
    rwa [hg0] at this
  filter_upwards [hgF, ht.eventually hFf, ht.eventually hup] with y e₁ e₂ e₃
  refine Prod.ext (by simpa using e₃) ?_
  have e : σ * ((γ (g y)).2 - (γ 0).2) = y := e₂.symm.trans e₁
  simp only [Prod.snd_add]
  linear_combination σ * e - ((γ (g y)).2 - (γ 0).2) * hσσ

/-- An arc with upright ends can be run through at unit speed near its ends. -/
private theorem exists_unitSpeeds {γ δ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hδ : ContDiff ℝ ∞ δ)
    (hγδ : ∀ t, δ t = γ (1 - t)) (h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).1 = (γ 0).1)
    (h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), (δ t).1 = (δ 0).1) (h₁' : startSlope γ ≠ 0)
    (h₂' : startSlope δ ≠ 0) :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ (∀ t, 0 < deriv H t) ∧ H 0 = 0 ∧ H 1 = 1 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), γ (H t) = γ 0 + (0, SignType.sign (startSlope γ) * t) ∧
        γ (H (1 - t)) = δ 0 + (0, SignType.sign (startSlope δ) * t) := by
  obtain ⟨g, hg, hg', hg0, hg1⟩ := exists_unitSpeed hγ h₁ h₁'
  obtain ⟨k, hk, hk', hk0, hk1⟩ := exists_unitSpeed hδ h₂ h₂'
  have hlt : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → f 0 = 0 → ∀ᶠ t in 𝓝 (0 : ℝ), f t < 1 / 2 :=
    fun f hf h0 => (hf.continuous.tendsto 0).eventually (gt_mem_nhds (by rw [h0]; norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hlt g hg hg0).and ((hlt k hk hk0).and (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))
  obtain ⟨e₁, e₂, e₃⟩ := hball (y := ε / 2) (by
    rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; linarith)
  have hd : ∀ t, HasDerivAt (fun t => 1 - k (1 - t)) (deriv k (1 - t)) t := fun t => by
    have := ((hk.differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_id t).const_sub 1)).const_sub 1
    exact this.congr_deriv (by simp)
  obtain ⟨H, hH, hH', hl, hr⟩ := Real.exists_increasing_join (f := g)
    (g := fun t => 1 - k (1 - t)) (p := -1) (q := 1) (p' := 0) (q' := 2) (a₀ := -(ε / 2))
    (a := ε / 2) (b := 1 - ε / 2) (b₀ := 1 + ε / 2) hg.contDiffOn
    (fun t _ => hg' t) (contDiff_const.sub (hk.comp (contDiff_const.sub contDiff_id))).contDiffOn
    (fun t _ => by rw [(hd t).deriv]; exact hk' _) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by
      rw [sub_sub_cancel]; linarith)
  refine ⟨H, hH, hH', ?_, ?_, ?_⟩
  · rw [hl 0 ⟨by linarith, by linarith⟩, hg0]
  · rw [hr 1 ⟨by linarith, by linarith⟩]
    simp [hk0]
  · filter_upwards [hg1, hk1, Icc_mem_nhds (show -(ε / 2) < (0 : ℝ) by linarith)
      (show (0 : ℝ) < ε / 2 by linarith)] with t h₃ h₄ ht
    refine ⟨by rw [hl t ht, h₃], ?_⟩
    rw [hr (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, ← h₄, hγδ]
    simp


/-- The arcs of a web can be directed so that each is followed by one at its end, unless this end is
free. -/
private theorem exists_direction {Z : Type} [Finite Z] {rev mate : Z → Z} (hr : Involutive rev)
    (hm : Involutive mate) (hr' : ∀ z, rev z ≠ z) :
    ∃ O : Set Z, (∀ z, z ∈ O ↔ rev z ∉ O) ∧ ∀ z ∈ O,
      (mate (rev z) ≠ rev z → mate (rev z) ∈ O) ∧ (mate z ≠ z → mate z ∉ O) := by
  classical
  -- two copies of the web, joined at the free ends
  set μ : Z × Bool → Z × Bool := fun z => if mate z.1 = z.1 then (z.1, !z.2) else (mate z.1, z.2)
    with hμ
  have hμ₁ : ∀ z, μ (μ z) = z := fun ⟨z, b⟩ => by
    by_cases h : mate z = z
    · simp [hμ, h]
    · simp [hμ, h, Ne.symm h, hm z]
  have hμ₂ : ∀ z, μ z ≠ z := fun ⟨z, b⟩ => by
    by_cases h : mate z = z <;> simp [hμ, h]
  obtain ⟨O, hO, hsucc⟩ := exists_directions (rev := Prod.map rev (id : Bool → Bool)) (mate := μ)
    (fun z => Prod.ext (hr z.1) rfl) hμ₁ (fun z e => hr' z.1 (congrArg Prod.fst e)) hμ₂
  refine ⟨{z | (z, true) ∈ O}, fun z => hO (z, true), fun z hz => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa [hμ, h] using (hsucc _ hz).1
  · simpa [hμ, h] using (hsucc _ hz).2

/-- Between the chosen points of the edges of the square a web fills an official diagram. -/
theorem isEmbeddedDiagram_of_hasWeb {m n : ℕ} {C : Set (ℝ × ℝ)}
    (h : HasWeb (endPoints m) (endPoints n) 0 1 C) (hC : ∀ p ∈ C, p.1 ∈ Ioo (0 : ℝ) 1) :
    IsEmbeddedDiagram m n C := by
  obtain ⟨Z, fZ, γ, r, μ, h, rfl⟩ := h
  obtain ⟨O, hO, hO'⟩ := exists_direction h.rev_rev h.mate_mate h.rev_ne
  choose H hH hH' hH0 hH1 hHe using fun z => exists_unitSpeeds (h.contDiff z) (h.contDiff (r z))
    (h.rev_apply z) (h.upright z) (h.upright (r z)) (h.slope_ne_zero z) (h.slope_ne_zero (r z))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hHe)
  have hη' : 0 < min η 1 := lt_min hη one_pos
  have hmono : ∀ z, StrictMono (H z) := fun z => strictMono_of_deriv_pos (hH' z)
  have hmem : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, H z t ∈ Icc (0 : ℝ) 1 := fun z t ht =>
    ⟨hH0 z ▸ (hmono z).monotone ht.1, hH1 z ▸ (hmono z).monotone ht.2⟩
  have hIcc : ∀ z, H z '' Icc 0 1 = Icc 0 1 := fun z => by
    refine subset_antisymm (image_subset_iff.2 (hmem z)) ?_
    have := intermediate_value_Icc zero_le_one (hH z).continuous.continuousOn
    rwa [hH0, hH1] at this
  have hend : ∀ z, γ z 1 = γ (r z) 0 := fun z => (h.rev_zero z).symm
  have hends : ∀ p, p ∈ diagramBoundary m n ↔ ∃ z, μ z = z ∧ γ z 0 = p := fun p => by
    constructor
    · rintro (⟨hp, hp'⟩ | ⟨hp, hp'⟩)
      · obtain ⟨z, hz, e⟩ := h.bottom _ hp
        exact ⟨z, hz, e.trans (Prod.ext rfl hp'.symm)⟩
      · obtain ⟨z, hz, e⟩ := h.top _ hp
        exact ⟨z, hz, e.trans (Prod.ext rfl hp'.symm)⟩
    · rintro ⟨z, hz, rfl⟩
      exact (h.free z hz).imp (fun k => ⟨k.1, k.2.1⟩) fun k => ⟨k.1, k.2.1⟩
  -- arcs of the chosen directions which meet inside one of them agree
  have hmeet : ∀ z ∈ O, ∀ z' ∈ O, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      γ z (H z s) = γ z' (H z' t) → z = z' ∧ s = t := fun z hz z' hz' s hs t ht e => by
    rcases h.eq_or_eq z z' _ ⟨hH0 z ▸ hmono z hs.1, hH1 z ▸ hmono z hs.2⟩ _ (hmem z' t ht) e with
      ⟨rfl, e'⟩ | ⟨rfl, -⟩
    · exact ⟨rfl, ((hmono _).injective e').symm⟩
    · exact absurd hz' ((hO z).1 hz)
  have hchain : IsChain (min η 1) (diagramBoundary m n) (fun _ : O => 1)
      fun z t => γ z.1 (H z.1 t) :=
    { length := fun _ => min_le_right _ _
      contDiff := fun z => (h.contDiff z.1).comp (hH z.1)
      immersed := fun z t ht => by
        have := ((h.contDiff z.1).differentiable (by simp) _).hasDerivAt.scomp t
          ((hH z.1).differentiable (by simp) t).hasDerivAt
        rw [show deriv (fun t => γ z.1 (H z.1 t)) t = _ from this.deriv]
        exact smul_ne_zero (hH' z.1 t).ne' (h.immersed _ _ (hmem _ t ht))
      left := fun ⟨z, hz⟩ ⟨z', hz'⟩ s hs t ht e => by
        simp only [Subtype.mk.injEq]
        rcases hs.1.eq_or_lt with rfl | s0
        swap
        · exact hmeet z hz z' hz' s ⟨s0, hs.2⟩ t (Ico_subset_Icc_self ht) e
        rcases ht.1.eq_or_lt with rfl | t0
        swap
        · exact (hmeet z' hz' z hz t ⟨t0, ht.2⟩ _ (Ico_subset_Icc_self hs) e.symm).imp
            Eq.symm Eq.symm
        simp only [hH0] at e
        refine ⟨?_, rfl⟩
        rcases h.start_eq z z' e with e' | e'
        · exact e'.symm
        · by_contra hne
          exact (hO' z hz).2 (fun k => hne (e'.trans k).symm) (e' ▸ hz')
      right := fun ⟨z, hz⟩ ⟨z', hz'⟩ s hs t ht e => by
        simp only [Subtype.mk.injEq]
        rcases hs.2.eq_or_lt with rfl | s1
        swap
        · exact hmeet z hz z' hz' s ⟨hs.1, s1⟩ t (Ioc_subset_Icc_self ht) e
        rcases ht.2.eq_or_lt with rfl | t1
        swap
        · exact (hmeet z' hz' z hz t ⟨ht.1, t1⟩ _ (Ioc_subset_Icc_self hs) e.symm).imp
            Eq.symm Eq.symm
        simp only [hH1, hend] at e
        refine ⟨?_, rfl⟩
        rcases h.start_eq _ _ e with e' | e'
        · rw [← h.rev_rev z, ← e', h.rev_rev]
        · by_contra hne
          refine (hO z').1 hz' (e' ▸ (hO' z hz).1 fun k => hne ?_)
          rw [← h.rev_rev z, ← k, ← e', h.rev_rev]
      joint := fun ⟨z, hz⟩ ⟨z', hz'⟩ e => by
        simp only [hH0, hH1, hend] at e ⊢
        have hne : z' ≠ r z := fun k => (hO z).1 hz (k ▸ hz')
        have e' := (h.start_eq _ _ e).resolve_left hne
        subst e'
        refine ⟨fun hD => ?_, fun τ hτ => ?_⟩
        · obtain ⟨w, hw, ew⟩ := (hends _).1 hD
          have : μ (r z) = w := (h.start_eq _ _ ew).elim id fun k => k.trans hw
          exact hne (by rw [this, ← hw, ← this, h.mate_mate])
        · have hd : ∀ x : ℝ, |x| = |τ| → dist x 0 < η := fun x hx => by
            rw [dist_zero_right, Real.norm_eq_abs, hx]
            exact hτ.trans_le (min_le_left _ _)
          have e₁ := (hball (hd (-τ) (abs_neg τ)) z).2
          have e₂ := (hball (hd τ rfl) (μ (r z))).1
          rw [sub_neg_eq_add] at e₁
          rw [e₁, e₂, h.mate_apply]
          have ht := h.turn (r z) hne
          rcases lt_or_gt_of_ne (h.slope_ne_zero (r z)) with k | k
          · simp [k, pos_of_mul_neg_right ht k.le]
          · simp [k, neg_of_mul_neg_right ht k.le]
      start := fun ⟨z, hz⟩ => by
        simp only [hH0, hH1, hend]
        by_cases hμ : μ z = z
        · exact .inl ((hends _).2 ⟨z, hμ, rfl⟩)
        · refine .inr ⟨⟨r (μ z), (hO _).2 ?_⟩, ?_⟩
          · rw [h.rev_rev]
            exact (hO' z hz).2 hμ
          · simp only [h.rev_rev, h.mate_apply]
      stop := fun ⟨z, hz⟩ => by
        simp only [hH0, hH1, hend]
        by_cases hμ : μ (r z) = r z
        · exact .inl ((hends _).2 ⟨r z, hμ, rfl⟩)
        · exact .inr ⟨⟨μ (r z), (hO' z hz).1 hμ⟩, h.mate_apply _⟩
      ends := fun p hp => by
        obtain ⟨z, -, rfl⟩ := (hends p).1 hp
        simp only [hH0, hH1, hend]
        by_cases hz : z ∈ O
        · exact ⟨⟨z, hz⟩, .inl rfl⟩
        · exact ⟨⟨r z, by_contra fun k => hz ((hO z).2 k)⟩, .inr (by rw [h.rev_rev])⟩ }
  have hU : ⋃ z : O, (fun t => γ z.1 (H z.1 t)) '' Icc 0 1 = ⋃ z, γ z '' Icc 0 1 := by
    refine subset_antisymm (iUnion_subset fun z => ?_) (iUnion_subset fun z => ?_)
    · rintro _ ⟨t, ht, rfl⟩
      exact mem_iUnion.2 ⟨z.1, _, hmem _ t ht, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      have cover : ∀ w (hw : w ∈ O), ∀ u ∈ Icc (0 : ℝ) 1,
          γ w u ∈ ⋃ z : O, (fun t => γ z.1 (H z.1 t)) '' Icc 0 1 := fun w hw u hu => by
        rw [← hIcc w] at hu
        obtain ⟨s, hs, rfl⟩ := hu
        exact mem_iUnion.2 ⟨⟨w, hw⟩, s, hs, rfl⟩
      by_cases hz : z ∈ O
      · exact cover z hz t ht
      · have := cover (r z) (by_contra fun k => hz ((hO z).2 k)) (1 - t)
          ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rwa [h.rev_apply, sub_sub_cancel] at this
  have hsq : ∀ p ∈ ⋃ z, γ z '' Icc 0 1, p ∉ diagramBoundary m n →
      p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun p hp hD => by
    refine ⟨hC p hp, ?_⟩
    have start : ∀ z, γ z 0 ∉ diagramBoundary m n → (γ z 0).2 ∈ Ioo (0 : ℝ) 1 := fun z hz =>
      h.start_inner z fun k => hz ((hends _).2 ⟨z, k, rfl⟩)
    obtain ⟨z, t, ht, rfl⟩ := mem_iUnion.1 hp
    rcases ht.1.eq_or_lt with rfl | t0
    · exact start z hD
    rcases ht.2.eq_or_lt with rfl | t1
    · rw [hend] at hD ⊢
      exact start _ hD
    · exact h.inner z t ⟨t0, t1⟩
  obtain ⟨J, fJ, ℓ, α, hα, hU', hJ⟩ := hchain.exists_joined hη'
  rw [← hU, ← hU']
  refine hα.isEmbeddedDiagram hη' hJ fun i t ht => hsq _ ?_
  rw [← hU, ← hU']
  exact mem_iUnion.2 ⟨i, t, ht, rfl⟩

end Published2.Links.TemperleyLieb
