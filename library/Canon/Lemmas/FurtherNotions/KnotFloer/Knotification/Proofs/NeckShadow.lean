/-
Shadows of the arcs of a link through the neck of a three-manifold.
-/
import Canon.Lemmas.FloerAnalysis.BP.SquareGlue
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.HalfNeck
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.LinkPath
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.Side

/-!
# Shadows through a neck

The shadows of the arcs of a link away from two balls stay when the balls are joined by a neck.  An
arc to the centre of one ball and one from the centre of the other become an arc through the neck,
and their shadows become a shadow of it.

## Main results

* `FurtherNotions.KnotFloer.IsNeckSide.isShadow_comp`: the arcs away from the balls.
* `FurtherNotions.KnotFloer.IsNeckSide.exists_join`: the arcs through the neck.
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

open Canon FloerAnalysis FloerAnalysis.Link FloerAnalysis.BP FurtherProofs.RibbonDiagrams

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M N : Canon.ClosedOrientedManifold 3} {l : ℕ}
  {i : N.carrier → M.carrier} {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier}
  {b : Bool → EuclideanSpace ℝ (Fin 3) → M.carrier} {a : Bool → Fin (l + 1)}
  {L : Knot.Link (𝓡 3) M.carrier (l + 1)} {L' : Knot.Link (𝓡 3) N.carrier l}
  {σ : ℝ} {A W B : Set M.carrier} {A' W' B' : Set N.carrier} {k : M.carrier → N.carrier}
  {F : ℝ × ℝ → M.carrier}

/-- A shadow run backwards. -/
theorem IsShadow.reverse {X : Type*} [TopologicalSpace X] {K A W B : Set X} {F : ℝ × ℝ → X}
    (hF : IsShadow K A W B F) : IsShadow K A W B fun p => F (1 - p.1, p.2) := by
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2 : ∀ s ∈ Ioo (0 : ℝ) 1, 1 - s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨hF.continuousOn.comp (by fun_prop) fun p hp => ⟨h1 _ hp.1, hp.2⟩,
    fun s hs => hF.start_mem _ (h1 s hs), fun s hs => hF.stop_mem _ (h1 s hs),
    fun s hs => hF.stop_mem_interior _ (h2 s hs),
    fun s hs t ht h => by linarith [hF.injOn (h1 s hs) (h1 t ht) h],
    fun t ht => by simpa using hF.right_eq t ht, fun t ht => by simpa using hF.left_eq t ht,
    fun s hs t ht => hF.mem _ (h1 s hs) t ht, fun s hs t ht => hF.notMem _ (h2 s hs) t ht⟩

/-- Half of a shadow, whose last side is free. -/
structure IsHalfShadow {X : Type*} [TopologicalSpace X] (K A W B : Set X) (F : ℝ × ℝ → X) :
    Prop where
  continuousOn : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1)
  start_mem : ∀ s ∈ Icc (0 : ℝ) 1, F (s, 0) ∈ B
  stop_mem : ∀ s ∈ Icc (0 : ℝ) 1, F (s, 1) ∈ K
  stop_mem_interior : ∀ s ∈ Ioc (0 : ℝ) 1, F (s, 1) ∈ W
  injOn : InjOn (fun s => F (s, 1)) (Icc 0 1)
  left_eq : ∀ t ∈ Icc (0 : ℝ) 1, F (0, t) = F (0, 1)
  mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F (s, t) ∈ A
  notMem : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, F (s, t) ∉ K

/-- **Two halves** with the same last side make a shadow. -/
theorem IsHalfShadow.exists_glue {X : Type*} [TopologicalSpace X] {K A W B : Set X}
    {F₁ F₂ : ℝ × ℝ → X} (h₁ : IsHalfShadow K A W B F₁) (h₂ : IsHalfShadow K A W B F₂)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, F₁ (1, t) = F₂ (1, t))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F₁ (s, 1) = F₂ (t, 1) → s = 1 ∧ t = 1) :
    ∃ F, IsShadow K A W B F ∧ (∀ s ∈ Icc (0 : ℝ) 1, F (s / 2, 1) = F₁ (s, 1)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, F (1 - s / 2, 1) = F₂ (s, 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨F, hF, hl, hr⟩ := exists_glue_squares (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    (G₂ := fun p => F₂ (1 - p.1, p.2)) h₁.continuousOn (h₂.continuousOn.comp (by fun_prop)
      fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩) (by simpa using he)
  replace hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, F (s / 2, t) = F₁ (s, t) := fun s hs t => by
    rw [hl (s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩ t]
    congr 2
    ring
  replace hr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F (1 - s / 2, t) = F₂ (s, t) :=
    fun s hs t ht => by
      rw [hr (1 - s / 2) ⟨by linarith [hs.2], by linarith [hs.1]⟩ t ht]
      congr 2
      ring
  have hcase : ∀ s ∈ Icc (0 : ℝ) 1, (∃ r ∈ Icc (0 : ℝ) 1, s = r / 2) ∨
      ∃ r ∈ Icc (0 : ℝ) 1, s = 1 - r / 2 := fun s hs => by
    rcases le_total s (1 / 2) with h | h
    · exact Or.inl ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, by ring⟩
    · exact Or.inr ⟨2 * (1 - s), ⟨by linarith [hs.2], by linarith⟩, by ring⟩
  refine ⟨F, ⟨hF, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs t ht e => ?_,
    fun t ht => ?_, fun t ht => ?_, fun s hs t ht => ?_, fun s hs t ht => ?_⟩,
    fun s hs => hl s hs 1, fun s hs => hr s hs 1 h1⟩
  · rcases hcase s hs with ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩
    exacts [hl r hr' 0 ▸ h₁.start_mem r hr', hr r hr' 0 h0 ▸ h₂.start_mem r hr']
  · rcases hcase s hs with ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩
    exacts [hl r hr' 1 ▸ h₁.stop_mem r hr', hr r hr' 1 h1 ▸ h₂.stop_mem r hr']
  · rcases hcase s (Ioo_subset_Icc_self hs) with ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩
    exacts [hl r hr' 1 ▸ h₁.stop_mem_interior r ⟨by linarith [hs.1], hr'.2⟩,
      hr r hr' 1 h1 ▸ h₂.stop_mem_interior r ⟨by linarith [hs.2], hr'.2⟩]
  · beta_reduce at e
    rcases hcase s hs with ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩ <;>
      rcases hcase t ht with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [hl r hr', hl q hq] at e
      rw [h₁.injOn hr' hq e]
    · rw [hl r hr', hr q hq 1 h1] at e
      rw [(hne r hr' q hq e).1, (hne r hr' q hq e).2]
      norm_num
    · rw [hr r hr' 1 h1, hl q hq] at e
      rw [(hne q hq r hr' e.symm).1, (hne q hq r hr' e.symm).2]
      norm_num
    · rw [hr r hr' 1 h1, hr q hq 1 h1] at e
      rw [h₂.injOn hr' hq e]
  · have h2 := hl 0 h0
    simp only [zero_div] at h2
    rw [h2, h2, h₁.left_eq t ht]
  · have h2 := hr 0 h0
    simp only [zero_div, sub_zero] at h2
    rw [h2 t ht, h2 1 h1, h₂.left_eq t ht]
  · rcases hcase s hs with ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩
    exacts [hl r hr' t ▸ h₁.mem r hr' t ht, hr r hr' t ht ▸ h₂.mem r hr' t ht]
  · rcases hcase s (Ioo_subset_Icc_self hs) with ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩
    exacts [hl r hr' t ▸ h₁.notMem r ⟨by linarith [hs.1], hr'.2⟩ t ht,
      hr r hr' t (Ico_subset_Icc_self ht) ▸ h₂.notMem r ⟨by linarith [hs.2], hr'.2⟩ t ht]

/-- The setting of the surface in a manifold with a neck: `k` is the inverse of `i` off the centres
of the balls, `B` and `B'` are the surfaces off the circles of one side. -/
structure IsNeckSurfacePair (i : N.carrier → M.carrier)
    (G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier)
    (b : Bool → EuclideanSpace ℝ (Fin 3) → M.carrier) (k : M.carrier → N.carrier)
    (B : Set M.carrier) (B' : Set N.carrier) (ρ : ℝ) : Prop where
  continuousAt : ∀ x ∉ range fun c => b c 0, ContinuousAt k x
  notMem_middle : ∀ x ∉ range fun c => b c 0, k x ∉ G '' ({0} ×ˢ univ)
  apply_inverse : ∀ x ∉ range fun c => b c 0, i (k x) = x
  inverse_apply : ∀ y ∉ G '' ({0} ×ˢ univ), k (i y) = y
  mem : ∀ x ∈ B, x ∉ (range fun c => b c 0) → k x ∈ B'
  eq_zero : ∀ j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, b j y ∈ B → y 0 = 0
  radius : ρ ∈ Ioo (0 : ℝ) 1
  neck_mem : ∀ t ∈ Ioo (-ρ) ρ, ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, v.1 0 = 0 →
    G (t, v) ∈ B'

namespace IsNeckSide

variable {ρ : ℝ} (hs : IsNeckSide i G b σ A W A' W') (h : IsLinkNeck i G b a L L')
  (hk : IsNeckSurfacePair i G b k B B' ρ)
include hs h hk

/-- **Arcs away from the balls** keep their shadows. -/
theorem isShadow_comp (hF : IsShadow L.carrier A W B F)
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F (s, t) ∉ range fun c => b c 0) :
    IsShadow L'.carrier A' W' B' (k ∘ F) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨fun p hp => (hk.continuousAt _ (hoff p.1 hp.1 p.2 hp.2)).comp_continuousWithinAt
    (hF.continuousOn p hp), fun s hs => hk.mem _ (hF.start_mem s hs) (hoff s hs 0 h0),
    fun s hs => ?_, fun s hs' => ?_, fun s hs t ht e => ?_,
    fun t ht => congrArg k (hF.left_eq t ht), fun t ht => congrArg k (hF.right_eq t ht),
    fun s hs' t ht => ?_, fun s hs t ht e => ?_⟩
  · have h2 := hoff s hs 1 h1
    exact (h.mem_carrier_iff (hk.notMem_middle _ h2)).2
      ((hk.apply_inverse _ h2).symm ▸ hF.stop_mem s hs)
  · have h2 := hoff s (Ioo_subset_Icc_self hs') 1 h1
    exact hs.mem_interior _ (hk.notMem_middle _ h2)
      ((hk.apply_inverse _ h2).symm ▸ hF.stop_mem_interior s hs')
  · exact hF.injOn hs ht ((hk.apply_inverse _ (hoff s hs 1 h1)).symm.trans
      ((congrArg i e).trans (hk.apply_inverse _ (hoff t ht 1 h1))))
  · have h2 := hoff s hs' t ht
    exact hs.mem _ (hk.notMem_middle _ h2) ((hk.apply_inverse _ h2).symm ▸ hF.mem s hs' t ht)
  · have h2 := hoff s (Ioo_subset_Icc_self hs) t (Ico_subset_Icc_self ht)
    refine hF.notMem s hs t ht (hk.apply_inverse _ h2 ▸ ?_)
    exact (h.mem_carrier_iff (hk.notMem_middle _ h2)).1 e

/-- **An arc to the centre of a ball** becomes one to the middle sphere. -/
theorem exists_half (hF : IsShadow L.carrier A W B F) {j : Bool} (hend : F (1, 1) = b j 0)
    (hoff : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F (s, t) ∉ range fun c => b c 0) :
    ∃ F', IsHalfShadow L'.carrier A' W' B' F' ∧
      (∀ s ∈ Ico (0 : ℝ) 1, F' (s, 1) = k (F (s, 1))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        v.1 = !₂[σ * √(1 - (1 - t) ^ 2), 1 - t, 0] → F' (1, t) = G (0, v) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨F', hc, htop, hleft, hright, hF'⟩ := exists_half_square h.toIsNeck hk.continuousAt
    hk.inverse_apply j hs.sq_eq hF.continuousOn (fun t ht => (hF.right_eq t ht).trans hend) hoff
    (fun s hs' t ht y hy e => by
      refine ⟨hs.nonneg j y hy (e ▸ hF.mem s (Ioo_subset_Icc_self hs') t ht), ?_, ?_⟩
      · rintro rfl
        exact hk.eq_zero j y hy (e ▸ hF.start_mem s (Ioo_subset_Icc_self hs'))
      · rw [← h.ball_mem_link j y hy, ← e]
        refine ⟨fun h2 => by_contra fun ht1 => ?_, ?_⟩
        · exact hF.notMem s hs' t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩ h2
        · rintro rfl
          exact hF.stop_mem s (Ioo_subset_Icc_self hs')) hk.radius
  have hρ : ∀ x ∈ Ioo (-ρ) ρ, x ∈ Ioo (-1 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.1, hk.radius.2], by linarith [hx.2, hk.radius.2]⟩
  have hmem : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, k (F (s, t)) ∈ A' := fun s hs' t ht =>
    hs.mem _ (hk.notMem_middle _ (hoff s hs' t ht))
      ((hk.apply_inverse _ (hoff s hs' t ht)).symm ▸ hF.mem s (Ico_subset_Icc_self hs') t ht)
  -- the end of the last path
  have hv1 : ∃ v : sphere (0 : E3) 1, v.1 = !₂[σ, 0, 0] := ⟨⟨!₂[σ, 0, 0], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, hs.sq_eq]⟩, rfl⟩
  obtain ⟨v₁, hv₁⟩ := hv1
  have hlast : F' (1, 1) = G (0, v₁) := hright 1 h1 v₁ (by simp [hv₁])
  have h01 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by simp
  have hmid : ∀ s ∈ Ico (0 : ℝ) 1, F' (s, 1) ≠ F' (1, 1) := fun s hs e =>
    hk.notMem_middle _ (hoff s hs 1 h1) ⟨(0, v₁), ⟨rfl, mem_univ _⟩, by rw [← htop s hs, e, hlast]⟩
  refine ⟨F', ⟨hc, fun s hs' => ?_, fun s hs' => ?_, fun s hs' => ?_, fun s hs' t ht e => ?_,
    fun t ht => ?_, fun s hs' t ht => ?_, fun s hs' t ht => ?_⟩, htop, hright⟩
  · have hB : ∀ s ∈ Ico (0 : ℝ) 1, k (F (s, 0)) ∈ B' := fun s hs =>
      hk.mem _ (hF.start_mem s (Ico_subset_Icc_self hs)) (hoff s hs 0 h0)
    rcases hs'.1.eq_or_lt with rfl | hs0
    · exact (hleft 0 h0).symm ▸ hB 0 ⟨le_rfl, one_pos⟩
    rcases hF' s ⟨hs0, hs'.2⟩ 0 h0 with ⟨hs1, e⟩ | ⟨x, hx, v, e, -, hv, -⟩
    · exact e.symm ▸ hB s ⟨hs0.le, hs1⟩
    · exact e.symm ▸ hk.neck_mem x hx v (hv rfl)
  · rcases hs'.2.eq_or_lt with rfl | hs1
    · rw [hlast, h.neck_mem_carrier_iff h01]
      simp [hv₁]
    · have h2 := hoff s ⟨hs'.1, hs1⟩ 1 h1
      rw [htop s ⟨hs'.1, hs1⟩, h.mem_carrier_iff (hk.notMem_middle _ h2), hk.apply_inverse _ h2]
      exact hF.stop_mem s hs'
  · rcases hs'.2.eq_or_lt with rfl | hs1
    · rw [hlast]
      refine hs.middle_mem v₁ ?_
      simp [hv₁, ← sq, hs.sq_eq]
    · have h2 := hoff s ⟨hs'.1.le, hs1⟩ 1 h1
      rw [htop s ⟨hs'.1.le, hs1⟩]
      exact hs.mem_interior _ (hk.notMem_middle _ h2)
        ((hk.apply_inverse _ h2).symm ▸ hF.stop_mem_interior s ⟨hs'.1, hs1⟩)
  · rcases hs'.2.eq_or_lt with rfl | hs1 <;> rcases ht.2.eq_or_lt with rfl | ht1
    · rfl
    · exact (hmid t ⟨ht.1, ht1⟩ e.symm).elim
    · exact (hmid s ⟨hs'.1, hs1⟩ e).elim
    · have h2 := hoff s ⟨hs'.1, hs1⟩ 1 h1
      have h3 := hoff t ⟨ht.1, ht1⟩ 1 h1
      beta_reduce at e
      rw [htop s ⟨hs'.1, hs1⟩, htop t ⟨ht.1, ht1⟩] at e
      exact hF.injOn hs' ht ((hk.apply_inverse _ h2).symm.trans
        ((congrArg i e).trans (hk.apply_inverse _ h3)))
  · rw [hleft t ht, hleft 1 h1, hF.left_eq t ht]
  · rcases hs'.1.eq_or_lt with rfl | hs0
    · exact (hleft t ht).symm ▸ hmem 0 ⟨le_rfl, one_pos⟩ t ht
    rcases hF' s ⟨hs0, hs'.2⟩ t ht with ⟨hs1, e⟩ | ⟨x, hx, v, e, hv, -⟩
    · exact e.symm ▸ hmem s ⟨hs0.le, hs1⟩ t ht
    · exact e.symm ▸ hs.neck_mem x (hρ x hx) v hv
  · rcases hF' s hs' t (Ico_subset_Icc_self ht) with ⟨hs1, e⟩ | ⟨x, hx, v, e, -, -, hv⟩
    · have h2 := hoff s ⟨hs'.1.le, hs1⟩ t (Ico_subset_Icc_self ht)
      rw [e, h.mem_carrier_iff (hk.notMem_middle _ h2), hk.apply_inverse _ h2]
      exact hF.notMem s ⟨hs'.1, hs1⟩ t ht
    · rw [e, h.neck_mem_carrier_iff (hρ x hx), hv]
      exact ht.2.ne

/-- **An arc to the centre of one ball and one from the centre of the other** make an arc through
the neck. -/
theorem exists_join {F₁ F₂ : ℝ × ℝ → M.carrier} (hF₁ : IsShadow L.carrier A W B F₁)
    (hF₂ : IsShadow L.carrier A W B F₂) {j j' : Bool} (h₁ : F₁ (1, 1) = b j 0)
    (h₂ : F₂ (0, 1) = b j' 0)
    (hoff₁ : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F₁ (s, t) ∉ range fun c => b c 0)
    (hoff₂ : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F₂ (s, t) ∉ range fun c => b c 0)
    (hdis : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F₁ (s, 1) ≠ F₂ (t, 1)) :
    ∃ F, IsShadow L'.carrier A' W' B' F ∧ (∀ s ∈ Ico (0 : ℝ) 1, F (s / 2, 1) = k (F₁ (s, 1))) ∧
      F (1, 1) = k (F₂ (1, 1)) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hoff₂' : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F₂ (1 - s, t) ∉ range fun c => b c 0 :=
    fun s hs => hoff₂ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨F₁', hF₁', ht₁, hr₁⟩ := exists_half hs h hk hF₁ h₁ hoff₁
  obtain ⟨F₂', hF₂', ht₂, hr₂⟩ :=
    exists_half hs h hk hF₂.reverse (j := j') (by simpa using h₂) hoff₂'
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v : sphere (0 : E3) 1,
      v.1 = !₂[σ * √(1 - (1 - t) ^ 2), 1 - t, 0] := fun t ht => ⟨⟨_, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have h3 : 0 ≤ 1 - (1 - t) ^ 2 := by nlinarith [ht.1, ht.2]
    simp [mul_pow, hs.sq_eq, Real.sq_sqrt h3]⟩, rfl⟩
  obtain ⟨F, hF, hl, hr⟩ := hF₁'.exists_glue hF₂' (fun t ht => by
    obtain ⟨v, hv⟩ := hv t ht
    rw [hr₁ t ht v hv, hr₂ t ht v hv]) fun s hs' t ht e => by
    obtain ⟨v, hv⟩ := hv 1 h1
    have hmid : ∀ x ∉ (range fun c => b c 0), k x ≠ G (0, v) := fun x hx e =>
      hk.notMem_middle x hx ⟨(0, v), ⟨rfl, mem_univ _⟩, e.symm⟩
    rcases hs'.2.eq_or_lt with rfl | hs1 <;> rcases ht.2.eq_or_lt with rfl | ht1
    · exact ⟨rfl, rfl⟩
    · rw [hr₁ 1 h1 v hv, ht₂ t ⟨ht.1, ht1⟩] at e
      exact (hmid _ (hoff₂' t ⟨ht.1, ht1⟩ 1 h1) e.symm).elim
    · rw [hr₂ 1 h1 v hv, ht₁ s ⟨hs'.1, hs1⟩] at e
      exact (hmid _ (hoff₁ s ⟨hs'.1, hs1⟩ 1 h1) e).elim
    · rw [ht₁ s ⟨hs'.1, hs1⟩, ht₂ t ⟨ht.1, ht1⟩] at e
      refine (hdis s hs' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_).elim
      exact (hk.apply_inverse _ (hoff₁ s ⟨hs'.1, hs1⟩ 1 h1)).symm.trans
        ((congrArg i e).trans (hk.apply_inverse _ (hoff₂' t ⟨ht.1, ht1⟩ 1 h1)))
  refine ⟨F, hF, fun s hs => (hl s (Ico_subset_Icc_self hs)).trans (ht₁ s hs), ?_⟩
  have h3 := (hr 0 (left_mem_Icc.2 zero_le_one)).trans (ht₂ 0 ⟨le_rfl, one_pos⟩)
  simpa using h3

end IsNeckSide

end FurtherNotions.KnotFloer
