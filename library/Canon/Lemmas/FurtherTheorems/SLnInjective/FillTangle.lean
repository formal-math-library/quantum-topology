/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillLocal
import Canon.Lemmas.FurtherTheorems.SLnInjective.Plugged
import Canon.Lemmas.Tangle.FramedJunction
import Canon.Lemmas.Tangle.FramedProductIsotopy

/-!
# The picture of a framed tangle is locally a web

## Main definitions

* `FurtherTheorems.SLnInjective.ContinuesBottom`: a framed tangle whose lowest part is the picture at
  the bottom of a face.

## Main results

* `FurtherTheorems.SLnInjective.isInnerWebAt_tanglePicture`: the picture of a framed tangle is a web
  near each of its points in the open box.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a c n : ℕ} {T : FramedTangleB a c} {x : TangentPair (𝓡 3) Space} {V : Set Space}

/-- The oriented framed points of an arc of a framed tangle. -/
def arcRay (T : FramedTangleB a c) (i : Fin a) (t : ℝ) : Set (TangentPair (𝓡 3) Space) :=
  frameRay (boxCoord (T.arc i t)) (boxCoord (deriv (T.arc i) t)) (boxCoord (T.arcFrame i t))

/-- The oriented framed points of a closed component of a framed tangle. -/
def circleRay (T : FramedTangleB a c) (j : Fin c) (t : ℝ) : Set (TangentPair (𝓡 3) Space) :=
  frameRay (boxCoord (T.circle j t)) (boxCoord (deriv (T.circle j) t))
    (boxCoord (T.circleFrame j t))

/-- The picture of a framed tangle consists of those of its components. -/
theorem mem_tanglePicture_iff : x ∈ tanglePicture T ↔
    (∃ i, ∃ t ∈ Icc (0 : ℝ) 1, x ∈ arcRay T i t) ∨ ∃ j t, x ∈ circleRay T j t := by
  constructor
  · rintro ⟨p, v, f, hv, hf, b, r, hb, rfl⟩
    rcases hv with ⟨i, t, ht, k, hk, he⟩ | ⟨j, t, k, hk, he⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    · obtain rfl := T.eq_arcFrame_of_mem_framing ht hf
      exact Or.inl ⟨i, t, ht, k, b, r * k, hk, hb, by rw [map_smul, smul_smul]⟩
    · obtain rfl : f = T.circleFrame j t := T.eq_circleFrame_of_mem_framing hf rfl
      exact Or.inr ⟨j, t, k, b, r * k, hk, hb, by rw [map_smul, smul_smul]⟩
  · rintro (⟨i, t, ht, k, b, r, hk, hb, rfl⟩ | ⟨j, t, k, b, r, hk, hb, rfl⟩)
    · exact ⟨_, k • deriv (T.arc i) t, T.arcFrame i t, Or.inl ⟨i, t, ht, k, hk, rfl⟩,
        Or.inl ⟨i, t, ht, rfl⟩, b, r / k, hb,
        by rw [map_smul, smul_smul, div_mul_cancel₀ _ hk.ne']⟩
    · exact ⟨_, k • deriv (T.circle j) t, T.circleFrame j t, Or.inr ⟨j, t, k, hk, rfl⟩,
        Or.inr ⟨j, t, rfl⟩, b, r / k, hb, by rw [map_smul, smul_smul, div_mul_cancel₀ _ hk.ne']⟩

/-- A picture is a web near a point if it is a framed curve and a part with other points. -/
theorem isInnerWebAt_of_union {A A' : Set (TangentPair (𝓡 3) Space)} {γ ν : ℝ → Space} {t₀ ρ : ℝ}
    {C : Set Space} (hρ : 0 < ρ) (hγ : ContDiff ℝ ∞ γ) (hν : Continuous ν)
    (hli : ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), LinearIndependent ℝ ![deriv γ t, ν t])
    (hinj : InjOn γ (Icc (t₀ - ρ) (t₀ + ρ)))
    (hA : ∀ x, x ∈ A ↔ (∃ t ∈ Icc (t₀ - ρ) (t₀ + ρ), x ∈ frameRay (γ t) (deriv γ t) (ν t)) ∨ x ∈ A')
    (hC : IsClosed C) (hAC : ∀ x ∈ A', x.1 ∈ C) (hp : γ t₀ ∉ C) (hV : γ t₀ ∉ V) :
    IsInnerWebAt A n V (γ t₀) := by
  refine isInnerWebAt_of_curve hρ hγ hν hli hinj ?_ hV
  filter_upwards [hC.isOpen_compl.mem_nhds hp] with q hq x hx
  rw [hA]
  exact or_iff_left fun h => hq (hx ▸ hAC x h)

/-- The velocity of a curve in the coordinate space. -/
theorem deriv_boxCoord {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    deriv (fun t => boxCoord (γ t)) t = boxCoord (deriv γ t) :=
  ((boxCoord : (ℝ × ℝ × ℝ) →L[ℝ] Space).hasFDerivAt.comp_hasDerivAt t
    (hγ.differentiable (by simp) t).hasDerivAt).deriv

/-- A framing which is nowhere tangent is independent of the velocity. -/
theorem linearIndependent_boxCoord {d f : ℝ × ℝ × ℝ} (hd : d ≠ 0) (hf : ∀ r : ℝ, f ≠ r • d) :
    LinearIndependent ℝ ![boxCoord d, boxCoord f] := by
  refine (LinearIndependent.pair_iff' fun h => hd (boxCoord.map_eq_zero_iff.1 h)).2
    fun r h => hf r ?_
  exact boxCoord.injective (h.symm.trans (map_smul boxCoord r d).symm)

/-- The oriented framed points of a closed component are periodic. -/
theorem circleRay_add_int (T : FramedTangleB a c) (j : Fin c) (t : ℝ) (m : ℤ) :
    circleRay T j (t + m) = circleRay T j t := by
  have h : ∀ {f : ℝ → ℝ × ℝ × ℝ}, Function.Periodic f 1 → f (t + m) = f t := fun hf => by
    simpa using hf.int_mul m t
  rw [circleRay, circleRay, h (T.circle_periodic j), h (T.toTangleB.deriv_circle_periodic j),
    h (T.circleFrame_periodic j)]

/-- **The picture of a framed tangle is a web near each of its points in the open box.** -/
theorem isInnerWebAt_tanglePicture (hx : x ∈ tanglePicture T)
    (hbox : x.1 ∈ boxCoord '' TangleB.openBox T.width T.height) (hV : x.1 ∉ V) :
    IsInnerWebAt (tanglePicture T) n V x.1 := by
  have hA : ∀ i, IsCompact (T.arc i '' Icc 0 1) := fun i =>
    isCompact_Icc.image (T.arc_contDiff i).continuous
  have hC : ∀ j, IsCompact (range (T.circle j)) := fun j =>
    (T.circle_periodic j).compact_of_continuous one_ne_zero (T.circle_contDiff j).continuous
  rcases mem_tanglePicture_iff.1 hx with ⟨i, t, ht, h⟩ | ⟨j, t, h⟩
  · have h1 : x.1 = boxCoord (T.arc i t) := fst_of_mem_frameRay h
    rw [h1] at hbox hV ⊢
    have hbox' : T.arc i t ∈ TangleB.openBox T.width T.height := by
      obtain ⟨p, hp, h2⟩ := hbox
      rwa [← boxCoord.injective h2]
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      have hend : ∀ p ∈ TangleB.endLines T.width T.height,
          p ∉ TangleB.openBox T.width T.height := by
        rintro p ⟨-, -, -, hp⟩ ⟨-, -, -, -, h3, h4⟩
        rcases hp with hp | hp <;> linarith
      refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩ <;> rintro rfl
      exacts [hend _ (T.arc_zero_mem i) hbox', hend _ (T.arc_one_mem i) hbox']
    obtain ⟨ρ, hρ, h0, h1⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 0 ≤ t - ρ ∧ t + ρ ≤ 1 :=
      ⟨min t (1 - t), lt_min ht'.1 (by linarith [ht'.2]), by linarith [min_le_left t (1 - t)],
        by linarith [min_le_right t (1 - t)]⟩
    have hsub : Icc (t - ρ) (t + ρ) ⊆ Icc 0 1 := Icc_subset_Icc h0 h1
    refine isInnerWebAt_of_union (γ := fun t => boxCoord (T.arc i t))
      (ν := fun t => boxCoord (T.arcFrame i t))
      (A' := {x | (∃ i', ∃ r ∈ Icc (0 : ℝ) 1, ¬ (i' = i ∧ r ∈ Ioo (t - ρ) (t + ρ)) ∧
        x ∈ arcRay T i' r) ∨ ∃ j r, x ∈ circleRay T j r})
      (C := boxCoord '' ((⋃ i' ∈ {i' | i' ≠ i}, T.arc i' '' Icc 0 1) ∪
        T.arc i '' (Icc 0 1 \ Ioo (t - ρ) (t + ρ)) ∪ ⋃ j, range (T.circle j))) hρ
      (boxCoord.contDiff.comp (T.arc_contDiff i))
      (boxCoord.continuous.comp (T.arcFrame_contDiff i).continuous) (fun r hr => ?_) ?_
      (fun x => ?_) ?_ ?_ ?_ hV
    · rw [deriv_boxCoord (T.arc_contDiff i)]
      exact linearIndependent_boxCoord (T.arc_deriv_ne_zero i r (hsub hr))
        (T.arcFrame_not_tangent i r (hsub hr))
    · exact fun r hr r' hr' he =>
        (T.arc_injective i i r (hsub hr) r' (hsub hr') (boxCoord.injective he)).2
    · simp only [deriv_boxCoord (T.arc_contDiff i)]
      rw [mem_tanglePicture_iff]
      constructor
      · rintro (⟨i', r, hr, h⟩ | h)
        · by_cases h2 : i' = i ∧ r ∈ Ioo (t - ρ) (t + ρ)
          · exact Or.inl ⟨r, Ioo_subset_Icc_self h2.2, h2.1 ▸ h⟩
          · exact Or.inr (Or.inl ⟨i', r, hr, h2, h⟩)
        · exact Or.inr (Or.inr h)
      · rintro (⟨r, hr, h⟩ | ⟨i', r, hr, -, h⟩ | h)
        exacts [Or.inl ⟨i, r, hsub hr, h⟩, Or.inl ⟨i', r, hr, h⟩, Or.inr h]
    · refine boxCoord.toHomeomorph.isClosed_image.2 ((((toFinite _).isClosed_biUnion fun i' _ =>
        (hA i').isClosed).union ((isCompact_Icc.diff isOpen_Ioo).image
          (T.arc_contDiff i).continuous).isClosed).union (isClosed_iUnion_of_finite fun j =>
            (hC j).isClosed))
    · rintro x (⟨i', r, hr, h2, h⟩ | ⟨j, r, h⟩)
      · rw [fst_of_mem_frameRay h]
        refine mem_image_of_mem _ (Or.inl ?_)
        by_cases h3 : i' = i
        · subst h3
          exact Or.inr ⟨r, ⟨hr, fun h4 => h2 ⟨rfl, h4⟩⟩, rfl⟩
        · exact Or.inl (mem_biUnion (show i' ∈ {i' | i' ≠ i} from h3) ⟨r, hr, rfl⟩)
      · rw [fst_of_mem_frameRay h]
        exact mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨j, r, rfl⟩))
    · rintro ⟨p, hp, h2⟩
      obtain rfl := boxCoord.injective h2
      rcases hp with (hp | ⟨r, hr, hp⟩) | hp
      · obtain ⟨i', hi, r, hr, hp⟩ := mem_iUnion₂.1 hp
        exact hi (T.arc_injective i' i r hr t ht hp).1
      · obtain rfl := (T.arc_injective i i r hr.1 t ht hp).2
        exact hr.2 ⟨by linarith, by linarith⟩
      · obtain ⟨j, r, hp⟩ := mem_iUnion.1 hp
        exact T.arc_ne_circle i j t ht r hp.symm
  · have h1 : x.1 = boxCoord (T.circle j t) := fst_of_mem_frameRay h
    rw [h1] at hV ⊢
    refine isInnerWebAt_of_union (γ := fun t => boxCoord (T.circle j t))
      (ν := fun t => boxCoord (T.circleFrame j t)) (ρ := 1 / 4)
      (A' := {x | (∃ i, ∃ r ∈ Icc (0 : ℝ) 1, x ∈ arcRay T i r) ∨
        (∃ j' ≠ j, ∃ r, x ∈ circleRay T j' r) ∨
          ∃ r ∈ Icc (t + 1 / 4) (t + 3 / 4), x ∈ circleRay T j r})
      (C := boxCoord '' ((⋃ i, T.arc i '' Icc 0 1) ∪ (⋃ j' ∈ {j' | j' ≠ j}, range (T.circle j')) ∪
        T.circle j '' Icc (t + 1 / 4) (t + 3 / 4))) (by norm_num)
      (boxCoord.contDiff.comp (T.circle_contDiff j))
      (boxCoord.continuous.comp (T.circleFrame_contDiff j).continuous) (fun r _ => ?_) ?_
      (fun x => ?_) ?_ ?_ ?_ hV
    · rw [deriv_boxCoord (T.circle_contDiff j)]
      exact linearIndependent_boxCoord (T.circle_deriv_ne_zero j r) (T.circleFrame_not_tangent j r)
    · intro r hr r' hr' he
      obtain ⟨-, k, hk⟩ := T.circle_eq_imp (boxCoord.injective he)
      have h2 : (k : ℝ) < 1 := by linarith [hr.2, hr'.1]
      have h3 : (-1 : ℝ) < k := by linarith [hr.1, hr'.2]
      have h4 : k = 0 := by
        have h5 : k < 1 := by exact_mod_cast h2
        have h6 : -1 < k := by exact_mod_cast h3
        omega
      rw [h4, Int.cast_zero] at hk
      linarith
    · simp only [deriv_boxCoord (T.circle_contDiff j)]
      rw [mem_tanglePicture_iff]
      constructor
      · rintro (⟨i, r, hr, h⟩ | ⟨j', r, h⟩)
        · exact Or.inr (Or.inl ⟨i, r, hr, h⟩)
        by_cases h2 : j' = j
        · subst h2
          set m := ⌊r - (t - 1 / 4)⌋
          have h3 : x ∈ circleRay T j' (r - m) := by
            rwa [← circleRay_add_int T j' (r - m) m, sub_add_cancel]
          have h4 := Int.floor_le (r - (t - 1 / 4))
          have h5 := Int.lt_floor_add_one (r - (t - 1 / 4))
          rcases le_total (r - m) (t + 1 / 4) with h6 | h6
          · exact Or.inl ⟨r - m, ⟨by linarith, h6⟩, h3⟩
          · exact Or.inr (Or.inr (Or.inr ⟨r - m, ⟨h6, by linarith⟩, h3⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨j', h2, r, h⟩))
      · rintro (⟨r, -, h⟩ | ⟨i, r, hr, h⟩ | ⟨j', -, r, h⟩ | ⟨r, -, h⟩)
        exacts [Or.inr ⟨j, r, h⟩, Or.inl ⟨i, r, hr, h⟩, Or.inr ⟨j', r, h⟩, Or.inr ⟨j, r, h⟩]
    · refine boxCoord.toHomeomorph.isClosed_image.2 (((isClosed_iUnion_of_finite fun i =>
        (hA i).isClosed).union ((toFinite _).isClosed_biUnion fun j' _ => (hC j').isClosed)).union
          (isCompact_Icc.image (T.circle_contDiff j).continuous).isClosed)
    · rintro x (⟨i, r, hr, h⟩ | ⟨j', hj, r, h⟩ | ⟨r, hr, h⟩) <;> rw [fst_of_mem_frameRay h] <;>
        refine mem_image_of_mem _ ?_
      · exact Or.inl (Or.inl (mem_iUnion.2 ⟨i, r, hr, rfl⟩))
      · exact Or.inl (Or.inr (mem_biUnion (show j' ∈ {j' | j' ≠ j} from hj) ⟨r, rfl⟩))
      · exact Or.inr ⟨r, hr, rfl⟩
    · rintro ⟨p, hp, h2⟩
      obtain rfl := boxCoord.injective h2
      rcases hp with (hp | hp) | ⟨r, hr, hp⟩
      · obtain ⟨i, r, hr, hp⟩ := mem_iUnion.1 hp
        exact T.arc_ne_circle i j r hr t hp
      · obtain ⟨j', hj, r, hp⟩ := mem_iUnion₂.1 hp
        exact hj (T.circle_eq_imp hp).1
      · obtain ⟨-, k, hk⟩ := T.circle_eq_imp hp
        have h2 : (k : ℝ) < 1 := by linarith [hr.2]
        have h3 : (0 : ℝ) < k := by linarith [hr.1]
        have h5 : k < 1 := by exact_mod_cast h2
        have h6 : 0 < k := by exact_mod_cast h3
        omega

/-- The framed tangle `T` *continues the bottom* of a face with the directions `w` of the strands at
the ports and the vertices `v`: up to the height `1/16` it consists of the strands of the picture at
the bottom, from the distance `1/8` from the edges on. -/
def ContinuesBottom (n : ℕ) (w : Fin 3 → List Bool) (v : List Bool) (T : FramedTangleB a c) :
    Prop :=
  ∀ x : TangentPair (𝓡 3) Space, x.1 0 < 1 / 16 → (x ∈ tanglePicture T ↔ 0 ≤ x.1 0 ∧
    (⟨!₂[x.1 0 + 1 / 8, x.1 1 + 3, x.1 2], x.2⟩ : TangentPair (𝓡 3) Space) ∈ bottomPicture n w v)

end FurtherTheorems.SLnInjective
