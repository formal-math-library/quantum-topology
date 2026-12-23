/-
Maps to the circle which are dual to a surface before and after a crosswise gluing.
-/
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Ray

/-!
# Common duals of the copies of the surface

A three-manifold is cut along two copies of a surface and glued again crosswise.  There is a map to
the circle that is constant near the middles of the collars and dual to one of the copies in the old
manifold and in the new one.

## Main result

* `FurtherProofs.InstantonKnot.Join.IsCrossing.exists_dual`
-/

open scoped Manifold ContDiff
open Set Topology Manifold Function
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

section Along

variable {S Y : Type} {u : (S ⊕ S) × ℝ → Y}

/-- A function of the height in one of the two collars. -/
private def along (u : (S ⊕ S) × ℝ → Y) (b : Bool) (φ : ℝ → ℂ) : Y → ℂ :=
  extend (fun p : S × ℝ => u (copy b p.1, p.2)) (fun p => φ p.2) fun _ => 1

private theorem injective_copy (b : Bool) : Injective (copy b : S → S ⊕ S) := by
  cases b
  · exact Sum.inr_injective
  · exact Sum.inl_injective

private theorem exists_copy (p : S ⊕ S) : ∃ b s, copy b s = p := by
  rcases p with s | s
  · exact ⟨true, s, rfl⟩
  · exact ⟨false, s, rfl⟩

private theorem injective_collar (hu : Injective u) (b : Bool) :
    Injective fun p : S × ℝ => u (copy b p.1, p.2) := fun p q e => by
  have h1 := hu e
  exact Prod.ext (injective_copy b (congrArg Prod.fst h1)) (congrArg Prod.snd h1 :)

private theorem along_apply (hu : Injective u) (b c : Bool) (φ : ℝ → ℂ) (s : S) (x : ℝ) :
    along u b φ (u (copy c s, x)) = if c = b then φ x else 1 := by
  split_ifs with h
  · subst h
    exact (injective_collar hu c).extend_apply (fun p : S × ℝ => φ p.2) _ (s, x)
  · refine extend_apply' _ _ _ ?_
    rintro ⟨p, e⟩
    have h1 := congrArg Prod.fst (hu e)
    cases b <;> cases c <;> simp [copy] at h1 h

private theorem along_of_notMem {y : Y} (hy : y ∉ range u) (b : Bool) (φ : ℝ → ℂ) :
    along u b φ y = 1 := by
  refine extend_apply' _ _ _ ?_
  rintro ⟨p, e⟩
  exact hy ⟨_, e⟩

end Along

variable {S Y Y' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [T2Space Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [T2Space Y']
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}

/-- **A map to the circle that is dual to a copy of the surface** in the old manifold and to one in
the new manifold. -/
theorem IsCrossing.exists_dual (hΨ : IsCrossing oS o o' u v Ψ) (b b' : Bool) :
    ∃ θ : Y → ℂ, IsCircleMap θ ∧ (∀ c s x, |x| ≤ far → θ (u (copy c s, x)) = 1) ∧
      (∀ D, IsDual D (fun p : S × ℝ => u (copy b p.1, p.2)) → SameClassOn univ D θ) ∧
      ∀ D, IsDual D (fun p : S × ℝ => v (copy b' p.1, p.2)) →
        SameClassOn univ D fun y => θ (Ψ.symm y) := by
  have hfar : 1 < far := Real.one_lt_exp_iff.2 (by positivity)
  let a : ℝ := if b' = b then -(far + 2) else far + 1
  have ha : -(far + 2) ≤ a ∧ a ≤ far + 1 := by
    simp only [a]
    split_ifs <;> constructor <;> linarith
  let h (x : ℝ) : ℝ := 2 * Real.pi * Real.smoothTransition (x - a)
  have h0 (x : ℝ) (hx : x ≤ a) : h x = 0 := by
    simp only [h, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx), mul_zero]
  have h1 (x : ℝ) (hx : a + 1 ≤ x) : h x = 2 * Real.pi := by
    simp only [h, Real.smoothTransition.one_of_one_le (show 1 ≤ x - a by linarith), mul_one]
  let φ (x : ℝ) : ℂ := Complex.exp (h x * Complex.I)
  have hφ (x : ℝ) (hx : x ≤ a ∨ a + 1 ≤ x) : φ x = 1 := by
    rcases hx with hx | hx
    · simp [φ, h0 x hx]
    · simp [φ, h1 x hx]
  have hu := hΨ.isReglued.isOpenEmbedding_source
  have hv := hΨ.isReglued.isOpenEmbedding_target
  have hh : ContDiff ℝ ∞ h :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hc (b : Bool) : IsOpenEmbedding (copy b : S → S ⊕ S) := by
    cases b
    · exact .inr
    · exact .inl
  have hU : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      fun p : S × ℝ => u (copy b p.1, p.2) := by
    cases b
    · exact hΨ.source_inr
    · exact hΨ.source_inl
  refine ⟨along u b φ, ⟨?_, fun y => ?_⟩, fun c s x hx => ?_, fun D hD => ?_, fun D hD => ?_⟩
  · have h2 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun p : S × ℝ => φ p.2 - 1 :=
      (((Complex.ofRealCLM.contDiff.comp hh).mul contDiff_const).cexp.sub
        contDiff_const).contMDiff.comp contMDiff_snd
    refine ((contMDiff_extend_zero hU (injective_collar hu.injective b) h2 (isCompact_univ.prod
      (isCompact_Icc (a := a) (b := a + 1))) fun p hp => ?_).add (contMDiff_const (c := 1))).congr
        fun y => ?_
    · refine sub_eq_zero.2 (hφ _ ?_)
      rw [or_iff_not_imp_left, not_le]
      exact fun h3 => le_of_not_gt fun h4 => hp ⟨mem_univ _, h3.le, h4.le⟩
    · by_cases hy : ∃ p : S × ℝ, u (copy b p.1, p.2) = y
      · obtain ⟨p, rfl⟩ := hy
        have h3 := injective_collar hu.injective b
        exact (h3.extend_apply (fun p => φ p.2) _ p).trans ((sub_add_cancel _ _).symm.trans
          (congrArg (· + 1) (h3.extend_apply (fun p => φ p.2 - 1) 0 p).symm))
      · have h3 := extend_apply' (fun p : S × ℝ => φ p.2 - 1) (0 : Y → ℂ) y hy
        exact (extend_apply' _ _ _ hy).trans ((zero_add 1).symm.trans (congrArg (· + 1) h3.symm))
  · by_cases hy : y ∈ range u
    · obtain ⟨⟨p, x⟩, rfl⟩ := hy
      obtain ⟨c, s, rfl⟩ := exists_copy p
      rw [along_apply hu.injective]
      split_ifs
      · exact Complex.norm_exp_ofReal_mul_I _
      · exact norm_one
    · rw [along_of_notMem hy, norm_one]
  · rw [along_apply hu.injective]
    split_ifs
    · refine hφ x ?_
      rw [abs_le] at hx
      simp only [a]
      split_ifs
      · exact .inr (by linarith)
      · exact .inl (by linarith)
    · rfl
  · exact sameClassOn_extend_collar (hu.comp ((hc b).prodMap .id)) hD hh.continuous
      (T := far + 2) (by linarith) (fun x hx => h0 x (by linarith)) fun x hx => h1 x (by linarith)
  · refine (sameClassOn_extend_collar (hv.comp ((hc b').prodMap .id)) hD hh.continuous
      (T := far + 2) (by linarith) (fun x hx => h0 x (by linarith)) fun x hx =>
        h1 x (by linarith)).congr (fun _ _ => rfl) fun y _ => ?_
    obtain ⟨y, rfl⟩ := Ψ.surjective y
    rw [Ψ.symm_apply_apply]
    change along v b' φ (Ψ y) = along u b φ y
    by_cases hy : y ∈ range u
    · obtain ⟨⟨p, x⟩, rfl⟩ := hy
      obtain ⟨c, s, rfl⟩ := exists_copy p
      rcases le_or_gt x 0 with hx | hx
      · rw [hΨ.isReglued.apply_of_nonpos _ x hx, along_apply hu.injective,
          along_apply hv.injective]
        by_cases hb : b' = b
        · rw [hb]
        · rw [hφ x (.inl (by simp only [a, if_neg hb]; linarith)), ite_self, ite_self]
      · rw [hΨ.isReglued.apply_of_pos _ x hx, along_apply hu.injective,
          show Homeomorph.sumComm _ _ (copy c s) = copy (!c) s by cases c <;> rfl,
          along_apply hv.injective]
        by_cases hb : b' = b
        · rw [hφ x (.inr (by simp only [a, if_pos hb]; linarith)), ite_self, ite_self]
        · rw [Bool.eq_not_of_ne hb]
          simp
    · rw [along_of_notMem hy, along_of_notMem]
      rintro ⟨⟨p, x⟩, e⟩
      have h2 := hΨ.isReglued.symm
      rcases le_or_gt x 0 with hx | hx
      · exact hy ⟨_, (h2.apply_of_nonpos p x hx).symm.trans ((congrArg _ e).trans
          (Ψ.symm_apply_apply y))⟩
      · exact hy ⟨_, (h2.apply_of_pos p x hx).symm.trans ((congrArg _ e).trans
          (Ψ.symm_apply_apply y))⟩

end FurtherProofs.InstantonKnot.Join
