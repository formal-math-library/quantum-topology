/-
Names of the arcs of a link that runs along parallels.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ArcNames
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.PictureReading

/-!
# Names of the arcs of pictures of parallels

A drawn link runs along parallels of a plane diagram.  Its arcs are named after the levels at which
they lie, if these levels are in disjoint closed sets.

## Main results

* `FoamCat.IsParallelPicture.exists_name`: names after levels.
-/

noncomputable section

open Diagram Set KhRTwo

namespace FoamCat

variable {r : ℕ}

theorem finite_setOf_lt (m : Fin r → ℕ) : {k : Fin r × ℕ | k.2 < m k.1}.Finite := by
  refine (finite_range fun a : Σ i, Fin (m i) => (a.1, (a.2 : ℕ))).subset ?_
  rintro ⟨i, n⟩ hn
  exact ⟨⟨i, n, hn⟩, rfl⟩

namespace IsParallelPicture

variable {D : PlaneDiagram r} {δ ε : ℝ} {Z : Canon.DrawnDiagram} {z : Fin r → ℝ → ℝ}
  {m : Fin r → ℕ} {lev : Fin r → ℕ → ℝ} {G : Fin r → ℕ → Set ℝ}
  (h : IsParallelPicture Z D z ε δ m lev G)
include h

/-- Points over parallels determine the level and the parameter. -/
theorem eq_of_ribbonPoint_eq {i i' : Fin r} {s s' θ θ' : ℝ} (hs : |s| ≤ ε) (hs' : |s'| ≤ ε)
    (he : ribbonPoint D z i s θ = ribbonPoint D z i' s' θ') : s = s' ∧ SameParam i i' θ θ' := by
  rcases h.grid.complete _ _ _ _ _ _ hs hs'
    (planePoint_ribbonPoint_eq_iff.1 (congrArg planePoint he)) with h1 | ⟨a, b, hab, ha, hb⟩
  · exact h1
  · have he' : z i θ = z i' θ' := congrArg (fun P : EuclideanSpace ℝ (Fin 3) => P 2) he
    have h1 := h.grid.height i i' a b hab θ θ' ha hb
    have h2 := h.grid.height i' i b a hab.symm θ' θ hb ha
    rw [he'] at h1 h2
    rcases (h.height_ne hab).lt_or_gt with h3 | h3
    · exact absurd (h1.2 h3) (lt_irrefl _)
    · exact absurd (h2.2 h3) (lt_irrefl _)

/-- **Names of the arcs after their levels.** -/
theorem exists_name [Nonempty (CodeArc Z.diagram)] {F : Set (Fin r × ℕ)} (hF : F.Finite)
    {I : Fin r × ℕ → Set ℝ} (hI : ∀ k ∈ F, IsCompact (I k) ∧ ∀ s ∈ I k, |s| ≤ ε)
    (hdisj : ∀ k ∈ F, ∀ l ∈ F, k ≠ l → k.1 = l.1 → Disjoint (I k) (I l))
    (hcov : ∀ P ∈ Z.link.image, ∃ k ∈ F, ∃ s ∈ I k, ∃ θ, ribbonPoint D z k.1 s θ = P) :
    ∃ name : CodeArc Z.diagram → Fin r × ℕ,
      (∀ c s, name (codeArc _ (.inl (c, s + 2))) = name (codeArc _ (.inl (c, s)))) ∧
      ∀ k ∈ F, ∀ n < m k.1, lev k.1 n ∈ I k → ∀ θ ∉ G k.1 n,
        (∀ j a b, D.IsCrossingParam k.1 j a b → δ ≤ |θ - a|) →
          name (parallelArc Z D z lev k.1 θ n) = k := by
  let K : Fin r × ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun k =>
    {P | ∃ s ∈ I k, ∃ θ, ribbonPoint D z k.1 s θ = P}
  have hcl : ∀ k ∈ F, IsClosed (K k) := fun k hk => by
    have hcont : Continuous fun p : ℝ × ℝ => ribbonPoint D z k.1 p.1 p.2 := by
      have h1 := (contDiff_parallel (D.contDiff k.1)).continuous
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      fin_cases j
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h1
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp h1
      · exact (h.contDiff k.1).continuous.comp continuous_snd
    have e : K k = (fun p : ℝ × ℝ => ribbonPoint D z k.1 p.1 p.2) ''
        (I k ×ˢ Icc 0 (2 * Real.pi)) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨s, hs, θ, rfl⟩
        have hθ := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
        refine ⟨(s, toIcoMod Real.two_pi_pos 0 θ), ⟨hs, hθ.1, (hθ.2.trans_eq (zero_add _)).le⟩, ?_⟩
        refine (h.ribbonPoint_eq_of_sameParam s ⟨rfl, toIcoDiv Real.two_pi_pos 0 θ, ?_⟩).symm
        rw [self_sub_toIcoMod, zsmul_eq_mul]
      · rintro _ ⟨⟨s, θ⟩, ⟨hs, -⟩, rfl⟩
        exact ⟨s, hs, θ, rfl⟩
    rw [e]
    exact (((hI k hk).1.prod isCompact_Icc).image hcont).isClosed
  have hdj : ∀ k ∈ F, ∀ l ∈ F, k ≠ l → Disjoint (K k) (K l) := fun k hk l hl hne => by
    refine disjoint_left.2 ?_
    rintro P ⟨s, hs, θ, hP⟩ ⟨s', hs', θ', hP'⟩
    obtain ⟨rfl, hp⟩ :=
      h.eq_of_ribbonPoint_eq ((hI k hk).2 s hs) ((hI l hl).2 s' hs') (hP.trans hP'.symm)
    exact disjoint_left.1 (hdisj k hk l hl hne hp.1) hs hs'
  obtain ⟨name, h1, h2⟩ := exists_arcName hF hcl hdj hcov
  refine ⟨name, h1, fun k hk n hn hs θ hθ hc => ?_⟩
  have hP := h.mem k.1 n hn θ hθ
  have hs' := h.isSingle (h.abs_le k.1 n hn) hc
  obtain ⟨q, hq⟩ := exists_isOver hP hs'
  rw [parallelArc, arcOver_eq_codeArc hq]
  exact h2 q _ hP hs' hq k hk ⟨_, hs, θ, rfl⟩

end IsParallelPicture

end FoamCat

end
