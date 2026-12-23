/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.StripPush
import Canon.Lemmas.FurtherTheorems.SLnInjective.EndRows

/-!
# Arcs with upward framing

Products of arcs with upward framing over curves of a surface, and the row of such an arc with all
states at its ends.

## Main results

* `FurtherTheorems.SLnInjective.mk_riseWeb_two`: two disjoint arcs that go down are a product.
* `FurtherTheorems.SLnInjective.isRow_riseWeb`: an upward arc with all states at its ends is a row.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein SLnTriangle RiseArcs

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n : ℕ}

/-- The heights of an arc that goes down. -/
theorem isSeparated_neg (c : ℝ → S) :
    IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ t => -t) fun _ _ => False :=
  isSeparated_single (by fun_prop) fun _ => by norm_num

/-- Two disjoint arcs that go down, the first above the second, are separated. -/
theorem isSeparated_two {c : Fin 2 → ℝ → S} {η : Fin 2 → ℝ → ℝ}
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, c 0 t ≠ c 1 t') (h0 : η 0 1 < η 0 0)
    (h1 : η 1 0 < η 0 1) (h2 : η 1 1 < η 1 0) : IsSeparated (𝓡∂ 2) c η fun _ _ => False where
  contDiffOn := hη
  above_or_above j j' hne t ht t' ht' e := by
    fin_cases j <;> fin_cases j'
    exacts [absurd rfl hne, absurd e (hd t ht t' ht'), absurd e.symm (hd t' ht' t ht),
      absurd rfl hne]
  lt_of_above _ _ := False.elim
  end_ne := by
    rintro ⟨i, b⟩ ⟨j, b'⟩ hpq - h
    fin_cases i <;> fin_cases j <;> cases b <;> cases b' <;>
      first
      | exact hpq rfl
      | simp [endTime] at h; linarith

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- Webs over the same arcs with the same heights are equal. -/
theorem riseWeb_congr {m : ℕ} {γ γ' : Fin m → ℝ → S} {η η' : Fin m → ℝ → ℝ}
    {above above' : Fin m → Fin m → Prop} (hγ : IsArcs (𝓡∂ 2) γ) (hγ' : IsArcs (𝓡∂ 2) γ')
    (h : IsSeparated (𝓡∂ 2) γ η above) (h' : IsSeparated (𝓡∂ 2) γ' η' above')
    {s s' : Fin m → Bool → Fin n} (e : γ = γ') (e' : η = η') (e'' : s = s') :
    riseWeb hγ h s = riseWeb hγ' h' s' := by
  subst e e' e''
  rfl

/-- **Two disjoint arcs that go down**, the first above the second, are a product. -/
theorem mk_riseWeb_two {R : Type*} [CommRing R] {v : Rˣ} {c : Fin 2 → ℝ → S} {η : Fin 2 → ℝ → ℝ}
    (hc : IsArcs (𝓡∂ 2) c) (hs : IsSeparated (𝓡∂ 2) c η fun _ _ => False) (h0 : η 0 1 < η 0 0)
    (h1 : η 1 0 < η 0 1) (h2 : η 1 1 < η 1 0) (s : Fin 2 → Bool → Fin n) :
    StatedSLnSkein.mk o R v (riseWeb hc hs s) =
      StatedSLnSkein.mk o R v (riseWeb (hc.comp fun _ : Fin 1 => 0) (isSeparated_neg (c 0))
          fun _ => s 0) *
        StatedSLnSkein.mk o R v (riseWeb (hc.comp fun _ : Fin 1 => 1) (isSeparated_neg (c 1))
          fun _ => s 1) := by
  have hord : ∀ p q : Fin 2 × Bool, η p.1 (endTime p.2) < η q.1 (endTime q.2) ↔
      ![2, 0] p.1 - endTime p.2 < ![(2 : ℝ), 0] q.1 - endTime q.2 := by
    rintro ⟨i, b⟩ ⟨j, b'⟩
    fin_cases i <;> fin_cases j <;> cases b <;> cases b' <;>
      first
      | exact iff_of_true (by simp [endTime]; linarith) (by norm_num [endTime])
      | exact iff_of_false (by simp [endTime]; linarith) (by norm_num [endTime])
      | exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  have hs' : IsSeparated (𝓡∂ 2) c (fun j t => ![2, 0] j - t) fun _ _ => False :=
    ⟨fun j => by fun_prop, hs.above_or_above, fun _ _ => False.elim, fun p q hpq h => by
      have h3 := hs.end_ne p q hpq h
      rcases lt_or_gt_of_ne h3 with h3 | h3
      exacts [((hord _ _).1 h3).ne, ((hord _ _).1 h3).ne']⟩
  rw [StatedSLnSkein.mk_eq_of_isotopic (isotopic_riseWeb hc hs hs' (fun p q _ => hord p q) s),
    mk_riseWeb_eq_mul o R v hc hs' s 0 fun j hj t ht t' ht' => ?_]
  · congr 1
    · exact StatedSLnSkein.mk_eq_of_isotopic (isotopic_riseWeb _ _ _ (fun p q _ => by
        simp) _)
    · refine congrArg _ (riseWeb_congr _ (hc.comp fun _ : Fin 1 => 1) _ (isSeparated_neg (c 1)) ?_
        ?_ ?_)
      all_goals
        refine funext fun i => ?_
        obtain rfl := Subsingleton.elim 0 i
      · rfl
      · exact funext fun t => zero_sub t
      · rfl
  · obtain rfl := Fin.eq_one_of_ne_zero j hj
    show (0 : ℝ) - t' < 2 - t
    linarith [ht.2, ht'.1]

/-- The two ends of an upward arc. -/
theorem hasEnds_riseWeb {c : ℝ → S} {η : ℝ → ℝ} (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False)
    (s : Fin 1 → Bool → Fin n) :
    HasEnds (riseWeb hc hs s) (fun i => (c (endTime i), η (endTime i))) Bool.not := by
  refine ⟨0, 1, _, _, s, fun b => (0, b), isWebParam hc hs.isApart, rfl, rfl, rfl,
    fun b b' h => congrArg Prod.snd h, ?_, fun i => ⟨rfl, rfl⟩⟩
  refine (range_eq_univ.2 fun x => ⟨x.2, Prod.ext (Subsingleton.elim _ _) rfl⟩).trans
    (eq_univ_of_forall fun x => ?_).symm
  exact (hc.mem_boundary_iff 0 _ (endTime_mem_Icc x.2)).2 (by cases x.2 <;> simp [endTime])

/-- **An upward arc with all states at its ends is a row.** -/
theorem isRow_riseWeb (hn : 0 < n) (o : Manifold.Orientation (𝓡∂ 2) S) {R : Type*} [CommRing R]
    (v : Rˣ) {c : ℝ → S} {η : ℝ → ℝ} (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False) :
    IsRow o v Bool.not (fun i => connectedComponentIn ((𝓡∂ 2).boundary S) (c (endTime i)))
      (fun i => η (endTime i)) fun s : Bool → Fin n =>
        StatedSLnSkein.mk o R v (riseWeb hc hs fun _ => s) := by
  refine ⟨_, _, hasEnds_riseWeb hc hs fun _ _ => ⟨0, hn⟩, ⟨fun _ => rfl, fun _ _ _ => Iff.rfl⟩,
    fun s => congrArg _ (FramedWeb.ext rfl rfl (funext fun k => Set.ext fun q => ?_))⟩
  constructor
  · rintro ⟨-, x, rfl, rfl⟩
    exact ⟨x.2, rfl, rfl⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨(hc.mem_boundary_iff 0 _ (endTime_mem_Icc i)).2 (by cases i <;> simp [endTime]), (0, i),
      rfl, rfl⟩

end FurtherTheorems.SLnInjective
