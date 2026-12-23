/-
The state of a movie at births and deaths between labelled braids.
-/
import Canon.Lemmas.Grid.Concordance.BraidBirth
import Canon.Lemmas.Grid.Torsion.BirthWeight
import Canon.Lemmas.Grid.Torsion.LevelInvariance
import Canon.Lemmas.Grid.Torsion.MovieBirth
import Canon.Lemmas.Grid.Torsion.SplitBirth

/-!
# Births and deaths of a movie between labelled braids

A small unknot next to a column splits the level as at a birth, next to the label of that column.
Hence the state of a movie passes through a birth between labelled braids with the new label in a
cluster of its own, and back through a death with one death more.

## Main results

* `Grid.Diagram.exists_isBirthSplitting`: the splitting.
* `Grid.Diagram.IsBraidBirth.levelMovieState_birth`: the birth.
* `Grid.Diagram.IsBraidBirth.levelMovieState_death`: the death.
-/

open Finset

namespace Grid

namespace Diagram

variable {n n' l : ℕ}

/-- The parities of a combination of cells. -/
theorem labelParity_sum_single {ι : Type*} [Fintype ι] (G : Diagram n) (lab : Fin n → Fin (l + 1))
    (a : ι → ZMod 2) (f : ι → Fin n × Fin n) (t : Fin (l + 1)) :
    G.labelParity lab (∑ i, a i • Pi.single (f i) 1) t = ∑ i, a i *
      ((if lab (f i).1 = t then 1 else 0) + if lab (G.X.symm (f i).2) = t then 1 else 0) := by
  unfold labelParity
  simp only [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (f i) fun p hp => by simp [Pi.single_eq_of_ne hp]]
  simp

/-- Two families of operators alike on all members are alike on all combinations. -/
theorem apply_sum_pair {W W' M N : Type*} [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup W']
    [Module (ZMod 2) W'] [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup N] [Module (ZMod 2) N]
    (e : (M × M) ≃ₗ[ZMod 2] N) (A : W →ₗ[ZMod 2] Module.End (ZMod 2) M)
    (A' : W' →ₗ[ZMod 2] Module.End (ZMod 2) N) {ι : Type*} [Fintype ι] (a : ι → ZMod 2)
    (w : ι → W) (w' : ι → W') (h : ∀ i x y, A' (w' i) (e (x, y)) = e (A (w i) x, A (w i) y))
    (x y : M) :
    A' (∑ i, a i • w' i) (e (x, y)) = e (A (∑ i, a i • w i) x, A (∑ i, a i • w i) y) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h]
  simp_rw [← map_smul e, ← map_sum e]
  exact congrArg e (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))

/-- The columns of a diagram with a small unknot: the two new ones and the old ones. -/
theorem splitUnknot_column_cases {P : Fin (n + 2) → Prop} (p : Fin (n + 1)) (h₁ : P p.castSucc)
    (h₂ : P p.succ) (hold : ∀ i, P (p.succ.succAbove (p.succAbove i))) (a : Fin (n + 2)) : P a := by
  rcases Fin.eq_self_or_eq_succAbove p.succ a with rfl | ⟨b, rfl⟩
  · exact h₂
  rcases Fin.eq_self_or_eq_succAbove p b with rfl | ⟨i, rfl⟩
  · rwa [Fin.succAbove_succ_self]
  · exact hold i

/-- **A small unknot next to the column `c` splits the level as at a birth next to the label of
`c`.** -/
theorem exists_isBirthSplitting (G : Diagram n) (c : Fin n) {μ : Fin n → Fin (l + 1)}
    (ε : G.Component ≃ Fin (l + 1)) (hε : ∀ i, ε (G.comp i) = μ i) {j₀ : Fin (l + 2)}
    {m : Fin (l + 1) → Fin n} (hm : ∀ t, μ (m t) = t) {ν : Fin (n + 2) → Fin (l + 2)}
    (hold : ∀ i, ν (c.succ.succ.succAbove (c.succ.succAbove i)) = j₀.succAbove (μ i))
    (hν₁ : ν c.succ.castSucc = j₀) (hν₂ : ν c.succ.succ = j₀) :
    ∃ (m' : Fin (l + 2) → Fin (n + 2)) (e : (G.collapsedHomology m × G.collapsedHomology m)
        ≃ₗ[ZMod 2] (G.splitUnknot c.succ (G.X c).castSucc false).collapsedHomology m'),
      (∀ t, ν (m' t) = t) ∧
        IsBirthSplitting G μ m (G.splitUnknot c.succ (G.X c).castSucc false) ν m' j₀ (μ c) e := by
  classical
  set G' := G.splitUnknot c.succ (G.X c).castSucc false with hG'
  set m' : Fin (l + 2) → Fin (n + 2) := Fin.insertNth j₀ c.succ.succ
    fun t => c.succ.succ.succAbove (c.succ.succAbove (m t))
  have hm'lab : ∀ t, ν (m' t) = t := fun t => by
    induction t using Fin.succAboveCases j₀ with
    | x => simp only [m', Fin.insertNth_apply_same, hν₂]
    | p t => simp only [m', Fin.insertNth_apply_succAbove, hold, hm]
  have hrange : Set.range m' =
      insert c.succ.succ ((fun i => c.succ.succ.succAbove (c.succ.succAbove i)) '' Set.range m) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      induction t using Fin.succAboveCases j₀ with
      | x => simp [m']
      | p t => exact Or.inr ⟨m t, ⟨t, rfl⟩, by simp [m']⟩
    · rintro (rfl | ⟨_, ⟨t, rfl⟩, rfl⟩)
      · exact ⟨j₀, by simp [m']⟩
      · exact ⟨j₀.succAbove t, by simp [m']⟩
  have hc : G.comp c = G.comp (m (μ c)) := ε.injective (by rw [hε, hε, hm])
  obtain ⟨H, hO, hB⟩ := G.exists_blockTwo c
  obtain ⟨e, hβ, hα, hv, hu, hD⟩ :=
    G.exists_splitBirth hO hB hrange (isInduced_mulVar_of_comp_eq hc)
  have hS := G.isSplitBlock_blockMarks (H := H) (c := c) hO
  have hmark : ∀ t, c.succ.castSucc.succAbove (c.succ.succAbove (m t)) ∈ Set.range m' := fun t =>
    hrange ▸ Or.inr ⟨m t, ⟨t, rfl⟩, (castSucc_succAbove_succAbove c (m t)).symm⟩
  refine ⟨m', e, hm'lab, fun x y => (hv x y).symm, fun F hF x y => hu F ?_ x y,
    fun t F F' hF hF' x => ?_, fun d => ?_, ?_⟩
  · convert hF using 2
    ext a
    induction a using splitUnknot_column_cases c.succ with
    | h₁ => simp only [mem_filter, mem_univ, true_and, hν₁, mem_insert_self]
    | h₂ => simp only [mem_filter, mem_univ, true_and, hν₂, mem_insert, mem_singleton, or_true]
    | hold i => ?_
    simp only [mem_filter, mem_univ, true_and, hold, mem_insert, mem_singleton,
      Fin.succAbove_ne, or_false, iff_false]
    exact fun h => Fin.succAbove_ne c.succ i (Fin.succAbove_right_injective
      (h.trans (Fin.succAbove_succ_self _).symm))
  · have h := hD (univ.filter fun i => μ i = t) F F' hF (by
      convert hF' using 2
      ext a
      induction a using splitUnknot_column_cases c.succ with
      | h₁ =>
        simp only [mem_image, mem_filter, mem_univ, true_and, hν₁, (Fin.succAbove_ne j₀ t).symm,
          iff_false, not_exists, not_and]
        exact fun i _ h => Fin.succAbove_ne c.succ i (Fin.succAbove_right_injective
          (h.trans (Fin.succAbove_succ_self _).symm))
      | h₂ => simp [hν₂, Fin.succAbove_ne, (Fin.succAbove_ne j₀ t).symm]
      | hold i => simp [hold]) x 0
    simpa using h
  · have hcol : ∀ q : Fin n × Fin n, ν (G.birthCell c q).1 = j₀.succAbove (μ q.1) :=
      fun q => hold q.1
    have hrow : ∀ q : Fin n × Fin n,
        ν (G'.X.symm (G.birthCell c q).2) = j₀.succAbove (μ (G.X.symm q.2)) := fun q => by
      rw [← hold]
      congr 1
      rw [Equiv.symm_apply_eq]
      show _ = insertPoint c.succ.succ (G.X c).castSucc.succ
        (insertPoint c.succ (G.X c).castSucc G.X) _
      rw [insertPoint_apply_succAbove, insertPoint_apply_succAbove, Equiv.apply_symm_apply]
      rfl
    refine ⟨∑ q, d q • Pi.single (G.birthCell c q) 1, ?_, fun t => ?_, fun x y => ?_⟩
    · rw [labelParity_sum_single]
      refine sum_eq_zero fun q _ => ?_
      simp [hcol, hrow, Fin.succAbove_ne]
    · rw [labelParity_sum_single, labelParity]
      refine sum_congr rfl fun q _ => ?_
      simp [hcol, hrow]
    · conv_rhs => rw [pi_eq_sum_univ' d]
      refine apply_sum_pair e (G.cellMap m) (G'.cellMap m') d _ _ (fun q x y => ?_) x y
      obtain ⟨h1, h2⟩ := hS.cellMap_birthCell_comp hO hmark hβ hα q
      rw [apply_prod_eq_add e x y, map_add, apply_prod_eq_add e]
      exact congrArg₂ (· + ·) (LinearMap.congr_fun h1 x) (LinearMap.congr_fun h2 y)
  · have hcol : ν (G.birthSquare c).1 = j₀.succAbove (μ c) := by
      rw [← hold c, Fin.succAbove_succ_self,
        Fin.succAbove_of_castSucc_lt c.succ.succ c.castSucc (by simp [Fin.lt_def])]
      rfl
    have hrow : ν (G'.X.symm (G.birthSquare c).2) = j₀ := by
      rw [← hν₁]
      congr 1
      rw [Equiv.symm_apply_eq]
      show _ = insertPoint c.succ.succ (G.X c).castSucc.succ
        (insertPoint c.succ (G.X c).castSucc G.X) c.succ.castSucc
      rw [← Fin.succAbove_succ_self c.succ, insertPoint_apply_succAbove, insertPoint_apply_self,
        Fin.succAbove_succ_self]
      rfl
    have hpar : ∀ t, G'.labelParity ν (Pi.single (G.birthSquare c) 1) t =
        (if j₀.succAbove (μ c) = t then 1 else 0) + if j₀ = t then 1 else 0 := fun t => by
      unfold labelParity
      rw [Fintype.sum_eq_single (G.birthSquare c) fun p hp => by simp [Pi.single_eq_of_ne hp],
        Pi.single_eq_same, one_mul, hcol, hrow]
    obtain ⟨h1, h2⟩ := hS.cellMap_birthSquare_comp hO hmark hβ hα
    refine ⟨Pi.single (G.birthSquare c) 1, by simp [hpar, Fin.succAbove_ne], fun t => ?_,
      fun x y => ?_⟩
    · rw [hpar, if_neg (Fin.succAbove_ne j₀ t).symm, add_zero]
      simp [eq_comm]
    · refine ((congrArg _ (apply_prod_eq_add e x y)).trans ((map_add _ _ _).trans
        (congrArg₂ (· + ·) (LinearMap.congr_fun h1 x) (LinearMap.congr_fun h2 y)))).trans ?_
      rw [LinearMap.zero_apply, add_zero]
      rfl

variable {M₀ : Type*} [AddCommGroup M₀] [Module (ZMod 2) M₀] {v₀ fK : Module.End (ZMod 2) M₀}
  {q d k : ℕ} {G : Diagram n} {G' : Diagram n'} {lab : Fin n → Fin (l + 1)}
  {lab' : Fin n' → Fin (l + 2)} {j₀ : Fin (l + 2)} {m : Fin (l + 1) → Fin n}
  {m' : Fin (l + 2) → Fin n'}

/-- **A birth between labelled braids**, when some label lies in the cluster of the bottom. -/
theorem IsBraidBirth.levelMovieState_birth (h : IsBraidBirth G lab G' lab' j₀)
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin (l + 2)) (he' : ∀ c, e' (G'.comp c) = lab' c)
    (hm : ∀ t, lab (m t) = t) (hm' : ∀ t, lab' (m' t) = t)
    {cl : Fin (l + 1) → Option (Fin q)} (ht : ∃ t, cl t = none)
    (hs : LevelMovieState v₀ fK G lab m cl d k) :
    LevelMovieState v₀ fK G' lab' m'
      (Fin.insertNth (α := fun _ => Option (Fin (q + 1))) j₀ (some (Fin.last q))
        fun t => (cl t).map Fin.castSucc) d k := by
  obtain ⟨t, ht⟩ := ht
  obtain ⟨N, H, μ, ε, c, j, hε, rfl, rfl, hH, hb⟩ := h.exists_splitUnknot e he e' he' t
  obtain ⟨ν, ε', hε', hold, hν₁, hν₂, hH'⟩ := hb false
  obtain ⟨mH, hmH⟩ := H.exists_marking ε hε
  obtain ⟨mH', u, hmH', hu⟩ := H.exists_isBirthSplitting c ε hε hmH hold hν₁ hν₂
  exact (levelEquiv_of_lMoveEquiv hH' e' he' ε' hε' hm' hmH').symm.levelMovieState ε' hε'
    (hu.levelMovieState_birth ε hε ε' hε' hmH' ht
      ((levelEquiv_of_lMoveEquiv hH e he ε hε hm hmH).levelMovieState e he hs))

/-- **A death between labelled braids**, with one death more. -/
theorem IsBraidBirth.levelMovieState_death (h : IsBraidBirth G lab G' lab' j₀)
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin (l + 2)) (he' : ∀ c, e' (G'.comp c) = lab' c)
    (hm : ∀ t, lab (m t) = t) (hm' : ∀ t, lab' (m' t) = t)
    {cl : Fin (l + 2) → Option (Fin q)} (hs : LevelMovieState v₀ fK G' lab' m' cl d k) :
    LevelMovieState v₀ fK G lab m (cl ∘ j₀.succAbove) (d + 1) k := by
  obtain ⟨N, H, μ, ε, c, j, hε, -, rfl, hH, hb⟩ := h.exists_splitUnknot e he e' he' 0
  obtain ⟨ν, ε', hε', hold, hν₁, hν₂, hH'⟩ := hb false
  obtain ⟨mH, hmH⟩ := H.exists_marking ε hε
  obtain ⟨mH', u, hmH', hu⟩ := H.exists_isBirthSplitting c ε hε hmH hold hν₁ hν₂
  exact (levelEquiv_of_lMoveEquiv hH e he ε hε hm hmH).symm.levelMovieState ε hε
    (hu.levelMovieState_death ε' hε'
      ((levelEquiv_of_lMoveEquiv hH' e' he' ε' hε' hm' hmH').levelMovieState e' he' hs))

end Diagram

end Grid
