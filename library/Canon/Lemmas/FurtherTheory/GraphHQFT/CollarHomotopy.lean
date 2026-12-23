/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.Cover.Gluing
import Mathlib.Topology.Homotopy.Basic

/-!
# Homotopies made constant on a collared subspace

A homotopy between two maps that agree on a collared closed subspace can be replaced by one that is
constant there if its restriction to the subspace is homotopic, with fixed ends, to a constant
homotopy.

## Main results

* `FurtherTheory.GraphHQFT.homotopicRel_of_square`
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {M Y X : Type*} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace X]
  {c : M × I → Y} {A : Set Y}

/-- A map on the product with the interval that is given on a closed collar and on the complement
of the open one. -/
theorem exists_continuousMap_collar (hc : IsClosedEmbedding c)
    (ho : IsOpen (c '' {p | p.2 < 1})) (F : C(I × (M × I), X)) (H : C(I × Y, X))
    (h : ∀ t m, F (t, m, 1) = H (t, c (m, 1))) :
    ∃ L : C(I × Y, X), (∀ t p, L (t, c p) = F (t, p)) ∧
      ∀ t, ∀ y ∉ c '' {p | p.2 < 1}, L (t, y) = H (t, y) := by
  have hr : IsClosedEmbedding (Subtype.val : ↥(c '' {p | p.2 < 1})ᶜ → Y) :=
    ho.isClosed_compl.isClosedEmbedding_subtypeVal
  obtain ⟨L, h₀, h₁⟩ := HQFT.Model.exists_continuousMap_sumElim
    ((IsClosedEmbedding.id (X := I)).prodMap hc) ((IsClosedEmbedding.id (X := I)).prodMap hr)
    (eq_univ_of_forall fun ⟨t, y⟩ => by
      by_cases hy : y ∈ c '' {p | p.2 < 1}
      · obtain ⟨p, -, rfl⟩ := hy
        exact Or.inl ⟨(t, p), rfl⟩
      · exact Or.inr ⟨(t, ⟨y, hy⟩), rfl⟩) F
    (H.comp ((ContinuousMap.id I).prodMap ⟨Subtype.val, continuous_subtype_val⟩)) (by
      rintro ⟨t, m, r⟩ ⟨t', y⟩ e
      obtain rfl : t = t' := (Prod.ext_iff.1 e).1
      have e : c (m, r) = y := (Prod.ext_iff.1 e).2
      obtain rfl : r = 1 := le_antisymm r.2.2 (not_lt.1 fun hr => y.2 ⟨_, hr, e⟩)
      exact (h t m).trans (congrArg (fun y => H (t, y)) e))
  exact ⟨L, fun t p => h₀ (t, p), fun t y hy => h₁ (t, ⟨y, hy⟩)⟩

/-- The point at twice the distance from the end `1`, or the end `0`. -/
def stretch (r : I) : I :=
  projIcc 0 1 zero_le_one (2 * (r : ℝ) - 1)

theorem continuous_stretch : Continuous stretch :=
  continuous_projIcc.comp (by fun_prop)

theorem stretch_zero : stretch 0 = 0 :=
  projIcc_of_le_left _ (by simp)

theorem stretch_one : stretch 1 = 1 :=
  projIcc_of_right_le _ (by norm_num)

/-- The point between `r` and `stretch r`. -/
def partway (s r : I) : I :=
  ⟨(1 - (s : ℝ)) * r + s * stretch r, (convex_Icc (0 : ℝ) 1) r.2 (stretch r).2
    (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)⟩

theorem continuous_partway : Continuous fun p : I × I => partway p.1 p.2 := by
  have := continuous_stretch
  exact Continuous.subtype_mk (by fun_prop) _

/-- **Pushing out of a collar**: a map is homotopic, relative to the collared subspace and to the
points off the collar, to any map that it becomes by the stretching of the collar. -/
theorem homotopicRel_of_stretch (hc : IsClosedEmbedding c) (ho : IsOpen (c '' {p | p.2 < 1}))
    (hA : Disjoint A (c '' {p | p.2 < 1})) {f g : C(Y, X)}
    (h : ∀ m r, g (c (m, r)) = f (c (m, stretch r)))
    (h' : ∀ y ∉ c '' {p | p.2 < 1}, g y = f y) :
    f.HomotopicRel g ((range fun m => c (m, 0)) ∪ A) := by
  obtain ⟨L, hL, hL'⟩ := exists_continuousMap_collar hc ho
    (f.comp ⟨fun p : I × (M × I) => c (p.2.1, partway p.1 p.2.2), by
      have := continuous_partway
      have := hc.continuous
      fun_prop⟩) (f.comp ⟨Prod.snd, continuous_snd⟩) fun t m => by
        have : partway t 1 = 1 := Subtype.ext (by simp [partway, stretch_one])
        simp [this]
  have cases : ∀ y, (∃ p, c p = y) ∨ y ∉ c '' {p | p.2 < 1} := fun y => by
    by_cases hy : y ∈ c '' {p | p.2 < 1}
    · exact Or.inl (hy.imp fun _ h => h.2)
    · exact Or.inr hy
  refine ⟨{ toFun := L, continuous_toFun := L.continuous, map_zero_left := fun y => ?_,
            map_one_left := fun y => ?_, prop' := ?_ }⟩
  · obtain ⟨⟨m, r⟩, rfl⟩ | hy := cases y
    · have : partway 0 r = r := Subtype.ext (by simp [partway])
      exact (hL _ _).trans (congrArg (fun r => f (c (m, r))) this)
    · exact hL' _ _ hy
  · obtain ⟨⟨m, r⟩, rfl⟩ | hy := cases y
    · have : partway 1 r = stretch r := Subtype.ext (by simp [partway])
      exact (hL _ _).trans ((congrArg (fun r => f (c (m, r))) this).trans (h m r).symm)
    · exact (hL' _ _ hy).trans (h' y hy).symm
  · rintro t y (⟨m, rfl⟩ | hy)
    · have : partway t 0 = 0 := Subtype.ext (by simp [partway, stretch_zero])
      exact (hL _ _).trans (congrArg (fun r => f (c (m, r))) this)
    · exact hL' _ _ (disjoint_left.1 hA hy)

/-- The height in the square over a point of the lower half of the collar. -/
def fold (r : I) : I :=
  projIcc 0 1 zero_le_one (1 - 2 * (r : ℝ))

theorem continuous_fold : Continuous fold :=
  continuous_projIcc.comp (by fun_prop)

/-- **Making a homotopy constant on a collared subspace.**  Let `H` be a homotopy from `f` to `f'`
relative to a set off the collar whose restriction to the subspace is moved by `S`, with fixed ends,
to a constant homotopy.  Then `f` and `f'` are homotopic relative to the subspace and the set. -/
theorem homotopicRel_of_square (hc : IsClosedEmbedding c) (ho : IsOpen (c '' {p | p.2 < 1}))
    (hA : Disjoint A (c '' {p | p.2 < 1})) {f f' : C(Y, X)} (H : f.HomotopyRel f' A)
    (S : C(M × I × I, X)) (h₀ : ∀ m t, S (m, 0, t) = H (t, c (m, 0)))
    (h₁ : ∀ m t, S (m, 1, t) = f (c (m, 0))) (hf : ∀ m s, S (m, s, 0) = f (c (m, 0)))
    (hf' : ∀ m s, S (m, s, 1) = f' (c (m, 0))) :
    f.HomotopicRel f' ((range fun m => c (m, 0)) ∪ A) := by
  -- the square on the lower half of the collar, the homotopy on the upper half
  let K : C(I × (M × I), X) :=
    { toFun := fun p => if (p.2.2 : ℝ) ≤ 1 / 2 then S (p.2.1, fold p.2.2, p.1)
        else H (p.1, c (p.2.1, stretch p.2.2))
      continuous_toFun := by
        have := continuous_fold
        have := continuous_stretch
        have := hc.continuous
        refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
        rintro ⟨t, m, r⟩ hr
        have hr : (r : ℝ) = 1 / 2 := hr
        have e : fold r = 0 := projIcc_of_le_left _ (by rw [hr]; norm_num)
        have e' : stretch r = 0 := projIcc_of_le_left _ (by rw [hr]; norm_num)
        show S (m, fold r, t) = H (t, c (m, stretch r))
        rw [e, e', h₀] }
  have hK : ∀ t m, K (t, m, 1) = H (t, c (m, 1)) := fun t m => by
    show (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else H (t, c (m, stretch 1))) = _
    rw [if_neg (by norm_num), stretch_one]
  obtain ⟨L, hL, hL'⟩ := exists_continuousMap_collar hc ho K H.toHomotopy.toContinuousMap hK
  have cases : ∀ y, (∃ p, c p = y) ∨ y ∉ c '' {p | p.2 < 1} := fun y => by
    by_cases hy : y ∈ c '' {p | p.2 < 1}
    · exact Or.inl (hy.imp fun _ h => h.2)
    · exact Or.inr hy
  have hend : ∀ {g : C(Y, X)} {t : I} (_ : ∀ m s, S (m, s, t) = g (c (m, 0)))
      (_ : ∀ y, H (t, y) = g y) m r, L (t, c (m, r)) = g (c (m, stretch r)) :=
    fun {g t} hS hH m r => by
      refine (hL t (m, r)).trans ?_
      show (if (r : ℝ) ≤ 1 / 2 then S (m, fold r, t) else H (t, c (m, stretch r))) = _
      split_ifs with hr
      · have e : stretch r = 0 := projIcc_of_le_left _ (by linarith)
        rw [hS, e]
      · exact hH _
  let g : I → C(Y, X) := fun t => L.comp ⟨fun y => (t, y), by fun_prop⟩
  have e₀ : f.HomotopicRel (g 0) ((range fun m => c (m, 0)) ∪ A) :=
    homotopicRel_of_stretch hc ho hA (hend hf H.apply_zero)
      fun y hy => (hL' 0 y hy).trans (H.apply_zero y)
  have e₁ : f'.HomotopicRel (g 1) ((range fun m => c (m, 0)) ∪ A) :=
    homotopicRel_of_stretch hc ho hA (hend hf' H.apply_one)
      fun y hy => (hL' 1 y hy).trans (H.apply_one y)
  refine e₀.trans (ContinuousMap.HomotopicRel.trans ⟨{
    toFun := L, continuous_toFun := L.continuous, map_zero_left := fun _ => rfl,
    map_one_left := fun _ => rfl, prop' := ?_ }⟩ e₁.symm)
  have key : ∀ t m, L (t, c (m, 0)) = f (c (m, 0)) := fun t m => by
    refine (hL t (m, 0)).trans ?_
    show (if ((0 : I) : ℝ) ≤ 1 / 2 then S (m, fold 0, t) else _) = _
    have e : fold 0 = 1 := projIcc_of_right_le _ (by simp)
    rw [if_pos (by norm_num), e, h₁]
  rintro t y (⟨m, rfl⟩ | hy)
  · exact (key t m).trans (key 0 m).symm
  · have hy' := disjoint_left.1 hA hy
    exact ((hL' t y hy').trans (H.eq_fst t hy)).trans
      ((hL' 0 y hy').trans (H.eq_fst 0 hy)).symm

end FurtherTheory.GraphHQFT

end
