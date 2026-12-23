/-
Changing the label of a vertex of a decorated sphere.
-/
import Canon.DefectTQFT.Bord.DefectData

/-!
# Changing the label of a vertex

A point of a decorated sphere may get any other label that asks for the same sphere around it.

## Main results

* `DefectTQFT.StratifiedComplex.setLabel h y`: the complex with the label `y` at a vertex.
* `DefectTQFT.StratifiedComplex.isDefectSphere_setLabel`: it remains a decorated sphere.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

section

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {K : StratifiedComplex L c} {p : ℕ} {i : Fin (n + 1)}
  {x : L i} (h : K.label {p} = some ⟨i, x⟩) (y : L i)

include h in
/-- The index of the stratum remains. -/
theorem map_fst_update (s : Finset ℕ) :
    (Function.update K.label {p} (some ⟨i, y⟩) s).map Sigma.fst = (K.label s).map Sigma.fst := by
  rcases eq_or_ne s {p} with rfl | hs
  · rw [Function.update_self, h]
    rfl
  · rw [Function.update_of_ne hs]

/-- The complex with the label `y` at the vertex `p`. -/
def setLabel : StratifiedComplex L c where
  label := Function.update K.label {p} (some ⟨i, y⟩)
  label_empty := (Function.update_of_ne (singleton_ne_empty p).symm _ _).trans K.label_empty
  finite_faces := K.finite_faces.subset fun s hs => by
    rwa [Set.mem_ofPred_eq, ← Option.isSome_map (f := Sigma.fst), map_fst_update h y,
      Option.isSome_map] at hs
  isSome_of_subset s t hs hts ht := by
    rw [← Option.isSome_map (f := Sigma.fst), map_fst_update h y, Option.isSome_map] at hs ⊢
    exact K.isSome_of_subset hs hts ht
  card_le s z hz := by
    have e := map_fst_update h y s
    rw [hz] at e
    obtain ⟨z', hz', e⟩ := Option.map_eq_some_iff.1 e.symm
    exact e ▸ K.card_le hz'
  orient := K.orient
  orient_eq_one s hs := K.orient_eq_one s fun z hz => by
    have e := map_fst_update h y s
    rw [hz] at e
    obtain ⟨z', hz', e⟩ := Option.map_eq_some_iff.1 e
    exact e ▸ hs z' hz'

theorem label_setLabel : (setLabel h y).label {p} = some ⟨i, y⟩ :=
  Function.update_self ..

theorem label_setLabel_of_ne {s : Finset ℕ} (hs : s ≠ {p}) : (setLabel h y).label s = K.label s :=
  Function.update_of_ne hs _ _

/-- The strata of other indices remain. -/
theorem label_setLabel_iff {s : Finset ℕ} {z : Σ i, L i} (hz : z.1 ≠ i) :
    (setLabel h y).label s = some z ↔ K.label s = some z := by
  rcases eq_or_ne s {p} with rfl | hs
  · rw [label_setLabel, h]
    exact iff_of_false (fun e => hz (congrArg Sigma.fst (Option.some.inj e)).symm)
      fun e => hz (congrArg Sigma.fst (Option.some.inj e)).symm
  · rw [label_setLabel_of_ne h y hs]

theorem faces_setLabel : (setLabel h y).faces = K.faces := by
  ext s
  rcases eq_or_ne s {p} with rfl | hs
  · rw [mem_faces, mem_faces, label_setLabel, h]
    rfl
  · rw [mem_faces, mem_faces, label_setLabel_of_ne h y hs]

theorem link_setLabel (v : ℕ) : (setLabel h y).link v = K.link v := by
  have key : (fun u => if v ∈ u ∨ u = ∅ then none else (setLabel h y).label (insert v u)) =
      fun u => if v ∈ u ∨ u = ∅ then none else K.label (insert v u) := by
    funext u
    split_ifs with hu
    · rfl
    · rw [not_or] at hu
      refine label_setLabel_of_ne h y fun e => hu.2 ?_
      have := congrArg card e
      rwa [card_insert_of_notMem hu.1, card_singleton, Nat.add_eq_right, card_eq_zero] at this
  ext1
  · exact key
  · exact congrArg
      (fun l => topOrient l (c + 1) fun u => K.orient (insert v u) * shuffleSign u {v}) key

theorem underlying_setLabel : (setLabel h y).underlying = K.underlying := by
  have key : (fun s => ((setLabel h y).label s).map fun _ =>
      (⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ : Σ i, bulkLabels.{u} n i)) = fun s => (K.label s).map fun _ =>
        ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ := by
    funext s
    rcases eq_or_ne s {p} with rfl | hs
    · rw [label_setLabel, h]
      rfl
    · rw [label_setLabel_of_ne h y hs]
  ext1
  · exact key
  · exact congrArg (fun l => topOrient l c K.orient) key

end

/-- The plain sphere around a stratum of dimension zero is empty. -/
theorem joinSphere_congr {n c : ℕ} {L : Fin (n + 1) → Type u} {i : Fin (n + 1)} (hi : (i : ℕ) = c)
    (x y : L i) (o : ℤˣ) (S : StratifiedComplex L (i + 1)) :
    joinSphere (c + 1) ⟨i, x⟩ o S = joinSphere (c + 1) ⟨i, y⟩ o S := by
  have key : joinLabel (c + 1) ⟨i, x⟩ S = joinLabel (c + 1) ⟨i, y⟩ S := by
    funext u
    simp only [joinLabel]
    split_ifs with h₁ h₂
    · rfl
    · rw [not_or, not_or, not_not, Nat.sub_eq_zero_of_le (by simp [hi]), zero_add, range_one,
        ssubset_singleton_iff] at h₁
      exact absurd (subset_empty.1 (subset_of_parts h₁.2.1.subset h₂.subset)) h₁.1
    · rfl
  ext1
  · exact key
  · funext u
    simp only [joinSphere, key]

/-- A decorated sphere remains one if a point gets another label with the same sphere. -/
theorem isDefectSphere_setLabel {n : ℕ} {L : Fin (n + 1) → Type u}
    {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)} {i j : Fin n} (hj : (j : ℕ) = i + 1)
    {K : StratifiedComplex L (i + 1)} {p : ℕ} {x : L j.castSucc} (h : K.label {p} = some ⟨_, x⟩)
    (y : L j.castSucc) (hxy : adj j x = adj j y) (hK : IsDefectSphere adj K) :
    IsDefectSphere adj (setLabel h y) := by
  refine ⟨fun v hv => ?_, (underlying_setLabel h y).symm ▸ hK.2⟩
  rw [vertices, faces_setLabel] at hv
  obtain ⟨z, o, hz, hc, hm⟩ := hK.1 v hv
  rcases eq_or_ne v p with rfl | hvp
  · obtain rfl := Option.some.inj (hz.symm.trans h)
    obtain ⟨k, x', ε, S, e, hS, h₁, h₂, h₃, h₄⟩ :=
      hm.resolve_left fun h => (Fin.castSucc_lt_last j).ne h.1
    obtain rfl : j = k := Fin.castSucc_injective _ (congrArg Sigma.fst e)
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 e).2
    refine ⟨⟨_, y⟩, o, label_setLabel h y, hc, Or.inr ⟨j, y, ε, S, rfl, hS.trans (congrFun hxy ε),
      h₁, h₂, h₃, ?_⟩⟩
    rw [link_setLabel, ← joinSphere_congr hj x y o S]
    exact h₄
  · refine ⟨z, o, (label_setLabel_of_ne h y fun e => hvp (singleton_injective e)).trans hz, hc, ?_⟩
    rw [link_setLabel]
    exact hm

end DefectTQFT.StratifiedComplex

end
