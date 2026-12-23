/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Rename
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Names
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Isotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Reaches

/-!
# Rows of triangles with the names of their places

Triangles that lie in rows between lines of strips get the names of their places.  The state sum
stays the same.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsPlaced.exists_line`: the lines.
* `FurtherTheory.GraphHQFT.RibbonGraph.Reaches.exists_row`: the triangles with the new names.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum RibbonGraphB
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open FurtherTheorems.GraphHQFT (Region)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- **Placed triangles lie between lines.** -/
theorem IsPlaced.exists_line {J : Type} {tri : J → C(stdSimplex ℝ (Fin 3), W.W)}
    {h : Fin Γ.arcs × Bool} {p p' : ℝ × ℝ} {n : ℕ} {t : Fin n → Bool} {c : Fin n → Bool → J}
    (H : IsPlaced tri h p' (List.ofFn fun i => (t i, c i)) p) :
    ∃ line : Fin (n + 1) → Bool → ℝ, (line 0 = fun z => bif z then p.2 else p.1) ∧
      (line (Fin.last n) = fun z => bif z then p'.2 else p'.1) ∧
      (∀ i, line i.succ (!t i) = line i.castSucc (!t i)) ∧
      (∀ i, line i.succ (t i) < line i.castSucc (t i)) ∧
      ∀ i o q, tri (c i o) q = sheet (h, !o) (∑ j, q j • ![(line i.castSucc false, outward false),
        (line i.succ (t i), outward (t i)), (line i.castSucc true, outward true)] j) := by
  induction n generalizing p with
  | zero =>
    obtain rfl : p = p' := by simpa [IsPlaced] using H
    exact ⟨fun _ z => bif z then p.2 else p.1, rfl, rfl, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | succ n ih =>
    rw [List.ofFn_succ] at H
    obtain ⟨u, hu, ht, H⟩ := H
    obtain ⟨line, h₀, h₁, h₂, h₃, h₄⟩ := ih H
    have key : ∀ z, line 0 z = bif z == t 0 then u else bif z then p.2 else p.1 := fun z => by
      rw [h₀]
      cases t 0 <;> cases z <;> rfl
    refine ⟨Fin.cons (fun z => bif z then p.2 else p.1) line, rfl, ?_, Fin.cases ?_ fun i => h₂ i,
      Fin.cases ?_ fun i => h₃ i, Fin.cases (fun o q => ?_) fun i o q => h₄ i o q⟩
    · exact h₁
    · exact (key _).trans (by cases t 0 <;> rfl)
    · exact (key _).trans_lt (by cases h : t 0 <;> simp_all)
    · refine (ht o q).trans ?_
      have e : line 0 (t 0) = u := (key _).trans (by simp)
      rw [← e]
      rfl

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {G : Type w'} [Group G] {γ : Grading G C}
  {R : Reps k γ} {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {g : C(↥Γ.supportᶜ, X)} [Nonempty R.Label] {K : (Γ.Leg → List (Step R.Label)) → k}
  {z : (∀ q, Path (g q) x) → k}

omit [Nonempty R.Label] in
/-- A weight of rows sees the labels and states of the triangles only. -/
theorem _root_.FurtherTheorems.GraphHQFT.Region.isWeight_rowWeight {P : Region X x} {H : Type*}
    (K : (H → List (Step R.Label)) → k) (row : H → List (Bool × (Bool → P.Index))) :
    P.IsWeight R (P.rowWeight K row) := by
  intro χ χ' s s' h h'
  refine congrArg K (funext fun a => congrArg (List.map · (row a)) (funext fun t => ?_))
  exact congrArg₂ (Step.mk t.1) (funext fun o => funext fun m => h _ m) (funext fun o => h' _)

/-- **Triangles in rows, with the names of their places.** -/
theorem Reaches.exists_row (hγ : γ.IsGFusion k)
    (hd : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {n : Γ.Leg → ℕ} {t : ∀ l, Fin (n l) → Bool}
    (h : Reaches φ g K z fun l => List.ofFn (t l)) :
    ∃ y : ∀ l, Row (t l), ∀ η, (Γ.region g η (rowTri y)).IsRegular ∧
      (Γ.region g η (rowTri y)).sum φ R (fun χ s => K fun l => List.ofFn fun i =>
        ⟨t l i, fun o j => χ (rowTri y (⟨l, i⟩, o) (sideMiddlePoint j)),
          fun o => s (rowTri y (⟨l, i⟩, o) stdSimplex.barycenter)⟩) = z η := by
  obtain ⟨J, tri, row, hm, hp, hr, hj, hP⟩ := h
  have hc : ∀ l, ∃ c : Fin (n l) → Bool → J, row l = List.ofFn fun i => (t l i, c i) := fun l => by
    have hl : (row l).length = n l := by simpa using congrArg List.length (hm l)
    refine ⟨fun i => (row l)[i].2, List.ext_getElem (by simpa) fun i h h' => ?_⟩
    have h₁ := List.getElem_of_eq (hm l) (i := i) (by simpa)
    simp only [List.getElem_map, List.getElem_ofFn] at h₁ ⊢
    exact Prod.ext h₁ rfl
  choose c hc using hc
  obtain rfl : row = fun l => List.ofFn fun i => (t l i, c l i) := funext hc
  choose line h₀ h₁ h₂ h₃ h₄ using fun l => (hp l).exists_line
  let y l : Row (t l) := ⟨line l, fun z => by rw [h₀]; cases z <;> rfl,
    fun z => by rw [h₁]; cases z <;> rfl, h₂ l, h₃ l⟩
  have hinj : Injective fun a : (Σ l, Fin (n l)) × Bool => c a.1.1 a.1.2 a.2 := by
    rintro ⟨⟨l, i⟩, o⟩ ⟨⟨l', i'⟩, o'⟩ h
    obtain rfl : l = l' := by
      by_contra hl
      exact hr.ne hl _ (List.mem_ofFn.2 ⟨i, rfl⟩) _ (List.mem_ofFn.2 ⟨i', rfl⟩) o o' h
    obtain ⟨h₁, h₂⟩ := List.nodup_flatMap.1 (hr.nodup l)
    rw [List.pairwise_ofFn] at h₂
    have hmem : ∀ (f : Bool → J) o, f o ∈ [f true, f false] := fun f o => by cases o <;> simp
    have key : ∀ i i' o o', i < i' → c l i o ≠ c l i' o' := fun i i' o o' hi h =>
      h₂ hi (hmem _ o) (show c l i o ∈ [c l i' true, c l i' false] from h ▸ hmem _ o')
    obtain rfl : i = i' := by
      rcases lt_trichotomy i i' with hi | hi | hi
      exacts [(key _ _ o o' hi h).elim, hi, (key _ _ o' o hi h.symm).elim]
    have h₃ : c l i true ≠ c l i false := by simpa using h₁ _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    cases o <;> cases o'
    exacts [rfl, (h₃ h.symm).elim, (h₃ h).elim, rfl]
  have hsurj : Surjective fun a : (Σ l, Fin (n l)) × Bool => c a.1.1 a.1.2 a.2 := fun j => by
    obtain ⟨l, t, ht, o, rfl⟩ := hj j
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
    exact ⟨(⟨l, i⟩, o), rfl⟩
  let e : (Σ l, Fin (n l)) × Bool ≃ J := .ofBijective _ ⟨hinj, hsurj⟩
  have he : rowTri y = fun a => tri (e a) :=
    funext fun a => ContinuousMap.ext fun q => (h₄ a.1.1 a.1.2 a.2 q).symm
  refine ⟨y, fun η => ?_⟩
  obtain ⟨hP, -, hz⟩ := hP η
  have hP' : (Γ.region g η fun a => tri (e a)).IsRegular :=
    Region.IsRegular.rename (P := Γ.region g η tri) e hP
  rw [← hz, he]
  refine ⟨hP', Eq.trans ?_ (Region.sum_withTriangles hP (e.surjective.range_comp tri) hP' hγ hd
    (Region.isWeight_rowWeight _ _))⟩
  refine congrArg (Region.sum _ φ R) (funext₂ fun χ s => congrArg K (funext fun l => Eq.symm ?_))
  exact List.map_ofFn

end FurtherTheory.GraphHQFT.RibbonGraph

end
