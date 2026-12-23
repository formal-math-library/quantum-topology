/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ArcChange
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ConeArcBehind

/-!
# The weight of a graph for new faces behind an arc

## Main results

* `FurtherTheory.GraphHQFT.Dress.coneSum_openWeight_behind`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum Function
open FurtherTheorems.GraphHQFT (coneSum coneSum_sum)

universe w w' v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal]

/-- The vector of a strand whose diagonals rise. -/
theorem halfStrand_true {Λ : Type*} (obj : Λ → C) {U V : C} {y y' : ∀ L R : C, L ⟶ V ⊗ R}
    (hy : y = y') (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A) {ρ : Bool → Bool} (hρ : ρ = fun _ => true)
    (nr : Bool → Fin 3 → Λ) {fr fr' : Bool → Fin 3 → Λ} (hf : fr = fr') (t : Bool → ℕ)
    {s s' : Bool → ℕ} (hs : s = s') :
    halfStrand k y κ ρ (fun near o i => obj (cond near nr fr o i)) (fun near => cond near t s) =
      passFront k (passBack k (obj (fr' true 2)) (y' (obj (fr' true 0)) (obj (fr' false 0)))
        (obj (fr' true 1)) (obj (fr' false 1)) s') (obj (nr true 1)) (obj (nr false 1)) t
          (κ (obj (nr true 0))) := by
  subst hy hρ hf hs
  exact strand_true _ _ _ _ fun near => cond near t s

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {ι : Type} (tip : ι → Fin Γ.arcs × Bool)
  (r₀ : Fin Γ.arcs)

/-- The labels of the triangles in the middle of the arc `r₀` are replaced by `μ` at the sides of
the arc and `ν` behind it. -/
def changeBehind {Λ : Type*} (lab : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → Λ) (μ ν : Bool → Λ)
    (h : Γ.Leg ⊕ ι) (near : Bool) : Bool → Fin 3 → Λ :=
  cond near (lab h true) fun o => if (endOf tip h).1 = r₀ then
    ![μ (o == (endOf tip h).2), lab h false o 1, ν (endOf tip h).2] else lab h false o

namespace Dress

variable {tip} {r₀} (d : Dress F Γ tip) (ρ : Γ.Flank → Bool) (out : ι → Bool) (b : ι → ℕ)
  {Λ : Type*} (obj : Λ → C) (lab : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → Λ)
  (st : Γ.Leg ⊕ ι → Bool → Bool → ℕ)
  (hm : IsMatched fun (l : Γ.Leg) near o i => obj (lab (.inl l) near o i))
  {G : Type w'} [Group G] {γ : Grading G C} (hγ : γ.IsGFusion k) (ht : Surjective (endOf tip))
  (hρ : ∀ e o, ρ ((r₀, e), o) = true) (l : Bool → Γ.Leg ⊕ ι) (hl : ∀ e, endOf tip (l e) = (r₀, e))
  (hl' : ∀ h, (endOf tip h).1 = r₀ → h = l (endOf tip h).2)

include hm hγ ht hρ hl hl'

/-- **The weight of a dressed graph as a function of one arc** is multilinear in its vectors. -/
theorem exists_openWeight_behind [Finite ι] : ∃ (T : Finset (Fin Γ.arcs → ℕ))
    (Φ : (Fin Γ.arcs → ℕ) → MultilinearMap k (fun e : Bool => obj (lab (l e) false true 1) ⟶
      F.obj (signed ((endOf tip (l e)).2 != false) (d.mid (endOf tip (l e)).1)) ⊗
        obj (lab (l e) false false 1)) k), ∀ μ ν r,
      d.openWeight (k := k) ρ out b (fun h near o i => obj (changeBehind tip r₀ lab μ ν h near o i))
          (changeState tip r₀ st r) =
        ∑ m ∈ T, ∑ n ∈ Finset.range (Module.finrank k
          (obj (μ true) ⟶ F.obj (d.mid r₀) ⊗ obj (μ false))), Φ m fun e =>
            passBack k (obj (ν e)) (fromMiddle k F (d.mid (endOf tip (l e)).1) n
              (obj (μ (true == e))) (obj (μ (false == e))) (endOf tip (l e)).2)
              (obj (lab (l e) false true 1)) (obj (lab (l e) false false 1)) fun o => r (e, o) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨Θ, hΘ⟩ := d.exists_value (k := k) (ob := fun h near o i => obj (lab h near o i)) out b hm
  have hne : l true ≠ l false := fun h => by
    have := (hl true).symm.trans ((congrArg (endOf tip) h).trans (hl false))
    simp at this
  -- the vector at an end from that in the middle
  let L (e : Bool) : (obj (lab (l e) false true 1) ⟶
      F.obj (signed ((endOf tip (l e)).2 != false) (d.mid (endOf tip (l e)).1)) ⊗
        obj (lab (l e) false false 1)) →ₗ[k]
          d.Strand (fun h near o i => obj (lab h near o i)) (l e) :=
    { toFun v := passFront k v (obj (lab (l e) true true 1)) (obj (lab (l e) true false 1))
        (st (l e) true) (d.pass (l e) (obj (lab (l e) true true 0)))
      map_add' _ _ := by simp [passFront]
      map_smul' _ _ := by simp [passFront] }
  let g (m : Fin Γ.arcs → ℕ) (u : ∀ e : Bool, obj (lab (l e) false true 1) ⟶
      F.obj (signed ((endOf tip (l e)).2 != false) (d.mid (endOf tip (l e)).1)) ⊗
        obj (lab (l e) false false 1)) : ∀ h, d.Strand (fun h near o i => obj (lab h near o i)) h :=
    update (update (d.strandVec (k := k) ρ _ st m) (l true) (L true (u true))) (l false)
      (L false (u false))
  have hgl : ∀ m u e, g m u (l e) = L e (u e) := fun m u e => by
    cases e
    exacts [update_self .., (update_of_ne hne _ _).trans (update_self ..)]
  have hgo : ∀ m u h, (∀ e, h ≠ l e) → g m u h = d.strandVec ρ _ st m h := fun m u h hh =>
    (update_of_ne (hh false) _ _).trans (update_of_ne (hh true) _ _)
  have hg : ∀ m, ∃ Φ : MultilinearMap k _ k, ∀ u, Φ u = Θ (g m u) := fun m => by
    refine Θ.exists_comp l (g m) (fun u e => ?_) fun u e v h hh => ?_
    · simp only [hgl, update_self]
      exact ⟨(L e).map_add, (L e).map_smul⟩
    · by_cases h' : ∃ e', h = l e'
      · obtain ⟨e', rfl⟩ := h'
        rw [hgl, hgl, update_of_ne fun h => hh (congrArg l h)]
      · rw [hgo _ _ _ fun e' h => h' ⟨e', h⟩, hgo _ _ _ fun e' h => h' ⟨e', h⟩]
  choose Φ hΦ using hg
  choose q hq using fun r => ht (r, true)
  -- the number of states of an arc in its middle
  let rk (lab : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → Λ) (r : Fin Γ.arcs) : ℕ :=
    Module.finrank k (obj (lab (q r) false true (bif ρ ((r, true), false) then 0 else 2)) ⟶
      F.obj (d.mid r) ⊗ obj (lab (q r) false false (bif ρ ((r, true), true) then 0 else 2)))
  refine ⟨Fintype.piFinset (update (fun r => Finset.range (rk lab r)) r₀ {0}), Φ, fun μ ν r => ?_⟩
  have hm' : IsMatched fun (l : Γ.Leg) near o i =>
    obj (changeBehind tip r₀ lab μ ν (.inl l) near o i) := ⟨hm.bottom, hm.top⟩
  have h₂ : ∀ y : ∀ h, d.Strand (fun h near o i => obj (changeBehind tip r₀ lab μ ν h near o i)) h,
      d.value (k := k) out b hm' y = Θ y := fun y => (hΘ y).symm
  refine (d.openWeight_eq (k := k) ρ out b (changeState tip r₀ st r) hm' hγ).trans ?_
  rw [finsum_eq_sum_piFinset (rk (changeBehind tip r₀ lab μ ν)) fun m r' hr => ?_]
  · rw [Fintype.sum_piFinset_update _ r₀ 0]
    refine Finset.sum_congr (congrArg Fintype.piFinset (funext fun r' => ?_)) fun m _ =>
      Finset.sum_congr (congrArg Finset.range ?_) fun n _ => ?_
    · by_cases hr : r' = r₀
      · subst hr
        rw [update_self, update_self]
      · rw [update_of_ne hr, update_of_ne hr]
        have h₃ : ∀ o, changeBehind tip r₀ lab μ ν (q r') false o = lab (q r') false o := fun o =>
          if_neg (by rwa [hq])
        simp only [rk]
        rw [h₃, h₃]
    · have h₃ : ∀ o i, ρ ((r₀, true), i) = true → changeBehind tip r₀ lab μ ν (q r₀) false o
          (bif ρ ((r₀, true), i) then 0 else 2) = μ (o == true) := fun o i hi => by
        have h : changeBehind tip r₀ lab μ ν (q r₀) false o = _ := if_pos (by rw [hq])
        rw [h, hi, hq]
        rfl
      exact congrArg₂ (fun X Y => Module.finrank k (obj X ⟶ F.obj (d.mid r₀) ⊗ obj Y))
        (h₃ true false (hρ _ _)) (h₃ false true (hρ _ _))
    · let y : ∀ h, d.Strand (fun h near o i => obj (lab h near o i)) h := d.strandVec (k := k) ρ
        (fun h near o i => obj (changeBehind tip r₀ lab μ ν h near o i)) (changeState tip r₀ st r)
          (update m r₀ n)
      let u (e : Bool) : obj (lab (l e) false true 1) ⟶ F.obj (signed ((endOf tip (l e)).2 != false)
          (d.mid (endOf tip (l e)).1)) ⊗ obj (lab (l e) false false 1) :=
        passBack k (obj (ν e)) (fromMiddle k F (d.mid (endOf tip (l e)).1) n
          (obj (μ (true == e))) (obj (μ (false == e))) (endOf tip (l e)).2)
            (obj (lab (l e) false true 1)) (obj (lab (l e) false false 1)) fun o => r (e, o)
      have hy : y = g m u := by
        funext h
        by_cases hr : (endOf tip h).1 = r₀
        · obtain ⟨e, rfl⟩ : ∃ e, h = l e := ⟨_, hl' h hr⟩
          rw [hgl]
          have hn : update m r₀ n (endOf tip (l e)).1 = n := by
            rw [hl]
            exact update_self ..
          have h₃ := halfStrand_true (k := k) obj
            (y := fun L R => fromMiddle k F (d.mid (endOf tip (l e)).1)
              (update m r₀ n (endOf tip (l e)).1) L R (endOf tip (l e)).2) (by rw [hn])
            (d.pass (l e)) (ρ := fun o => ρ (endOf tip (l e), !o)) (funext fun o => by rw [hl, hρ])
            (lab (l e) true) (fr := fun o => if (endOf tip (l e)).1 = r₀ then
              ![μ (o == (endOf tip (l e)).2), lab (l e) false o 1, ν (endOf tip (l e)).2] else
                lab (l e) false o)
            (fr' := fun o => ![μ (o == e), lab (l e) false o 1, ν e])
            (funext fun o => (if_pos hr).trans (by rw [hl])) (st (l e) true)
            (s := fun o => if (endOf tip (l e)).1 = r₀ then r ((endOf tip (l e)).2, o)
              else st (l e) false o) (s' := fun o => r (e, o))
            (funext fun o => (if_pos hr).trans (by rw [hl]))
          cases e
          exacts [h₃, h₃]
        · rw [hgo _ _ _ fun e he => hr (by rw [he, hl])]
          have h₃ : changeBehind tip r₀ lab μ ν h = lab h := funext fun near => by
            cases near
            exacts [funext fun o => if_neg hr, rfl]
          have h₄ : changeState tip r₀ st r h = st h := funext fun near => by
            cases near
            exacts [funext fun o => if_neg hr, rfl]
          have hn : update m r₀ n (endOf tip h).1 = m (endOf tip h).1 := update_of_ne hr _ _
          have h₆ := halfStrand_heq (k := k) (V := F.obj (signed ((endOf tip h).2 != false)
            (d.mid (endOf tip h).1))) rfl (y' := fun L R => fromMiddle k F (d.mid (endOf tip h).1)
              (update m r₀ n (endOf tip h).1) L R (endOf tip h).2) (heq_of_eq (by rw [hn]))
            (HEq.refl (d.pass h)) (fun o => ρ (endOf tip h, !o))
            (ob' := fun near o i => obj (changeBehind tip r₀ lab μ ν h near o i))
            (ob := fun near o i => obj (lab h near o i)) (by rw [h₃]) h₄
          exact eq_of_heq h₆
      exact (h₂ _).trans ((congrArg Θ hy).trans (hΦ m u).symm)
  · refine (h₂ _).trans (Θ.map_coord_zero (q r') (halfStrand_eq_zero (by rw [hq]) _ _ _ _ ?_))
    rw [hq]
    exact hr

omit hm ht hρ hl hl' in
/-- `coneSum_behind_arc` for an arc in a family. -/
theorem coneSum_behind_arc_of_eq {R : Reps k γ}
    (hB : ∀ a b c n, R.B a b c n = vec k (R.obj b) (R.obj a ⊗ R.obj c) n)
    (hB' : ∀ a b c n, R.B' a b c n = covec k (R.obj b) (R.obj a ⊗ R.obj c) n)
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {I : Type*} {x : Bool → I × Bool} {r₀ : I}
    (hx : ∀ e, x e = (r₀, e)) {mid : I → D} {g h : G} (hV : γ.component h (F.obj (mid r₀)))
    {x₀ x₁ : Bool → R.Label} {y : Bool × Bool → R.Label} (s : Bool × Bool → ℕ)
    (Θ : MultilinearMap k (fun e => R.obj (y (e, true)) ⟶
      F.obj (signed ((x e).2 != false) (mid (x e).1)) ⊗ R.obj (y (e, false))) k) :
    coneSum R 1 true (fun i => !i.2) (fun i => i.2 == i.1) Prod.fst g y x₀ x₁ s (fun μ ν r =>
        ∑ n ∈ Finset.range (Module.finrank k (R.obj (μ true) ⟶ F.obj (mid r₀) ⊗ R.obj (μ false))),
          Θ fun e => passBack k (R.obj (ν e)) (fromMiddle k F (mid (x e).1) n
            (R.obj (μ (true == e))) (R.obj (μ (false == e))) (x e).2) (R.obj (y (e, true)))
              (R.obj (y (e, false))) fun o => r (e, o)) =
      ∑ n ∈ Finset.range (Module.finrank k (R.obj (x₀ true) ⟶ F.obj (mid r₀) ⊗ R.obj (x₀ false))),
        Θ fun e => passBack k (R.obj (x₁ e)) (fromMiddle k F (mid (x e).1) n
          (R.obj (x₀ (true == e))) (R.obj (x₀ (false == e))) (x e).2) (R.obj (y (e, true)))
            (R.obj (y (e, false))) fun o => s (e, o) := by
  obtain rfl : x = fun e => (r₀, e) := funext hx
  have h : ∀ (x₀ x₁ : Bool → R.Label) s n, frontMiddle R F (mid r₀) y x₀ x₁ s n = fun e =>
      passBack k (R.obj (x₁ e)) (fromMiddle k F (mid r₀) n (R.obj (x₀ (true == e)))
        (R.obj (x₀ (false == e))) e) (R.obj (y (e, true))) (R.obj (y (e, false))) fun o =>
          s (e, o) := fun x₀ x₁ s n => funext fun e => by
    rw [frontMiddle, hB, hB']
    rfl
  simp only [← h]
  exact coneSum_behind_arc R F hγ hdim hV y x₀ x₁ s Θ

omit hm in
/-- **The sum over a cone behind an arc** is the weight itself. -/
theorem coneSum_openWeight_behind [Finite ι] {R : Reps k γ}
    (hB : ∀ a b c n, R.B a b c n = vec k (R.obj b) (R.obj a ⊗ R.obj c) n)
    (hB' : ∀ a b c n, R.B' a b c n = covec k (R.obj b) (R.obj a ⊗ R.obj c) n)
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {g h : G}
    (hV : γ.component h (F.obj (d.mid r₀))) (lab : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → R.Label)
    (hm : IsMatched fun (l : Γ.Leg) near o i => R.obj (lab (.inl l) near o i))
    {x₀ x₁ : Bool → R.Label} (h₀ : ∀ e o, lab (l e) false o 0 = x₀ (o == e))
    (h₁ : ∀ e o, lab (l e) false o 2 = x₁ e) :
    coneSum R 1 true (fun i => !i.2) (fun i : Bool × Bool => i.2 == i.1) Prod.fst g
        (fun i => lab (l i.1) false i.2 1) x₀ x₁ (fun i => st (l i.1) false i.2) (fun μ ν r =>
          d.openWeight (k := k) ρ out b
            (fun h near o i => R.obj (changeBehind tip r₀ lab μ ν h near o i))
            (changeState tip r₀ st r)) =
      d.openWeight ρ out b (fun h near o i => R.obj (lab h near o i)) st := by
  obtain ⟨T, Φ, h⟩ := d.exists_openWeight_behind (k := k) ρ out b R.obj lab st hm hγ ht hρ l hl hl'
  have h₂ := h x₀ x₁ fun i => st (l i.1) false i.2
  have h₃ : changeBehind tip r₀ lab x₀ x₁ = lab := by
    funext h near
    cases near
    · funext o
      by_cases hr : (endOf tip h).1 = r₀
      · obtain ⟨e, rfl⟩ : ∃ e, h = l e := ⟨_, hl' h hr⟩
        refine (if_pos hr).trans (funext fun i => ?_)
        rw [hl]
        fin_cases i
        exacts [(h₀ e o).symm, rfl, (h₁ e o).symm]
      · exact if_neg hr
    · rfl
  have h₄ : changeState tip r₀ st (fun i => st (l i.1) false i.2) = st := by
    funext h near
    cases near
    · funext o
      by_cases hr : (endOf tip h).1 = r₀
      · obtain ⟨e, rfl⟩ : ∃ e, h = l e := ⟨_, hl' h hr⟩
        refine (if_pos hr).trans ?_
        rw [hl]
      · exact if_neg hr
    · rfl
  rw [h₃, h₄] at h₂
  refine Eq.trans ?_ h₂.symm
  rw [← Finset.sum_congr rfl fun m _ => coneSum_behind_arc_of_eq (F := F) hγ hB hB' hdim (g := g)
    (x := fun e => endOf tip (l e)) hl (mid := d.mid) hV (x₀ := x₀) (x₁ := x₁)
    (y := fun i => lab (l i.1) false i.2 1) (fun i => st (l i.1) false i.2) (Φ m), ← coneSum_sum]
  exact congrArg _ (funext₃ h)

end Dress

end FurtherTheory.GraphHQFT

end
