/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ConeArc
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.MiddleSum

/-!
# The weight of a graph as a function of one arc

The weight of a dressed graph is a multilinear function of the vectors of one arc.  So when the
colour of the arc in its middle changes, the sum over the cone in front of the arc is the old
weight.

## Main definitions

* `FurtherTheory.GraphHQFT.changeFar`: labels of the triangles at an arc.

## Main results

* `FurtherTheory.GraphHQFT.Dress.coneSum_arc`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum Function
open FurtherTheorems.GraphHQFT (coneSum coneSum_sum)

universe w w' v v'' u u'

noncomputable section

/-- A sum over families where one member is summed apart. -/
theorem Fintype.sum_piFinset_update {I N A : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid A]
    (T : I → Finset N) (i : I) (a : N) (f : (I → N) → A) : ∑ m ∈ Fintype.piFinset T, f m =
      ∑ m ∈ Fintype.piFinset (update T i {a}), ∑ n ∈ T i, f (update m i n) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun m => (update m i a, m i)) (fun q => update q.1 i q.2) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Fintype.mem_piFinset] at hm
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => ?_, hm i⟩
    by_cases h : j = i
    · subst h
      simp
    · simpa only [update_of_ne h] using hm j
  · intro q hq
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hq
    rw [Fintype.mem_piFinset] at h₁ ⊢
    intro j
    by_cases h : j = i
    · subst h
      simpa using h₂
    · simpa only [update_of_ne h] using h₁ j
  · intro m _
    simp
  · intro q hq
    have h := Fintype.mem_piFinset.1 (Finset.mem_product.1 hq).1 i
    rw [update_self, Finset.mem_singleton] at h
    refine Prod.ext ?_ (by simp)
    simp [← h]
  · intro m _
    simp

namespace FurtherTheory.GraphHQFT

section Strand

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- The vector of a strand whose diagonals fall. -/
theorem halfStrand_false {Λ : Type*} (obj : Λ → C) {U V : C} {y y' : ∀ L R : C, L ⟶ V ⊗ R}
    (hy : y = y') (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A) {ρ : Bool → Bool} (hρ : ρ = fun _ => false)
    (nr : Bool → Fin 3 → Λ) {fr fr' : Bool → Fin 3 → Λ} (hf : fr = fr') (t : Bool → ℕ)
    {s s' : Bool → ℕ} (hs : s = s') :
    halfStrand k y κ ρ (fun near o i => obj (cond near nr fr o i)) (fun near => cond near t s) =
      passBack k (obj (nr true 2)) (passFront k (y' (obj (fr' true 2)) (obj (fr' false 2)))
        (obj (fr' true 1)) (obj (fr' false 1)) s' (κ (obj (fr' true 0)))) (obj (nr true 1))
        (obj (nr false 1)) t := by
  subst hy hρ hf hs
  exact strand_false _ _ _ _ fun near => cond near t s

/-- A strand vanishes for a state of its middle that is too large. -/
theorem halfStrand_eq_zero {D : Type u'} [Category.{v''} D] [MonoidalCategory D]
    [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal] {V : D} {U : C} {e : Bool}
    (he : e = true) {m : ℕ} (κ : ∀ A : C, A ⊗ F.obj (signed (e != false) V) ⟶ U ⊗ A)
    (ρ : Bool → Bool) (ob : Bool → Bool → Fin 3 → C) (s : Bool → Bool → ℕ)
    (h : Module.finrank k (ob false true (bif ρ true then 0 else 2) ⟶
      F.obj V ⊗ ob false false (bif ρ false then 0 else 2)) ≤ m) :
    halfStrand k (fun L R => fromMiddle k F V m L R e) κ ρ ob s = 0 := by
  subst he
  have h₀ : fromMiddle k F V m (ob false true (bif ρ true then 0 else 2))
      (ob false false (bif ρ false then 0 else 2)) true = 0 := vec_eq_zero h
  simp [halfStrand, h₀, strand]

/-- The vectors of equal strands. -/
theorem halfStrand_heq {U V V' : C} (hV : V' = V) {y' : ∀ L R : C, L ⟶ V' ⊗ R}
    {y : ∀ L R : C, L ⟶ V ⊗ R} (hy : y' ≍ y) {κ' : ∀ A : C, A ⊗ V' ⟶ U ⊗ A}
    {κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A} (hκ : κ' ≍ κ) (ρ : Bool → Bool) {ob' ob : Bool → Bool → Fin 3 → C}
    (hob : ob' = ob) {s' s : Bool → Bool → ℕ} (hs : s' = s) :
    halfStrand k y' κ' ρ ob' s' ≍ halfStrand k y κ ρ ob s := by
  subst hV hob hs
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hκ
  rfl

end Strand

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal]
  {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {ι : Type} (tip : ι → Fin Γ.arcs × Bool)
  (r₀ : Fin Γ.arcs)

section Labels

variable {Λ : Type*} (lab : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → Λ)
  (st : Γ.Leg ⊕ ι → Bool → Bool → ℕ) (μ ν : Bool → Λ) (r : Bool × Bool → ℕ)

/-- The labels of the triangles in the middle of the arc `r₀` are replaced by `μ` in front of the
arc and `ν` at its sides. -/
def changeFar (h : Γ.Leg ⊕ ι) (near : Bool) : Bool → Fin 3 → Λ :=
  cond near (lab h true) fun o => if (endOf tip h).1 = r₀ then
    ![μ (endOf tip h).2, lab h false o 1, ν (o == (endOf tip h).2)] else lab h false o

/-- The states of the triangles in the middle of the arc `r₀` are replaced by `r`. -/
def changeState (h : Γ.Leg ⊕ ι) (near : Bool) : Bool → ℕ :=
  cond near (st h true) fun o => if (endOf tip h).1 = r₀ then r ((endOf tip h).2, o)
    else st h false o

end Labels

namespace Dress

variable {tip} {r₀} (d : Dress F Γ tip) (ρ : Γ.Flank → Bool) (out : ι → Bool) (b : ι → ℕ)
  {Λ : Type*} (obj : Λ → C) (lab : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → Λ)
  (st : Γ.Leg ⊕ ι → Bool → Bool → ℕ)
  (hm : IsMatched fun (l : Γ.Leg) near o i => obj (lab (.inl l) near o i))
  {G : Type w'} [Group G] {γ : Grading G C} (hγ : γ.IsGFusion k) (ht : Surjective (endOf tip))
  (hρ : ∀ e o, ρ ((r₀, e), o) = false) (l : Bool → Γ.Leg ⊕ ι) (hl : ∀ e, endOf tip (l e) = (r₀, e))
  (hl' : ∀ h, (endOf tip h).1 = r₀ → h = l (endOf tip h).2)

include hm hγ ht hρ hl hl'

/-- **The weight of a dressed graph as a function of one arc** is multilinear in its vectors. -/
theorem exists_openWeight_arc [Finite ι] : ∃ (T : Finset (Fin Γ.arcs → ℕ))
    (Φ : (Fin Γ.arcs → ℕ) → MultilinearMap k (fun e : Bool => obj (lab (l e) false true 1) ⟶
      F.obj (signed ((endOf tip (l e)).2 != false) (d.near (l e))) ⊗
        obj (lab (l e) false false 1)) k),
    ∀ (mid : Fin Γ.arcs → D) (pass : ∀ h (A : C),
      A ⊗ F.obj (signed ((endOf tip h).2 != false) (mid (endOf tip h).1)) ⟶
        F.obj (signed ((endOf tip h).2 != false) (d.near h)) ⊗ A),
      (∀ r ≠ r₀, mid r = d.mid r) → (∀ h, (endOf tip h).1 ≠ r₀ → pass h ≍ d.pass h) → ∀ μ ν r,
      openWeight (k := k) ⟨mid, d.near, pass, d.hom⟩ ρ out b
          (fun h near o i => obj (changeFar tip r₀ lab μ ν h near o i))
          (changeState tip r₀ st r) =
        ∑ m ∈ T, ∑ n ∈ Finset.range (Module.finrank k
          (obj (ν true) ⟶ F.obj (mid r₀) ⊗ obj (ν false))), Φ m fun e =>
            passBetween
              (vec k (obj (lab (l e) false true 1)) (obj (μ e) ⊗ obj (ν e)) (r (e, true)))
              (fromMiddle k F (mid (endOf tip (l e)).1) n (obj (ν e)) (obj (ν !e))
                (endOf tip (l e)).2) (pass (l e) (obj (μ e)))
              (covec k (obj (lab (l e) false false 1)) (obj (μ e) ⊗ obj (ν !e))
                (r (e, false))) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨Θ, hΘ⟩ := d.exists_value (k := k) (ob := fun h near o i => obj (lab h near o i)) out b hm
  have hne : l true ≠ l false := fun h => by
    have := (hl true).symm.trans ((congrArg (endOf tip) h).trans (hl false))
    simp at this
  -- the vector at an end from that in the middle
  let L (e : Bool) : (obj (lab (l e) false true 1) ⟶
      F.obj (signed ((endOf tip (l e)).2 != false) (d.near (l e))) ⊗ obj (lab (l e) false false 1))
        →ₗ[k] d.Strand (fun h near o i => obj (lab h near o i)) (l e) :=
    { toFun v := passBack k (obj (lab (l e) true true 2)) v (obj (lab (l e) true true 1))
        (obj (lab (l e) true false 1)) (st (l e) true)
      map_add' _ _ := by simp [passBack]
      map_smul' _ _ := by simp [passBack] }
  let g (m : Fin Γ.arcs → ℕ) (u : ∀ e : Bool, obj (lab (l e) false true 1) ⟶
      F.obj (signed ((endOf tip (l e)).2 != false) (d.near (l e))) ⊗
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
  let rk (mid : Fin Γ.arcs → D) (lab : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → Λ) (r : Fin Γ.arcs) : ℕ :=
    Module.finrank k (obj (lab (q r) false true (bif ρ ((r, true), false) then 0 else 2)) ⟶
      F.obj (mid r) ⊗ obj (lab (q r) false false (bif ρ ((r, true), true) then 0 else 2)))
  refine ⟨Fintype.piFinset (update (fun r => Finset.range (rk d.mid lab r)) r₀ {0}), Φ,
    fun mid pass hmid hpass μ ν r => ?_⟩
  let d' : Dress F Γ tip := ⟨mid, d.near, pass, d.hom⟩
  have hm' : IsMatched fun (l : Γ.Leg) near o i =>
    obj (changeFar tip r₀ lab μ ν (.inl l) near o i) := ⟨hm.bottom, hm.top⟩
  have h₂ : ∀ y : ∀ h, d'.Strand (fun h near o i => obj (changeFar tip r₀ lab μ ν h near o i)) h,
      d'.value (k := k) out b hm' y = Θ y := fun y => (hΘ y).symm
  refine (d'.openWeight_eq (k := k) ρ out b (changeState tip r₀ st r) hm' hγ).trans ?_
  rw [finsum_eq_sum_piFinset (rk mid (changeFar tip r₀ lab μ ν)) fun m r' hr => ?_]
  · rw [Fintype.sum_piFinset_update _ r₀ 0]
    refine Finset.sum_congr (congrArg Fintype.piFinset (funext fun r' => ?_)) fun m _ =>
      Finset.sum_congr (congrArg Finset.range ?_) fun n _ => ?_
    · by_cases hr : r' = r₀
      · subst hr
        rw [update_self, update_self]
      · rw [update_of_ne hr, update_of_ne hr]
        have h₃ : ∀ o, changeFar tip r₀ lab μ ν (q r') false o = lab (q r') false o := fun o =>
          if_neg (by rwa [hq])
        simp only [rk]
        rw [h₃, h₃, hmid r' hr]
    · have h₃ : ∀ o i, ρ ((r₀, true), i) = false → changeFar tip r₀ lab μ ν (q r₀) false o
          (bif ρ ((r₀, true), i) then 0 else 2) = ν (o == true) := fun o i hi => by
        have h : changeFar tip r₀ lab μ ν (q r₀) false o = _ := if_pos (by rw [hq])
        rw [h, hi, hq]
        rfl
      exact congrArg₂ (fun X Y => Module.finrank k (obj X ⟶ F.obj (mid r₀) ⊗ obj Y))
        (h₃ true false (hρ _ _)) (h₃ false true (hρ _ _))
    · let y : ∀ h, d.Strand (fun h near o i => obj (lab h near o i)) h := d'.strandVec (k := k) ρ
        (fun h near o i => obj (changeFar tip r₀ lab μ ν h near o i)) (changeState tip r₀ st r)
          (update m r₀ n)
      let u (e : Bool) : obj (lab (l e) false true 1) ⟶ F.obj (signed ((endOf tip (l e)).2 != false)
          (d.near (l e))) ⊗ obj (lab (l e) false false 1) :=
        passBetween (vec k (obj (lab (l e) false true 1)) (obj (μ e) ⊗ obj (ν e)) (r (e, true)))
          (fromMiddle k F (mid (endOf tip (l e)).1) n (obj (ν e)) (obj (ν !e)) (endOf tip (l e)).2)
          (pass (l e) (obj (μ e)))
          (covec k (obj (lab (l e) false false 1)) (obj (μ e) ⊗ obj (ν !e)) (r (e, false)))
      have hy : y = g m u := by
        funext h
        by_cases hr : (endOf tip h).1 = r₀
        · obtain ⟨e, rfl⟩ : ∃ e, h = l e := ⟨_, hl' h hr⟩
          rw [hgl]
          have hn : update m r₀ n (endOf tip (l e)).1 = n := by
            rw [hl]
            exact update_self ..
          have h₃ := halfStrand_false (k := k) obj
            (y := fun L R => fromMiddle k F (mid (endOf tip (l e)).1)
              (update m r₀ n (endOf tip (l e)).1) L R (endOf tip (l e)).2) (by rw [hn]) (pass (l e))
            (ρ := fun o => ρ (endOf tip (l e), !o)) (funext fun o => by rw [hl, hρ])
            (lab (l e) true) (fr := fun o => if (endOf tip (l e)).1 = r₀ then
              ![μ (endOf tip (l e)).2, lab (l e) false o 1, ν (o == (endOf tip (l e)).2)] else
                lab (l e) false o)
            (fr' := fun o => ![μ e, lab (l e) false o 1, ν (o == e)])
            (funext fun o => (if_pos hr).trans (by rw [hl])) (st (l e) true)
            (s := fun o => if (endOf tip (l e)).1 = r₀ then r ((endOf tip (l e)).2, o)
              else st (l e) false o) (s' := fun o => r (e, o))
            (funext fun o => (if_pos hr).trans (by rw [hl]))
          cases e
          exacts [h₃, h₃]
        · rw [hgo _ _ _ fun e he => hr (by rw [he, hl])]
          have h₃ : changeFar tip r₀ lab μ ν h = lab h := funext fun near => by
            cases near
            exacts [funext fun o => if_neg hr, rfl]
          have h₄ : changeState tip r₀ st r h = st h := funext fun near => by
            cases near
            exacts [funext fun o => if_neg hr, rfl]
          have h₅ : ∀ {V V' : D} (_ : V' = V) {m m' : ℕ} (_ : m' = m) (e : Bool),
              (fun L R => fromMiddle k F V' m' L R e) ≍ fun L R => fromMiddle k F V m L R e := by
            rintro V _ rfl m _ rfl e
            rfl
          have hn : update m r₀ n (endOf tip h).1 = m (endOf tip h).1 := update_of_ne hr _ _
          have h₆ := halfStrand_heq (k := k)
            (congrArg (fun V => F.obj (signed ((endOf tip h).2 != false) V)) (hmid _ hr))
            (h₅ (hmid _ hr) hn (endOf tip h).2) (hpass h hr) (fun o => ρ (endOf tip h, !o))
            (ob' := fun near o i => obj (changeFar tip r₀ lab μ ν h near o i))
            (ob := fun near o i => obj (lab h near o i)) (by rw [h₃]) h₄
          exact eq_of_heq h₆
      exact (h₂ _).trans ((congrArg Θ hy).trans (hΦ m u).symm)
  · refine (h₂ _).trans (Θ.map_coord_zero (q r') (halfStrand_eq_zero (by rw [hq]) _ _ _ _ ?_))
    rw [hq]
    exact hr

omit hm ht hρ hl hl' in
/-- `coneSum_arc` for an arc in a family. -/
theorem coneSum_arc_of_eq {R : Reps k γ}
    (hB : ∀ a b c n, R.B a b c n = vec k (R.obj b) (R.obj a ⊗ R.obj c) n)
    (hB' : ∀ a b c n, R.B' a b c n = covec k (R.obj b) (R.obj a ⊗ R.obj c) n) {I : Type*}
    {x : Bool → I × Bool} {r₀ : I} (hx : ∀ e, x e = (r₀, e)) {mid mid' : I → D} {g dV dW : G}
    {A N : Bool → R.Label} {y : Bool × Bool → R.Label} (s : Bool × Bool → ℕ) {U : Bool → C}
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (hV : γ.component dV (F.obj (mid r₀)))
    (hW : γ.component dW (F.obj (mid' r₀))) (hd : g * dW = dV * g)
    (θ : ∀ J ∈ R.labelsOfDegree g, ∀ x : I × Bool, x.1 = r₀ → (R.obj J ⊗ F.obj (signed
      (x.2 != false) (mid' x.1)) ≅ F.obj (signed (x.2 != false) (mid x.1)) ⊗ R.obj J))
    (hθ : ∀ J hJ, R.obj J ◁ cup F (mid' r₀) ≫ (α_ _ _ _).inv ≫
      (θ J hJ (r₀, false) rfl).hom ▷ F.obj (mid' r₀) ≫ (α_ _ _ _).hom ≫
        F.obj ((mid r₀)ᘁ : D) ◁ (θ J hJ (r₀, true) rfl).hom =
          (ρ_ _).hom ≫ (λ_ _).inv ≫ cup F (mid r₀) ▷ R.obj J ≫ (α_ _ _ _).hom)
    (κ : ∀ e, R.obj (A e) ⊗ F.obj (signed ((x e).2 != false) (mid (x e).1)) ⟶ U e ⊗ R.obj (A e))
    (κ' : ∀ e j, R.obj j ⊗ F.obj (signed ((x e).2 != false) (mid' (x e).1)) ⟶ U e ⊗ R.obj j)
    (hκ : ∀ e (he : (x e).1 = r₀) J hJ, ∀ j ∈ R.labelsOfDegree ((A e).1 * J.1),
      ∀ b : R.obj j ⟶ R.obj (A e) ⊗ R.obj J, κ' e j ≫ U e ◁ b = b ▷ _ ≫ (α_ _ _ _).hom ≫
        R.obj (A e) ◁ (θ J hJ (x e) he).hom ≫ (α_ _ _ _).inv ≫ κ e ▷ R.obj J ≫ (α_ _ _ _).hom)
    (Θ : MultilinearMap k (fun e => R.obj (y (e, true)) ⟶ U e ⊗ R.obj (y (e, false))) k) :
    coneSum R 1 false Prod.snd Prod.fst (fun i => i.2 == i.1) g y A N s (fun μ ν r =>
        ∑ m ∈ Finset.range (Module.finrank k (R.obj (ν true) ⟶ F.obj (mid' r₀) ⊗ R.obj (ν false))),
          Θ fun e => passBetween
            (vec k (R.obj (y (e, true))) (R.obj (μ e) ⊗ R.obj (ν e)) (r (e, true)))
            (fromMiddle k F (mid' (x e).1) m (R.obj (ν e)) (R.obj (ν !e)) (x e).2) (κ' e (μ e))
            (covec k (R.obj (y (e, false))) (R.obj (μ e) ⊗ R.obj (ν !e)) (r (e, false)))) =
      ∑ m ∈ Finset.range (Module.finrank k (R.obj (N true) ⟶ F.obj (mid r₀) ⊗ R.obj (N false))),
        Θ fun e => passBetween
          (vec k (R.obj (y (e, true))) (R.obj (A e) ⊗ R.obj (N e)) (s (e, true)))
          (fromMiddle k F (mid (x e).1) m (R.obj (N e)) (R.obj (N !e)) (x e).2) (κ e)
          (covec k (R.obj (y (e, false))) (R.obj (A e) ⊗ R.obj (N !e)) (s (e, false))) := by
  obtain rfl : x = fun e => (r₀, e) := funext hx
  exact coneSum_arc hγ hB hB' s hdim hV hW hd (fun J hJ e => θ J hJ (r₀, e) rfl) hθ κ κ'
    (fun e => hκ e rfl) Θ

omit hm in
/-- **The sum over a cone in front of an arc** is the weight with another colour of this arc. -/
theorem coneSum_arc [Finite ι] {R : Reps k γ}
    (hB : ∀ a b c n, R.B a b c n = vec k (R.obj b) (R.obj a ⊗ R.obj c) n)
    (hB' : ∀ a b c n, R.B' a b c n = covec k (R.obj b) (R.obj a ⊗ R.obj c) n)
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {mid' : Fin Γ.arcs → D}
    {pass' : ∀ h (A : C), A ⊗ F.obj (signed ((endOf tip h).2 != false) (mid' (endOf tip h).1)) ⟶
      F.obj (signed ((endOf tip h).2 != false) (d.near h)) ⊗ A}
    (hmid : ∀ r ≠ r₀, mid' r = d.mid r) (hpass : ∀ h, (endOf tip h).1 ≠ r₀ → pass' h ≍ d.pass h)
    {g dV dW : G} (hV : γ.component dV (F.obj (d.mid r₀))) (hW : γ.component dW (F.obj (mid' r₀)))
    (hd : g * dW = dV * g)
    (θ : ∀ J ∈ R.labelsOfDegree g, ∀ x : Fin Γ.arcs × Bool, x.1 = r₀ → (R.obj J ⊗ F.obj (signed
      (x.2 != false) (mid' x.1)) ≅ F.obj (signed (x.2 != false) (d.mid x.1)) ⊗ R.obj J))
    (hθ : ∀ J hJ, R.obj J ◁ cup F (mid' r₀) ≫ (α_ _ _ _).inv ≫
      (θ J hJ (r₀, false) rfl).hom ▷ F.obj (mid' r₀) ≫ (α_ _ _ _).hom ≫
        F.obj ((d.mid r₀)ᘁ : D) ◁ (θ J hJ (r₀, true) rfl).hom =
          (ρ_ _).hom ≫ (λ_ _).inv ≫ cup F (d.mid r₀) ▷ R.obj J ≫ (α_ _ _ _).hom)
    (hκ : ∀ h (hr : (endOf tip h).1 = r₀) J hJ (A : R.Label),
      ∀ j ∈ R.labelsOfDegree (A.1 * J.1), ∀ b : R.obj j ⟶ R.obj A ⊗ R.obj J,
        pass' h (R.obj j) ≫ _ ◁ b = b ▷ _ ≫ (α_ _ _ _).hom ≫ R.obj A ◁ (θ J hJ _ hr).hom ≫
          (α_ _ _ _).inv ≫ d.pass h (R.obj A) ▷ R.obj J ≫ (α_ _ _ _).hom)
    (lab : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → R.Label) {A N : Bool → R.Label}
    (hm : IsMatched fun (l : Γ.Leg) near o i => R.obj (lab (.inl l) near o i))
    (hA : ∀ e o, lab (l e) false o 0 = A e) (hN : ∀ e o, lab (l e) false o 2 = N (o == e)) :
    coneSum R 1 false Prod.snd Prod.fst (fun i : Bool × Bool => i.2 == i.1) g
        (fun i => lab (l i.1) false i.2 1) A N (fun i => st (l i.1) false i.2) (fun μ ν r =>
          openWeight (k := k) ⟨mid', d.near, pass', d.hom⟩ ρ out b
            (fun h near o i => R.obj (changeFar tip r₀ lab μ ν h near o i))
            (changeState tip r₀ st r)) =
      d.openWeight ρ out b (fun h near o i => R.obj (lab h near o i)) st := by
  obtain ⟨T, Φ, h⟩ := d.exists_openWeight_arc (k := k) ρ out b R.obj lab st hm hγ ht hρ l hl hl'
  have h₁ := h mid' pass' hmid hpass
  have h₂ := h d.mid d.pass (fun _ _ => rfl) (fun _ _ => HEq.rfl) A N fun i => st (l i.1) false i.2
  have h₃ : changeFar tip r₀ lab A N = lab := by
    funext h near
    cases near
    · funext o
      by_cases hr : (endOf tip h).1 = r₀
      · obtain ⟨e, rfl⟩ : ∃ e, h = l e := ⟨_, hl' h hr⟩
        refine (if_pos hr).trans (funext fun i => ?_)
        rw [hl]
        fin_cases i
        exacts [(hA e o).symm, rfl, (hN e o).symm]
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
  have h₅ := fun m => coneSum_arc_of_eq (F := F) hγ hB hB' (x := fun e => endOf tip (l e)) hl
    (mid := d.mid) (mid' := mid') (A := A) (N := N) (y := fun i => lab (l i.1) false i.2 1)
    (fun i => st (l i.1) false i.2)
    (U := fun e => F.obj (signed ((endOf tip (l e)).2 != false) (d.near (l e)))) hdim hV hW hd θ hθ
    (fun e => d.pass (l e) (R.obj (A e))) (fun e j => pass' (l e) (R.obj j))
    (fun e he J hJ j hj => hκ (l e) he J hJ (A e) j hj) (Φ m)
  rw [← Finset.sum_congr rfl fun m _ => h₅ m, ← coneSum_sum]
  exact congrArg _ (funext₃ h₁)

end Dress

end FurtherTheory.GraphHQFT

end
