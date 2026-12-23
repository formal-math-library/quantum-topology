import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.FirstVertex
import Canon.Lemmas.InfinityCat.UnderVertex.Basic
import Canon.Lemmas.InfinityCat.UnderVertex.Subtraction

/-!
# Differences of arrows out of an object of a differential graded nerve

In a full simplicial subset of a differential graded nerve the arrows out of a vertex `a` with
the same face opposite `a` are subtracted on the chains from `a`, and zero there is an arrow.

## Main definitions

* `InfinityCat.DGNerve.Simplex.underVertexSubtraction`: the structure.
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.DGNerve.Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
  {P : Set ((dgNerve k C) _⦋0⦌)}

/-- The simplex underlying a simplex of a full simplicial subset. -/
abbrev under {Δ : SimplexCategoryᵒᵖ}
    (x : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}).obj Δ) : Simplex k C Δ.unop.len :=
  x.1

/-- A simplex whose vertices are those of simplices in `P` lies in the full subset on `P`. -/
theorem mem_fullSubcomplex {n : ℕ} (x : Simplex k C n)
    (h : ∀ i, ∃ p : Simplex k C 0, (p : (dgNerve k C) _⦋0⦌) ∈ P ∧ p.obj 0 = x.obj i) :
    (x : (dgNerve k C) _⦋n⦌) ∈ (fullSubcomplex (dgNerve k C) P).obj (op ⦋n⦌) := by
  intro v
  obtain ⟨p, hp, hpx⟩ := h (v.toOrderHom 0)
  have e : x.map v.toOrderHom = p := ext_point hpx.symm
  show (x.map v.toOrderHom : (dgNerve k C) _⦋0⦌) ∈ P
  rw [e]
  exact hp

/-- A vertex of a simplex of the full subset on `P` is that of a simplex in `P`. -/
theorem exists_point {n : ℕ} (x : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋n⦌)
    (i : Fin (n + 1)) :
    ∃ p : Simplex k C 0, (p : (dgNerve k C) _⦋0⦌) ∈ P ∧ p.obj 0 = (under x).obj i :=
  ⟨_, x.2 (SimplexCategory.const ⦋0⦌ ⦋n⦌ i), rfl⟩

variable (a : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌)

/-- The first vertex of an arrow out of `a`. -/
theorem obj_zero {n : SimplexCategoryᵒᵖ} (σ : (underVertex a).obj n) :
    (under σ.1).obj 0 = (under a).obj 0 :=
  congrArg (fun p => (under p).obj 0) σ.2

/-- Arrows out of `a` with one face opposite `a` have the same vertices. -/
theorem obj_eq {n : SimplexCategoryᵒᵖ} (σ τ : (underVertex a).obj n)
    (h : (underVertex.forget a).app n σ = (underVertex.forget a).app n τ) :
    (under τ.1).obj = (under σ.1).obj :=
  funext <| Fin.cases ((obj_zero a τ).trans (obj_zero a σ).symm) fun i =>
    congrFun (congrArg (fun p => (under p).obj) h.symm) i

/-- The faces opposite `a` of arrows with the same projection agree. -/
theorem tail_eq {n : SimplexCategoryᵒᵖ} (σ τ : (underVertex a).obj n)
    (h : (underVertex.forget a).app n σ = (underVertex.forget a).app n τ) :
    (under σ.1).map (Fin.succAboveOrderEmb 0).toOrderHom =
      (under τ.1).map (Fin.succAboveOrderEmb 0).toOrderHom := by
  have e : ∀ s : (underVertex a).obj n, under ((underVertex.forget a).app n s) =
      (under s.1).map (Fin.succAboveOrderEmb 0).toOrderHom := fun s => by
    show (under s.1).map (underVertex.tailFace n.unop).toOrderHom = _
    exact congrArg _ (OrderHom.ext _ _ (funext fun i => (congrFun Fin.succAbove_zero i).symm))
  rw [← e σ, ← e τ, h]

/-- The arrow out of `a` to a simplex with zero on the chains from `a`. -/
def zeroArrow {n : SimplexCategoryᵒᵖ}
    (τ : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}).obj n) : (underVertex a).obj n :=
  ⟨⟨consZero ((under a).obj 0) (under τ), mem_fullSubcomplex _ <| Fin.cases (exists_point a 0)
      fun i => exists_point (n := n.unop.len) τ i⟩,
    Subtype.ext (ext_point rfl)⟩

/-- The difference of two arrows out of `a` with the same face opposite `a`. -/
def subArrow {n : SimplexCategoryᵒᵖ} (σ τ : (underVertex a).obj n)
    (h : (underVertex.forget a).app n σ = (underVertex.forget a).app n τ) :
    (underVertex a).obj n :=
  ⟨⟨firstSub (under σ.1) (under τ.1) (obj_eq a σ τ h) (tail_eq a σ τ h),
      mem_fullSubcomplex _ fun i => exists_point σ.1 i⟩,
    Subtype.ext (ext_point (obj_zero a σ))⟩

/-- Zero has the simplex as its face. -/
theorem forget_zeroArrow {n : SimplexCategoryᵒᵖ}
    (τ : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}).obj n) :
    (underVertex.forget a).app n (zeroArrow a τ) = τ := by
  refine Subtype.ext (ext_of_forall rfl fun m i j c h => ?_)
  show HEq (consValue ((under a).obj 0) (under τ) m i.succ j.succ (Fin.succ ∘ c))
    ((under τ).f m i j c h)
  refine heq_of_eq ?_
  show (under τ).rawValue m i j (dropFirst ∘ Fin.succ ∘ c) = _
  rw [show dropFirst ∘ Fin.succ ∘ c = c from funext fun t => dropFirst_succ (c t)]
  exact rawValue_eq _ h

/-- The zero section. -/
def zeroSection :
    (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) ⟶ underVertex a where
  app _ := ↾zeroArrow a
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext <| Subtype.ext <|
    (map_consZero _ _ g.unop.toOrderHom (underVertex.cons g.unop).toOrderHom rfl
      fun _ => rfl).symm

/-- Differences of arrows out of `a` over their faces opposite `a`. -/
def underVertexSubtraction : SubtractionOver (underVertex.forget a) where
  zero := zeroSection a
  sub := subArrow a
  zero_comp := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ (forget_zeroArrow a)
  sub_over σ τ h := by
    refine Subtype.ext (ext_of_forall rfl fun m i j c hc => heq_of_eq ?_)
    exact firstSub_f_rest (under σ.1) (under τ.1) (obj_eq a σ τ h) (tail_eq a σ τ h) 
      (hc.map ⟨Fin.succ, fun _ _ hab => Fin.succ_le_succ_iff.2 hab⟩) fun e => Fin.succ_ne_zero i e.1
  map_sub g σ τ h h' := Subtype.ext <| Subtype.ext <|
    map_firstSub _ _ (obj_eq a σ τ h) (tail_eq a σ τ h) (underVertex.cons g.unop).toOrderHom
      (Fin.cases (by simp) fun i => by simp [Fin.succ_ne_zero])
      (obj_eq a _ _ h') (tail_eq a _ _ h')
  sub_self {n} σ := by
    refine Subtype.ext (Subtype.ext ((firstSub_self _).trans ?_))
    show consZero _ _ = consZero _ _
    rw [obj_zero a σ]
    exact congrArg _ (congrArg (under σ.1).map
      (OrderHom.ext _ _ (funext fun i => congrFun Fin.succAbove_zero i)))
  sub_zero {n} σ h := Subtype.ext <| Subtype.ext <|
    firstSub_eq_self _ _ (obj_eq a _ _ h) (tail_eq a _ _ h) fun _ _ _ _ => rfl
  sub_sub_cancel σ τ h h' h'' := Subtype.ext <| Subtype.ext <|
    firstSub_cancel _ _ (obj_eq a σ τ h) (tail_eq a σ τ h) _ (fun _ _ _ _ => rfl) (obj_eq a _ _ h')
      (tail_eq a _ _ h') (obj_eq a _ _ h'') (tail_eq a _ _ h'')

end InfinityCat.DGNerve.Simplex
