import Canon.Lemmas.HigherCat.DiscretePullback
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# Filling boundaries of simplices

A map from the boundary of a simplex of dimension at least `2` into a discrete simplicial set
extends to the simplex, as the boundary is connected. In the nerve of a non-trivial group there
is a boundary of a `2`-simplex without filling.

## Main results

* `HigherCat.exists_boundary_ι_comp_eq_discrete`
* `HigherCat.exists_boundary_two_nerve_not_extend`
* `HigherCat.exists_boundary_ι_comp_eq_nerve`: in dimensions at least `3` the boundaries of
  simplices in the nerve of a group can be filled.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- A map from the boundary of a simplex of dimension at least `2` into a discrete simplicial
set extends to the simplex. -/
theorem exists_boundary_ι_comp_eq_discrete {S : Type u} {k : ℕ} (hk : 2 ≤ k)
    (f : (∂Δ[k] : SSet.{u}) ⟶ discrete.obj S) :
    ∃ g : Δ[k] ⟶ discrete.obj S, (∂Δ[k]).ι ≫ g = f := by
  have h0 : (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) = .univ :=
    SSet.boundary_obj_eq_univ 0 k (by omega)
  have h1 : (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) = .univ :=
    SSet.boundary_obj_eq_univ 1 k (by omega)
  let v : Fin (k + 1) → S := fun i =>
    f.app (op ⦋0⦌) ⟨SSet.stdSimplex.obj₀Equiv.symm i, h0 ▸ Set.mem_univ _⟩
  have hv : ∀ i j : Fin (k + 1), i ≤ j → v i = v j := by
    intro i j hij
    let e : (∂Δ[k] : SSet.{u}) _⦋1⦌ :=
      ⟨SSet.stdSimplex.edge k i j hij, h1 ▸ Set.mem_univ _⟩
    refine (Eq.trans ?_ (discrete_app_map f (SimplexCategory.δ (1 : Fin 2)).op e)).trans
      ((discrete_app_map f (SimplexCategory.δ (0 : Fin 2)).op e).symm.trans ?_) <;>
      refine congrArg (f.app (op ⦋0⦌)) (Subtype.ext ?_) <;>
      ext t <;> fin_cases t <;> rfl
  refine ⟨SSet.const (Y := discrete.obj S) (v 0), discrete_hom_ext fun x => ?_⟩
  obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x.val
  obtain rfl : x = ⟨SSet.stdSimplex.obj₀Equiv.symm i, h0 ▸ Set.mem_univ _⟩ :=
    Subtype.ext hi.symm
  exact hv 0 i (Fin.zero_le i)

variable {G : Type u} [Group G]

/-- The label of the edge from `a` to `b` in the boundary of a `2`-simplex with composite edge
`g` and two trivial edges. -/
def boundaryLabel (g : G) (a b : Fin 3) : G :=
  if a = 0 ∧ b = 2 then g else 1

/-- On a non-surjective monotone sequence in `Fin 3` the labels compose. -/
theorem boundaryLabel_mul (g : G) {m : ℕ} (s : Fin m →o Fin 3) (hs : ¬ Function.Surjective s)
    {a b c : Fin m} (hab : a ≤ b) (hbc : b ≤ c) :
    boundaryLabel g (s b) (s c) * boundaryLabel g (s a) (s b) =
      boundaryLabel g (s a) (s c) := by
  have key : ∀ x y z : Fin 3, x ≤ y → y ≤ z → x = y ∨ y = z ∨ (x = 0 ∧ y = 1 ∧ z = 2) := by
    decide
  rcases key _ _ _ (s.monotone hab) (s.monotone hbc) with h | h | ⟨h₀, h₁, h₂⟩
  · have : ∀ x : Fin 3, ¬ (x = 0 ∧ x = 2) := by decide
    simp [boundaryLabel, h, this]
  · have : ∀ x : Fin 3, ¬ (x = 0 ∧ x = 2) := by decide
    simp [boundaryLabel, h, this]
  · refine absurd (fun y => ?_) hs
    fin_cases y
    · exact ⟨a, h₀⟩
    · exact ⟨b, h₁⟩
    · exact ⟨c, h₂⟩

/-- The map from the boundary of the `2`-simplex to the nerve of a group whose edge from `0` to
`2` is `g` and whose other edges are trivial. -/
def boundaryTwoNerve (g : G) : (∂Δ[2] : SSet.{u}) ⟶ nerve (SingleObj G) where
  app Δ := ↾fun s =>
    { obj := fun _ => SingleObj.star G
      map := fun {a b} _ => boundaryLabel g (SSet.stdSimplex.asOrderHom s.val a)
        (SSet.stdSimplex.asOrderHom s.val b)
      map_id := fun a => by
        have : ∀ x : Fin 3, ¬ (x = 0 ∧ x = 2) := by decide
        exact if_neg (this _)
      map_comp := fun {a b c} h h' =>
        (boundaryLabel_mul g (SSet.stdSimplex.asOrderHom s.val) s.2 (leOfHom h)
          (leOfHom h')).symm }
  naturality Δ Δ' θ := by
    ext s
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b h => ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- In the nerve of a non-trivial group some boundary of a `2`-simplex has no filling. -/
theorem exists_boundary_two_nerve_not_extend (G : Type u) [Group G] [Nontrivial G] :
    ∃ f : (∂Δ[2] : SSet.{u}) ⟶ nerve (SingleObj G),
      ∀ t : Δ[2] ⟶ nerve (SingleObj G), (∂Δ[2]).ι ≫ t ≠ f := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine ⟨boundaryTwoNerve g, fun t ht => hg ?_⟩
  have h1 : ∀ x : (Δ[2] : SSet.{u}) _⦋1⦌,
      x ∈ (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := fun x =>
    SSet.boundary_obj_eq_univ 1 2 ▸ Set.mem_univ x
  let T : (nerve (SingleObj G)) _⦋2⦌ := t.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have edge : ∀ (i j : Fin 3) (hij : i ≤ j),
      T.map (homOfLE hij) = boundaryLabel g i j := by
    intro i j hij
    let θ : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.mkOfLe i j hij
    have e1 := congrArg (fun q : (∂Δ[2] : SSet.{u}) ⟶ nerve (SingleObj G) =>
      q.app (op ⦋1⦌) ⟨SSet.stdSimplex.objEquiv.symm θ, h1 _⟩) ht
    have e2 : t.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm θ) =
        (nerve (SingleObj G)).map θ.op T := by
      refine (congrArg (t.app (op ⦋1⦌)) ?_).trans (NatTrans.naturality_apply t θ.op _)
      exact ((SSet.stdSimplex.map_objEquiv_symm _ _).trans
        (congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id θ))).symm
    have e3 := congrArg (fun S : ComposableArrows (SingleObj G) 1 => S.map' 0 1) (e2.symm.trans e1)
    exact e3
  have h := T.map_comp (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
    (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
  rw [homOfLE_comp, edge 0 2 (by decide), edge 0 1 (by decide), edge 1 2 (by decide)] at h
  simpa [boundaryLabel, SingleObj.comp_as_mul] using h

/-- The value of a map from a subcomplex of a simplex to the nerve of a group is given by the
edges of the simplex. -/
theorem map_eq_of_boundary_edge {k m : ℕ} (f : (∂Δ[k] : SSet.{u}) ⟶ nerve (SingleObj G))
    (s : (∂Δ[k] : SSet.{u}) _⦋m⦌) {a b : Fin (m + 1)} (h : a ≤ b)
    (hs : SSet.stdSimplex.edge k (SSet.stdSimplex.asOrderHom s.val a)
      (SSet.stdSimplex.asOrderHom s.val b) ((SSet.stdSimplex.asOrderHom s.val).monotone h) ∈
        (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj (op ⦋1⦌)) :
    (f.app (op ⦋m⦌) s).map (homOfLE h) = (f.app (op ⦋1⦌) ⟨_, hs⟩).map' 0 1 := by
  have e : (⟨_, hs⟩ : (∂Δ[k] : SSet.{u}) _⦋1⦌) =
      (∂Δ[k] : SSet.{u}).map (SimplexCategory.mkOfLe a b h).op s := by
    refine Subtype.ext ?_
    ext t
    fin_cases t <;> rfl
  rw [e, NatTrans.naturality_apply f]
  rfl

/-- In dimensions at least `3` every boundary of a simplex in the nerve of a group has a
filling. -/
theorem exists_boundary_ι_comp_eq_nerve {k : ℕ} (hk : 3 ≤ k)
    (f : (∂Δ[k] : SSet.{u}) ⟶ nerve (SingleObj G)) :
    ∃ g : Δ[k] ⟶ nerve (SingleObj G), (∂Δ[k]).ι ≫ g = f := by
  have hmem : ∀ {m : ℕ}, m < k → ∀ x : (Δ[k] : SSet.{u}) _⦋m⦌,
      x ∈ (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) := fun hm x =>
    SSet.boundary_obj_eq_univ _ k hm ▸ Set.mem_univ x
  let W : ∀ a b : Fin (k + 1), a ≤ b → G := fun a b h =>
    (f.app (op ⦋1⦌) ⟨SSet.stdSimplex.edge k a b h, hmem (by omega) _⟩).map' 0 1
  have hW : ∀ {m : ℕ} (s : (∂Δ[k] : SSet.{u}) _⦋m⦌) {a b : Fin (m + 1)} (h : a ≤ b),
      (f.app (op ⦋m⦌) s).map (homOfLE h) =
        W _ _ ((SSet.stdSimplex.asOrderHom s.val).monotone h) :=
    fun {_} s {a b} h => map_eq_of_boundary_edge f s h (hmem (by omega) _)
  let T : ComposableArrows (SingleObj G) k :=
    { obj := fun _ => SingleObj.star G
      map := fun {a b} h => W a b (leOfHom h)
      map_id := fun a => by
        let s : (∂Δ[k] : SSet.{u}) _⦋0⦌ :=
          ⟨SSet.stdSimplex.obj₀Equiv.symm a, hmem (by omega) _⟩
        exact (hW s (le_refl (0 : Fin 1))).symm.trans ((f.app (op ⦋0⦌) s).map_id 0)
      map_comp := fun {a b c} h h' => by
        let s : (∂Δ[k] : SSet.{u}) _⦋2⦌ :=
          ⟨SSet.stdSimplex.triangle a b c (leOfHom h) (leOfHom h'), hmem (by omega) _⟩
        have e := (f.app (op ⦋2⦌) s).map_comp (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
          (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
        rw [homOfLE_comp, hW s, hW s, hW s] at e
        exact e }
  refine ⟨SSet.yonedaEquiv.symm T, ?_⟩
  ext ⟨d⟩ s
  induction d using SimplexCategory.rec with | _ m
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b h => ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (hW s (leOfHom h)).symm

end HigherCat
