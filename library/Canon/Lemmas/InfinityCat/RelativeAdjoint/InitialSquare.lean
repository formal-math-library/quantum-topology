import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Absolute

/-!
# Cylinders and squares out of relatively initial maps

A cylinder over a given one exists between two maps when the values of the first are initial
over the base, and so does a square with given sides when the values at its first corner are.

## Main definitions and results

* `InfinityCat.exists_cylinder_of_isInitialOver`: cylinders.
* `InfinityCat.exists_square_of_isInitialOver`: squares.
* `InfinityCat.maxCylinder`: the square that is the maximum of the two coordinates.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed

namespace InfinityCat

variable {Z S K T : SSet.{u}}

/-- The map out of the empty simplicial subset. -/
def fromBot (K Z : SSet.{u}) : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ Z where
  app _ := ↾fun z => z.2.elim
  naturality _ _ _ := TypeCat.homEquiv.injective (funext fun z => z.2.elim)

/-- A simplex of `Δ[1]` is constant at `1` when its first vertex is `1`, and the first vertex is
otherwise `0`. -/
theorem eq_const_one_or_first_eq_zero {n : ℕ} (a : (Δ[1] : SSet.{u}) _⦋n⦌) :
    a = (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _
        (SSet.stdSimplex.isTerminalObj₀.from _ |>.app _ a) ∨
      (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op a =
        stdSimplex.obj₀Equiv.symm 0 := by
  by_cases h : stdSimplex.asOrderHom a 0 = 0
  · refine Or.inr (asOrderHom_injective fun i => ?_)
    exact h
  · refine Or.inl (asOrderHom_injective fun i => ?_)
    have h₁ := (stdSimplex.asOrderHom a).monotone (Fin.zero_le i)
    change stdSimplex.asOrderHom a i = 1
    revert h h₁
    generalize stdSimplex.asOrderHom a 0 = x
    generalize stdSimplex.asOrderHom a i = y
    revert x y
    decide

/-- A simplex of a cylinder outside the ends starts at the end `0`. -/
theorem first_eq_zero_of_notMem_endsUnion (i : T ⟶ K) {n : ℕ} (b : (Δ[1] ⊗ K : SSet.{u}) _⦋n⦌)
    (hb : b ∉ (endsUnion i).obj (op ⦋n⦌)) :
    (Δ[1] ⊗ K : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b =
      (endIncl 0 K).app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b.2) := by
  rcases eq_const_one_or_first_eq_zero b.1 with h | h
  · exact absurd (Or.inl (Or.inr ⟨b.2, Prod.ext h.symm rfl⟩)) hb
  · exact Prod.ext h rfl

/-- Every vertex of a cylinder lies in one of the ends. -/
theorem exists_endIncl_eq (b : (Δ[1] ⊗ K : SSet.{u}) _⦋0⦌) :
    ∃ ε a, (endIncl ε K).app _ a = b :=
  ⟨stdSimplex.obj₀Equiv b.1, b.2, Prod.ext
    ((congrArg stdSimplex.obj₀Equiv.symm rfl).trans (Equiv.symm_apply_apply _ _)) rfl⟩

/-- Between two maps, the first with values initial over the base, there is a cylinder over any
given one. -/
theorem exists_cylinder_of_isInitialOver {π : Z ⟶ S} (f : Fin 2 → (K ⟶ Z))
    (v : Δ[1] ⊗ K ⟶ S) (hv : ∀ ε, endIncl ε K ≫ v = f ε ≫ π)
    (hf : ∀ k, IsInitialOver π ((f 0).app _ k)) :
    ∃ Φ : Δ[1] ⊗ K ⟶ Z, (∀ ε, endIncl ε K ≫ Φ = f ε) ∧ Φ ≫ π = v := by
  let i : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K := (⊥ : K.Subcomplex).ι
  obtain ⟨g, hgf, -⟩ := endsUnion.exists_desc i f
    (snd _ _ ≫ fromBot K Z) fun ε => by ext d z; exact z.2.elim
  have hg : g ≫ π = (endsUnion i).ι ≫ v := endsUnion.hom_ext i
    (fun ε => by rw [← Category.assoc, hgf, ← Category.assoc, endsUnion.ofEnd_ι, hv])
    (by ext d z; exact z.2.2.elim)
  have hvert : ∀ b : (Δ[1] ⊗ K : SSet.{u}) _⦋0⦌, b ∈ (endsUnion i).obj (op ⦋0⦌) := fun b => by
    obtain ⟨ε, a, rfl⟩ := exists_endIncl_eq b
    match ε with
    | 0 => exact Or.inl (Or.inl ⟨a, rfl⟩)
    | 1 => exact Or.inl (Or.inr ⟨a, rfl⟩)
  obtain ⟨Φ, hΦ, hΦπ⟩ := IsInitialOver.exists_extension (π := π) (endsUnion i) hvert g v hg
    fun n b _ hb => by
      let k := K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b.2
      have e : (⟨_, hvert _⟩ : (endsUnion i : SSet.{u}) _⦋0⦌) = (endsUnion.ofEnd i 0).app _ k :=
        Subtype.ext (first_eq_zero_of_notMem_endsUnion i b hb)
      refine (congrArg (fun z => IsInitialOver π (g.app _ z)) e).mpr ?_
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hgf 0) (op ⦋0⦌)) k
      exact (congrArg (IsInitialOver π) h).mpr (hf k)
  refine ⟨Φ, fun ε => ?_, hΦπ⟩
  rw [← endsUnion.ofEnd_ι i ε, Category.assoc, hΦ, hgf]

/-- A square with given sides over a given one exists when the values at the first corner are
initial over the base. The sides `f ε` are at the ends of the outer coordinate, the sides `g ε`
at those of the inner one. -/
theorem exists_square_of_isInitialOver {π : Z ⟶ S} (f g : Fin 2 → (Δ[1] ⊗ K ⟶ Z))
    (w : Δ[1] ⊗ (Δ[1] ⊗ K) ⟶ S) (hfg : ∀ a b, endIncl b K ≫ f a = endIncl a K ≫ g b)
    (hf : ∀ a, f a ≫ π = endIncl a _ ≫ w)
    (hg : ∀ b, g b ≫ π = (Δ[1] : SSet.{u}) ◁ endIncl b K ≫ w)
    (hinit : ∀ k, IsInitialOver π ((endIncl 0 K ≫ f 0).app _ k)) :
    ∃ R : Δ[1] ⊗ (Δ[1] ⊗ K) ⟶ Z, (∀ a, endIncl a _ ≫ R = f a) ∧
      (∀ b, (Δ[1] : SSet.{u}) ◁ endIncl b K ≫ R = g b) ∧ R ≫ π = w := by
  let i : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K := (⊥ : K.Subcomplex).ι
  let E := endsUnion i
  obtain ⟨g', hg', -⟩ := endsUnion.exists_desc (Z := (ihom (Δ[1] : SSet.{u})).obj Z) i
    (fun b => curry (g b)) (snd _ _ ≫ fromBot K _) fun ε => by ext d z; exact z.2.elim
  have hgc : ∀ b, (Δ[1] : SSet.{u}) ◁ endsUnion.ofEnd i b ≫ uncurry g' = g b := fun b => by
    rw [← uncurry_natural_left, hg', uncurry_curry]
  obtain ⟨G, hGf, hGg⟩ := endsUnion.exists_desc E.ι f (uncurry g') fun a =>
    endsUnion.hom_ext i (fun b => by
      rw [endIncl_naturality_assoc, hgc, ← Category.assoc _ E.ι, endsUnion.ofEnd_ι, hfg])
      (by ext d z; exact z.2.2.elim)
  have hG : G ≫ π = (endsUnion E.ι).ι ≫ w := endsUnion.hom_ext E.ι
    (fun a => by rw [← Category.assoc, hGf, ← Category.assoc, endsUnion.ofEnd_ι, hf])
    (curry_injective (endsUnion.hom_ext i (fun b => by
      rw [← Category.assoc, hGg, ← Category.assoc _ (endsUnion E.ι).ι, endsUnion.ofCylinder_ι,
        ← curry_natural_left, ← curry_natural_left, ← Category.assoc, hgc, hg,
        ← whiskerLeft_comp_assoc, endsUnion.ofEnd_ι])
      (by ext d z; exact z.2.2.elim)))
  have hvert : ∀ b : (Δ[1] ⊗ (Δ[1] ⊗ K) : SSet.{u}) _⦋0⦌,
      b ∈ (endsUnion E.ι).obj (op ⦋0⦌) := fun b => by
    obtain ⟨ε, a, rfl⟩ := exists_endIncl_eq b
    match ε with
    | 0 => exact Or.inl (Or.inl ⟨a, rfl⟩)
    | 1 => exact Or.inl (Or.inr ⟨a, rfl⟩)
  obtain ⟨R, hR, hRπ⟩ := IsInitialOver.exists_extension (π := π) (endsUnion E.ι) hvert G w hG
    fun n b _ hb => by
      let k := K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b.2.2
      have hb₂ : b.2 ∉ E.obj (op ⦋n + 1⦌) := fun h => hb (Or.inr ⟨(b.1, ⟨b.2, h⟩), rfl⟩)
      have e : (⟨_, hvert _⟩ : (endsUnion E.ι : SSet.{u}) _⦋0⦌) =
          (endsUnion.ofEnd E.ι 0).app _ ((endIncl 0 K).app _ k) :=
        Subtype.ext ((first_eq_zero_of_notMem_endsUnion E.ι b hb).trans
          (congrArg ((endIncl 0 (Δ[1] ⊗ K)).app (op ⦋0⦌))
            (first_eq_zero_of_notMem_endsUnion i b.2 hb₂)))
      refine (congrArg (fun z => IsInitialOver π (G.app _ z)) e).mpr ?_
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hGf 0) (op ⦋0⦌))
        ((endIncl 0 K).app _ k)
      exact (congrArg (IsInitialOver π) h).mpr (hinit k)
  refine ⟨R, fun a => ?_, fun b => ?_, hRπ⟩
  · rw [← endsUnion.ofEnd_ι E.ι a, Category.assoc, hR, hGf]
  · rw [← endsUnion.ofEnd_ι i b, whiskerLeft_comp_assoc, ← endsUnion.ofCylinder_ι E.ι,
      Category.assoc, hR, hGg, hgc]

/-- The map of squares to cylinders which takes the maximum of the two coordinates. -/
def maxCylinder (T : SSet.{u}) : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ Δ[1] ⊗ T where
  app _ := ↾fun z => (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun l => max (stdSimplex.asOrderHom z.1 l) (stdSimplex.asOrderHom z.2.1 l),
      fun _ _ h => max_le_max ((stdSimplex.asOrderHom z.1).monotone h)
        ((stdSimplex.asOrderHom z.2.1).monotone h)⟩), z.2.2)
  naturality _ _ _ := rfl

/-- At the outer end `0` the maximum is the inner coordinate. -/
theorem endIncl_zero_maxCylinder (T : SSet.{u}) : endIncl 0 _ ≫ maxCylinder T = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Prod.ext (asOrderHom_injective fun l => ?_) rfl
  exact max_eq_right (Fin.zero_le (stdSimplex.asOrderHom z.1 l))

/-- At the outer end `1` the maximum is `1`. -/
theorem endIncl_one_maxCylinder (T : SSet.{u}) :
    endIncl 1 _ ≫ maxCylinder T = snd _ _ ≫ endIncl 1 T := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Prod.ext (asOrderHom_injective fun l => ?_) rfl
  exact max_eq_left (Fin.le_last (stdSimplex.asOrderHom z.1 l))

/-- At the inner end `0` the maximum is the outer coordinate. -/
theorem whiskerLeft_endIncl_zero_maxCylinder (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ◁ endIncl 0 T ≫ maxCylinder T = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Prod.ext (asOrderHom_injective fun l => ?_) rfl
  exact max_eq_left (Fin.zero_le (stdSimplex.asOrderHom z.1 l))

/-- At the inner end `1` the maximum is `1`. -/
theorem whiskerLeft_endIncl_one_maxCylinder (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ◁ endIncl 1 T ≫ maxCylinder T = snd _ _ ≫ endIncl 1 T := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Prod.ext (asOrderHom_injective fun l => ?_) rfl
  exact max_eq_right (Fin.le_last (stdSimplex.asOrderHom z.1 l))

end InfinityCat
