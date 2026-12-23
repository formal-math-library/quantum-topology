import Canon.InfinityCat.FinPointedSmash
import Canon.InfinityCat.NerveHomotopy
import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCone
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# Operations on two copies of a tuple in a family

Let `q : X ⟶ S × N(Fin_*)` be a family over parameters and pointed finite sets.  Two copies of
pointed finite sets have natural maps to one: keeping either copy, and folding both.  So a family
of objects over two copies of the tuples of a map `g : K ⟶ S × N(Fin_*)` has transports over `g`
along these maps.

## Main definitions and results

* `InfinityCat.PointwiseTensor.double`, with `copy` and `fold`.
* `InfinityCat.PointwiseTensor.IsOperation`, with `exists_operation`, `IsOperation.exists_comp`
  and `IsOperation.isCoCartesianEdge_app`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.PointwiseTensor

/-- Two copies of a pointed finite set. -/
def double : FinPtd.{u} ⥤ FinPtd.{u} :=
  CategoryTheory.Prod.sectR (FinPtd.of.{u} 2) FinPtd.{u} ⋙ FinPtd.smash

/-- Keeping the copy `j`. -/
def copy (j : Fin 2) : double.{u} ⟶ 𝟭 FinPtd.{u} where
  app a := fun i : Fin (2 * a.card) =>
    if (finProdFinEquiv.symm i).1 = j then some (finProdFinEquiv.symm i).2 else none
  naturality a b f := by
    funext (i : Fin (2 * a.card))
    change ((some (finProdFinEquiv.symm i).1).bind fun x =>
        (f (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)).bind
          (fun l => if (finProdFinEquiv.symm l).1 = j then some (finProdFinEquiv.symm l).2
            else none) =
      (if (finProdFinEquiv.symm i).1 = j then some (finProdFinEquiv.symm i).2 else none).bind f
    rw [Option.bind_some]
    cases h : f (finProdFinEquiv.symm i).2 with
    | none =>
      by_cases hj : (finProdFinEquiv.symm i).1 = j
      · rw [if_pos hj, Option.bind_some, h]
        rfl
      · rw [if_neg hj]
        rfl
    | some y =>
      rw [Option.map_some, Option.bind_some, Equiv.symm_apply_apply]
      by_cases hj : (finProdFinEquiv.symm i).1 = j
      · rw [if_pos hj, if_pos hj, Option.bind_some, h]
      · rw [if_neg hj, if_neg hj]
        rfl

/-- Folding the two copies. -/
def fold : double.{u} ⟶ 𝟭 FinPtd.{u} where
  app a := fun i : Fin (2 * a.card) => some (finProdFinEquiv.symm i).2
  naturality a b f := by
    funext (i : Fin (2 * a.card))
    change ((some (finProdFinEquiv.symm i).1).bind fun x =>
        (f (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)).bind
          (fun l => some (finProdFinEquiv.symm l).2) =
      (some (finProdFinEquiv.symm i).2).bind f
    rw [Option.bind_some, Option.bind_some]
    cases h : f (finProdFinEquiv.symm i).2 with
    | none => rfl
    | some y => rw [Option.map_some, Option.bind_some, Equiv.symm_apply_apply]

/-- Two copies of the tuples over the parameters. -/
def doubleMap (S : SSet.{u}) : S ⊗ NFin.{u} ⟶ S ⊗ NFin.{u} :=
  S ◁ nerveMap double.{u}

variable {X S K L : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}}

/-- The base of a transport along a natural map from two copies to one. -/
def operationMap (g : K ⟶ S ⊗ NFin.{u}) (α : double.{u} ⟶ 𝟭 FinPtd.{u}) :
    K ⊗ Δ[1] ⟶ S ⊗ NFin.{u} :=
  CartesianMonoidalCategory.lift (fst _ _ ≫ g ≫ fst S NFin.{u})
    ((g ≫ snd S NFin.{u}) ▷ Δ[1] ≫ nerveHomotopy α)

/-- It starts at two copies. -/
@[reassoc]
theorem ι₀_operationMap (g : K ⟶ S ⊗ NFin.{u}) (α : double.{u} ⟶ 𝟭 FinPtd.{u}) :
    ι₀ ≫ operationMap g α = g ≫ doubleMap S := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [operationMap, Category.assoc, lift_fst, ι₀_fst_assoc, doubleMap, Category.assoc]
    exact congrArg (g ≫ ·) (whiskerLeft_fst _ _).symm
  · rw [operationMap, Category.assoc, lift_snd]
    refine (ι₀_comp_assoc _ _).trans ((congrArg _ (ι₀_nerveHomotopy α)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (g ≫ ·) (whiskerLeft_snd _ _).symm

/-- It ends at one copy. -/
@[reassoc]
theorem ι₁_operationMap (g : K ⟶ S ⊗ NFin.{u}) (α : double.{u} ⟶ 𝟭 FinPtd.{u}) :
    ι₁ ≫ operationMap g α = g := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [operationMap, Category.assoc, lift_fst, ι₁_fst_assoc]
  · rw [operationMap, Category.assoc, lift_snd]
    refine (ι₁_comp_assoc _ _).trans ((congrArg _ (ι₁_nerveHomotopy α)).trans ?_)
    exact Category.comp_id _

/-- It is natural in the source. -/
theorem whiskerRight_operationMap (c : L ⟶ K) (g : K ⟶ S ⊗ NFin.{u})
    (α : double.{u} ⟶ 𝟭 FinPtd.{u}) :
    c ▷ Δ[1] ≫ operationMap g α = operationMap (c ≫ g) α := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [operationMap]
  · rw [operationMap, operationMap, Category.assoc, lift_snd, lift_snd]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact (comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ Δ[1]) (Category.assoc _ _ _).symm)

variable (q) in
/-- `d` is a transport over `g` along `α` from `d₀` to `d₁`, with coCartesian components. -/
structure IsOperation (g : K ⟶ S ⊗ NFin.{u}) (α : double.{u} ⟶ 𝟭 FinPtd.{u}) (d₀ d₁ : K ⟶ X)
    (d : K ⊗ Δ[1] ⟶ X) : Prop where
  start : ι₀ ≫ d = d₀
  finish : ι₁ ≫ d = d₁
  comp_family : d ≫ q = operationMap g α
  component : ∀ z, IsCoCartesianEdge q
    (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫ d))

variable {g : K ⟶ S ⊗ NFin.{u}} {α : double.{u} ⟶ 𝟭 FinPtd.{u}} {d₀ d₁ : K ⟶ X}
  {d : K ⊗ Δ[1] ⟶ X}

/-- The start of an operation lies over two copies. -/
theorem IsOperation.start_comp (h : IsOperation q g α d₀ d₁ d) :
    d₀ ≫ q = g ≫ doubleMap S := by
  rw [← h.start, Category.assoc, h.comp_family, ι₀_operationMap]

/-- The end of an operation lies over one copy. -/
theorem IsOperation.finish_comp (h : IsOperation q g α d₀ d₁ d) : d₁ ≫ q = g := by
  rw [← h.finish, Category.assoc, h.comp_family, ι₁_operationMap]

/-- Operations restrict along maps. -/
theorem IsOperation.precomp (h : IsOperation q g α d₀ d₁ d) (c : L ⟶ K) :
    IsOperation q (c ≫ g) α (c ≫ d₀) (c ≫ d₁) (c ▷ Δ[1] ≫ d) where
  start := by rw [ι₀_comp_assoc, h.start]
  finish := by rw [ι₁_comp_assoc, h.finish]
  comp_family := by rw [Category.assoc, h.comp_family, whiskerRight_operationMap]
  component z := by
    rw [← Category.assoc, lift_whiskerRight, const_comp]
    exact h.component _

/-- Operations exist from every family over two copies. -/
theorem exists_operation (hq : IsCoCartesianFibration q) (g : K ⟶ S ⊗ NFin.{u})
    (α : double.{u} ⟶ 𝟭 FinPtd.{u}) (c : K ⟶ X) (hc : c ≫ q = g ≫ doubleMap S) :
    ∃ c' d, IsOperation q g α c c' d := by
  obtain ⟨d, hd, hd₀, hdc⟩ := hq.exists_coCartesian_homotopy c (operationMap g α)
    (by rw [ι₀_operationMap, hc])
  exact ⟨ι₁ ≫ d, d, hd₀, rfl, hd, hdc⟩

variable [Quasicategory S]

/-- The end of an operation carries an edge to a coCartesian edge if the start does. -/
theorem IsOperation.isCoCartesianEdge_app (hq : IsCoCartesianFibration q)
    (h : IsOperation q g α d₀ d₁ d) (e : K _⦋1⦌) (he : IsCoCartesianEdge q (d₀.app _ e)) :
    IsCoCartesianEdge q (d₁.app _ e) := by
  have := quasicategory_tensor_NFin S
  rw [← h.finish]
  exact isCoCartesianEdge_app_end hq.1 d e (by rw [h.start]; exact he) h.component

/-- An operation followed by an invertible transformation over the base is an operation. -/
theorem IsOperation.exists_comp (hq : IsCoCartesianFibration q)
    (h : IsOperation q g α d₀ d₁ d) {e : K ⟶ X} (H : K ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = d₁)
    (h₁ : ι₁ ≫ H = e) (hH : H ≫ q = fst _ _ ≫ g) (hi : IsInvertibleTransformation H) :
    ∃ d', IsOperation q g α d₀ e d' := by
  have := quasicategory_tensor_NFin S
  have hσ : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    ext n x
    apply SSet.stdSimplex.ext
    intro l
    change (1 : Fin 2).predAbove ((0 : Fin 3).succAbove (stdSimplex.asOrderHom x l)) = (1 : Fin 2)
    generalize stdSimplex.asOrderHom x l = z
    revert z
    decide
  have : Quasicategory X :=
    have := hq.1
    quasicategory_of_innerFibration q
  obtain ⟨c, hcq, hc₀, hc₁, hcc⟩ := exists_composite_over hq.1 d H (h.finish.trans h₀.symm)
    (K ◁ stdSimplex.σ (1 : Fin 2) ≫ d ≫ q)
    (by
      rw [← whiskerLeft_comp_assoc, show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        𝟙 (Δ[1] : SSet.{u}) from SSet.stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2)),
        MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by
      have hι : K ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
          fst K Δ[1] ≫ ι₁ := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [comp_const]
      rw [← whiskerLeft_comp_assoc, hσ, hι, Category.assoc, hH, reassoc_of% h.finish,
        h.finish_comp])
    h.component fun z => by
      obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 (hi z)
      exact isCoCartesianEdge_of_isInvertibleEdge hq.1 (Edge.mk' _) ⟨I⟩
  refine ⟨c, hc₀.trans h.start, hc₁.trans h₁, ?_, hcc⟩
  rw [hcq, ← whiskerLeft_comp_assoc, show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
    𝟙 (Δ[1] : SSet.{u}) from SSet.stdSimplex.δ_comp_σ_self (i := (1 : Fin 2)),
    MonoidalCategory.whiskerLeft_id, Category.id_comp, h.comp_family]

end InfinityCat.PointwiseTensor
