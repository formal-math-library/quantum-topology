import Canon.Lemmas.SSet.KanOfAddCommGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# The normalised cocycles of degree four modulo two

`fourCocycles` is the simplicial set whose simplices over `[n]` are the `ZMod 2`-valued functions
on the maps `[4] ⟶ [n]` that vanish on the maps which are not injective and are cocycles: a space
`K(ZMod 2, 4)`. It is a Kan complex, maps to it from simplicial sets of dimension at most three are
unique, and the boundary of the five-simplex has a map to it that does not extend.

## Main results

* `FoundationalLemmas.InfinityOperad.kanComplex_fourCocycles`.
* `FoundationalLemmas.InfinityOperad.hom_ext_of_le`: uniqueness of maps from low dimensions.
* `FoundationalLemmas.InfinityOperad.markedSphere_not_extends`.
-/

open CategoryTheory SSet Simplicial Opposite Function

noncomputable section

namespace FoundationalLemmas.InfinityOperad

/-- The normalised cocycles of degree four modulo two on the simplex `[n]`. -/
def cocyclesOn (n : SimplexCategory) : AddSubgroup ((⦋4⦌ ⟶ n) → ZMod 2) where
  carrier := {c | (∀ e, ¬ Injective e.toOrderHom → c e = 0) ∧
    ∀ y : ⦋5⦌ ⟶ n, ∑ j, c (SimplexCategory.δ j ≫ y) = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ by simp⟩
  add_mem' {a b} ha hb := ⟨fun e he ↦ by simp [ha.1 e he, hb.1 e he],
    fun y ↦ by simp [Finset.sum_add_distrib, ha.2 y, hb.2 y]⟩
  neg_mem' {a} ha := ⟨fun e he ↦ by simp [ha.1 e he],
    fun y ↦ by simp [ha.2 y]⟩

/-- The simplicial set of the normalised cocycles of degree four modulo two. -/
abbrev fourCocycles : SSet.{0} where
  obj n := cocyclesOn n.unop
  map θ := ↾fun c ↦ ⟨fun e ↦ c.1 (e ≫ θ.unop),
    fun e he ↦ c.2.1 _ fun h ↦ he fun a b hab ↦ h (congrArg θ.unop.toOrderHom hab),
    fun y ↦ by simpa only [Category.assoc] using c.2.2 (y ≫ θ.unop)⟩
  map_id _ := ConcreteCategory.ext_apply fun c ↦
    Subtype.ext (funext fun e ↦ congrArg c.1 (Category.comp_id e))
  map_comp f g := ConcreteCategory.ext_apply fun c ↦
    Subtype.ext (funext fun e ↦ congrArg c.1 (Category.assoc e g.unop f.unop).symm)

/-- The normalised cocycles form a Kan complex, as a simplicial abelian group. -/
theorem kanComplex_fourCocycles : KanComplex fourCocycles :=
  letI (k : SimplexCategoryᵒᵖ) : AddCommGroup (fourCocycles.obj k) :=
    inferInstanceAs (AddCommGroup (cocyclesOn k.unop))
  SSet.kanComplex_of_addCommGroup _ fun _ _ _ ↦ rfl

/-- The zero cocycle, as a map out of any simplicial set. -/
def zeroMap (K : SSet.{0}) : K ⟶ fourCocycles where
  app n := ↾fun _ ↦ (0 : cocyclesOn n.unop)
  naturality _ _ _ := rfl

/-- A value of a simplicial map to the cocycles is a value at a face of dimension four. -/
theorem app_val {K : SSet.{0}} (f : K ⟶ fourCocycles) {n : SimplexCategoryᵒᵖ} (x : K.obj n)
    (e : ⦋4⦌ ⟶ n.unop) : (f.app n x).1 e = (f.app _ (K.map e.op x)).1 (𝟙 _) :=
  Eq.symm ((congrArg (fun c ↦ c.1 (𝟙 _)) (NatTrans.naturality_apply f e.op x)).trans
    (congrArg (f.app n x).1 (Category.id_comp e)))

/-- Maps to the cocycles from a simplicial subset of a simplex of dimension at most three are
unique. -/
theorem hom_ext_of_le {m : ℕ} (hm : m ≤ 3) (A : (Δ[m] : SSet.{0}).Subcomplex)
    (f g : (A : SSet.{0}) ⟶ fourCocycles) : f = g := by
  have key : ∀ (h : (A : SSet.{0}) ⟶ fourCocycles) (x : (A : SSet.{0}) _⦋4⦌),
      (h.app _ x).1 (𝟙 _) = 0 := by
    rintro h ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    have hinj : ¬ Injective x.toOrderHom := fun hi ↦ by
      have := Fintype.card_le_of_injective _ hi
      simp at this
      omega
    obtain ⟨i, y, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective x hinj
    have hy : stdSimplex.objEquiv.symm y ∈ A.obj (op ⦋3⦌) := by
      have := A.map (SimplexCategory.δ i.castSucc).op hx
      change stdSimplex.objEquiv.symm (SimplexCategory.δ i.castSucc ≫ SimplexCategory.σ i ≫ y)
        ∈ A.obj (op ⦋3⦌) at this
      rwa [SimplexCategory.δ_comp_σ_self_assoc] at this
    refine (congrArg (fun c ↦ c.1 (𝟙 _))
      (NatTrans.naturality_apply h (SimplexCategory.σ i).op ⟨_, hy⟩)).trans ?_
    refine (h.app _ ⟨_, hy⟩).2.1 _ fun hi ↦ ?_
    have := Fintype.card_le_of_injective _ hi
    simp at this
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.ext_apply fun x ↦
    Subtype.ext (funext fun e ↦ ?_))
  rw [app_val f, app_val g, key f, key g]

/-- The colour of the sphere: one on the face opposite to the vertex `0`, zero elsewhere. -/
def markedColour (e : ⦋4⦌ ⟶ ⦋5⦌) : ZMod 2 :=
  if e = SimplexCategory.δ 0 then 1 else 0

/-- A map whose range misses a vertex is not surjective after composition. -/
theorem sum_marked_eq_zero {n : SimplexCategory} (x : n ⟶ ⦋5⦌)
    (hx : Set.range x.toOrderHom ≠ Set.univ) (y : ⦋5⦌ ⟶ n) :
    ∑ j, markedColour (SimplexCategory.δ j ≫ y ≫ x) = 0 := by
  have hni : ¬ Injective (y ≫ x).toOrderHom := by
    intro hi
    refine hx (Set.eq_univ_of_forall fun v ↦ ?_)
    obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.1 hi) v
    exact ⟨y.toOrderHom a, ha⟩
  obtain ⟨i, g, hg⟩ := SimplexCategory.eq_σ_comp_of_not_injective (y ≫ x) hni
  rw [hg]
  have h (k : Fin 6) (h₀ : k ≠ i.castSucc) (h₁ : k ≠ i.succ) :
      markedColour (SimplexCategory.δ k ≫ SimplexCategory.σ i ≫ g) = 0 := by
    refine if_neg fun he ↦ ?_
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq h₀.symm
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq h₁.symm
    have hinj : Injective
        (SimplexCategory.δ k ≫ SimplexCategory.σ i ≫ g).toOrderHom := by
      rw [he]
      exact Fin.succAbove_right_injective (p := (0 : Fin 6))
    have hab : a = b := hinj <| congrArg g.toOrderHom <| show
        Fin.predAbove i (k.succAbove a) = Fin.predAbove i (k.succAbove b) by
      rw [ha, hb, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
    exact absurd (ha.symm.trans ((congrArg _ hab).trans hb)) (Fin.castSucc_lt_succ).ne
  rw [Fintype.sum_eq_add i.castSucc i.succ (Fin.castSucc_lt_succ).ne fun k hk ↦ h k hk.1 hk.2,
    SimplexCategory.δ_comp_σ_self_assoc, SimplexCategory.δ_comp_σ_succ_assoc,
    CharTwo.add_self_eq_zero]

/-- The map on the boundary of the five-simplex with colour one on one face. -/
def markedSphere : (∂Δ[5] : SSet.{0}) ⟶ fourCocycles where
  app n := ↾fun x ↦ ⟨fun e ↦ markedColour (e ≫ stdSimplex.objEquiv x.1),
    fun e he ↦ if_neg fun h ↦ he fun a b hab ↦
      Fin.succAbove_right_injective (p := (0 : Fin 6)) <| by
        have := congrArg (stdSimplex.objEquiv x.1).toOrderHom hab
        exact (congrArg (fun f ↦ f.toOrderHom a) h).symm.trans
          (this.trans (congrArg (fun f ↦ f.toOrderHom b) h)),
    fun y ↦ by
      simpa only [Category.assoc] using sum_marked_eq_zero (stdSimplex.objEquiv x.1)
        (fun h ↦ x.2 (Set.range_eq_univ.1 h)) y⟩
  naturality _ _ θ := ConcreteCategory.ext_apply fun x ↦
    Subtype.ext (funext fun e ↦
      congrArg markedColour (Category.assoc e θ.unop (stdSimplex.objEquiv x.1)).symm)

/-- The marked sphere has no filler: the sum of its colours is one. -/
theorem markedSphere_not_extends (σ : (Δ[5] : SSet.{0}) ⟶ fourCocycles) :
    ∂Δ[5].ι ≫ σ ≠ markedSphere := by
  intro h
  have hc (j : Fin 6) : (SSet.yonedaEquiv σ).1 (SimplexCategory.δ j) =
      markedColour (SimplexCategory.δ j) := by
    have hmem : stdSimplex.objEquiv.symm (SimplexCategory.δ j) ∈
        (∂Δ[5] : (Δ[5] : SSet.{0}).Subcomplex).obj (op ⦋4⦌) := by
      rw [boundary_obj_eq_univ 4 5]
      trivial
    refine Eq.trans ?_ ((congrArg (fun t ↦ t.1 (𝟙 _))
      (congrArg (fun f ↦ f.app (op ⦋4⦌) ⟨_, hmem⟩) h)).trans
        (congrArg markedColour (Category.id_comp _)))
    rw [← SSet.yonedaEquiv.symm_apply_apply σ]
    exact (congrArg (SSet.yonedaEquiv σ).1 (Category.id_comp _)).symm
  have h' := (SSet.yonedaEquiv σ).2.2 (𝟙 _)
  simp only [Category.comp_id, hc] at h'
  exact absurd h' (by decide)

end FoundationalLemmas.InfinityOperad
