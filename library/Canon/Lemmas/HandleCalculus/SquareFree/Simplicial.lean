/-
The simplicial fibre of the square of the tautological class of degree two.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyGroups
import Canon.Lemmas.SSet.CocycleLoop
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# The fibre of the square

A simplex of `HandleCalculus.SquareFree.target` is a 2-cocycle `x` of the standard simplex over
`ℤ/2` with a 3-cochain `u` whose coboundary is `x ⌣ x`.  A map into it is a cocycle with a
cochain whose coboundary is its square, and it is a Kan complex: the cocycle extends over a horn,
its square is exact on a simplex, and the difference of two solutions is a 3-cocycle.

## Main definitions

* `HandleCalculus.SquareFree.target`, `projection`, `primitive`, `lift`.

## Main results

* `HandleCalculus.SquareFree.coboundary_square`: the square is a cocycle.
* `HandleCalculus.SquareFree.kanComplex_target`, `finite_target_obj`.
* `HandleCalculus.SquareFree.eq_constSimplex`: there are no spheres of dimension four or more.
* `HandleCalculus.SquareFree.exists_sphere`: a sphere of dimension two with cocycle one.
-/

noncomputable section

open CategoryTheory Simplicial Opposite SSet HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace HandleCalculus.SquareFree

/-- The value on a 4-simplex of the square of the tautological 2-cocycle. -/
def square : (cocycleSpace (ZMod 2) 2) _⦋4⦌ → ZMod 2 :=
  AlgebraicTopology.cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 cocycleSpace.gen
    cocycleSpace.gen

private theorem smul_neg_one_pow (j : ℕ) (z : ZMod 2) : ((-1 : ℤ) ^ j) • z = z := by
  rcases neg_one_pow_eq_or ℤ j with h | h <;> simp [h, ZMod.neg_eq_self_mod_two]

private theorem coboundary_eq {X : SSet.{0}} {n : ℕ} (c : X _⦋n⦌ → ZMod 2) (y : X _⦋n + 1⦌) :
    coboundary c y = ∑ j, c (X.δ j y) :=
  Finset.sum_congr rfl fun _ _ => smul_neg_one_pow _ _

/-- The value of a 2-cocycle on a triangle of vertices. -/
private def triangle {m : ℕ} (y : (cocycleSpace (ZMod 2) 2) _⦋m⦌) (φ : ⦋2⦌ ⟶ ⦋m⦌) : ZMod 2 :=
  cocycleSpace.gen ((cocycleSpace (ZMod 2) 2).map φ.op y)

private theorem triangle_δ {m : ℕ} (y : (cocycleSpace (ZMod 2) 2) _⦋m + 1⦌) (i : Fin (m + 2))
    (φ : ⦋2⦌ ⟶ ⦋m⦌) :
    triangle ((cocycleSpace (ZMod 2) 2).δ i y) φ = triangle y (φ ≫ SimplexCategory.δ i) := by
  rw [triangle, triangle, SimplicialObject.δ, ← Functor.map_comp_apply]
  rfl

private theorem sum_triangle {m : ℕ} (y : (cocycleSpace (ZMod 2) 2) _⦋m⦌) (ψ : ⦋3⦌ ⟶ ⦋m⦌) :
    triangle y (SimplexCategory.δ 0 ≫ ψ) + triangle y (SimplexCategory.δ 1 ≫ ψ) +
      triangle y (SimplexCategory.δ 2 ≫ ψ) + triangle y (SimplexCategory.δ 3 ≫ ψ) = 0 := by
  have h := congrFun (cocycleSpace.coboundary_gen (A := ZMod 2) (n := 2))
    ((cocycleSpace (ZMod 2) 2).map ψ.op y)
  rw [coboundary_eq, Fin.sum_univ_four, Pi.zero_apply] at h
  simp only [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp] at h
  exact h

/-- **The square is a cocycle.** -/
theorem coboundary_square : coboundary square = 0 := by
  funext y
  let t : ∀ a b c : Fin 6, a ≤ b → b ≤ c → (⦋2⦌ ⟶ ⦋5⦌) := fun a b c h h' =>
    SimplexCategory.Hom.mk ⟨![a, b, c], by
      refine Fin.monotone_iff_le_succ.2 fun i => ?_
      fin_cases i
      · exact h
      · exact h'⟩
  let q : ∀ a b c d : Fin 6, a ≤ b → b ≤ c → c ≤ d → (⦋3⦌ ⟶ ⦋5⦌) := fun a b c d h h' h'' =>
    SimplexCategory.Hom.mk ⟨![a, b, c, d], by
      refine Fin.monotone_iff_le_succ.2 fun i => ?_
      fin_cases i
      · exact h
      · exact h'
      · exact h''⟩
  have ht : ∀ j : Fin 6, square ((cocycleSpace (ZMod 2) 2).δ j y) =
      triangle y (AlgebraicTopology.frontFace 2 4 ≫ SimplexCategory.δ j) *
        triangle y (AlgebraicTopology.backFace 2 4 ≫ SimplexCategory.δ j) := fun j => by
    rw [← triangle_δ, ← triangle_δ]
    rfl
  rw [coboundary_eq, Fin.sum_univ_six, Pi.zero_apply]
  simp only [ht]
  have e0 := sum_triangle y (q 0 1 2 3 (by decide) (by decide) (by decide))
  have e1 := sum_triangle y (q 2 3 4 5 (by decide) (by decide) (by decide))
  generalize hA : triangle y = X at e0 e1 ⊢
  clear hA
  have f0 : AlgebraicTopology.frontFace 2 4 ≫ SimplexCategory.δ (0 : Fin 6) =
      t 1 2 3 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have g0 : AlgebraicTopology.backFace 2 4 ≫ SimplexCategory.δ (0 : Fin 6) =
      t 3 4 5 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have f1 : AlgebraicTopology.frontFace 2 4 ≫ SimplexCategory.δ (1 : Fin 6) =
      t 0 2 3 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have g1 : AlgebraicTopology.backFace 2 4 ≫ SimplexCategory.δ (1 : Fin 6) =
      t 3 4 5 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have f2 : AlgebraicTopology.frontFace 2 4 ≫ SimplexCategory.δ (2 : Fin 6) =
      t 0 1 3 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have g2 : AlgebraicTopology.backFace 2 4 ≫ SimplexCategory.δ (2 : Fin 6) =
      t 3 4 5 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have f3 : AlgebraicTopology.frontFace 2 4 ≫ SimplexCategory.δ (3 : Fin 6) =
      t 0 1 2 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have g3 : AlgebraicTopology.backFace 2 4 ≫ SimplexCategory.δ (3 : Fin 6) =
      t 2 4 5 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have f4 : AlgebraicTopology.frontFace 2 4 ≫ SimplexCategory.δ (4 : Fin 6) =
      t 0 1 2 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have g4 : AlgebraicTopology.backFace 2 4 ≫ SimplexCategory.δ (4 : Fin 6) =
      t 2 3 5 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have f5 : AlgebraicTopology.frontFace 2 4 ≫ SimplexCategory.δ (5 : Fin 6) =
      t 0 1 2 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have g5 : AlgebraicTopology.backFace 2 4 ≫ SimplexCategory.δ (5 : Fin 6) =
      t 2 3 4 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have a0 : SimplexCategory.δ (0 : Fin 4) ≫ q 0 1 2 3 (by decide) (by decide) (by decide) =
      t 1 2 3 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have a1 : SimplexCategory.δ (1 : Fin 4) ≫ q 0 1 2 3 (by decide) (by decide) (by decide) =
      t 0 2 3 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have a2 : SimplexCategory.δ (2 : Fin 4) ≫ q 0 1 2 3 (by decide) (by decide) (by decide) =
      t 0 1 3 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have a3 : SimplexCategory.δ (3 : Fin 4) ≫ q 0 1 2 3 (by decide) (by decide) (by decide) =
      t 0 1 2 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have b0 : SimplexCategory.δ (0 : Fin 4) ≫ q 2 3 4 5 (by decide) (by decide) (by decide) =
      t 3 4 5 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have b1 : SimplexCategory.δ (1 : Fin 4) ≫ q 2 3 4 5 (by decide) (by decide) (by decide) =
      t 2 4 5 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have b2 : SimplexCategory.δ (2 : Fin 4) ≫ q 2 3 4 5 (by decide) (by decide) (by decide) =
      t 2 3 5 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  have b3 : SimplexCategory.δ (3 : Fin 4) ≫ q 2 3 4 5 (by decide) (by decide) (by decide) =
      t 2 3 4 (by decide) (by decide) := by ext i; fin_cases i <;> rfl
  rw [a0, a1, a2, a3] at e0
  rw [b0, b1, b2, b3] at e1
  rw [f0, g0, f1, g1, f2, g2, f3, g3, f4, g4, f5, g5]
  have key : ∀ p q r s p' q' r' s' : ZMod 2, p + q + r + s = 0 → p' + q' + r' + s' = 0 →
      p * p' + q * p' + r * p' + s * q' + s * r' + s * s' = 0 := by decide
  exact key _ _ _ _ _ _ _ _ e0 e1

/-- A simplex: a 2-cocycle of the standard simplex with a 3-cochain whose coboundary is its
square. -/
@[ext]
structure Simplex (k : SimplexCategory) where
  /-- the cocycle -/
  cocycle : (cocycleSpace (ZMod 2) 2).obj (op k)
  /-- the cochain -/
  cochain : (SSet.stdSimplex.obj k : SSet.{0}) _⦋3⦌ → ZMod 2
  /-- its coboundary is the square -/
  coboundary_cochain : coboundary cochain = pullCochain (SSet.yonedaEquiv.symm cocycle) square

/-- **The fibre of the square.** -/
def target : SSet.{0} where
  obj k := Simplex k.unop
  map θ := TypeCat.ofHom fun p =>
    ⟨(cocycleSpace (ZMod 2) 2).map θ p.cocycle,
      pullCochain (SSet.stdSimplex.map θ.unop) p.cochain, by
      rw [coboundary_pullCochain, p.coboundary_cochain, ← pullCochain_comp,
        SSet.yonedaEquiv_symm_naturality_left]
      rfl⟩
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun p => Simplex.ext ?_ ?_
    · exact (cocycleSpace (ZMod 2) 2).map_id_apply _ p.cocycle
    · change pullCochain (SSet.stdSimplex.map (𝟙 k.unop)) p.cochain = p.cochain
      rw [CategoryTheory.Functor.map_id SSet.stdSimplex.{0} k.unop, pullCochain_id]
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun p => Simplex.ext ?_ ?_
    · exact (cocycleSpace (ZMod 2) 2).map_comp_apply θ θ' p.cocycle
    · change pullCochain (SSet.stdSimplex.map (θ'.unop ≫ θ.unop)) p.cochain = _
      rw [CategoryTheory.Functor.map_comp SSet.stdSimplex.{0}, pullCochain_comp]
      rfl

/-- The cocycle of a simplex. -/
def projection : target ⟶ cocycleSpace (ZMod 2) 2 where
  app _ := TypeCat.ofHom fun p => p.cocycle
  naturality _ _ _ := rfl

/-- The tautological 3-cochain. -/
def primitive : target _⦋3⦌ → ZMod 2 :=
  fun p => p.cochain (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋3⦌))

/-- The tautological cochain on a face is the cochain of the simplex there. -/
theorem primitive_map {k : SimplexCategoryᵒᵖ} (p : target.obj k) (φ : ⦋3⦌ ⟶ k.unop) :
    primitive (target.map φ.op p) = p.cochain (SSet.stdSimplex.objEquiv.symm φ) := by
  change p.cochain ((SSet.stdSimplex.map φ).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋3⦌))) = _
  rw [← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp]

/-- The coboundary of the tautological cochain is the square of the cocycle. -/
theorem coboundary_primitive : coboundary primitive = pullCochain projection square := by
  funext p
  have h := congrFun p.coboundary_cochain (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋4⦌))
  rw [pullCochain_apply, SSet.yonedaEquiv_symm_app_objEquiv_symm] at h
  refine Eq.trans ?_ (h.trans (congrArg square
    ((cocycleSpace (ZMod 2) 2).map_id_apply _ p.cocycle)))
  exact Finset.sum_congr rfl fun j _ => congrArg _ (primitive_map p (SimplexCategory.δ j))

/-- The map classifying a cocycle and a cochain whose coboundary is its square. -/
def lift {X : SSet.{0}} (f : X ⟶ cocycleSpace (ZMod 2) 2) (u : X _⦋3⦌ → ZMod 2)
    (h : coboundary u = pullCochain f square) : X ⟶ target where
  app k := TypeCat.ofHom fun x => ⟨f.app k x, pullCochain (SSet.yonedaEquiv.symm x) u, by
    rw [coboundary_pullCochain, h, ← pullCochain_comp, SSet.yonedaEquiv_symm_comp]⟩
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => Simplex.ext ?_ ?_
    · exact NatTrans.naturality_apply f θ x
    · change pullCochain (SSet.yonedaEquiv.symm (X.map θ x)) u =
        pullCochain (SSet.stdSimplex.map θ.unop) (pullCochain (SSet.yonedaEquiv.symm x) u)
      rw [← pullCochain_comp, SSet.yonedaEquiv_symm_naturality_left]
      rfl

/-- The cochain of a lift. -/
theorem pullCochain_lift {X : SSet.{0}} (f : X ⟶ cocycleSpace (ZMod 2) 2) (u : X _⦋3⦌ → ZMod 2)
    (h : coboundary u = pullCochain f square) : pullCochain (lift f u h) primitive = u := by
  funext x
  change u ((SSet.yonedaEquiv.symm x).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋3⦌))) = u x
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
  simp

/-- The cocycle of a lift. -/
theorem lift_projection {X : SSet.{0}} (f : X ⟶ cocycleSpace (ZMod 2) 2) (u : X _⦋3⦌ → ZMod 2)
    (h : coboundary u = pullCochain f square) : lift f u h ≫ projection = f := rfl

/-- Maps into the fibre with the same cocycle and the same cochain are equal. -/
theorem hom_ext {X : SSet.{0}} {f g : X ⟶ target} (h : f ≫ projection = g ≫ projection)
    (h' : pullCochain f primitive = pullCochain g primitive) : f = g := by
  ext k x
  refine Simplex.ext (congrArg (fun F => F.app k x) h) (funext fun θ => ?_)
  obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective θ
  rw [← primitive_map, ← primitive_map]
  change primitive (target.map φ.op (f.app k x)) = primitive (target.map φ.op (g.app k x))
  rw [← NatTrans.naturality_apply f φ.op x, ← NatTrans.naturality_apply g φ.op x]
  exact congrFun h' _

/-- A cocycle of degree four on a standard simplex is a coboundary. -/
theorem exists_coboundary_eq {m : ℕ} (c : (Δ[m] : SSet.{0}) _⦋4⦌ → ZMod 2)
    (hc : coboundary c = 0) :
    ∃ u : (Δ[m] : SSet.{0}) _⦋3⦌ → ZMod 2, coboundary u = c := by
  let cone : ∀ {d : ℕ}, (⦋d⦌ ⟶ ⦋m⦌) → (⦋d + 1⦌ ⟶ ⦋m⦌) := fun {d} φ =>
    SimplexCategory.Hom.mk ⟨Fin.cons 0 φ.toOrderHom, by
      refine Fin.monotone_iff_le_succ.2 fun i => ?_
      cases i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ j => exact φ.toOrderHom.monotone (Fin.castSucc_le_succ j)⟩
  refine ⟨fun s => c (SSet.stdSimplex.objEquiv.symm (cone (SSet.stdSimplex.objEquiv s))),
    funext fun y => ?_⟩
  obtain ⟨ψ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective y
  have h := congrFun hc (SSet.stdSimplex.objEquiv.symm (cone ψ))
  rw [coboundary_eq, Fin.sum_univ_succ, Pi.zero_apply] at h
  rw [coboundary_eq]
  have hδ : ∀ {d : ℕ} (χ : ⦋d + 1⦌ ⟶ ⦋m⦌) (j : Fin (d + 2)),
      (Δ[m] : SSet.{0}).δ j (SSet.stdSimplex.objEquiv.symm χ) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j ≫ χ) :=
    fun χ j => SSet.stdSimplex.map_objEquiv_symm χ (SimplexCategory.δ j).op
  simp only [hδ, Equiv.apply_symm_apply] at h ⊢
  have e0 : SimplexCategory.δ 0 ≫ cone ψ = ψ := by ext i; rfl
  have e : ∀ j : Fin 5, SimplexCategory.δ j.succ ≫ cone ψ = cone (SimplexCategory.δ j ≫ ψ) :=
    fun j => by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · change ((Fin.cons (0 : Fin (m + 1)) ψ.toOrderHom : Fin 6 → Fin (m + 1))
          (j.succ.succAbove 0) : ℕ) = 0
        simp
      · change ((Fin.cons (0 : Fin (m + 1)) ψ.toOrderHom : Fin 6 → Fin (m + 1))
          (j.succ.succAbove i.succ) : ℕ) = (ψ.toOrderHom (j.succAbove i) : ℕ)
        simp
  simp only [e0, e] at h
  have key : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
  exact key _ _ h

/-- **The fibre of the square is a Kan complex.** -/
theorem kanComplex_target : KanComplex target := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {g _} _ => ?_⟩
  have := cocycleSpace.kanComplex (ZMod 2) 2
  have := cocycleSpace.kanComplex (ZMod 2) 3
  obtain ⟨x, hx⟩ := KanComplex.hornFilling (g ≫ projection)
  obtain ⟨u, hu⟩ := exists_coboundary_eq (pullCochain x square) (by
    rw [coboundary_pullCochain, coboundary_square]
    rfl)
  have hw : coboundary (pullCochain g primitive - pullCochain Λ[n + 1, i].ι u) = 0 := by
    rw [← coboundaryHom_apply, map_sub, coboundaryHom_apply, coboundaryHom_apply,
      coboundary_pullCochain, coboundary_pullCochain, coboundary_primitive, hu,
      ← pullCochain_comp, ← pullCochain_comp, hx, sub_self]
  obtain ⟨w, hwx⟩ := KanComplex.hornFilling (cocycleSpace.lift _ hw)
  have hu' : coboundary (u + pullCochain w cocycleSpace.gen) = pullCochain x square := by
    rw [← coboundaryHom_apply, map_add, coboundaryHom_apply, coboundaryHom_apply, hu,
      cocycleSpace.coboundary_pullCochain_gen, add_zero]
  refine ⟨⟨{
    l := lift x (u + pullCochain w cocycleSpace.gen) hu'
    fac_left := hom_ext (by rw [Category.assoc, lift_projection, ← hx]) ?_
    fac_right := by subsingleton }⟩⟩
  rw [pullCochain_comp, pullCochain_lift]
  have e := congrArg (fun f => pullCochain f cocycleSpace.gen) hwx
  rw [cocycleSpace.pullCochain_lift, pullCochain_comp] at e
  funext s
  have es := congrFun e s
  simp only [pullCochain_apply, Pi.sub_apply, Pi.add_apply] at es ⊢
  rw [← es]
  abel

/-- The simplices of each dimension are finitely many. -/
theorem finite_target_obj (m : ℕ) : Finite (target _⦋m⦌) := by
  have hfin : ∀ d, Finite ((SSet.stdSimplex.obj ⦋m⦌ : SSet.{0}) _⦋d⦌) := fun d => by
    have : Finite (⦋d⦌ ⟶ ⦋m⦌) := Finite.of_injective
      (fun φ => (φ.toOrderHom : Fin (d + 1) → Fin (m + 1)))
      fun _ _ h => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h)
    exact Finite.of_equiv _ SSet.stdSimplex.objEquiv.symm
  have := hfin 2
  have := hfin 3
  have : Finite ((cocycleSpace (ZMod 2) 2) _⦋m⦌) :=
    Subtype.finite (α := (SSet.stdSimplex.obj ⦋m⦌ : SSet.{0}) _⦋2⦌ → ZMod 2)
  exact Finite.of_injective (fun p : Simplex ⦋m⦌ => (p.cocycle, p.cochain))
    fun p q h => Simplex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Simplices with the same values on all faces of dimensions two and three are equal. -/
theorem ext_faces {m : ℕ} {p q : target _⦋m⦌}
    (h₂ : ∀ φ : ⦋2⦌ ⟶ ⦋m⦌, target.map φ.op p = target.map φ.op q)
    (h₃ : ∀ φ : ⦋3⦌ ⟶ ⦋m⦌, target.map φ.op p = target.map φ.op q) : p = q := by
  refine Simplex.ext (Subtype.ext (funext fun s => ?_)) (funext fun s => ?_)
  · obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
    refine Eq.trans ?_ ((congrArg (fun r => cocycleSpace.gen (projection.app _ r)) (h₂ φ)).trans
      (cocycleSpace.gen_map q.cocycle φ))
    exact (cocycleSpace.gen_map p.cocycle φ).symm
  · obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
    rw [← primitive_map, ← primitive_map, h₃ φ]

/-- **There are no spheres of dimension four or more.** -/
theorem eq_constSimplex {v : target _⦋0⦌} {n : ℕ} (hn : 3 ≤ n) {s : target _⦋n + 1⦌}
    (hs : IsSphere v s) : s = constSimplex v (n + 1) := by
  refine ext_faces (fun φ => ?_) fun φ => ?_ <;>
  · rw [map_constSimplex]
    refine hs.map_eq φ fun h => ?_
    have := Fintype.card_le_of_surjective φ.toOrderHom h
    simp at this
    omega

/-- **A sphere of dimension two on which the cocycle is not that of the constant sphere.** -/
theorem exists_sphere : ∃ (v : target _⦋0⦌) (s : target _⦋2⦌), IsSphere v s ∧
    cocycleSpace.gen (projection.app _ (constSimplex v 2)) = 0 ∧
      cocycleSpace.gen (projection.app _ s) = 1 := by
  classical
  let c : (Δ[2] : SSet.{0}) _⦋2⦌ → ZMod 2 := fun s =>
    if ((SSet.stdSimplex.objEquiv s).toOrderHom : Fin 3 → Fin 3) = id then 1 else 0
  have hc : coboundary c = 0 := by
    funext y
    obtain ⟨ψ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective y
    rw [coboundary_eq, Fin.sum_univ_four]
    have hz : ∀ f : Fin 4 → Fin 3, Monotone f →
        ((if f ∘ (0 : Fin 4).succAbove = id then 1 else 0 : ZMod 2) +
          (if f ∘ (1 : Fin 4).succAbove = id then 1 else 0) +
          (if f ∘ (2 : Fin 4).succAbove = id then 1 else 0) +
          (if f ∘ (3 : Fin 4).succAbove = id then 1 else 0)) = 0 := by decide
    simp only [c, SimplicialObject.δ]
    exact hz ψ.toOrderHom ψ.toOrderHom.monotone
  let x : (cocycleSpace (ZMod 2) 2) _⦋2⦌ := ⟨c, hc⟩
  have hu : coboundary (0 : (Δ[2] : SSet.{0}) _⦋3⦌ → ZMod 2) =
      pullCochain (SSet.yonedaEquiv.symm x) square := by
    rw [coboundary_zero]
    funext y
    obtain ⟨ψ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective y
    rw [pullCochain_apply, SSet.yonedaEquiv_symm_app_objEquiv_symm]
    change 0 = cocycleSpace.gen ((cocycleSpace (ZMod 2) 2).map _
        ((cocycleSpace (ZMod 2) 2).map ψ.op x)) *
      cocycleSpace.gen ((cocycleSpace (ZMod 2) 2).map _ ((cocycleSpace (ZMod 2) 2).map ψ.op x))
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      cocycleSpace.gen_map, cocycleSpace.gen_map]
    simp only [x, c, Equiv.apply_symm_apply]
    split_ifs with h₁ h₂
    · have e₁ := congrArg Fin.val (congrFun h₁ 2)
      have e₂ := congrArg Fin.val (congrFun h₂ 0)
      exact absurd (e₁.symm.trans e₂) (by decide)
    all_goals simp
  let s : target _⦋2⦌ := ⟨x, 0, hu⟩
  let v : target _⦋0⦌ := target.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op s
  have hedge : ∀ θ θ' : ⦋1⦌ ⟶ ⦋2⦌, target.map θ.op s = target.map θ'.op s := fun θ θ' => by
    refine Simplex.ext (Subtype.ext (funext fun t => ?_)) rfl
    obtain ⟨χ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    have hne : ∀ η : ⦋1⦌ ⟶ ⦋2⦌, ((χ ≫ η).toOrderHom : Fin 3 → Fin 3) ≠ id := fun η h => by
      have hinj : Function.Injective (χ.toOrderHom : Fin 3 → Fin 2) :=
        fun a b e => (congrFun h a).symm.trans ((congrArg η.toOrderHom e).trans (congrFun h b))
      simpa using Fintype.card_le_of_injective _ hinj
    change c ((SSet.stdSimplex.map θ).app _ (SSet.stdSimplex.objEquiv.symm χ)) =
      c ((SSet.stdSimplex.map θ').app _ (SSet.stdSimplex.objEquiv.symm χ))
    rw [← SSet.stdSimplex.objEquiv_symm_comp, ← SSet.stdSimplex.objEquiv_symm_comp]
    simp only [c, Equiv.apply_symm_apply, if_neg (hne θ), if_neg (hne θ')]
  refine ⟨v, s, fun i => ?_, ?_, ?_⟩
  rotate_left
  · rw [constSimplex, ← Functor.map_comp_apply, ← op_comp]
    refine (cocycleSpace.gen_map x _).trans ?_
    simp only [x, c, Equiv.apply_symm_apply]
    refine if_neg fun h => ?_
    exact absurd (congrArg Fin.val (congrFun h (1 : Fin 3))) (Nat.zero_ne_one)
  · change c (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = 1
    simp only [c, Equiv.apply_symm_apply]
    exact if_pos rfl
  rw [constSimplex, ← Functor.map_comp_apply, ← op_comp]
  exact hedge _ _

end HandleCalculus.SquareFree
