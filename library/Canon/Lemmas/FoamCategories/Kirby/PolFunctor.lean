import Canon.Lemmas.Bicategory.PresentedEval
import Canon.Lemmas.FoamCategories.Kirby.DottedTLMoves
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# The polynomial representation as a functor on the dotted Temperley–Lieb category

Each letter acts on modules by `M ↦ (Bool → M)`, the tensor product with the two-dimensional
space of Hogancamp–Rose–Wedrich (Remark dTLrepth, §3.4); the dot, the cup and the cap act by
their formulas there. All relations act by zero, which gives a linear functor on
`FoamCat.DottedTL k`.

## Main results

* `FoamCat.DottedTL.pol`: the functor.
* `FoamCat.DottedTL.pol_gen_succ`: one more strand on the left acts pointwise.
-/

noncomputable section

namespace FoamCat.DottedTL

open CategoryTheory PresentedBicategory

variable (k : Type) [CommRing k]

/-- Tensoring with the two-dimensional space. -/
def strand : ModuleCat k ⥤ ModuleCat k where
  obj M := ModuleCat.of k (Bool → M)
  map f := ModuleCat.ofHom (f.hom.compLeft Bool)

instance : (strand k).Additive where

instance : (strand k).Linear k where

variable (M : Type) [AddCommGroup M] [Module k M]

/-- The dot: `v₋ ↦ v₊`, `v₊ ↦ 0`. -/
def dotMap : (Bool → M) →ₗ[k] Bool → M :=
  LinearMap.pi fun s => if s then LinearMap.proj false else 0

/-- The cup: `1 ↦ v₊ ⊗ v₋ + v₋ ⊗ v₊`. -/
def cupMap : M →ₗ[k] Bool → Bool → M :=
  LinearMap.pi fun s => LinearMap.pi fun t => if s = t then 0 else LinearMap.id

/-- The cap: the pairing of `v₊` with `v₋`. -/
def capMap : (Bool → Bool → M) →ₗ[k] M where
  toFun f := f true false + f false true
  map_add' f g := by simp only [Pi.add_apply]; abel
  map_smul' c f := by simp only [Pi.smul_apply, RingHom.id_apply, smul_add]

/-- The functor model of the polynomial representation. -/
def polModel : FunctorModel k source target (ModuleCat k) where
  map _ := strand k
  app g M :=
    match g with
    | .dot => ModuleCat.ofHom (X := Bool → M) (Y := Bool → M) (dotMap k M)
    | .cup => ModuleCat.ofHom (X := M) (Y := Bool → Bool → M) (cupMap k M)
    | .cap => ModuleCat.ofHom (X := Bool → Bool → M) (Y := M) (capMap k M)

variable {k}

/-- Two vectors of a strand are equal if they are equal on both states. -/
theorem strand_ext {M : ModuleCat k} {x y : (strand k).obj M}
    (h : ∀ s : Bool, (x : Bool → M) s = (y : Bool → M) s) : x = y :=
  funext h

/-- The morphisms of the generators are natural. -/
theorem polModel_isWeighted :
    (polModel k).IsWeighted (fun (_ _ : Unit) => ()) (fun _ => ()) (fun _ _ => True) where
  map_weight _ _ _ h := h
  natural g M N _ _ f := by
    rcases g with _ | _ | _ <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro x
    · refine strand_ext fun s => ?_
      cases s
      · exact (map_zero f.hom).symm
      · rfl
    · refine strand_ext fun s => strand_ext fun t => ?_
      cases s <;> cases t <;> first | rfl | exact (map_zero f.hom).symm
    · exact (map_add f.hom _ _).symm

/-- The local relations act by zero. -/
theorem polModel_relation {x y : List Unit} {ρ : PreCell k Unit DottedTLGen}
    (h : Relation k x y ρ) (N : ModuleCat k) : (polModel k).eval N x y ρ = 0 := by
  cases h <;> simp only [diagram]
  · rw [map_sub, FunctorModel.eval_prod, FunctorModel.eval_one, sub_eq_zero]
    simp only [FunctorModel.evalList, layer, word, source, target, DottedTLGen.dom, DottedTLGen.cod,
      List.replicate, List.nil_append, List.cons_append, List.append_nil, ↓reduceDIte]
    refine ModuleCat.hom_ext (LinearMap.ext fun f => strand_ext fun s => ?_)
    cases s <;> first | rfl | exact add_zero _ | exact zero_add _
  · rw [map_sub, FunctorModel.eval_prod, FunctorModel.eval_one, sub_eq_zero]
    simp only [FunctorModel.evalList, layer, word, source, target, DottedTLGen.dom, DottedTLGen.cod,
      List.replicate, List.nil_append, List.cons_append, List.append_nil, ↓reduceDIte]
    refine ModuleCat.hom_ext (LinearMap.ext fun f => strand_ext fun s => ?_)
    cases s <;> first | rfl | exact add_zero _ | exact zero_add _
  · rw [map_sub, FunctorModel.eval_prod, FunctorModel.eval_prod, sub_eq_zero]
    simp only [FunctorModel.evalList, layer, word, source, target, DottedTLGen.dom, DottedTLGen.cod,
      List.replicate, List.nil_append, List.cons_append, List.append_nil, ↓reduceDIte]
    exact ModuleCat.hom_ext (LinearMap.ext fun f => (add_zero _).trans (zero_add _).symm)
  · rw [map_sub, FunctorModel.eval_prod, FunctorModel.eval_prod, sub_eq_zero]
    simp only [FunctorModel.evalList, layer, word, source, target, DottedTLGen.dom, DottedTLGen.cod,
      List.replicate, List.nil_append, List.cons_append, List.append_nil, ↓reduceDIte]
    refine ModuleCat.hom_ext (LinearMap.ext fun f => strand_ext fun s => strand_ext fun t => ?_)
    cases s <;> cases t <;> rfl
  · rw [map_sub, map_smul, FunctorModel.eval_prod, FunctorModel.eval_one, sub_eq_zero]
    simp only [FunctorModel.evalList, layer, word, source, target, DottedTLGen.dom, DottedTLGen.cod,
      List.replicate, List.nil_append, List.cons_append, List.append_nil, ↓reduceDIte]
    exact ModuleCat.hom_ext (LinearMap.ext fun (f : N) => (two_smul k f).symm)
  · rw [FunctorModel.eval_prod]
    simp only [FunctorModel.evalList, layer, word, source, target, DottedTLGen.dom, DottedTLGen.cod,
      List.replicate, List.nil_append, List.cons_append, List.append_nil, ↓reduceDIte]
    refine ModuleCat.hom_ext (LinearMap.ext fun f => strand_ext fun s => ?_)
    cases s <;> rfl
  · rw [map_sub, map_sub, map_add, FunctorModel.eval_prod, FunctorModel.eval_prod,
      FunctorModel.eval_prod, FunctorModel.eval_prod, sub_sub, sub_eq_zero]
    simp only [FunctorModel.evalList, layer, word, source, target, DottedTLGen.dom, DottedTLGen.cod,
      List.replicate, List.nil_append, List.cons_append, List.append_nil, ↓reduceDIte]
    refine ModuleCat.hom_ext (LinearMap.ext fun (f : Bool → Bool → N) =>
      strand_ext fun s => strand_ext fun t => ?_)
    cases s <;> cases t
    · rfl
    · change (0 : N) + f false false = f false false + 0 + 0
      abel
    · change f false false + (0 : N) = f false false + 0 + 0
      abel
    · change f false true + f true false = (0 : N) + (f true false + f false true)
      abel

/-- All relations act by zero. -/
theorem polModel_ideal (M : ModuleCat k) {x y : List Unit} {m : PreCell k Unit DottedTLGen}
    (hm : m ∈ ideal k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) source target
      (relations k) () x y) : (polModel k).eval M x y m = 0 :=
  polModel_isWeighted.eval_eq_zero_of_mem_ideal (fun h _ _ => polModel_relation h _) trivial hm

/-- The linear map of a morphism in the polynomial representation. -/
def polMap (x y : List Unit) :
    Hom₂ k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) source target (relations k)
        () x y →ₗ[k]
      (wordObj (polModel k).map x (ModuleCat.of k k) ⟶
        wordObj (polModel k).map y (ModuleCat.of k k)) :=
  Submodule.liftQ _ (((polModel k).eval (ModuleCat.of k k) x y).comp (Submodule.subtype _))
    fun m hm => polModel_ideal _ (m := m.1) hm

variable (k)

/-- The polynomial representation of the dotted Temperley–Lieb category. -/
def pol : DottedTL k ⥤ ModuleCat k where
  obj X := wordObj (polModel k).map X.1 (ModuleCat.of k k)
  map {X Y} η := polMap X.1 Y.1 η
  map_id X := (polModel k).eval_one _ X.1
  map_comp {X Y Z} η θ := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
    obtain ⟨p, hp, rfl⟩ := Hom₂.exists_mk θ
    exact (polModel k).eval_mul _ hm hp

instance : (pol k).Additive where
  map_add {X Y} f g := map_add (polMap X.1 Y.1) f g

instance : (pol k).Linear k where
  map_smul {X Y} f c := map_smul (polMap X.1 Y.1) c f

variable {k}

/-- The map of a generator is the evaluation of its layer. -/
theorem pol_gen {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) :
    (pol k).map (gen g a b hn hm) =
      (polModel k).evalList (ModuleCat.of k k) (word m) (word n) [layer a g b] :=
  (polModel k).eval_prod _ _ _ _

/-- A generator next to a further strand on its left acts pointwise on that strand. -/
theorem pol_gen_succ {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hn' : a + 1 + g.dom + b = n + 1) (hm' : a + 1 + g.cod + b = m + 1) :
    (pol k).map (gen g (a + 1) b hn' hm') = (strand k).map ((pol k).map (gen g a b hn hm)) := by
  rw [pol_gen, pol_gen]
  have h := (polModel k).evalList_whisk (ModuleCat.of k k) [()] []
    (a := ()) (isDiag_layer hn hm)
  simp only [List.map_cons, List.map_nil, List.append_nil, List.singleton_append] at h
  rw [show () :: word n ++ [] = word (n + 1) by rw [List.append_nil]; rfl,
    show () :: word m ++ [] = word (m + 1) by rw [List.append_nil]; rfl] at h
  exact eq_of_heq h

end FoamCat.DottedTL
