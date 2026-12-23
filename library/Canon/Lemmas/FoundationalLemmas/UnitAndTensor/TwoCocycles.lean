import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.TwoCells
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

/-!
# A symmetric monoidal infinity-category with a non-trivial two-type

The two-cocycles modulo two on the standard simplices form a simplicial abelian group with one
vertex and one edge, a model of `K(ℤ/2, 2)`.  Its powers, with addition over pointed maps, give
by the relative nerve a symmetric monoidal infinity-category.  Its homotopy category is trivial,
and the identity of its underlying infinity-category is not naturally equivalent to a constant
map.

## Main results

* `FoundationalLemmas.TwoCocycles.isSymmetricMonoidal_proj`
* `FoundationalLemmas.TwoCocycles.nonempty_iso_hoFunctor_map`: any two maps into the underlying
  infinity-category induce isomorphic functors of homotopy categories.
* `FoundationalLemmas.TwoCocycles.not_areNaturallyEquivalent_const_id`
-/

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat

noncomputable section

namespace FoundationalLemmas.TwoCocycles

/-- Functions of three vertices of the simplex `[n]`. -/
abbrev Cochain (n : ℕ) : Type := Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ZMod 2

/-- The two-cocycles modulo two of `[n]`, supported on the triples that increase strictly. -/
def cocycles (n : ℕ) : AddSubgroup (Cochain n) where
  carrier := {ω | (∀ i j l, ¬ (i < j ∧ j < l) → ω i j l = 0) ∧
    ∀ i j l m, i ≤ j → j ≤ l → l ≤ m → ω j l m + ω i l m + ω i j m + ω i j l = 0}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => by simp⟩
  add_mem' {a b} ha hb := ⟨fun i j l h => by simp [ha.1 i j l h, hb.1 i j l h],
    fun i j l m h₁ h₂ h₃ => by
      simp only [Pi.add_apply]
      linear_combination ha.2 i j l m h₁ h₂ h₃ + hb.2 i j l m h₁ h₂ h₃⟩
  neg_mem' {a} ha := ⟨fun i j l h => by simp [ha.1 i j l h],
    fun i j l m h₁ h₂ h₃ => by
      simp only [Pi.neg_apply]
      linear_combination -(ha.2 i j l m h₁ h₂ h₃)⟩

/-- Restriction of cocycles along a monotone map. -/
def restrict {a b : SimplexCategory} (θ : a ⟶ b) : cocycles b.len →+ cocycles a.len where
  toFun ω := ⟨fun i j l => ω.1 (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom l),
    fun _ _ _ h => ω.2.1 _ _ _ fun h' => h ⟨θ.toOrderHom.monotone.reflect_lt h'.1,
      θ.toOrderHom.monotone.reflect_lt h'.2⟩,
    fun _ _ _ _ h₁ h₂ h₃ => ω.2.2 _ _ _ _ (θ.toOrderHom.monotone h₁)
      (θ.toOrderHom.monotone h₂) (θ.toOrderHom.monotone h₃)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The simplicial abelian group of families, indexed by `Fin m`, of cocycles. -/
def powers (m : ℕ) : SimplicialObject AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of (Fin m → cocycles n.unop.len)
  map θ := AddCommGrpCat.ofHom ((restrict θ.unop).compLeft (Fin m))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Its underlying simplicial set. -/
abbrev space (m : ℕ) : SSet.{0} := powers m ⋙ forget AddCommGrpCat

/-- Addition of the members over a pointed map. -/
def push {m k : ℕ} (f : Fin m → Option (Fin k)) (n : ℕ) :
    (Fin m → cocycles n) →+ (Fin k → cocycles n) where
  toFun x j := ∑ i with f i = some j, x i
  map_zero' := funext fun _ => Finset.sum_const_zero
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib

/-- Addition over a composite of pointed maps. -/
theorem sum_bind {l m k : ℕ} {M : Type} [AddCommMonoid M] (f : Fin l → Option (Fin m))
    (g : Fin m → Option (Fin k)) (x : Fin l → M) (c : Fin k) :
    ∑ i with (f i).bind g = some c, x i = ∑ j with g j = some c, ∑ i with f i = some j, x i := by
  calc ∑ i with (f i).bind g = some c, x i
      = ∑ i, ∑ j, if g j = some c ∧ f i = some j then x i else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases hfi : f i with
        | none => simp
        | some j₀ =>
          simp only [Option.bind_some, Option.some.injEq]
          rw [Finset.sum_eq_single j₀ (fun j _ hj => if_neg fun h => hj h.2.symm)
            (fun h => absurd (Finset.mem_univ _) h)]
          simp
    _ = ∑ j, ∑ i, if g j = some c ∧ f i = some j then x i else 0 := Finset.sum_comm
    _ = ∑ j with g j = some c, ∑ i with f i = some j, x i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter]
        split_ifs with h <;> simp [h]

/-- Addition over a projection picks the member. -/
theorem sum_rho {n : ℕ} {M : Type} [AddCommMonoid M] (x : Fin n → M) (i : Fin n) :
    ∑ j with (if j = i then some (0 : Fin 1) else none) = some 0, x j = x i :=
  Finset.sum_eq_single_of_mem i (by simp) fun j hj hji => by simp [hji] at hj

/-- The powers, with addition over pointed maps, as a functor. -/
def diagram : FinPtd.{0} ⥤ SSet.{0} where
  obj m := space m.card
  map {m k} f :=
    { app := fun n => ↾fun x => push f n.unop.len x
      naturality := fun n n' θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_
        change ∑ i with f i = some j, restrict θ.unop (x i) =
          restrict θ.unop (∑ i with f i = some j, x i)
        exact (map_sum _ _ _).symm }
  map_id m := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_)
    change ∑ i with some i = some j, x i = x j
    simp only [Option.some.injEq, Finset.filter_eq', Finset.mem_univ, if_true]
    exact Finset.sum_singleton x j
  map_comp {l m k} f g := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => funext fun c => ?_)
    exact sum_bind f g x c

/-- Every value is a Kan complex. -/
theorem quasicategory_diagram (m : FinPtd.{0}) : Quasicategory (diagram.obj m) :=
  have : KanComplex (space m.card) := DerivedGeometry.kanComplex_simplicialAddCommGrp _
  inferInstanceAs (Quasicategory (space m.card))

/-- The nerve of pointed finite sets as the base. -/
abbrev toNFin : nerve FinPtd.{0} ⟶ NFin.{0} :=
  𝟙 _

/-- That map is an isomorphism. -/
instance : IsIso toNFin :=
  IsIso.id _

/-- The structure map of the relative nerve. -/
abbrev proj : Export.relativeNerve diagram ⟶ NFin.{0} :=
  Export.relativeNerve.proj diagram ≫ toNFin

/-- The fibre over `{*, 1, …, n}` is the power. -/
def fibreIso (n : ℕ) : space n ≅ (fibre proj (NFin.pt n) : SSet.{0}) :=
  Monadicity.fibreValueIso diagram toNFin (FinPtd.of n)

/-- The map of the powers along a pointed map, between the fibres, is an associated functor. -/
theorem isAssociatedFunctor_push {n k : ℕ} (f : FinPtd.of.{0} n ⟶ FinPtd.of k)
    (E : SSet.Edge (NFin.pt.{0} n) (NFin.pt k)) (hE : E.edge = Monadicity.homEdge f) :
    IsAssociatedFunctor proj E ((fibreIso n).inv ≫ diagram.map f ≫ (fibreIso k).hom) :=
  Monadicity.isAssociatedFunctor_fibreTransport (e := toNFin) f quasicategory_diagram E hE

/-- The relative nerve of the powers is a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_proj : IsSymmetricMonoidal proj where
  isCoCartesianFibration := Monadicity.isCoCartesianFibration_proj_comp quasicategory_diagram toNFin
  segal n := by
    have hc := Monadicity.isCoCartesianFibration_proj_comp quasicategory_diagram toNFin
    refine ⟨fun i => (fibreIso n).inv ≫ diagram.map (FinPtd.rho n i) ≫ (fibreIso 1).hom,
      fun i => isAssociatedFunctor_push _ _ rfl, ?_⟩
    let r : space n ⟶ ∏ᶜ fun _ : Fin n => space 1 :=
      Pi.lift fun i => diagram.map (FinPtd.rho n i)
    let s : (∏ᶜ fun _ : Fin n => space 1) ⟶ space n :=
      { app := fun d => ↾fun x i => (Pi.π (fun _ : Fin n => space 1) i).app d x 0
        naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun x => funext fun i => by
          exact congrFun (NatTrans.naturality_apply (Pi.π (fun _ : Fin n => space 1) i) θ x) 0 }
    have hrs : r ≫ s = 𝟙 _ := by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_)
      refine (congrFun (congr($(NatTrans.congr_app (Pi.lift_π
        (fun i => diagram.map (FinPtd.rho n i)) i) d) x)) 0).trans ?_
      exact sum_rho (M := cocycles d.unop.len) x i
    have hsr : s ≫ r = 𝟙 _ := Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, show r ≫ Pi.π _ i = diagram.map (FinPtd.rho n i) from Pi.lift_π _ i,
        Category.id_comp]
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_)
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact sum_rho (M := cocycles d.unop.len)
        (fun l => (Pi.π (fun _ : Fin n => space 1) l).app d x 0) i
    have : IsIso r := ⟨s, hrs, hsr⟩
    have e : (Pi.lift fun i => (fibreIso n).inv ≫ diagram.map (FinPtd.rho n i) ≫
        (fibreIso 1).hom) = (fibreIso n).inv ≫ r ≫ (Pi.mapIso fun _ : Fin n => fibreIso 1).hom :=
      Pi.hom_ext _ _ fun i => by simp [r]; rfl
    have hiso : IsIso (Pi.lift fun i => (fibreIso n).inv ≫ diagram.map (FinPtd.rho n i) ≫
        (fibreIso 1).hom) := e ▸ inferInstance
    exact @isEquivalence_of_isIso _ _ _ hiso (@quasicategory_fibre _ _ _ hc.1 _)

/-- The underlying infinity-category, the one power. -/
abbrev Underlying : SSet.{0} := (fibre proj (NFin.pt 1) : SSet.{0})

/-- There is one vertex and one edge. -/
theorem subsingleton_cocycles {n : ℕ} (h : n ≤ 1) : Subsingleton (cocycles n) := by
  refine ⟨fun a b => Subtype.ext (funext fun i => funext fun j => funext fun l => ?_)⟩
  have : ¬ (i < j ∧ j < l) := by simp only [Fin.lt_def]; omega
  rw [a.2.1 i j l this, b.2.1 i j l this]

/-- The underlying infinity-category has one simplex in each dimension at most one. -/
theorem subsingleton_underlying {n : ℕ} (h : n ≤ 1) : Subsingleton (Underlying _⦋n⦌) :=
  have := subsingleton_cocycles h
  have : Subsingleton ((space 1) _⦋n⦌) := inferInstanceAs (Subsingleton (Fin 1 → cocycles n))
  ((fibreIso 1).app (op ⦋n⦌)).toEquiv.symm.subsingleton

/-- Any two maps into the underlying infinity-category induce isomorphic functors of homotopy
categories. -/
theorem nonempty_iso_hoFunctor_map {A : SSet.{0}} (f g : A ⟶ Underlying) :
    Nonempty ((SSet.hoFunctor.map f).toFunctor ≅ (SSet.hoFunctor.map g).toFunctor) := by
  have : Quasicategory Underlying :=
    @quasicategory_fibre _ _ _ isSymmetricMonoidal_proj.isCoCartesianFibration.1 _
  have hobj := subsingleton_underlying (Nat.zero_le 1)
  have hedge := subsingleton_underlying (le_refl 1)
  have hhom : ∀ {x : Underlying _⦋0⦌} (m m' : Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj Underlying) x ⟶ Truncated.HomotopyCategory.mk x), m = m' := by
    intro x m m'
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq m'
    exact congrArg (fun d : SSet.Edge x x => Truncated.HomotopyCategory.homMk d.toTruncated)
      (SSet.Edge.ext (Subsingleton.elim _ _))
  have hm : ∀ {a b : SSet.hoFunctor.obj Underlying} (m m' : a ⟶ b), m = m' := by
    intro a b
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    obtain rfl : x = y := hobj.elim _ _
    exact hhom
  have ho : Subsingleton (SSet.hoFunctor.obj Underlying) :=
    (SSet.hoFunctor.obj.equiv Underlying).subsingleton
  exact ⟨NatIso.ofComponents (fun a => eqToIso (ho.elim _ _)) fun _ => hm _ _⟩

/-- The two-simplex with the value one. -/
def triangle : (space 1) _⦋2⦌ := fun _ =>
  ⟨fun i j l => if i < j ∧ j < l then 1 else 0, fun i j l h => if_neg h, by decide⟩

/-- A restriction of the triangle that misses a vertex is zero. -/
theorem restrict_triangle (θ : ⦋2⦌ ⟶ ⦋2⦌) (h : θ ≠ 𝟙 _) :
    (space 1).map θ.op triangle = fun _ => 0 := by
  refine funext fun _ => Subtype.ext (funext fun i => funext fun j => funext fun l => ?_)
  change (if θ.toOrderHom i < θ.toOrderHom j ∧ θ.toOrderHom j < θ.toOrderHom l then (1 : ZMod 2)
    else 0) = 0
  refine if_neg fun hlt => ?_
  have key : ∀ f : Fin 3 → Fin 3, (∀ a b : Fin 3, a ≤ b → f a ≤ f b) → f ≠ id →
      ∀ i j l : Fin 3, ¬ (f i < f j ∧ f j < f l) := by decide
  exact key θ.toOrderHom (fun _ _ hab => θ.toOrderHom.monotone hab) (fun e => h
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ e))) i j l hlt

/-- The map from `[2]` to `[1]` that is one from `s` on. -/
def cut (s : Fin 4) : ⦋2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i.val < s.val then 0 else 1, fun a b hab => by
    dsimp only
    split_ifs <;> first | rfl | decide | (rw [Fin.le_def] at hab; omega)⟩

/-- The map from `[3]` to `[1]` that is one after `t`. -/
def cutAfter (t : Fin 3) : ⦋3⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i.val ≤ t.val then 0 else 1, fun a b hab => by
    dsimp only
    split_ifs <;> first | rfl | decide | (rw [Fin.le_def] at hab; omega)⟩

/-- A simplex of the cylinder on the underlying space. -/
abbrev prism {n : ℕ} (x : (space 1) _⦋n⦌) (b : ⦋n⦌ ⟶ ⦋1⦌) :
    (space 1 ⊗ Δ[1] : SSet.{0}) _⦋n⦌ :=
  (x, stdSimplex.objEquiv.symm b)

/-- Restriction of a simplex of the cylinder. -/
theorem map_prism {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : (space 1) _⦋n⦌) (b : ⦋n⦌ ⟶ ⦋1⦌) :
    (space 1 ⊗ Δ[1] : SSet.{0}).map θ.op (prism x b) = prism ((space 1).map θ.op x) (θ ≫ b) :=
  rfl

/-- The identity of the underlying infinity-category is not naturally equivalent to a constant
map. -/
theorem not_areNaturallyEquivalent_const_id (x : Underlying _⦋0⦌) :
    ¬ AreNaturallyEquivalent (SSet.const x) (𝟙 Underlying) := by
  rintro ⟨h, h₀, h₁, -⟩
  let h' : space 1 ⊗ Δ[1] ⟶ space 1 := (fibreIso 1).hom ▷ Δ[1] ≫ h ≫ (fibreIso 1).inv
  let y : (space 1) _⦋0⦌ := (fibreIso 1).inv.app _ x
  have hι₀ : ι₀ ≫ h' = SSet.const y := by
    rw [ι₀_comp_assoc, reassoc_of% h₀, const_comp, comp_const]
  have hι₁ : ι₁ ≫ h' = 𝟙 _ := by
    rw [ι₁_comp_assoc, reassoc_of% h₁, Iso.hom_inv_id]
  let H (θ : ⦋2⦌ ⟶ ⦋2⦌) (b : ⦋2⦌ ⟶ ⦋1⦌) : ZMod 2 :=
    (h'.app (op ⦋2⦌) (prism ((space 1).map θ.op triangle) b) 0).1 0 1 2
  have zero : ∀ θ b, θ ≠ 𝟙 _ → H θ b = 0 := by
    intro θ b hθ
    have := subsingleton_cocycles (le_refl 1)
    have : Subsingleton ((space 1) _⦋1⦌) := inferInstanceAs (Subsingleton (Fin 1 → cocycles 1))
    have h1 : h'.app (op ⦋1⦌) (prism (fun _ => 0) (𝟙 ⦋1⦌)) = fun _ => 0 :=
      Subsingleton.elim _ _
    have h2 := NatTrans.naturality_apply h' b.op (prism (fun _ => 0) (𝟙 ⦋1⦌))
    rw [h1, map_prism, Category.comp_id] at h2
    refine (congrArg (fun z => (h'.app (op ⦋2⦌) (prism z b) 0).1 0 1 2)
      (restrict_triangle θ hθ)).trans ?_
    exact congrArg (fun z : (space 1) _⦋2⦌ => (z 0).1 0 1 2) h2
  have relation : ∀ t : Fin 3, H (𝟙 _) (cut t.castSucc) + H (𝟙 _) (cut t.succ) = 0 := by
    intro t
    let z := prism ((space 1).map (SimplexCategory.σ t).op triangle) (cutAfter t)
    let c := h'.app (op ⦋3⦌) z
    let G (s : Fin 4) : ZMod 2 :=
      H (SimplexCategory.δ s ≫ SimplexCategory.σ t) (SimplexCategory.δ s ≫ cutAfter t)
    have face : ∀ s : Fin 4, (c 0).1 (s.succAbove 0) (s.succAbove 1) (s.succAbove 2) = G s := by
      intro s
      have hs := NatTrans.naturality_apply h' (SimplexCategory.δ s).op z
      rw [map_prism, ← Functor.map_comp_apply, ← op_comp] at hs
      exact congrArg (fun w : (space 1) _⦋2⦌ => (w 0).1 0 1 2) hs.symm
    have hc : G 0 + G 1 + G 2 + G 3 = 0 := by
      rw [← face 0, ← face 1, ← face 2, ← face 3]
      exact (c 0).2.2 0 1 2 3 (by decide) (by decide) (by decide)
    have ne : ∀ s : Fin 4, s ≠ t.castSucc ∧ s ≠ t.succ →
        SimplexCategory.δ s ≫ SimplexCategory.σ t ≠ 𝟙 _ := fun s hs e => by
      have e' : ∀ i : Fin 3, t.predAbove (s.succAbove i) = i := fun i =>
        congrArg (fun f : ⦋2⦌ ⟶ ⦋2⦌ => f.toOrderHom i) e
      revert e' hs
      clear_value z
      fin_cases s <;> fin_cases t <;> decide
    have cutEq : SimplexCategory.δ t.castSucc ≫ cutAfter t = cut t.castSucc ∧
        SimplexCategory.δ t.succ ≫ cutAfter t = cut t.succ := by
      constructor <;> refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)) <;>
        fin_cases t <;> fin_cases i <;> rfl
    rw [← Fin.sum_univ_four, Fintype.sum_eq_add t.castSucc t.succ
      (Fin.castSucc_lt_succ (i := t)).ne fun s hs => zero _ _ (ne s hs)] at hc
    refine Eq.trans ?_ hc
    simp only [SimplexCategory.δ_comp_σ_self, SimplexCategory.δ_comp_σ_succ, cutEq.1, cutEq.2]
  have r0 : H (𝟙 _) (cut 0) + H (𝟙 _) (cut 1) = 0 := relation 0
  have r1 : H (𝟙 _) (cut 1) + H (𝟙 _) (cut 2) = 0 := relation 1
  have r2 : H (𝟙 _) (cut 2) + H (𝟙 _) (cut 3) = 0 := relation 2
  have v₀ : H (𝟙 _) (cut 0) = 1 := by
    have e : h'.app (op ⦋2⦌) (prism ((space 1).map (𝟙 ⦋2⦌).op triangle) (cut 0)) =
        (ι₁ ≫ h').app (op ⦋2⦌) triangle :=
      congrArg (h'.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
          fin_cases i <;> rfl)))))
    refine (congrArg (fun z : (space 1) _⦋2⦌ => (z 0).1 0 1 2) e).trans ?_
    rw [hι₁]
    rfl
  have v₃ : H (𝟙 _) (cut 3) = 0 := by
    have e : h'.app (op ⦋2⦌) (prism ((space 1).map (𝟙 ⦋2⦌).op triangle) (cut 3)) =
        (ι₀ ≫ h').app (op ⦋2⦌) triangle :=
      congrArg (h'.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
          fin_cases i <;> rfl)))))
    refine (congrArg (fun z : (space 1) _⦋2⦌ => (z 0).1 0 1 2) e).trans ?_
    rw [hι₀]
    exact (y 0).2.1 _ _ _ fun h => h.1.ne (Subsingleton.elim (α := Fin 1) _ _)
  have key : H (𝟙 _) (cut 0) + H (𝟙 _) (cut 3) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    linear_combination r0 + r1 + r2 - h2 * (H (𝟙 _) (cut 1) + H (𝟙 _) (cut 2))
  rw [v₀, v₃, add_zero] at key
  exact one_ne_zero key

end FoundationalLemmas.TwoCocycles

end
