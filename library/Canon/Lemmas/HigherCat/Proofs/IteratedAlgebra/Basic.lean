import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.Lemmas.ChainFactorization.Powers.Iterated
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.CutProduct

/-!
# Iterated associative algebras

The associative algebras in a symmetric monoidal infinity-category `C` form a symmetric monoidal
infinity-category `Alg(C)`, and the `n`-fold iterated ones, `Alg(Alg(⋯ Alg(C)))`, are the maps from
the nerve of `(Δⁿ)ᵒᵖ` to `C` over the cut functor that send inert edges to coCartesian edges (Lurie,
*On the classification of topological field theories*, 4.1.1).

## Main definitions and results

* `HigherCat.associativeAlgebras`: the symmetric monoidal infinity-category `Alg(C)`
* `HigherCat.iteratedAlgebras`: the symmetric monoidal infinity-category `Alg^(n)(C)`
* `HigherCat.associativeAlgebras.forget`, `HigherCat.iteratedAlgebras.forget`: the underlying object
* `HigherCat.exists_iteratedAlgebras_isIso`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open FieldTheoryResults.DefectTriple

noncomputable section

namespace HigherCat

instance quasicategory_nDelta (n : ℕ) : Quasicategory (NDelta.{u} n) :=
  inferInstanceAs (Quasicategory (nerve _))

/-- The symmetric monoidal infinity-category `Alg(C)` of **associative algebras** in a symmetric
monoidal infinity-category `C`. An associative algebra in `C` is a map from `N(Δᵒᵖ)` to `C^⊗` over
`[i] ↦ ⟨i⟩` that sends the edges of inclusions of intervals to coCartesian edges, and `Alg(C)^⊗` has
over `⟨m⟩` the maps over `[i] ↦ ⟨m⟩ ∧ ⟨i⟩` with this property, the families of `m` associative
algebras. The tensor product of two algebras is that of their underlying objects. -/
def associativeAlgebras (C : SymmetricMonoidalInfinityCategory.{u}) :
    SymmetricMonoidalInfinityCategory.{u} where
  total := markedPowers C.proj (smashPairing (NDelta.cut 1)) {e | NDelta.IsInertEdge e}
  proj := markedPowers.proj C.proj (smashPairing (NDelta.cut 1)) {e | NDelta.IsInertEdge e}
  isSymmetricMonoidal := isSymmetricMonoidal_markedPowers C.isSymmetricMonoidal
    (isPartitionFamily_braiding_smashProj _)

/-- The symmetric monoidal infinity-category `Alg^(n)(C)` of `n`-fold iterated associative algebras:
`Alg^(1)(C)` is `Alg(C)` and `Alg^(n)(C)` is `Alg(Alg^(n-1)(C))`; it is `C` for `n = 0`. -/
def iteratedAlgebras (C : SymmetricMonoidalInfinityCategory.{u}) (n : ℕ) :
    SymmetricMonoidalInfinityCategory.{u} :=
  match n with
  | 0 => C
  | n + 1 => associativeAlgebras (iteratedAlgebras C n)

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The object underlying an associative algebra: its value at `[1]`. -/
def associativeAlgebras.forget : (associativeAlgebras C).total ⟶ C.total :=
  lift (SSet.const (NDelta.corolla 1)) (markedPowers C.proj (smashPairing (NDelta.cut 1))
    {e | NDelta.IsInertEdge e}).ι ≫ powers.eval C.proj (smashPairing (NDelta.cut 1))

/-- The object underlying an iterated algebra. -/
def iteratedAlgebras.forget (n : ℕ) : (iteratedAlgebras C n).total ⟶ C.total :=
  match n with
  | 0 => 𝟙 C.total
  | n + 1 => associativeAlgebras.forget (iteratedAlgebras C n) ≫ iteratedAlgebras.forget n

/-- Inert edges of the product are the pairs of inert edges. -/
theorem isInertEdge_split (n : ℕ) (e : (NDelta.{u} (n + 1)) _⦋1⦌) :
    NDelta.IsInertEdge e ↔ NDelta.IsInertEdge ((NDelta.split n).app _ e).1 ∧
      NDelta.IsInertEdge ((NDelta.split n).app _ e).2 :=
  Fin.forall_fin_succ.trans (and_congr ⟨fun h _ => h, fun h => h 0⟩ Iff.rfl)

/-- Degenerate edges are inert. -/
theorem isInertEdge_degenerate (n : ℕ) (x : (NDelta.{u} n) _⦋0⦌) :
    NDelta.IsInertEdge ((NDelta.{u} n).σ 0 x) := by
  have h : (ComposableArrows.hom ((NDelta.{u} n).σ 0 x)).unop = 𝟙 _ :=
    congrArg Quiver.Hom.unop ((x : ComposableArrows _ 0).map_id 0)
  intro k i
  rw [h]
  exact (Nat.zero_add _).symm

/-- The smash product of pointed maps at a pair of points. -/
theorem smash_map_apply {a b a' b' : FinPtd.{u}} (f : a ⟶ a') (g : b ⟶ b') (x : Fin a.card)
    (y : Fin b.card) : FinPtd.smash.map ((f, g) : (a, b) ⟶ (a', b'))
        (finProdFinEquiv (x, y) : Fin (a.card * b.card)) =
      (f x).bind fun x' => (g y).map fun y' => finProdFinEquiv (x', y') := by
  change (f (finProdFinEquiv.symm (finProdFinEquiv (x, y))).1).bind (fun x' =>
    (g (finProdFinEquiv.symm (finProdFinEquiv (x, y))).2).map fun y' =>
      finProdFinEquiv (x', y')) = _
  rw [Equiv.symm_apply_apply]

/-- The smash product of chains of pointed finite sets is associative. -/
theorem smash_assoc {J : Type*} [Category J] (A B D : J ⥤ FinPtd.{u}) :
    Functor.prod' A (Functor.prod' B D ⋙ FinPtd.smash) ⋙ FinPtd.smash =
      Functor.prod' (Functor.prod' A B ⋙ FinPtd.smash) D ⋙ FinPtd.smash := by
  have hobj : ∀ i, (Functor.prod' A (Functor.prod' B D ⋙ FinPtd.smash) ⋙ FinPtd.smash).obj i =
      (Functor.prod' (Functor.prod' A B ⋙ FinPtd.smash) D ⋙ FinPtd.smash).obj i := fun i =>
    congrArg FinPtd.of (mul_assoc _ _ _).symm
  refine CategoryTheory.Functor.hext hobj fun i j f => FinPtd.heq_of_forall (hobj i) (hobj j) ?_
  intro (x : Fin ((A.obj i).card * ((B.obj i).card * (D.obj i).card)))
    (y : Fin ((A.obj i).card * (B.obj i).card * (D.obj i).card)) hxy
  obtain ⟨⟨a, w⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective w
  obtain rfl : finProdFinEquiv (finProdFinEquiv (a, b), c) = y := by
    refine Fin.ext (Eq.trans ?_ hxy)
    simp only [finProdFinEquiv_apply_val]
    ring
  refine (congrArg (Option.map Fin.val) (smash_map_apply (A.map f) _ a _)).trans
    (Eq.trans ?_ (congrArg (Option.map Fin.val) (smash_map_apply _ (D.map f) _ c)).symm)
  rw [show (Functor.prod' B D ⋙ FinPtd.smash).map f (finProdFinEquiv (b, c)) = _ from
    smash_map_apply (B.map f) (D.map f) b c, show (Functor.prod' A B ⋙ FinPtd.smash).map f
      (finProdFinEquiv (a, b)) = _ from smash_map_apply (A.map f) (B.map f) a b]
  rcases A.map f a with _ | a'
  · rfl
  rcases B.map f b with _ | b'
  · rfl
  rcases D.map f c with _ | c'
  · rfl
  refine congrArg some ?_
  change ((finProdFinEquiv (a', finProdFinEquiv (b', c')) : Fin _) : ℕ) =
    (finProdFinEquiv (finProdFinEquiv (a', b'), c') : Fin _)
  simp only [finProdFinEquiv_apply_val]
  ring

/-- The pairing with the cut functor is the iterated smash product. -/
theorem smashPairing_cut (n : ℕ) : smashPairing (NDelta.cut.{u} (n + 1)) =
    NDelta.split n ▷ NFin.{u} ≫ powerVariables _ _ _ ≫
      _ ◁ smashPairing (NDelta.cut 1) ≫ smashPairing (NDelta.cut n) := by
  rw [NDelta.cut_succ]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, m⟩ => ?_
  exact smash_assoc (m : ComposableArrows FinPtd.{u} _) _ _

/-- **Iterated associative algebras as maps of `n` variables**, the underlying object being the
value at `([1], …, [1])`. -/
theorem exists_iteratedAlgebras_isIso (n : ℕ) :
    ∃ φ : (iteratedAlgebras C (n + 1)).total ⟶ (markedPowers C.proj
        (smashPairing (NDelta.cut (n + 1))) {e | NDelta.IsInertEdge e} : SSet.{u}),
      φ ≫ markedPowers.proj C.proj (smashPairing (NDelta.cut (n + 1))) {e | NDelta.IsInertEdge e} =
        (iteratedAlgebras C (n + 1)).proj ∧
      lift (SSet.const (NDelta.corolla (n + 1))) (φ ≫ Subfunctor.ι _) ≫
          powers.eval C.proj (smashPairing (NDelta.cut (n + 1))) =
        iteratedAlgebras.forget C (n + 1) ∧ IsIso φ := by
  induction n with
  | zero => exact ⟨𝟙 (associativeAlgebras C).total, Category.id_comp _, rfl, IsIso.id _⟩
  | succ n ih =>
    obtain ⟨φ, hφ, hφE, hφi⟩ := ih
    obtain ⟨ψ, hψ, hψE, hψi⟩ := exists_markedPowers_map_isIso φ hφ (smashPairing (NDelta.cut 1))
      {e | NDelta.IsInertEdge e}
    obtain ⟨χ, hχ, hχE, hχi⟩ := exists_iso_markedPowers (M := {e | NDelta.IsInertEdge e})
      (M' := {e | NDelta.IsInertEdge e}) (M'' := {e | NDelta.IsInertEdge e})
      C.isSymmetricMonoidal.isCoCartesianFibration (NDelta.split.{u} (n + 1))
      (smashPairing_cut (n + 1)) (isInertEdge_degenerate _) (isInertEdge_degenerate _)
      (isInertEdge_split _)
    refine ⟨ψ ≫ χ, (Category.assoc ψ χ _).trans ((congrArg (ψ ≫ ·) hχ).trans hψ), ?_,
      IsIso.comp_isIso' hψi hχi⟩
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    let c (k : ℕ) : (NDelta.{u} k).obj d :=
      (NDelta.{u} k).map (d.unop.const ⦋0⦌ 0).op (NDelta.corolla k)
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hχE d)
      ((c (n + 2), ψ.app d x) : (_ ⊗ _ : SSet.{u}).obj d)
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hψE d)
      ((c 1, x) : (_ ⊗ _ : SSet.{u}).obj d)
    have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app hφE d)
      ((associativeAlgebras.forget (iteratedAlgebras C (n + 1))).app d x)
    refine h₁.trans (Eq.trans ?_ h₃)
    exact congrArg (fun z => (powers.eval C.proj (smashPairing (NDelta.cut (n + 1)))).app d
      (c (n + 1), z.1)) h₂

end HigherCat

end
