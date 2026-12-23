/-
The weight grading of cohomology on the Satake category.
-/
import Canon.Lemmas.LanglandsSatake.Semisimple.GermDecomposition
import Canon.Lemmas.LanglandsSatake.Semisimple.GysinWeight
import Canon.Lemmas.LanglandsSatake.Semisimple.LevelWeights

/-!
# The weight grading of cohomology on the Satake category

For fundamental classes the transition maps of cohomology carry weight `l` onto weight `l`. So
the parts of weight `l` decompose the cohomology of every object, and those with
`⟨2ρ, l⟩ = e` make up the part of degree `e`.

## Main results

* `LanglandsSatake.map_mem_closureWeightPart`: functoriality.
* `LanglandsSatake.weightGrading`: the grading of cohomology by weights.
* `LanglandsSatake.isInternal_closureWeightPart`: the decomposition.
* `LanglandsSatake.biSup_closureWeightPart_eq`: the parts of one degree.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.StableSystemCat AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement
open scoped DirectSum

namespace LanglandsSatake

section Precomp

universe t w v s u'

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {D : Type u'} [Category D]
  {k : Type t} [CommRing k] {H : ∀ n, C n ⥤ ModuleCat.{t} k}
  {τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)} (G : D ⥤ StableSystemCat R F) {ι : Type s}
  (W : ∀ n, ι → ∀ M : C n, Submodule k ((H n).obj M))
  (hmap : ∀ n i {M M' : C n} (f : M ⟶ M') {x : (H n).obj M}, x ∈ W n i M →
    ((H n).map f).hom x ∈ W n i M')
  {K : D ⥤ ModuleCat.{t} k} (hK : K = G ⋙ descend (R := R) H τ)
  {T : ∀ A : D, ι → Submodule k (K.obj A)}
  (hT : ∀ A i, HEq (T A i)
    (germsInPrecomp H τ G A fun n => W n i (StableSystem.obj (G.obj A) n)))

/-
The functor `K` and the submodules `T` stand for cohomology and its parts of each weight. They
are compared with the composite and its germs once, and proofs about germs see only `W`.
-/
include hmap hK hT

private theorem map_mem_germsInPrecomp {A B : D} (f : A ⟶ B) (i : ι) {z : K.obj A}
    (hz : z ∈ T A i) : (K.map f).hom z ∈ T B i := by
  subst hK
  rw [eq_of_heq (hT A i)] at hz
  rw [eq_of_heq (hT B i)]
  exact descendMorphism_mem_germsIn (G.map f) ⟨0, fun n _ g _ hx => hmap n i g hx⟩ hz

variable (A : D) {m : ℕ}
  (hτ : ∀ n, m ≤ n → ∀ (_ : StableSystem.start (G.obj A) ≤ n) i,
    (W n i (StableSystem.obj (G.obj A) n)).map ((τ n).app (StableSystem.obj (G.obj A) n)).hom =
      W (n + 1) i ((F n).obj (StableSystem.obj (G.obj A) n)))

include hτ

omit hK hT in
private theorem transition_mem {n : ℕ} (hn : m ≤ n) (h : StableSystem.start (G.obj A) ≤ n) (i : ι)
    (x : (H n).obj (StableSystem.obj (G.obj A) n))
    (hx : x ∈ W n i (StableSystem.obj (G.obj A) n)) :
    (transition H τ (G.obj A) n h).hom x ∈ W (n + 1) i (StableSystem.obj (G.obj A) (n + 1)) :=
  hmap (n + 1) i _ ((hτ n hn h i).le ⟨x, hx, rfl⟩)

private theorem isInternal_germsInPrecomp [DecidableEq ι]
    (hint : ∀ n, m ≤ n → DirectSum.IsInternal fun i => W n i (StableSystem.obj (G.obj A) n)) :
    DirectSum.IsInternal (T A) := by
  subst hK
  rw [show T A = fun i => germsInPrecomp H τ G A fun n => W n i (StableSystem.obj (G.obj A) n)
    from funext fun i => eq_of_heq (hT A i)]
  exact isInternal_germsIn (fun n hn h => transition_mem G W hmap A hτ hn h) hint

private theorem biSup_germsInPrecomp_eq (p : ι → Prop) (g : ∀ n, (H n).Grading ℤ)
    (hg : ∀ n (Z : C n) (i : ℤ) (x : (H n).obj Z),
      x ∈ (g n).part Z i → ((τ n).app Z).hom x ∈ (g (n + 1)).part ((F n).obj Z) i) (e : ℤ)
    {gK : K.Grading ℤ} (hgK : HEq gK ((descendGrading (R := R) H τ g hg).precomp G))
    (hp : ∀ n, m ≤ n → ⨆ (i) (_ : p i), W n i (StableSystem.obj (G.obj A) n) =
      (g n).part (StableSystem.obj (G.obj A) n) e) :
    ⨆ (i) (_ : p i), T A i = gK.part A e := by
  subst hK
  obtain rfl := eq_of_heq hgK
  rw [show T A = fun i => germsInPrecomp H τ G A fun n => W n i (StableSystem.obj (G.obj A) n)
    from funext fun i => eq_of_heq (hT A i)]
  exact biSup_germsIn_eq (fun n hn h => transition_mem G W hmap A hτ hn h) p hp

end Precomp

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

/-- The part of weight `l` consists of germs of the composite with the descended functor. -/
private theorem closureWeightPart_heq (A : ρ.SatakeCategory P) (l : X →+ ℤ) :
    HEq (ρ.closureWeightPart P γ A l) (germsInPrecomp (R := k)
      (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
      (ρ.IsSatakeSystem P).ι A fun n =>
        ρ.closureWeightsTotal P n l (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n)) :=
  HEq.rfl

/-- Maps of objects preserve the parts of each weight. -/
theorem map_mem_closureWeightPart {A B : ρ.SatakeCategory P} (f : A ⟶ B) (l : X →+ ℤ)
    {z : (ρ.cohomology P γ).obj A} (hz : z ∈ ρ.closureWeightPart P γ A l) :
    ((ρ.cohomology P γ).map f).hom z ∈ ρ.closureWeightPart P γ B l :=
  map_mem_germsInPrecomp (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (H := fun n => totalPointPushforward (ρ.latticeAmbient n k)) (τ := ρ.levelTransition γ)
    (ρ.IsSatakeSystem P).ι (ρ.closureWeightsTotal P) (map_mem_closureWeightsTotal ρ P)
    (K := ρ.cohomology P γ) rfl (T := ρ.closureWeightPart P γ)
    (closureWeightPart_heq ρ P γ) f l hz

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hG hγ

private theorem exists_map_closureWeightsTotal_eq (A : ρ.SatakeCategory P) :
    ∃ m, ∀ n, m ≤ n →
      ρ.IsSatakeModule P n (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n) ∧
      ∀ (_ : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ n) (l : X →+ ℤ),
        (ρ.closureWeightsTotal P n l (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n)).map
            ((ρ.levelTransition γ n).app (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n)).hom =
          ρ.closureWeightsTotal P (n + 1) l ((pushforwardDModule (ρ.ambientInclusion n k)).obj
            (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n)) := by
  obtain ⟨m, hm⟩ := A.property
  exact ⟨m, fun n hn => ⟨hm n hn, fun h l => map_closureWeightsTotal_levelTransition ρ P hG (hγ n)
    (M := StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n) (hm n hn)
    ((hm (n + 1) (hn.trans n.le_succ)).of_iso
      (StableSystem.iso ((ρ.IsSatakeSystem P).ι.obj A) n h).symm) l⟩⟩

/-- **The weights decompose cohomology.** -/
theorem isInternal_closureWeightPart [DecidableEq (X →+ ℤ)] (A : ρ.SatakeCategory P) :
    DirectSum.IsInternal fun l => ρ.closureWeightPart P γ A l := by
  obtain ⟨m, hm⟩ := exists_map_closureWeightsTotal_eq ρ P γ hG hγ A
  exact isInternal_germsInPrecomp (R := k)
    (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (H := fun n => totalPointPushforward (ρ.latticeAmbient n k)) (τ := ρ.levelTransition γ)
    (ρ.IsSatakeSystem P).ι (ρ.closureWeightsTotal P) (map_mem_closureWeightsTotal ρ P)
    (K := ρ.cohomology P γ) rfl (T := ρ.closureWeightPart P γ)
    (closureWeightPart_heq ρ P γ) A (fun n hn => (hm n hn).2)
    fun n hn => isInternal_closureWeightsTotal ρ P hG (hm n hn).1

/-- **The grading of cohomology by weights.** -/
def weightGrading : (ρ.cohomology P γ).Grading (X →+ ℤ) where
  part A l := ρ.closureWeightPart P γ A l
  independent A := by
    classical exact (isInternal_closureWeightPart ρ P γ hG hγ A).submodule_iSupIndep
  iSup_eq_top A := by
    classical exact (isInternal_closureWeightPart ρ P γ hG hγ A).submodule_iSup_eq_top
  map_mem := fun {A B} f {l z} hz => map_mem_closureWeightPart ρ P γ f l hz

/-- **The weights of one degree make up its part.** -/
theorem biSup_closureWeightPart_eq (A : ρ.SatakeCategory P) (e : ℤ) :
    ⨆ (l : X →+ ℤ) (_ : l P.twoRho = e), ρ.closureWeightPart P γ A l =
      (ρ.cohomologyGrading P γ).part A e := by
  obtain ⟨m, hm⟩ := exists_map_closureWeightsTotal_eq ρ P γ hG hγ A
  exact biSup_germsInPrecomp_eq (R := k)
    (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (H := fun n => totalPointPushforward (ρ.latticeAmbient n k)) (τ := ρ.levelTransition γ)
    (ρ.IsSatakeSystem P).ι (ρ.closureWeightsTotal P) (map_mem_closureWeightsTotal ρ P)
    (K := ρ.cohomology P γ) rfl (T := ρ.closureWeightPart P γ)
    (closureWeightPart_heq ρ P γ) A (fun n hn => (hm n hn).2) (fun l => l P.twoRho = e)
    (fun n => totalPointPushforwardGrading (ρ.latticeAmbient n k))
    (fun n M i x hx => ρ.levelTransition_mem_part γ n M i x hx) e
    (gK := ρ.cohomologyGrading P γ) HEq.rfl
    fun n hn => biSup_closureWeightsTotal_eq ρ P hG (hm n hn).1 e

end LanglandsSatake

end
