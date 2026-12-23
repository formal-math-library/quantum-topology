import Canon.Lemmas.LanglandsSatake.Fibre.WeightBijOn
import Canon.Lemmas.LanglandsSatake.Pinning.GermWeights
import Canon.Lemmas.LanglandsSatake.Semisimple.CohomologyLevel
import Canon.Lemmas.LanglandsSatake.Semisimple.GysinWeight
import Canon.Lemmas.LanglandsSatake.Semisimple.LevelWeights
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.LanglandsStatement.Satake.ConvolutionStructure

/-!
# The weights of the intersection cohomology objects

If at every level the weight functors of `IC_μ` count the components of `S_χ ∩ Gr^{≤μ}`, then the
weights of the cohomology of the object `IC_μ` of the Satake category are the `χ` with `t^χ` in the
closure of `Gr^μ`, as this intersection is non-empty exactly then and the transition maps carry
weights onto weights.

## Main results

* `LanglandsSatake.closureWeightsTotal_ne_bot_iff`: the weights at a level.
* `LanglandsSatake.closureWeightPart_ne_bot_iff`: the weights of `IC_μ`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
open LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

section Germs

universe t w v

open StableSystemCat

variable {C : ℕ → Type v} [∀ n, Category.{w} (C n)] [∀ n, Preadditive (C n)]
  {F : ∀ n, C n ⥤ C (n + 1)} [∀ n, (F n).Additive]
  {R : Type*} [CommRing R] [∀ n, Linear R (C n)] [∀ n, (F n).Linear R]
  {k : Type t} [CommRing k] {H : ∀ n, C n ⥤ ModuleCat.{t} k}
  {τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)}

/-- Germs in submodules preserved by isomorphic transitions: non-zero exactly under a condition
under which the submodules are non-zero from some level on. -/
theorem germsInPrecomp_ne_bot_iff_of_isIso [∀ n, IsIso (τ n)] {D : Type*} [Category D]
    (G : D ⥤ StableSystemCat R F) (B : D)
    {S : ∀ n, Submodule k ((H n).obj (StableSystem.obj (G.obj B) n))}
    {S' : ∀ n, Submodule k ((H (n + 1)).obj ((F n).obj (StableSystem.obj (G.obj B) n)))} {m : ℕ}
    (hm : StableSystem.start (G.obj B) ≤ m)
    (hτ : ∀ n, m ≤ n → ∀ x ∈ S n, ((τ n).app (StableSystem.obj (G.obj B) n)).hom x ∈ S' n)
    (hiso : ∀ n, m ≤ n → ∀ h, ∀ y ∈ S' n,
      ((H (n + 1)).map (StableSystem.iso (G.obj B) n h).hom).hom y ∈ S (n + 1))
    {p : Prop} (hlev : ∀ n, m ≤ n → (S n ≠ ⊥ ↔ p)) :
    germsInPrecomp (R := R) H τ G B S ≠ ⊥ ↔ p := by
  refine germsInPrecomp_ne_bot_iff (R := R) (H := H) (τ := τ) G B (S := S) (m := m) hm
    (fun n _ h => ?_) (fun n hn h x hx => ?_) hlev
  · have : IsIso (transition H τ (G.obj B) n h) := by
      unfold transition
      infer_instance
    exact (ConcreteCategory.bijective_of_isIso (transition H τ (G.obj B) n h)).1
  · exact hiso n hn h _ (hτ n hn x hx)

/-- That a subspace is non-zero exactly under a condition passes to equal functors and subspaces. -/
theorem ne_bot_iff_of_heq {D : Type*} [Category D] {Φ Φ' : D ⥤ ModuleCat.{t} k} {B : D}
    {S' : Submodule k (Φ'.obj B)} {p : Prop} (h : S' ≠ ⊥ ↔ p) {S : Submodule k (Φ.obj B)}
    (hΦ : Φ = Φ') (hS : HEq S S') : S ≠ ⊥ ↔ p := by
  subst hΦ
  cases hS
  exact h

end Germs

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

include hG

/-- When the weight functor of a Satake module at level `N` counts the components of
`S_l ∩ Gr^{≤m}`, its part of weight `l` is not zero exactly when `t^l` lies in `Gr^{≤m}`. -/
theorem closureWeightsTotal_ne_bot_iff {N : ℕ} {l m : X →+ ℤ} (hm : P.IsDominant m)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsSatakeModule P N A)
    (hcount : Finite (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ∧
      Module.Finite k ((ρ.weightFunctor P N l).obj A) ∧
      Module.finrank k ((ρ.weightFunctor P N l).obj A) =
        Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)))) :
    ρ.closureWeightsTotal P N l A ≠ ⊥ ↔ P.grassmannianPoint l ∈ closure (P.arcOrbit m) := by
  obtain ⟨_, _, hcard⟩ := hcount
  obtain ⟨hmap, hres⟩ := weightFunctorToClosure_and_bijOn_closureWeights hG ρ P hA l
  have hpos : 0 < Nat.card
      (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ↔
        P.grassmannianPoint l ∈ closure (P.arcOrbit m) := by
    rw [← (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).1, Nat.card_pos_iff,
      and_iff_left (inferInstance : Finite _), nonempty_subtype]
    refine ⟨fun ⟨C, hC⟩ => ?_, fun ⟨x, hx⟩ => ?_⟩
    · obtain ⟨x, -⟩ := hC.1.nonempty
      exact ⟨x.1, x.2⟩
    · exact ⟨_, irreducibleComponent_mem_irreducibleComponents (⟨x, hx⟩ : ↥(_ : Set _))⟩
  rw [← hpos, ← hcard, Module.finrank_pos_iff, closureWeightsTotal, Submodule.ne_bot_iff]
  refine ⟨?_, fun _ => ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hx0⟩
    obtain ⟨y, hy⟩ := hmap.2 (((deRhamRestriction (ρ.latticeAmbient N k)
      (ρ.isClosed_semiInfiniteClosure P N l) (l P.twoRho)).app A).hom x)
    refine nontrivial_of_ne y 0 fun h0 => hx0 ?_
    exact (congrArg _ (hres.injOn hx (Submodule.zero_mem _)
      (by rw [← hy, h0, map_zero, map_zero]))).trans (map_zero _)
  · obtain ⟨y, hy⟩ := exists_ne (0 : (ρ.weightFunctor P N l).obj A)
    obtain ⟨x, hx, hxy⟩ := hres.surjOn (Set.mem_univ
      (((ρ.weightFunctorToClosure P N l).app A).hom y))
    refine ⟨_, Submodule.mem_map_of_mem hx, fun h0 => hy (hmap.1 ?_)⟩
    rw [← hxy, DirectSum.of_injective _ (h0.trans (map_zero _).symm), map_zero, map_zero]

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

/-- The transition maps of fundamental classes preserve the parts of weight `l`. -/
theorem levelTransition_mem_closureWeightsTotal (hγ : ∀ n, IsFundamentalClass (γ n)) {n : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hM : ρ.IsSatakeModule P n M)
    (hFM : ρ.IsSatakeModule P (n + 1) ((pushforwardDModule (ρ.ambientInclusion n k)).obj M))
    {l : X →+ ℤ} {x : (totalPointPushforward (ρ.latticeAmbient n k)).obj M}
    (hx : x ∈ ρ.closureWeightsTotal P n l M) :
    ((ρ.levelTransition γ n).app M).hom x ∈
      ρ.closureWeightsTotal P (n + 1) l ((pushforwardDModule (ρ.ambientInclusion n k)).obj M) := by
  rw [← map_closureWeightsTotal_levelTransition ρ P hG (hγ n) hM hFM l]
  exact Submodule.mem_map_of_mem hx

/-- **The weights of `IC_μ`** are the `χ` with `t^χ` in the closure of `Gr^μ`, given the count of
components at the levels. -/
theorem closureWeightPart_ne_bot_iff (hγ : ∀ n, IsFundamentalClass (γ n)) {μ : X →+ ℤ}
    (hμ : P.IsDominant μ) {A : ρ.SatakeCategory P}
    (hA : ρ.IsIntersectionCohomologySystem P μ A) (χ : X →+ ℤ)
    (hcount : ∀ (n : ℕ) (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))),
      ρ.IsIntersectionCohomology P n μ M →
        Finite (irreducibleComponents ↥(P.semiInfiniteOrbit χ ∩ closure (P.arcOrbit μ))) ∧
        Module.Finite k ((ρ.weightFunctor P n χ).obj M) ∧
        Module.finrank k ((ρ.weightFunctor P n χ).obj M) =
          Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit χ ∩ closure (P.arcOrbit μ)))) :
    ρ.closureWeightPart P γ A χ ≠ ⊥ ↔ P.grassmannianPoint χ ∈ closure (P.arcOrbit μ) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := A.property
  have := isIso_levelTransition ρ γ hγ
  let m := max (max a b) (StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A))
  have hbn : ∀ n, m ≤ n → b ≤ n := fun n hn =>
    ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  refine ne_bot_iff_of_heq (S := ρ.closureWeightPart P γ A χ)
    (germsInPrecomp_ne_bot_iff_of_isIso (R := k)
      (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (H := fun n => totalPointPushforward (ρ.latticeAmbient n k)) (τ := ρ.levelTransition γ)
      (ρ.IsSatakeSystem P).ι A
      (S := fun n => ρ.closureWeightsTotal P n χ
        (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n))
      (S' := fun n => ρ.closureWeightsTotal P (n + 1) χ
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n)))
      (m := m) (le_max_right _ _) ?_ ?_ ?_) rfl HEq.rfl
  · intro n hn x hx
    have key := levelTransition_mem_closureWeightsTotal hG P ρ hγ
      (M := StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n) (x := x) (l := χ) (hb n (hbn n hn))
      (IsSatakeModule.of_iso (StableSystem.iso ((ρ.IsSatakeSystem P).ι.obj A) n
        ((le_max_right _ _).trans hn)).symm
        (hb (n + 1) ((hbn n hn).trans n.le_succ)))
    exact key hx
  · exact fun n _ h y hy => map_mem_closureWeightsTotal ρ P (n + 1) χ _ hy
  · exact fun n hn => closureWeightsTotal_ne_bot_iff hG P ρ hμ (hb n (hbn n hn))
      (hcount n _ (ha n (((le_max_left _ _).trans (le_max_left _ _)).trans hn)))

end LanglandsSatake

end
