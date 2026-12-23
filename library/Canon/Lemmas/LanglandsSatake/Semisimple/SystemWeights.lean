/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.CentralCocharacter
import Canon.Lemmas.LanglandsSatake.Semisimple.CohomologyExact
import Canon.Lemmas.LanglandsSatake.Semisimple.ExtremeWeights
import Canon.Lemmas.LanglandsSatake.Semisimple.GysinWeight
import Canon.Lemmas.LanglandsSatake.Semisimple.LevelWeights
import Canon.Lemmas.LanglandsSatake.Semisimple.PointPushforwardExact
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts

/-!
# The weights of the objects `IC` of the Satake category

For fundamental classes the part of weight `l` of the cohomology of an object is, from some level
on, the weight subspace of its member, so it has the dimension of `F_l` of that member. So the
weights of `IC_μ` lie among the translations in the closure of the orbit of `t^μ`, `μ` is one of
them, the part of a central weight is at most a line and otherwise two weights occur.

## Main results

* `LanglandsSatake.exists_forall_finrank_closureWeightPart`: the parts at the levels.
* `LanglandsSatake.mem_closure_of_closureWeightPart_ne_bot`,
  `LanglandsSatake.closureWeightPart_self_ne_bot`,
  `LanglandsSatake.finrank_closureWeightPart_le_one`,
  `LanglandsSatake.exists_two_closureWeightPart_ne_bot`: the weights of `IC_μ`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt

section Precomp

open StableSystemCat

universe t w v v' u'

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  {k : Type t} [CommRing k] (H : ∀ n, C n ⥤ ModuleCat.{t} k)
  (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)) {D : Type u'} [Category.{v'} D] (G : D ⥤ StableSystemCat R F)

/-- Germs in natural subspaces that invertible transitions carry onto one another are the classes
from one level, read on a composite with the descended functor. -/
theorem map_levelPrecomp_eq [∀ n, IsIso (τ n)] (A : D) {m : ℕ}
    (hm : StableSystem.start (G.obj A) ≤ m) (W : ∀ (n : ℕ) (Y : C n), Submodule k ((H n).obj Y))
    (hiso : ∀ (n : ℕ) {Y Y' : C n} (e : Y ≅ Y'), (W n Y).map ((H n).map e.hom).hom = W n Y')
    (hτ : ∀ n, m ≤ n → (W n (StableSystem.obj (G.obj A) n)).map
      ((τ n).app (StableSystem.obj (G.obj A) n)).hom =
        W (n + 1) ((F n).obj (StableSystem.obj (G.obj A) n))) :
    (W m (StableSystem.obj (G.obj A) m)).map (levelPrecomp H τ G A hm) =
      germsInPrecomp (R := R) H τ G A fun n => W n (StableSystem.obj (G.obj A) n) :=
  map_spreadGerm_eq_germsIn H τ (G.obj A) hm (fun n => W n (StableSystem.obj (G.obj A) n))
    fun n hn => by
      change Submodule.map ((τ n).app _ ≫ (H (n + 1)).map _).hom _ = _
      rw [ModuleCat.hom_comp, Submodule.map_comp]
      exact (congrArg (Submodule.map _) (hτ n hn)).trans (hiso (n + 1) _)

/-- The same germs, read in a functor equal to the composite, have the rank of the subspace of
the level. -/
theorem finrank_eq_of_heq_germsInPrecomp [∀ n, IsIso (τ n)] (A : D) {m : ℕ}
    (hm : StableSystem.start (G.obj A) ≤ m) (W : ∀ (n : ℕ) (Y : C n), Submodule k ((H n).obj Y))
    (hiso : ∀ (n : ℕ) {Y Y' : C n} (e : Y ≅ Y'), (W n Y).map ((H n).map e.hom).hom = W n Y')
    (hτ : ∀ n, m ≤ n → (W n (StableSystem.obj (G.obj A) n)).map
      ((τ n).app (StableSystem.obj (G.obj A) n)).hom =
        W (n + 1) ((F n).obj (StableSystem.obj (G.obj A) n)))
    {K : D ⥤ ModuleCat.{t} k} (hK : K = G ⋙ descend (R := R) H τ) {T : Submodule k (K.obj A)}
    (hT : HEq T (germsInPrecomp (R := R) H τ G A fun n => W n (StableSystem.obj (G.obj A) n))) :
    _root_.Module.finrank k T = _root_.Module.finrank k (W m (StableSystem.obj (G.obj A) m)) := by
  subst hK
  obtain rfl := eq_of_heq hT
  rw [← map_levelPrecomp_eq H τ G A hm W hiso hτ]
  exact (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ (bijective_levelPrecomp H τ G A hm).1 _)).symm

end Precomp

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

omit [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [ConnectedSpace (PrimeSpectrum H)] in
/-- An isomorphism of modules carries the weight subspaces onto one another. -/
theorem map_closureWeightsTotal_of_iso (n : ℕ) (l : X →+ ℤ)
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))} (e : M ≅ M') :
    (ρ.closureWeightsTotal P n l M).map
        ((totalPointPushforward (ρ.latticeAmbient n k)).map e.hom).hom =
      ρ.closureWeightsTotal P n l M' := by
  refine le_antisymm ?_ fun x hx => ⟨_, map_mem_closureWeightsTotal ρ P n l e.inv hx, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact map_mem_closureWeightsTotal ρ P n l e.hom hx
  · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((totalPointPushforward (ρ.latticeAmbient n k)).mapIso e).inv_hom_id) x

omit [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [ConnectedSpace (PrimeSpectrum H)] in
/-- The weight subspace keeps its rank in the sum over all degrees. -/
theorem finrank_closureWeightsTotal (n : ℕ) (l : X →+ ℤ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) :
    _root_.Module.finrank k (ρ.closureWeightsTotal P n l M) =
      _root_.Module.finrank k (ρ.closureWeights P n l M) :=
  (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ (DirectSum.of_injective (l P.twoRho)) _)).symm

include hG hγ in
/-- **The part of weight `l` is read at a level**: from the level `m` on, past which the members
are Satake modules, it has the dimension of `F_l` of the member. -/
theorem finrank_closureWeightPart (A : ρ.SatakeCategory P) (l : X →+ ℤ) {m : ℕ}
    (hm : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ m)
    (hA : ∀ n, m ≤ n →
      ρ.IsSatakeModule P n (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n)) :
    _root_.Module.finrank k (ρ.closureWeightPart P γ A l) = _root_.Module.finrank k
      ((ρ.weightFunctor P m l).obj (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) m)) := by
  have := isIso_levelTransition ρ γ hγ
  refine (finrank_eq_of_heq_germsInPrecomp (R := k)
    (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
    (ρ.IsSatakeSystem P).ι A hm (fun n Y => ρ.closureWeightsTotal P n l Y)
    (fun n _ _ e => map_closureWeightsTotal_of_iso P ρ n l e)
    (fun n hn => map_closureWeightsTotal_levelTransition ρ P hG (hγ n) (hA n hn)
      ((hA (n + 1) (by omega)).of_iso
        (StableSystem.iso ((ρ.IsSatakeSystem P).ι.obj A) n (hm.trans hn)).symm) l)
    (K := ρ.cohomology P γ) rfl (T := ρ.closureWeightPart P γ A l) HEq.rfl).trans ?_
  exact (finrank_closureWeightsTotal P ρ m l _).trans
    (finrank_closureWeights hG P ρ m (hA m le_rfl) l)

include hG hγ in
/-- The parts of weight at the levels of an object `IC_μ`. -/
theorem exists_forall_finrank_closureWeightPart {μ : X →+ ℤ} {A : ρ.SatakeCategory P}
    (hA : ρ.IsIntersectionCohomologySystem P μ A) :
    ∃ n, ρ.IsIntersectionCohomology P n μ (StableSystem.obj A.obj n) ∧
      ∀ l : X →+ ℤ, _root_.Module.finrank k (ρ.closureWeightPart P γ A l) =
        _root_.Module.finrank k ((ρ.weightFunctor P n l).obj (StableSystem.obj A.obj n)) := by
  obtain ⟨a, ha⟩ := A.property
  obtain ⟨b, hb⟩ := hA
  let n := max (max a b) (StableSystem.start A.obj)
  exact ⟨n, hb n ((le_max_right a b).trans (le_max_left _ _)), fun l =>
    finrank_closureWeightPart hG P ρ γ hγ A l (le_max_right _ _) fun r hr =>
      ha r (((le_max_left a b).trans (le_max_left _ _)).trans hr)⟩

include hG hγ in
/-- **The weights of `IC_μ` lie among the translations in the closure of its orbit.** -/
theorem mem_closure_of_closureWeightPart_ne_bot {μ l : X →+ ℤ} {A : ρ.SatakeCategory P}
    (hμ : P.IsDominant μ) (hA : ρ.IsIntersectionCohomologySystem P μ A)
    (hl : ρ.closureWeightPart P γ A l ≠ ⊥) :
    P.grassmannianPoint l ∈ closure (P.arcOrbit μ) := by
  by_contra hnot
  obtain ⟨n, hn, h⟩ := exists_forall_finrank_closureWeightPart hG P ρ γ hγ hA
  have := subsingleton_weightFunctor_intersectionCohomology hG P ρ n l hμ hn hnot
  have := finite_cohomology hG P ρ γ hγ A
  exact hl (Submodule.finrank_eq_zero.1 ((h l).trans Module.finrank_zero_of_subsingleton))

include hG hγ in
/-- The translations in the orbit are weights of `IC_μ`. -/
theorem closureWeightPart_ne_bot_of_mem_arcOrbit {μ l : X →+ ℤ} {A : ρ.SatakeCategory P}
    (hμ : P.IsDominant μ) (hA : ρ.IsIntersectionCohomologySystem P μ A)
    (hl : P.grassmannianPoint l ∈ P.arcOrbit μ) : ρ.closureWeightPart P γ A l ≠ ⊥ := fun h0 => by
  obtain ⟨n, hn, h⟩ := exists_forall_finrank_closureWeightPart hG P ρ γ hγ hA
  have hpos := (finrank_weightFunctor_intersectionCohomology hG P ρ n l hμ hn hl).2
  rw [← h l, h0, finrank_bot] at hpos
  exact lt_irrefl 0 hpos

include hG hγ in
/-- **The highest weight occurs.** -/
theorem closureWeightPart_self_ne_bot {μ : X →+ ℤ} {A : ρ.SatakeCategory P}
    (hμ : P.IsDominant μ) (hA : ρ.IsIntersectionCohomologySystem P μ A) :
    ρ.closureWeightPart P γ A μ ≠ ⊥ :=
  closureWeightPart_ne_bot_of_mem_arcOrbit hG P ρ γ hγ hμ hA
    ⟨1, congrArg _ ((congrArg (· * _) (map_one _)).trans (one_mul _))⟩

include hG hγ in
/-- **Unless `μ` is central two weights occur.** -/
theorem exists_two_closureWeightPart_ne_bot {μ : X →+ ℤ} {A : ρ.SatakeCategory P}
    (hμ : P.IsDominant μ) (hne : ∃ α ∈ P.positiveRoots, μ α ≠ 0)
    (hA : ρ.IsIntersectionCohomologySystem P μ A) :
    ∃ a b, a ≠ b ∧ ρ.closureWeightPart P γ A a ≠ ⊥ ∧ ρ.closureWeightPart P γ A b ≠ ⊥ :=
  have ⟨l, hlμ, hl⟩ := exists_ne_grassmannianPoint_mem_arcOrbit hG P hμ hne
  ⟨l, μ, hlμ, closureWeightPart_ne_bot_of_mem_arcOrbit hG P ρ γ hγ hμ hA hl,
    closureWeightPart_self_ne_bot hG P ρ γ hγ hμ hA⟩

include hG hγ in
/-- **The part of a central weight is at most a line.** -/
theorem finrank_closureWeightPart_le_one {c : X →+ ℤ} {A : ρ.SatakeCategory P}
    (hc : ∀ α ∈ P.positiveRoots, c α = 0) (hA : ρ.IsIntersectionCohomologySystem P c A) :
    _root_.Module.finrank k (ρ.closureWeightPart P γ A c) ≤ 1 := by
  obtain ⟨n, hn, h⟩ := exists_forall_finrank_closureWeightPart hG P ρ γ hγ hA
  have hd := (isDominant_neg_of_orthogonal P hc).1
  rw [h c, (finrank_weightFunctor_intersectionCohomology hG P ρ n c hd hn
    ⟨1, congrArg _ ((congrArg (· * _) (map_one _)).trans (one_mul _))⟩).1]
  have := Set.subsingleton_coe (P.semiInfiniteOrbit c ∩ closure (P.arcOrbit c)) |>.2
    ((subsingleton_closure_arcOrbit hG P ρ hc hn.1).anti Set.inter_subset_right)
  exact Finite.card_le_one_iff_subsingleton.2
    ⟨fun a b => Subtype.ext (Set.ext fun x =>
      iff_of_true (by obtain ⟨y, hy⟩ := a.2.1.nonempty; rwa [Subsingleton.elim x y])
        (by obtain ⟨y, hy⟩ := b.2.1.nonempty; rwa [Subsingleton.elim x y]))⟩

end LanglandsSatake

end
