import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Letters
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ProjectorMaps

/-!
# Schur classes on the stacks of projectors

The stack of the projectors on the edges of a web is locally equivalent to the quotient stack of the
web in which the strands are cut. So the Schur classes of the strands are classes on it.

## Main definitions

* `WebsterWilliamson.Web.projectorClasses`: the products of Schur classes.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsLocalEquivalence.bijective_pull`: local equivalences do not
  change the classes of sheaves.
* `WebsterWilliamson.Web.pull_projectorClasses`: the classes are natural.
* `WebsterWilliamson.Web.bijective_sum_projectorClasses`: bases.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {φ : Map S T} (hφ : φ.IsLocalEquivalence)

include hφ

/-- A local equivalence does not change the classes between Tate twists. -/
theorem Map.IsLocalEquivalence.bijective_pull_twistClasses (d : ℕ) :
    Function.Bijective (TwistClasses.pull (F := F) (ℓ := ℓ) (d := d) @hφ.isSmooth) := by
  refine ⟨fun z z' h ↦ funext fun b ↦ funext fun b' ↦ funext fun hb ↦
    hφ.bijective_twistMap.1 (congrFun (congrFun (congrFun h b) b') hb), fun z ↦ ?_⟩
  choose y hy using fun b b' hb ↦
    (hφ.bijective_twistMap (b := b) (b' := b') (n := 2 * d)).2 (z b b' hb)
  exact ⟨y, funext fun b ↦ funext fun b' ↦ funext fun hb ↦ hy b b' hb⟩

omit [IsAlgClosed F] in
/-- A local equivalence does not change the classes of a sheaf. -/
theorem Map.IsLocalEquivalence.bijective_pull
    (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) :
    Function.Bijective (Classes.pull @hφ.isSmooth X) := by
  have key (b : ℤ) (n : ℕ) := bijective_extMap @hφ.isSmooth (.refl _)
    (fun b n ↦ hφ.bijective_mapExtAddHom X _ n) b n
  refine ⟨fun x y hxy ↦ funext fun b ↦ funext fun n ↦ (key b n).1 ?_, fun z ↦ ?_⟩
  · exact congrFun (congrFun hxy b) n
  · choose x hx using fun b n ↦ (key b n).2 (z b n)
    exact ⟨x, funext fun b ↦ funext (hx b)⟩

end WebsterWilliamson.QuotientStack

namespace WebsterWilliamson.Web

open QuotientStack Charts

variable {N : ℕ} {W W' : Web N} [Finite W.Edge] [Finite W'.Edge] {D : W.Edge → Set (Fin N)}
  {D' : W'.Edge → Set (Fin N)} {k : Type} [Field k] [Fintype k]
  {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {ι : Type} [Fintype ι] {n l : ι → ℕ} {x : ι → W.Edge}
  {e : ∀ t, Fin (n t) ↪ Fin N} (he : ∀ t, (W.refined D).IsUnion (x t) (e t))
  (ν : ∀ t, Fin (l t) → ℕ)

/-- The products of Schur classes, on the stack of the projectors. -/
def projectorClasses : TwistClasses F ℓ (W.projectors D k) (∑ t, ∑ i, ν t i) :=
  (((W.isLocalEquivalence_toProjectors D k).bijective_pull_twistClasses _).2
    (schurClasses c he ν)).choose

theorem pull_toProjectors_projectorClasses (h : (W.toProjectors D k).IsSmooth) :
    (projectorClasses c he ν).pull @h = schurClasses c he ν :=
  (((W.isLocalEquivalence_toProjectors D k).bijective_pull_twistClasses _).2
    (schurClasses c he ν)).choose_spec

/-- The products of Schur classes on the stacks of the projectors are natural. -/
theorem pull_projectorClasses {f : W'.Hom W} {hD : ∀ x, D' (f.edge x) = D x}
    (hf : (f.mapProjectors hD k).IsSmooth) (hf' : ((f.mapRefined hD).map k).IsSmooth)
    (he' : ∀ t, (W'.refined D').IsUnion (f.edge (x t)) (e t)) :
    (projectorClasses c he ν).pull @hf = projectorClasses c he' ν := by
  have ht : (W.toProjectors D k).IsSmooth := (W.isLocalEquivalence_toProjectors D k).isSmooth
  have ht' : (W'.toProjectors D' k).IsSmooth := (W'.isLocalEquivalence_toProjectors D' k).isSmooth
  have h : ((W.toProjectors D k).comp ((f.mapRefined hD).map k)).IsSmooth :=
    Map.IsSmooth.comp @ht @hf'
  refine ((W'.isLocalEquivalence_toProjectors D' k).bijective_pull_twistClasses _).1 ?_
  rw [TwistClasses.pull_pull @ht' @hf @h (f.toProjectors_comp_mapRefined hD k).symm,
    ← TwistClasses.pull_pull @hf' @ht @h rfl, pull_toProjectors_projectorClasses c he ν @ht,
    pull_schurClasses c he ν @hf' he']
  exact (pull_toProjectors_projectorClasses c he' ν @ht').symm

omit [Finite W'.Edge] in
/-- A basis of the classes on the web in which the strands are cut gives one on the stack of the
projectors. -/
theorem bijective_sum_projectorClasses {Λ : Type*} [Fintype Λ] (ν : Λ → ∀ t, Fin (l t) → ℕ)
    (hf : ((W.fromRefined D).map k).IsSmooth) (hφ : (W.ofProjectors D k).IsSmooth)
    {Y : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])}
    (h : Function.Bijective fun y : Λ → Classes Y ↦
      ∑ i, Classes.product (schurClasses c he (ν i)) (Classes.pull @hf Y (y i))) :
    Function.Bijective fun y : Λ → Classes Y ↦
      ∑ i, Classes.product (projectorClasses c he (ν i)) (Classes.pull @hφ Y (y i)) := by
  have ht := W.isLocalEquivalence_toProjectors D k
  have ht' : (W.toProjectors D k).IsSmooth := ht.isSmooth
  obtain ⟨α, hα⟩ := Classes.exists_pull_pull @ht' @hφ @hf rfl Y
  refine (Function.Bijective.of_comp_iff' (ht.bijective_pull _) _).1 ?_
  refine (congrArg Function.Bijective (funext fun y ↦ ?_)).mp
    ((Classes.bijective_comap α.hom).comp h)
  refine (map_sum (Classes.comap α.hom) _ _).trans (.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    (map_sum (Classes.pull @ht' _) _ _).symm)
  rw [Classes.comap_product, Classes.pull_product, hα, pull_toProjectors_projectorClasses]

end WebsterWilliamson.Web
