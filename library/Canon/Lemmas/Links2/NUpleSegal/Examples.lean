import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.SimplicialPresheaf.Discrete
import Canon.Lemmas.SimplicialPresheaf.MappingSpaceInvariance

/-!
# Simplicial spaces that are fibrant, or not, in the injective model structure

A simplicial set, regarded as a simplicial space with discrete levels, is injectively fibrant. The
constant simplicial space at a contractible Kan complex with two vertices is not: it is a levelwise
weak homotopy equivalent part, but no retract, of the simplicial space of lists of vertices.

## Main results

* `Published2.NUpleSegal.isNUpleSegal_discreteLevels_iff`
* `Published2.NUpleSegal.injectiveFibrations_discreteLevels`
* `Published2.NUpleSegal.not_injectiveFibrations_const_codiscrete`
* `Published2.NUpleSegal.not_surjective_mapπ₀_precomp_codiscrete`
-/

universe u

open CategoryTheory HigherCat Limits NUpleSimplicialSpace Opposite Simplicial

namespace Published2.NUpleSegal

/-- The 1-uple simplicial space with discrete levels of a simplicial set. -/
abbrev discreteLevels : SSet.{u} ⥤ NUpleSimplicialSpace.{u} 1 :=
  (Functor.whiskeringRight _ _ _).obj discrete ⋙ ofSimplicial

/-- With one direction the Segal condition is that of a simplicial space. -/
theorem isNUpleSegal_ofSimplicial_iff (X : SimplicialObject SSet.{u}) :
    IsNUpleSegal (ofSimplicial.obj X) ↔ IsSegalSpace X :=
  ⟨fun h => ofSimplicial_slice X 0 (zeroIndex 1) ▸ h 0 (zeroIndex 1),
    fun h i k => (ofSimplicial_slice X i k).symm ▸ h⟩

/-- With discrete levels the Segal condition is the strict one. -/
theorem isNUpleSegal_discreteLevels_iff (Y : SSet.{u}) :
    IsNUpleSegal (discreteLevels.obj Y) ↔ Y.IsStrictSegal :=
  (isNUpleSegal_ofSimplicial_iff _).trans (isSegalSpace_comp_discrete_iff_isStrictSegal Y)

/-- A simplicial space with discrete levels is injectively fibrant. -/
theorem injectiveFibrations_discreteLevels (Y : SSet.{u}) :
    SimplicialPresheaf.injectiveFibrations _ (terminal.from (discreteLevels.obj Y)) :=
  DiscretePresheaf.injectiveFibrations_disc
    ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ Y)

/-- The simplicial space whose level `m` is the nerve of the codiscrete category on the lists of
`m + 1` elements of `T`; its face maps forget entries. -/
def lists (T : Type u) : NUpleSimplicialSpace.{u} 1 where
  obj d := nerve (Codiscrete (Fin ((d.unop 0).len + 1) → T))
  map f := nerveMap (Codiscrete.functorOfFun fun t => t ∘ (f.unop 0).toOrderHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The constant simplicial space at a contractible Kan complex with two vertices is not injectively
fibrant: the constant lists include it into the simplicial space of lists, and a retraction would
identify the two entries of every list of length two. -/
theorem not_injectiveFibrations_const_codiscrete (T : Type u) [Nontrivial T] :
    ¬ SimplicialPresheaf.injectiveFibrations _
      (terminal.from (NUpleSimplicialSpace.const 1 (nerve (Codiscrete T)))) := by
  intro h
  let i : NUpleSimplicialSpace.const 1 (nerve (Codiscrete T)) ⟶ lists T :=
    { app := fun d => nerveMap (Codiscrete.functorOfFun fun t _ => t)
      naturality := fun _ _ _ => rfl }
  have hi : (SimplicialPresheaf.injectiveCofibrations _ ⊓
      SimplicialPresheaf.injectiveWeakEquivalences _) i := by
    refine ⟨fun d => ?_, fun d => ?_⟩
    · have e : i.app d ≫ nerveMap (Codiscrete.functorOfFun fun t => t 0) =
          𝟙 (nerve (Codiscrete T)) := rfl
      exact SplitMono.mono ⟨_, e⟩
    · exact (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).2
        (isWeakEquivalence_nerveMap_functorOfFun _)
  have := h i hi
  have sq : CommSq (𝟙 _) i (terminal.from _) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  let v : ∀ {S : Type u}, S → (nerve (Codiscrete S)) _⦋0⦌ := fun s => ComposableArrows.mk₀ ⟨s⟩
  have hr : ∀ c : T, (sq.lift.app (op (zeroIndex 1))).app (op ⦋0⦌) (v fun _ => c) = v c :=
    fun c => congrArg (fun f : NUpleSimplicialSpace.const 1 (nerve (Codiscrete T)) ⟶ _ =>
      (f.app (op (zeroIndex 1))).app (op ⦋0⦌) (v c)) sq.fac_left
  let w : Fin 2 → T := ![a, b]
  have hn : ∀ j : Fin 2,
      (sq.lift.app (op fun _ => ⦋1⦌)).app (op ⦋0⦌) (v w) = v (w j) := fun j =>
    (congrArg (fun f => f.app (op ⦋0⦌) (v w)) (sq.lift.naturality
      (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ j :
        op (fun _ : Fin 1 => ⦋1⦌) ⟶ op (zeroIndex 1)))).symm.trans (hr (w j))
  exact hab (congrArg (fun x : (nerve (Codiscrete T)) _⦋0⦌ => (x.obj 0).as)
    ((hn 0).symm.trans (hn 1)))

/-- Not every map from the nerve of the codiscrete category on a set with two elements to itself,
both with discrete levels, factors through the point, even up to homotopy. -/
theorem not_surjective_mapπ₀_precomp_codiscrete (T : Type u) [Nontrivial T] :
    ¬ Function.Surjective (SSet.mapπ₀ (coherentNat.precomp (discreteLevels.map
      (nerveMap (Codiscrete.functorOfFun fun _ : T => PUnit.unit.{u + 1})))
        (discreteLevels.obj (nerve (Codiscrete T))))) := by
  let f := discreteLevels.map (nerveMap (Codiscrete.functorOfFun fun _ : T => PUnit.unit.{u + 1}))
  let X := discreteLevels.obj (nerve (Codiscrete T))
  intro (h : Function.Surjective (SSet.mapπ₀ (coherentNat.precomp f X)))
  let d : (Fin 1 → SimplexCategory)ᵒᵖ := op (zeroIndex 1)
  obtain ⟨φ, hφ⟩ := h (SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 X)))
  obtain ⟨φ, rfl⟩ := SSet.π₀.mk_surjective φ
  have hx : ∀ x : X.obj d _⦋0⦌,
      (coherentNat.evalAt (G := X) d ((f.app d).app _ x)).app (op ⦋0⦌) φ = x := fun x =>
    (congrArg (fun g => g.app (op ⦋0⦌) φ) (coherentNat.precomp_evalAt (G := X) f d x)).symm.trans
      ((congrArg (discreteHomEquiv (coherentNat.evalAt (G := X) d x)) hφ).trans
        (coherentNat.evalAt_ofNatTrans (𝟙 X) d x))
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact hab (congrArg (fun x : (nerve (Codiscrete T)) _⦋0⦌ => (x.obj 0).as)
    ((hx (ComposableArrows.mk₀ ⟨a⟩)).symm.trans (hx (ComposableArrows.mk₀ ⟨b⟩))))

end Published2.NUpleSegal
