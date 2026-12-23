import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.Generation.LegImages
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.InfinityCat.Proofs.FullFunctorColimits
import Canon.Lemmas.InfinityCat.Proofs.GeneratedTransformations
import Canon.Lemmas.InfinityCat.Stable.DetectsInvertible

/-!
# Detection gives generation, and conservative restriction of cocontinuous functors

Let `D` be a cocomplete, locally small quasicategory.  A small set of compact objects that detects
invertible edges, for example one that detects the zero objects of a triangulated homotopy
category, generates `D` under small colimits: it lies in a small closed set of compact objects
inside every class closed under colimits, and every object is a filtered colimit of that set.
Restriction of colimit preserving functors along a map that meets a generating set up to
equivalence is then conservative (compare Lurie, *Higher algebra*, Proposition 4.7.3.14 and
Ben-Zvi–Francis–Nadler, Section 4).

## Main results

* `InfinityCat.generatesUnderColimits_of_detecting`: detection gives generation.
* `InfinityCat.generatesUnderColimits_of_isZero`: detection of zero objects gives generation.
* `InfinityCat.GeneratesUnderColimits.mem_smallColimitClosure`: the closure is everything.
* `InfinityCat.GeneratesUnderColimits.isInvertibleEdge_of_evalAt`: an edge of `Fun^L` invertible
  at generators is invertible.
* `InfinityCat.GeneratesUnderColimits.isConservative_cocontinuous_pre`: restriction along a map
  meeting the generators is conservative.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits Pretriangulated
open InfinityCat.MapEdge (component)

namespace InfinityCat

variable {D E : SSet.{u}} [Quasicategory D] {κ : Cardinal.{w}}

/-- **Detection gives generation.**  In a cocomplete locally small quasicategory a small set of
compact objects that detects invertible edges generates under small colimits. -/
theorem generatesUnderColimits_of_detecting (hD : SSet.IsCocomplete.{w} D)
    (hloc : ∀ a b : D _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace D a b), SSet.IsWeakEquivalence f)
    (hκ : κ.IsRegular) (G₀ : Set (D _⦋0⦌)) [Small.{w} G₀]
    (hG₀ : ∀ g ∈ G₀, SSet.IsCardinalCompact.{w} κ g) (hdet : DetectsInvertible G₀) :
    GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) G₀ := by
  intro P hPS hcol _ x
  have hfill : HasSmallFillers.{w} D := hasSmallFillers_of_locallySmall hloc
  have hcolim : ∀ K : SSet.{u}, (∀ d, Small.{w} (K.obj d)) → HasColimitsOfShape K D :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hD hK
  obtain ⟨G, hGsmall, hG, hGP, hclosed⟩ := exists_small_colimitClosed hκ hfill hcolim
    {g | SSet.IsCardinalCompact.{w} κ g ∧ P g}
    (fun N hN h y hh hk => ⟨hh.isCardinalCompact hκ hN fun k => (hk k).1,
      hcol N h y (small_obj_of_hasCardinalLT hN) hh fun k => (hk k).2⟩)
    G₀ fun g hg => ⟨hG₀ g hg, hPS g hg⟩
  obtain ⟨K, hK, h, -, hh, hk⟩ := exists_isColimitCocone_of_detecting hκ hfill hcolim G
    (fun g hg => (hGP hg).1) hclosed (fun a b e he => hdet e fun s hs => he s (hG hs)) x
  exact hcol K h x hK hh fun k => (hGP (hk k)).2

/-- **Detection of zero objects gives generation.**  In a cocomplete locally small quasicategory
with triangulated homotopy category a small set of compact objects closed under desuspension that
detects zero objects generates under small colimits. -/
theorem generatesUnderColimits_of_isZero [HasZeroObject ((truncation 2).obj D).HomotopyCategory]
    [HasShift ((truncation 2).obj D).HomotopyCategory ℤ]
    [Preadditive ((truncation 2).obj D).HomotopyCategory]
    [∀ n : ℤ, (shiftFunctor ((truncation 2).obj D).HomotopyCategory n).Additive]
    [Pretriangulated ((truncation 2).obj D).HomotopyCategory] (hD : SSet.IsCocomplete.{w} D)
    (hloc : ∀ a b : D _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace D a b), SSet.IsWeakEquivalence f)
    (hκ : κ.IsRegular) (S : Set (D _⦋0⦌)) [Small.{w} S]
    (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} κ s)
    (hshift : ∀ s ∈ S, ∃ t ∈ S, Nonempty
      ((Truncated.HomotopyCategory.mk (V := (truncation 2).obj D) t)⟦(1 : ℤ)⟧ ≅
        Truncated.HomotopyCategory.mk s))
    (horth : ∀ Z : ((truncation 2).obj D).HomotopyCategory,
      (∀ s ∈ S, ∀ f : Truncated.HomotopyCategory.mk s ⟶ Z, f = 0) → IsZero Z) :
    GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) S :=
  generatesUnderColimits_of_detecting hD hloc hκ S hS (detectsInvertible_of_isZero S hshift horth)

/-- The small colimit closure of a generating set is everything. -/
theorem GeneratesUnderColimits.mem_smallColimitClosure {S : Set (D _⦋0⦌)}
    (hS : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) S) (x : D _⦋0⦌) :
    x ∈ Generation.smallColimitClosure.{w} D S := by
  refine hS (fun z => z ∈ Generation.smallColimitClosure.{w} D S)
    (fun s hs => Generation.subset_smallColimitClosure hs) (fun K h y hK hh hk => ?_)
    (fun f hf hy => Generation.isReplete_smallColimitClosure f hf hy) x
  obtain ⟨c, hc, hy⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h y rfl hh.1
  rw [← hc, ← hy] at hh
  exact hy ▸ Generation.isClosedUnderSmallColimits_smallColimitClosure K hK (ι₀ ≫ h) c hk hh.sset

omit [Quasicategory D] in
/-- The component at `k` of the transformation of an edge of functors is its value at `k`. -/
theorem yonedaEquiv_lift_comp_uncurry (s : ((ihom D).obj E) _⦋1⦌) (k : D _⦋0⦌) :
    SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫
      uncurry (SSet.yonedaEquiv.symm s)) = (SSet.evalAt E k).app _ s := by
  rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, ← yonedaEquiv_symm_comp, SSet.evalAt]
  simp [← Category.assoc]

variable [Quasicategory E] {S : Set (D _⦋0⦌)}

/-- An edge of `Fun^L(D, E)` whose values at the objects of a generating set are invertible is
invertible. -/
theorem GeneratesUnderColimits.isInvertibleEdge_of_evalAt
    (hS : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) S)
    (e : (cocontinuousFunctors.{w} D E : SSet.{u}) _⦋1⦌)
    (he : ∀ s ∈ S, IsInvertibleEdge (Edge.mk' ((SSet.evalAt E s).app _ e.1))) :
    IsInvertibleEdge (Edge.mk' e) := by
  let h : D ⊗ Δ[1] ⟶ E := uncurry (SSet.yonedaEquiv.symm e.1)
  have hmem : ∀ i : Fin 2, SSet.PreservesSmallColimits.{w}
      (CartesianMonoidalCategory.lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D) ≫
        D ◁ SSet.stdSimplex.δ i ≫ h) := fun i => by
    have hm := (vertex_mem_fullSubcomplex_iff _).1
      ((cocontinuousFunctors.{w} D E : SSet.{u}).δ i e).2
    rw [Set.mem_ofPred_eq] at hm
    rwa [show h = uncurry (SSet.yonedaEquiv.symm e.1) from rfl, ← uncurry_natural_left,
      stdSimplex.δ_comp_yonedaEquiv_symm]
  have hι₀ : ι₀ ≫ h = CartesianMonoidalCategory.lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D) ≫
      D ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫ h := by
    rw [lift_whiskerLeft_assoc]
    congr 1
  have hι₁ : ι₁ ≫ h = CartesianMonoidalCategory.lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D) ≫
      D ◁ SSet.stdSimplex.δ (0 : Fin 2) ≫ h := by
    rw [lift_whiskerLeft_assoc]
    congr 1
  have hinv : IsInvertibleTransformation h := hS.isInvertibleTransformation h
    (fun K hK => hι₀ ▸ (preservesSmallColimits_iff _).1 (hmem 1) K hK)
    (fun K hK => hι₁ ▸ (preservesSmallColimits_iff _).1 (hmem 0) K hK)
    fun s hs => isInvertibleEdge_of_edge_eq
      (f := Edge.mk' ((SSet.evalAt E s).app _ e.1))
      (yonedaEquiv_lift_comp_uncurry e.1 s).symm (he s hs)
  refine isInvertibleEdge_fullSubcomplex_of_evalAt e fun k => ?_
  obtain ⟨I⟩ := (hinv k).nonempty_invStruct
  exact ⟨I.ofEq (yonedaEquiv_lift_comp_uncurry e.1 k)⟩

omit [Quasicategory D] [Quasicategory E] in
/-- Evaluation after restriction along `F` is evaluation at the image, on edges. -/
theorem evalAt_app_pre_app {Z : SSet.{u}} (F : Z ⟶ D) (z : Z _⦋0⦌)
    (s : ((ihom D).obj E) _⦋1⦌) :
    (SSet.evalAt E z).app _ (((MonoidalClosed.pre F).app E).app _ s) =
      (SSet.evalAt E (F.app _ z)).app _ s := by
  rw [← NatTrans.comp_app_apply, pre_app_comp_evalAt]

/-- **Restriction of colimit preserving functors along a map that meets a generating set up to
equivalence is conservative.** -/
theorem GeneratesUnderColimits.isConservative_cocontinuous_pre
    (hS : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) S)
    {Z : SSet.{u}} (F : Z ⟶ D)
    (hF : ∀ s ∈ S, ∃ (z : Z _⦋0⦌) (f : Edge (F.app _ z) s), IsInvertibleEdge f) :
    IsConservative ((cocontinuousFunctors.{w} D E).ι ≫ (MonoidalClosed.pre F).app E) := by
  intro x y e he
  have hgen : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      (Set.range (F.app (op ⦋0⦌))) := hS.of_invertible_edges fun s hs =>
    let ⟨z, f, hf⟩ := hF s hs
    ⟨_, f, ⟨z, rfl⟩, hf⟩
  have hk := hgen.isInvertibleEdge_of_evalAt e.edge fun s hs => by
    obtain ⟨z, rfl⟩ := hs
    refine isInvertibleEdge_of_edge_eq
      (f := (e.map ((cocontinuousFunctors.{w} D E).ι ≫
        (MonoidalClosed.pre F).app E)).map (SSet.evalAt E z)) ?_ (he.map (SSet.evalAt E z))
    rw [Edge.map_edge, Edge.map_edge, ← evalAt_app_pre_app]
    rfl
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl hk

end InfinityCat
