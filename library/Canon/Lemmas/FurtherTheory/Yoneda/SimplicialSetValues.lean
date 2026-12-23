import Canon.Lemmas.FurtherTheory.Yoneda.SimplicialSetEmbedding
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.LocalObjects.UnderObjects
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.Quasicategory.ChainColimit
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Values of representable presheaves of a simplicial set

A map inner anodyne into a quasicategory reflects the existence of morphisms of the homotopy
category, as the nerve of the homotopy category of its source is a quasicategory.  Hence under a
Yoneda embedding of a simplicial set `S` the value at `c` of the presheaf of `d` has a point
exactly when the homotopy category of `S` has a morphism from `c` to `d`.

See more: Lurie, *Higher topos theory*, Section 5.1.3.

## Main results

* `FurtherTheory.nonempty_edge_iff_of_innerAnodyne`
* `FurtherTheory.nonempty_value_iff_of_isSimplicialSetYonedaEmbedding`
-/

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace FurtherTheory

open InfinityFoundations

/-- A simplicial set maps to the nerve of its homotopy category, a vertex to itself. -/
theorem exists_toNerve_homotopyCategory (S : SSet.{u}) :
    ∃ η : S ⟶ nerve ((truncation 2).obj S).HomotopyCategory,
      ∀ c : S _⦋0⦌, η.app _ c =
        nerveEquiv.symm (HomotopyCategory.mk (V := (truncation 2).obj S) c) := by
  let N : SSet.{u} := nerve ((truncation 2).obj S).HomotopyCategory
  let t : (truncation 2).obj S ⟶ (truncation 2).obj N := HomotopyCategory.homToNerveMk (𝟭 _)
  let i := N.isoCoskOfIsCoskeletal 2
  let η : S ⟶ N := (coskAdj 2).homEquiv _ _ t ≫ i.inv
  have hη : (truncation 2).map η = t := by
    refine ((coskAdj 2).homEquiv _ _).injective ?_
    rw [Adjunction.homEquiv_unit]
    refine ((coskAdj 2).unit.naturality η).symm.trans ?_
    change ((coskAdj 2).homEquiv _ _ t ≫ i.inv) ≫ i.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨η, fun c => ConcreteCategory.congr_hom
    (NatTrans.congr_app hη (op ⟨⦋0⦌, by simp⟩)) c⟩

/-- A map inner anodyne into a quasicategory has an edge between two images exactly when the
homotopy category of its source has a morphism between the two objects. -/
theorem nonempty_edge_iff_of_innerAnodyne {S C : SSet.{u}} [Quasicategory C] {f : S ⟶ C}
    (hf : innerAnodyneExtensions f) (c d : S _⦋0⦌) :
    Nonempty (Edge (f.app _ c) (f.app _ d)) ↔
      Nonempty (HomotopyCategory.mk (V := (truncation 2).obj S) c ⟶ HomotopyCategory.mk d) := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨m⟩ => ?_⟩
  · obtain ⟨η, hη⟩ := exists_toNerve_homotopyCategory S
    let N : SSet.{u} := nerve ((truncation 2).obj S).HomotopyCategory
    have sq : CommSq η f (terminal.from N) (terminal.from C) := ⟨terminalIsTerminal.hom_ext _ _⟩
    have : HasLiftingProperty f (terminal.from N) :=
      hf _ ((innerFibration_iff _).1 ((quasicategory_iff_innerFibration N).1 inferInstance))
    have hv : ∀ v : S _⦋0⦌, sq.lift.app _ (f.app _ v) =
        nerveEquiv.symm (HomotopyCategory.mk (V := (truncation 2).obj S) v) := fun v =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left (op ⦋0⦌)) v).trans (hη v)
    exact ⟨nerve.homEquiv ((e.map sq.lift).ofEq (hv c) (hv d))⟩
  · have m' := (mapHomotopyCategory ((truncation 2).map f)).map m
    obtain ⟨e, -⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := C) (x := f.app _ c)
      (y := f.app _ d) m'
    exact ⟨e⟩

/-- The universal left fibration has a point over a space exactly when the space has one. -/
theorem exists_pointed_iff (x : kanComplexNerve.{w} _⦋0⦌) :
    (∃ t, pointedSpacesProjection.{w}.app _ t = x) ↔
      Nonempty (Edge kanComplexNerve.point x) := by
  let z : (Δ[0] : SSet.{w + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Edge.mk (SSet.yonedaEquiv (lift (SSet.const
        ((z, z) : ((Δ[0] : SSet.{w + 1}) ⊗ Δ[0]) _⦋0⦌)) (𝟙 Δ[1]) ≫ t.1.1))
      ((InfinityCat.δ_one_component _ _).trans
        ((congrArg (fun g : ((Δ[0] : SSet.{w + 1}) ⊗ Δ[0]) ⟶ kanComplexNerve.{w} =>
          g.app (op ⦋0⦌) (z, z)) t.2.1).trans (SSet.const_app_vertex _ _)))
      ((InfinityCat.δ_zero_component _ _).trans
        ((congrArg (fun g : ((Δ[0] : SSet.{w + 1}) ⊗ Δ[0]) ⟶ kanComplexNerve.{w} =>
          g.app (op ⦋0⦌) (z, z)) t.2.2).trans
          (congrArg (t.1.2.app _) (stdSimplex.objEquiv.injective
            (SimplexCategory.isTerminalZero.hom_ext _ _)))))⟩
  · rintro ⟨e⟩
    let G : (Δ[0] : SSet.{w + 1}) ⊗ Δ[1] ⟶ kanComplexNerve.{w} :=
      snd _ _ ≫ SSet.yonedaEquiv.symm e.edge
    have h₀ : ι₀ ≫ G = SSet.const kanComplexNerve.point := by
      rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, e.src_eq]
    have h₁ : ι₁ ≫ G = SSet.const x := by
      rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, e.tgt_eq]
    let l : (Δ[0] : SSet.{w + 1}) ⟶ InfinityCat.altSliceUnder kanComplexNerve.point.{w} :=
      InfinityCat.altSliceUnder.mk G h₀
    have hl : l ≫ pointedSpacesProjection.{w} = SSet.const x :=
      (InfinityCat.altSliceUnder.mk_forget G h₀).trans h₁
    clear_value l
    exact ⟨l.app (op ⦋0⦌) z, (ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) z :
        pointedSpacesProjection.{w}.app (op ⦋0⦌) (l.app (op ⦋0⦌) z) =
          (SSet.const x : (Δ[0] : SSet.{w + 1}) ⟶ _).app (op ⦋0⦌) z).trans
      (SSet.const_app_vertex x z)⟩

/-- A point moves along an arrow of spaces. -/
theorem nonempty_edge_point_trans {x x' : kanComplexNerve.{w} _⦋0⦌}
    (e : Edge kanComplexNerve.point x) (m : HomotopyCategory.mk
      (V := (truncation 2).obj kanComplexNerve.{w}) x ⟶ HomotopyCategory.mk x') :
    Nonempty (Edge kanComplexNerve.point x') := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  obtain ⟨e', -⟩ := InfinityCat.TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk e.toTruncated ≫ m)
  exact ⟨e'⟩

/-- Under a Yoneda embedding of a simplicial set the value at `c` of the presheaf of `d` has a
point exactly when the homotopy category has a morphism from `c` to `d`. -/
theorem nonempty_value_iff_of_isSimplicialSetYonedaEmbedding {S : SSet.{w + 1}}
    {y : S ⟶ presheaves.{w} S} (h : IsSimplicialSetYonedaEmbedding y) (c d : S _⦋0⦌) :
    Nonempty (Edge kanComplexNerve.point
        ((adjointFunctor y).app (op ⦋0⦌) (opObjEquiv.symm c, d))) ↔
      Nonempty (HomotopyCategory.mk (V := (truncation 2).obj S) c ⟶ HomotopyCategory.mk d) := by
  obtain ⟨C, f, j, hC, -, hf, ⟨-, χ, hχ, g, hg, -, -⟩, hy⟩ := h
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  let b : (C.op ⊗ C) _⦋0⦌ := (opObjEquiv.symm (f.app _ c), f.app _ d)
  have hC' : Nonempty (Edge kanComplexNerve.point ((adjointFunctor j).app _ b)) ↔
      Nonempty (Edge (f.app _ c) (f.app _ d)) := by
    rw [← exists_pointed_iff]
    constructor
    · rintro ⟨t, ht⟩
      let l : (Δ[0] : SSet.{w + 1}) ⟶ classifiedFibration (adjointFunctor j) :=
        pullback.lift (SSet.yonedaEquiv.symm b) (SSet.yonedaEquiv.symm t)
          (SSet.yonedaEquiv.injective (by
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply]
            exact ht.symm))
      let s : C _⦋1⦌ := g.app (op ⦋0⦌) (SSet.yonedaEquiv l)
      have hs : (twistedDiagonal C).app (op ⦋0⦌) s = b :=
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) _).trans
          (SSet.yonedaEquiv_comp l _).symm).trans
            ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans
              (Equiv.apply_symm_apply _ _))
      have hs' := (twistedDiagonal_app_edge (Edge.mk' s)).symm.trans hs
      exact ⟨Edge.mk s (congrArg (fun z : (C.op ⊗ C) _⦋0⦌ => opObjEquiv z.1) hs')
        (congrArg (fun z : (C.op ⊗ C) _⦋0⦌ => z.2) hs')⟩
    · rintro ⟨e⟩
      let e₀ : (edgewiseSubdivision.obj C) _⦋0⦌ := e.edge
      exact ⟨_, (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := adjointFunctor j) (g := pointedSpacesProjection.{w})) (op ⦋0⦌))
          (χ.app (op ⦋0⦌) e₀)).symm.trans
          (congrArg ((adjointFunctor j).app (op ⦋0⦌))
            ((ConcreteCategory.congr_hom (NatTrans.congr_app hχ (op ⦋0⦌))
              e₀).trans
              (twistedDiagonal_app_edge e)))⟩
  let co : S.op _⦋0⦌ := opObjEquiv.symm c
  have hval : ∀ g : S ⟶ presheaves.{w} S, (g ≫ evalAt kanComplexNerve.{w} co).app _ d =
      (adjointFunctor g).app (op ⦋0⦌) (co, d) := fun g => by
    change ((ihom.ev S.op).app kanComplexNerve.{w}).app (op ⦋0⦌)
        ((SSet.const co).app (op ⦋0⦌) (g.app (op ⦋0⦌) d), g.app (op ⦋0⦌) d) =
      ((ihom.ev S.op).app kanComplexNerve.{w}).app (op ⦋0⦌) (co, g.app (op ⦋0⦌) d)
    rw [SSet.const_app_vertex]
  obtain ⟨a, ha⟩ := (hy.comp_right (evalAt kanComplexNerve.{w} co)).exists_edge d
  have ha' := (InfinityCat.CoreKan.isInvertibleEdge_iff_isIso a).1 ha
  have hab : (adjointFunctor (f ≫ j ≫ (pre (opFunctor.map f)).app kanComplexNerve.{w})).app _
      (co, d) = (adjointFunctor j).app _ b := by
    rw [adjointFunctor_comp_restriction]
    rfl
  rw [← nonempty_edge_iff_of_innerAnodyne hf, ← hC', ← hab, ← hval, ← hval]
  exact ⟨fun ⟨e⟩ => nonempty_edge_point_trans e (HomotopyCategory.homMk a.toTruncated),
    fun ⟨e⟩ => nonempty_edge_point_trans e (inv (HomotopyCategory.homMk a.toTruncated))⟩

/-- The horn `0 → 1 → 2`, which is no quasicategory: under a Yoneda embedding the value at `0`
of the presheaf of `2` has a point, though no edge leads from `0` to `2`, and the value at `2` of
the presheaf of `0` has none. -/
theorem value_horn_of_isSimplicialSetYonedaEmbedding
    {y : (Λ[2, 1] : SSet.{w + 1}) ⟶ presheaves.{w} Λ[2, 1]}
    (h : IsSimplicialSetYonedaEmbedding y) :
    let v (k : Fin 3) : (Λ[2, 1] : SSet.{w + 1}) _⦋0⦌ := horn.const 0 1 k _
    Nonempty (Edge kanComplexNerve.point
        ((adjointFunctor y).app (op ⦋0⦌) (opObjEquiv.symm (v 0), v 2))) ∧
      IsEmpty (Edge (v 0) (v 2)) ∧
      IsEmpty (Edge kanComplexNerve.point
        ((adjointFunctor y).app (op ⦋0⦌) (opObjEquiv.symm (v 2), v 0))) := by
  intro v
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w + 1} 2
  have hedge : ∀ (a b : Fin 3) (hab : a ≤ b) (H : ({1, a, b} : Finset (Fin 3)).card ≤ 2),
      ∃ e : Edge (v a) (v b), e.edge = horn.edge 2 1 a b hab H := fun a b hab H =>
    ⟨Edge.mk (horn.edge 2 1 a b hab H)
      (Subtype.ext (by ext i; fin_cases i; rfl))
      (Subtype.ext (by ext i; fin_cases i; rfl)), rfl⟩
  refine ⟨?_, ⟨fun e => ?_⟩, not_nonempty_iff.1 fun hne => ?_⟩
  · obtain ⟨e₀, -⟩ := hedge 0 1 (by decide) (by decide)
    obtain ⟨e₁, -⟩ := hedge 1 2 (by decide) (by decide)
    exact (nonempty_value_iff_of_isSimplicialSetYonedaEmbedding h _ _).2
      ⟨HomotopyCategory.homMk e₀.toTruncated ≫ HomotopyCategory.homMk e₁.toTruncated⟩
  · obtain ⟨j, hj, hmem⟩ := (mem_horn_iff_notMem_range e.edge.1 1).1 e.edge.2
    have h₀ : e.edge.1 0 = 0 := congrArg (fun x : (Λ[2, 1] : SSet.{w + 1}) _⦋0⦌ => x.1 0) e.src_eq
    have h₂ : e.edge.1 1 = 2 := congrArg (fun x : (Λ[2, 1] : SSet.{w + 1}) _⦋0⦌ => x.1 0) e.tgt_eq
    fin_cases j
    · exact hmem ⟨0, h₀⟩
    · exact hj rfl
    · exact hmem ⟨1, h₂⟩
  · obtain ⟨m⟩ := (nonempty_value_iff_of_isSimplicialSetYonedaEmbedding h _ _).1 hne
    obtain ⟨e, -⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := (Δ[2] : SSet.{w + 1}))
      (x := (v 2).1) (y := (v 0).1)
      ((mapHomotopyCategory ((truncation 2).map (horn 2 1).ι)).map m)
    have h₂ : e.edge 0 = (2 : Fin 3) :=
      congrArg (fun x : (Δ[2] : SSet.{w + 1}) _⦋0⦌ => x 0) e.src_eq
    have h₀ : e.edge 1 = (0 : Fin 3) :=
      congrArg (fun x : (Δ[2] : SSet.{w + 1}) _⦋0⦌ => x 0) e.tgt_eq
    exact absurd ((stdSimplex.asOrderHom e.edge).monotone (show (0 : Fin 2) ≤ 1 by decide))
      (by rw [show stdSimplex.asOrderHom e.edge 0 = (2 : Fin 3) from h₂,
        show stdSimplex.asOrderHom e.edge 1 = (0 : Fin 3) from h₀]; decide)

end FurtherTheory
