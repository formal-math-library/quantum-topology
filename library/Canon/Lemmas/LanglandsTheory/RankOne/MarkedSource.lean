import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.ModuleObjectSource
import Canon.Lemmas.InfinityCat.Operators.ProductHomotopy
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# The marked source detects isomorphism classes

For a monoidal functor `f : A ⟶ B` an object over the empty family of `B`, as tensored over `A`,
is determined up to isomorphism by its marked source: a coCartesian edge between marked sources
lifts to an invertible edge, as the fibres over `[0]` are contractible.

## Main results

* `LanglandsTheory.RankOne.homMk_eq_of_fibre_zero`: parallel edges over `[0]` are homotopic;
* `LanglandsTheory.RankOne.nonempty_iso_of_source_edge`: the lift.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat

noncomputable section

namespace LanglandsTheory.RankOne

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- Parallel edges of the fibre over `[0]` of a monoidal infinity-category are homotopic. -/
theorem homMk_eq_of_fibre_zero (hq : IsDeltaMonoidal 1 q)
    {x y : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌} (e e' : Edge x y) :
    HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated := by
  obtain ⟨F, -, hE⟩ := hq.segal fun _ => ⦋0⦌
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  have := hq.isCoCartesianFibration.1
  have := quasicategory_fibre q (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  have := quasicategory_fibre q (NDelta.corolla.{u} 1)
  exact Operators.homMk_eq_of_isEquivalence hE isEmptyElim

/-- An edge over a degenerate edge, in the fibre. -/
def fibreEdge {X S : SSet.{u}} {r : X ⟶ S} {s : S _⦋0⦌} {x y : (fibre r s : SSet.{u}) _⦋0⦌}
    (e : Edge x.1 y.1) (h : r.app _ e.edge = S.σ 0 s) : Edge x y :=
  Edge.mk ⟨e.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) h⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)

/-- A coCartesian edge over the corolla between the marked sources of two objects of `LB^⊗` over
the empty family is the marked source of an edge over the empty family between them. -/
theorem exists_edge_source_eq (hq : IsCoCartesianFibration q)
    {x x' : (selfTensored q : SSet.{u}) _⦋0⦌}
    (hx : (selfTensored.toBase q).app _ x = NDelta.pt fun _ => ⦋0⦌)
    (hx' : (selfTensored.toBase q).app _ x' = NDelta.pt fun _ => ⦋0⦌)
    (e : Edge ((selfTensored.source q).app _ x) ((selfTensored.source q).app _ x'))
    (he : q.app _ e.edge = (NDelta.{u} 1).σ 0 (NDelta.corolla 1)) :
    ∃ η : Edge x x', (selfTensored.source q).app _ η.edge = e.edge ∧
      (selfTensored.toBase q).app _ η.edge = (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋0⦌) := by
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  obtain ⟨σ, hσ₀, hσ₁⟩ := exists_boundary_one x x'
  have hend : ∀ i : Fin 2, (boundary.ι.{u} i ≫ σ) = SSet.yonedaEquiv.symm (![x', x] i) := fun i => by
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply,
      boundary_ι_app_vertex]
    fin_cases i
    · exact hσ₁
    · exact hσ₀
  obtain ⟨σ', hσ', hτ', hs'⟩ := selfTensored.exists_extension hq ∂Δ[1].ι σ (SSet.const s)
    (SSet.yonedaEquiv.symm e.edge)
    (boundary.hom_ext fun i => by
      rw [← Category.assoc, hend, SSet.yonedaEquiv_symm_comp, ← Category.assoc, boundary.ι_ι,
        comp_const]
      refine SSet.yonedaEquiv.injective ?_
      rw [Equiv.apply_symm_apply]
      fin_cases i
      · exact hx'.trans (by simp [s, SSet.const, yonedaEquiv_zero])
      · exact hx.trans (by simp [s, SSet.const, yonedaEquiv_zero]))
    (by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, he, const_comp]
      rw [show NDelta.addMarked.{u}.app _ s = NDelta.corolla 1 from nerveMap_app_mk₀ _ _]
      rfl)
    (boundary.hom_ext fun i => by
      rw [← Category.assoc, boundary.ι_ι, ← Category.assoc, hend, SSet.yonedaEquiv_symm_comp,
        stdSimplex.δ_comp_yonedaEquiv_symm]
      fin_cases i
      · exact congrArg _ e.tgt_eq
      · exact congrArg _ e.src_eq)
  have hv : ∀ i : Fin 2, (selfTensored q : SSet.{u}).δ i (SSet.yonedaEquiv σ') = ![x', x] i :=
    fun i => by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← boundary.ι_ι,
        Category.assoc, hσ', hend]
  exact ⟨Edge.mk (SSet.yonedaEquiv σ') (hv 1) (hv 0),
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hs')).trans
      (Equiv.apply_symm_apply _ _),
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hτ')).trans rfl⟩

/-- Any edge over the empty family between the images of two objects of `LB^⊗` is the image of an
edge between them with coCartesian marked source, given one coCartesian edge between their marked
sources. -/
theorem exists_edge_toOperad_eq (hq : IsDeltaMonoidal 1 q)
    {x x' : (selfTensored q : SSet.{u}) _⦋0⦌} (η : Edge x x')
    (hη : IsCoCartesianEdge q ((selfTensored.source q).app _ η.edge))
    (hη₂ : (selfTensored.toBase q).app _ η.edge = (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋0⦌))
    (hx : (selfTensored.toBase q).app _ x = NDelta.pt fun _ => ⦋0⦌)
    (hx' : (selfTensored.toBase q).app _ x' = NDelta.pt fun _ => ⦋0⦌)
    (e₁ : Edge ((selfTensored.toOperad q).app _ x) ((selfTensored.toOperad q).app _ x'))
    (he₁ : q.app _ e₁.edge = (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋0⦌)) :
    ∃ k : Edge x x', (selfTensored.toOperad q).app _ k.edge = e₁.edge ∧
      IsCoCartesianEdge q ((selfTensored.source q).app _ k.edge) := by
  have hB := hq.isCoCartesianFibration
  have := hB.1
  have : Quasicategory (NDelta.{u} 1) := quasicategory_nDelta_one
  have : Quasicategory B := quasicategory_of_innerFibration q
  have := quasicategory_fibre q (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  let x₀ : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌ :=
    ⟨(selfTensored.toOperad q).app _ x, (vertex_mem_fibre_iff _ _ _).2 hx⟩
  let x₁ : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌ :=
    ⟨(selfTensored.toOperad q).app _ x', (vertex_mem_fibre_iff _ _ _).2 hx'⟩
  let e₂ : Edge x₀.1 x₁.1 := η.map (selfTensored.toOperad q)
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (fibreEdge (x := x₀) (y := x₁) e₂ hη₂)
    (Edge.id x₁) (fibreEdge (x := x₀) (y := x₁) e₁ he₁)).2
    (((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _)).trans (homMk_eq_of_fibre_zero hq _ _))
  have : InnerFibration (selfTensored.toOperad q) := selfTensored.innerFibration_toOperad
  obtain ⟨k, hk, ⟨d⟩⟩ := exists_compStruct_over (q := selfTensored.toOperad q) η (Edge.id x')
    (h := e₁) (Edge.CompStruct.mk c.simplex.1 ((congrArg Subtype.val c.d₂).trans rfl)
      ((congrArg Subtype.val c.d₀).trans (σ_naturality_apply _ 0 _).symm)
      (congrArg Subtype.val c.d₁))
  refine ⟨k, hk, ?_⟩
  rw [show (selfTensored.source q).app _ k.edge = B.δ 1 (d.map (selfTensored.source q)).simplex
    from (d.map (selfTensored.source q)).d₁.symm]
  refine IsCoCartesianEdge.long_of_triangle hB.1 _ ?_ ?_
  · rw [(d.map (selfTensored.source q)).d₂]
    exact hη
  · rw [(d.map (selfTensored.source q)).d₀, Edge.map_id]
    exact isCoCartesianEdge_σ hB.1 _

/-- Two vertices of `B`, as tensored over `A`, with equal components are equal. -/
theorem vertex_ext {z z' : (leftModuleOfFunctor q f) _⦋0⦌}
    (h₁ : (leftModuleOfFunctor.toAlgebra q f).app _ z = (leftModuleOfFunctor.toAlgebra q f).app _ z')
    (h₂ : (pullback.snd f (selfTensored.toOperad q)).app _ z =
      (pullback.snd f (selfTensored.toOperad q)).app _ z') : z = z' :=
  SSet.yonedaEquiv.symm.injective (pullback.hom_ext
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]; exact congrArg _ h₁)
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]; exact congrArg _ h₂))

/-- **The marked source detects isomorphism classes** over the empty family: a coCartesian edge
over the corolla between the marked sources of two objects makes them isomorphic. -/
theorem nonempty_iso_of_source_edge (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f)
    {b b' : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) _⦋0⦌}
    (e : Edge ((leftModuleOfFunctor.source q f).app _ b.1)
      ((leftModuleOfFunctor.source q f).app _ b'.1))
    (he : q.app _ e.edge = (NDelta.{u} 1).σ 0 (NDelta.corolla 1))
    (hec : IsCoCartesianEdge q e.edge) :
    Nonempty (hoObj b ≅ hoObj b') := by
  have hA := hp.isCoCartesianFibration
  have hB := hq.isCoCartesianFibration
  let r := leftModuleOfFunctor.toAlgebra q f
  let t : leftModuleOfFunctor q f ⟶ (selfTensored q : SSet.{u}) :=
    pullback.snd f (selfTensored.toOperad q)
  have hb : ∀ c : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌,
      p.app _ (r.app _ c.1) = NDelta.pt fun _ => ⦋0⦌ := fun c => (vertex_mem_fibre_iff _ _ _).1 c.2
  have hop : ∀ z, (selfTensored.toOperad q).app (op ⦋0⦌) (t.app _ z) = f.app _ (r.app _ z) :=
    fun z => ((NatTrans.comp_app_apply _ _ _ _).symm.trans
      (congrArg (fun φ : leftModuleOfFunctor q f ⟶ B => φ.app _ z)
        pullback.condition.symm)).trans (NatTrans.comp_app_apply _ _ _ _)
  have hqf : ∀ {Δ : SimplexCategoryᵒᵖ} (a : A.obj Δ), q.app Δ (f.app Δ a) = p.app Δ a := fun a =>
    congrArg (fun φ : A ⟶ NDelta.{u} 1 => φ.app _ a) hf.1
  have htb : ∀ c : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌,
      (selfTensored.toBase q).app _ (t.app _ c.1) = NDelta.pt fun _ => ⦋0⦌ := fun c =>
    ((NatTrans.comp_app_apply _ _ _ _).trans
      (congrArg (q.app _) (hop c.1))).trans ((hqf _).trans (hb c))
  obtain ⟨η, hη₁, hη₂⟩ := exists_edge_source_eq hB (htb b) (htb b')
    (Edge.mk e.edge e.src_eq e.tgt_eq) he
  obtain ⟨α, hα⟩ := hp.exists_edge_fibre_zero ⟨r.app _ b.1, (vertex_mem_fibre_iff _ _ _).2 (hb b)⟩
    ⟨r.app _ b'.1, (vertex_mem_fibre_iff _ _ _).2 (hb b')⟩
  let α' : Edge (r.app _ b.1) (r.app _ b'.1) := α.map (fibre p _).ι
  have hα' : p.app _ α'.edge = (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋0⦌) :=
    congrArg (fun φ => φ.app (op ⦋1⦌) α.edge) (fibre_ι_comp p _)
  obtain ⟨k, hk, hkc⟩ := exists_edge_toOperad_eq hq η
    ((congrArg (IsCoCartesianEdge q) hη₁).mpr hec) hη₂ (htb b) (htb b')
    (Edge.mk (f.app _ α'.edge)
      ((δ_naturality_apply f 1 α'.edge).symm.trans
        ((congrArg (f.app _) α'.src_eq).trans (hop b.1).symm))
      ((δ_naturality_apply f 0 α'.edge).symm.trans
        ((congrArg (f.app _) α'.tgt_eq).trans (hop b'.1).symm)))
    ((hqf _).trans hα')
  obtain ⟨m, hm₁, hm₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback f (selfTensored.toOperad q)) (Δ := op ⦋1⦌) α'.edge k.edge hk.symm
  let E : Edge b.1 b'.1 := Edge.mk m
    (vertex_ext ((δ_naturality_apply r 1 m).trans ((congrArg (A.δ 1) hm₁).trans α'.src_eq))
      ((δ_naturality_apply t 1 m).trans ((congrArg _ hm₂).trans k.src_eq)))
    (vertex_ext ((δ_naturality_apply r 0 m).trans ((congrArg (A.δ 0) hm₁).trans α'.tgt_eq))
      ((δ_naturality_apply t 0 m).trans ((congrArg _ hm₂).trans k.tgt_eq)))
  have hE : (r ≫ p).app _ E.edge = (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋0⦌) :=
    ((NatTrans.comp_app_apply _ _ _ _).trans (congrArg (p.app _) hm₁)).trans hα'
  have hαc : IsCoCartesianEdge p α'.edge :=
    Straightening.isCoCartesianEdge_of_vertical_invertible hA α' (hα.map _) hα'
  have hsrc : (leftModuleOfFunctor.source q f).app _ m = (selfTensored.source q).app _ k.edge := by
    rw [leftModuleOfFunctor.source, NatTrans.comp_app_apply]
    exact congrArg ((selfTensored.source q).app _) hm₂
  have hEc : IsCoCartesianEdge (r ≫ p) E.edge :=
    leftModuleOfFunctor.isCoCartesianEdge_of_components (e := m) hB
      ((congrArg (IsCoCartesianEdge p) hm₁).mpr hαc)
      ((congrArg (IsCoCartesianEdge q) hsrc).mpr hkc)
  let E' := fibreEdge (r := r ≫ p) (x := b) (y := b') E hE
  have := (hf.isCoCartesianFibration_module hA hB).1
  have := quasicategory_fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  have hi := Straightening.isInvertibleEdge_fibre (hf.isCoCartesianFibration_module hA hB) E'.edge
    hEc
  have := (isInvertibleEdge_iff_isIso_class E').1
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' E'.edge) rfl hi)
  exact ⟨@asIso _ _ _ _ _ this⟩

end LanglandsTheory.RankOne

end
