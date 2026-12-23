import Canon.InfinityCat.LeftTensored
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.LinearPrecomposition
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues

/-!
# Invertibility of transformations of linear functors

A transformation over `A` between linear functors of tensored infinity-categories is invertible as
soon as its components at the underlying infinity-category, the fibre over `[0]`, are: an object
over `[n]` has a coCartesian edge to its marked entry, both functors keep it coCartesian, and the
Segal equivalence of the target reflects invertibility (Lurie, *Higher algebra*, 4.2.2.15).

## Main results

* `InfinityCat.IsLeftTensored.isInvertibleEdge_of_square`: invertibility is detected on the
  marked entry.
* `InfinityCat.isInvertibleTransformation_of_underlying`: the criterion for transformations.
* `InfinityCat.isInvertibleEdge_linearFunctorsOn_of_underlying`: the criterion for morphisms of
  the infinity-categories of linear functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component isInvertibleTransformation_iff)

namespace InfinityCat

/-- Every object of `N(Δᵒᵖ)` is some `[n]`. -/
theorem NDelta.exists_pt_eq (v : (NDelta.{u} 1) _⦋0⦌) :
    ∃ n : ℕ, NDelta.pt (fun _ : Fin 1 => ⦋n⦌) = v := by
  refine ⟨(((nerveEquiv v).unop.shape) 0).len, nerveEquiv.injective ?_⟩
  rw [NDelta.pt, Equiv.apply_symm_apply]
  refine congrArg op (congrArg DeltaN.of (funext fun i => ?_))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

variable {A M E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {s : E ⟶ A}

/-- In a left-tensored infinity-category an edge over a degenerate edge of `A` is invertible if it
completes a square of coCartesian edges to the marked entries with an invertible edge. -/
theorem IsLeftTensored.isInvertibleEdge_of_square (hE : IsLeftTensored p s) {n : ℕ}
    {a a' b b' : E _⦋0⦌} {l : Edge a a'} {e : Edge a b} {e' : Edge a' b'} {t : Edge b b'}
    {α : A _⦋0⦌} (hl : s.app _ l.edge = A.σ 0 α)
    (hα : p.app _ α = NDelta.pt fun _ => ⦋n⦌)
    (he : IsCoCartesianEdge (s ≫ p) e.edge) (he' : IsCoCartesianEdge (s ≫ p) e'.edge)
    (hpe : (s ≫ p).app _ e.edge = (NDelta.lastVertexEdge n).edge)
    (hpe' : (s ≫ p).app _ e'.edge = (NDelta.lastVertexEdge n).edge)
    (hpt : (s ≫ p).app _ t.edge = (NDelta 1).σ 0 (NDelta.pt fun _ => ⦋0⦌))
    (hsq : haveI := hE.isIsofibration.1
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk t.toTruncated =
        HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated)
    (ht : IsInvertibleEdge t) : IsInvertibleEdge l := by
  have := hE.isIsofibration.1
  have := hE.isCoCartesianFibration.1
  have := hE.isDeltaMonoidal.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p s : SSet.{u}) := quasicategory_fibre _ _
  let I : Fin 1 → SimplexCategory := fun _ => ⦋n⦌
  obtain ⟨F, ⟨H, ⟨hH, hHc⟩, H₀, H₁⟩, heq⟩ := hE.segal n
  have hql : (s ≫ p).app _ l.edge = (NDelta 1).σ 0 (NDelta.pt I) := by
    rw [NatTrans.comp_app_apply, hl, σ_naturality_apply, hα]
  let l₁ : (fibre (s ≫ p) (NDelta.pt I) : SSet.{u}) _⦋1⦌ :=
    ⟨l.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hql⟩
  let x : (fibre (s ≫ p) (NDelta.pt I) : SSet.{u}) _⦋0⦌ :=
    ⟨a, by rw [vertex_mem_fibre_iff, ← l.src_eq, δ_naturality_apply, hql]
           exact δ_comp_σ_succ_apply (0 : Fin 1) _⟩
  let y : (fibre (s ≫ p) (NDelta.pt I) : SSet.{u}) _⦋0⦌ :=
    ⟨a', by rw [vertex_mem_fibre_iff, ← l.tgt_eq, δ_naturality_apply, hql]
            exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _⟩
  let ε : Edge x y := Edge.mk l₁ (Subtype.ext l.src_eq) (Subtype.ext l.tgt_eq)
  have : Quasicategory (fibre p (NDelta.pt I) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory ((fibre p (NDelta.pt I) : SSet.{u}) ⊗ (tensoredUnderlying p s : SSet.{u})) :=
    heq.2.1
  have hF : IsInvertibleEdge (ε.map F) := by
    let q' : E ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := s ≫ p
    have : InnerFibration q' := hE.isCoCartesianFibration.1
    exact IsAssociatedFunctor.isInvertibleEdge_map (p := q') ⟨H, ⟨hH, hHc⟩, H₀, H₁⟩ ε (l := l)
      (r := t) he he' hpe hpe' rfl hpt hsq ((isInvertibleEdge_iff_edge t).1 ht)
  have hpair : IsInvertibleEdge
      (ε.map (lift (fibreMap s rfl (NDelta.pt I)) F)) := by
    refine IsInvertibleEdge.of_prod ?_ ?_
    · refine isInvertibleEdge_of_edge_eq
        (f := Edge.id ((fibreMap s rfl (NDelta.pt I)).app _ x)) ?_ (isInvertibleEdge_id _)
      refine Subtype.ext (Eq.trans ?_ hl.symm)
      change A.σ 0 (s.app _ a) = _
      rw [← l.src_eq, δ_naturality_apply, hl]
      exact congrArg (A.σ 0) (δ_comp_σ_succ_apply (0 : Fin 1) _)
    · exact isInvertibleEdge_of_edge_eq (f := ε.map F) rfl hF
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' l.edge) rfl ((isInvertibleEdge_iff_edge _).2
    (LocalizationExistence.isInvertibleEdge_app (fibre (s ≫ p) (NDelta.pt I)).ι
      ((isInvertibleEdge_iff_edge ε).1 (heq.isInvertibleEdge_of_map ε hpair))))

/-- A transformation over `A` between maps that keep coCartesian edges is invertible as soon as
its components at the objects over `[0]` are. -/
theorem isInvertibleTransformation_of_underlying (hE : IsLeftTensored p s)
    (hM : IsCoCartesianFibration (r ≫ p)) {F G : M ⟶ E} (hF : IsLinearFunctor p r s F)
    (hG : IsLinearFunctor p r s G) (h : M ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G)
    (hh : h ≫ s = fst M Δ[1] ≫ r)
    (h0 : ∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌,
      IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (SSet.const m.1) (𝟙 Δ[1]) ≫ h)))) :
    IsInvertibleTransformation h := by
  have := hE.isIsofibration.1
  have hover : ∀ k : M _⦋0⦌, s.app _ (component h h₀ h₁ k).edge = A.σ 0 (r.app _ k) := fun k => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hh, lift_fst_assoc, const_comp]
    exact const_app_one (A := (Δ[1] : SSet.{u})) (r.app _ k) (SSet.yonedaEquiv (𝟙 _))
  refine (isInvertibleTransformation_iff h h₀ h₁).2 fun x => ?_
  obtain ⟨n, hn⟩ := NDelta.exists_pt_eq ((r ≫ p).app _ x)
  obtain ⟨c, hc₁, hc, hcc⟩ := hM.2 x (NDelta.lastVertexEdge n).edge
    ((NDelta.lastVertexEdge n).src_eq.trans hn)
  let ec : Edge x (M.δ 0 c) := Edge.mk c hc₁ rfl
  have hm : M.δ 0 c ∈ (tensoredUnderlying p r).obj (op ⦋0⦌) := by
    rw [vertex_mem_fibre_iff, δ_naturality_apply, hc]
    exact (NDelta.lastVertexEdge n).tgt_eq
  have hFc : ∀ {K : M ⟶ E}, K ≫ s = r →
      (s ≫ p).app _ (K.app _ c) = (NDelta.lastVertexEdge n).edge := fun {K} hK => by
    rw [← NatTrans.comp_app_apply, ← Category.assoc, hK, hc]
  refine (isInvertibleEdge_iff_isIso_class _).1 (hE.isInvertibleEdge_of_square (n := n)
    (e := ec.map F) (e' := ec.map G) (t := component h h₀ h₁ (M.δ 0 c)) (hover x)
    ((NatTrans.comp_app_apply r p _ x).symm.trans hn.symm)
    (hF.2 c hcc) (hG.2 c hcc) (hFc hF.1) (hFc hG.1) ?_
    (homMk_component_square h h₀ h₁ ec).symm
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (h0 ⟨_, hm⟩)))
  rw [NatTrans.comp_app_apply, hover, σ_naturality_apply]
  exact congrArg _ ((vertex_mem_fibre_iff _ _ _).1 hm)

/-- An edge of a simplicial subset cut out by a set of vertices is invertible as soon as it is
invertible in the ambient simplicial subset. -/
theorem isInvertibleEdge_inf_fullSubcomplex {X : SSet.{u}} {B : X.Subcomplex}
    {P : Set (X _⦋0⦌)} (e : ((B ⊓ fullSubcomplex X P : X.Subcomplex) : SSet.{u}) _⦋1⦌)
    (h : IsInvertibleEdge (Edge.mk' (X := (B : SSet.{u})) ⟨e.1, e.2.1⟩)) :
    IsInvertibleEdge (Edge.mk' e) := by
  obtain ⟨g, l, ⟨cg⟩, ⟨cl⟩⟩ := h
  let g' : Edge (X.δ 0 e.1) (X.δ 1 e.1) :=
    Edge.mk g.edge.1 (congrArg Subtype.val g.src_eq) (congrArg Subtype.val g.tgt_eq)
  let l' : Edge (X.δ 0 e.1) (X.δ 1 e.1) :=
    Edge.mk l.edge.1 (congrArg Subtype.val l.src_eq) (congrArg Subtype.val l.tgt_eq)
  have hP : ∀ j : Fin 2, X.δ j e.1 ∈ P := fun j => e.2.2 _
  have h₀ : g.edge.1 ∈ (fullSubcomplex X P).obj _ := mem_fullSubcomplex_of_edge g' (hP 0) (hP 1)
  have h₁ : l.edge.1 ∈ (fullSubcomplex X P).obj _ := mem_fullSubcomplex_of_edge l' (hP 0) (hP 1)
  have key : ∀ {a b : X _⦋1⦌}, a = b → b ∈ (fullSubcomplex X P).obj (op ⦋1⦌) →
      a ∈ (fullSubcomplex X P).obj (op ⦋1⦌) := fun {a b} hab hb => hab ▸ hb
  exact ⟨Edge.mk ⟨g.edge.1, g.edge.2, h₀⟩ (Subtype.ext g'.src_eq) (Subtype.ext g'.tgt_eq),
    Edge.mk ⟨l.edge.1, l.edge.2, h₁⟩ (Subtype.ext l'.src_eq) (Subtype.ext l'.tgt_eq),
    ⟨Edge.CompStruct.mk ⟨cg.simplex.1, cg.simplex.2,
        CoherentNerve.mem_fullSubcomplex_of_δ_two_of_δ_zero P _
          (key (congrArg Subtype.val cg.d₂ :) e.2.2) (key (congrArg Subtype.val cg.d₀ :) h₀)⟩
      (Subtype.ext (congrArg Subtype.val cg.d₂ :)) (Subtype.ext (congrArg Subtype.val cg.d₀ :))
      (Subtype.ext (congrArg Subtype.val cg.d₁ :))⟩,
    ⟨Edge.CompStruct.mk ⟨cl.simplex.1, cl.simplex.2,
        CoherentNerve.mem_fullSubcomplex_of_δ_two_of_δ_zero P _
          (key (congrArg Subtype.val cl.d₂ :) h₁) (key (congrArg Subtype.val cl.d₀ :) e.2.2)⟩
      (Subtype.ext (congrArg Subtype.val cl.d₂ :)) (Subtype.ext (congrArg Subtype.val cl.d₀ :))
      (Subtype.ext (congrArg Subtype.val cl.d₁ :))⟩⟩

/-- A morphism of linear functors is invertible as soon as its components at the underlying
infinity-category are. -/
theorem isInvertibleEdge_linearFunctorsOn_of_underlying [InnerFibration s]
    (hE : IsLeftTensored p s) (hM : IsCoCartesianFibration (r ≫ p)) {P : (M ⟶ E) → Prop}
    {x y : (linearFunctorsOn p r s P : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (h0 : ∀ m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌, IsInvertibleEdge (Edge.mk'
      (yonedaEquiv (lift (SSet.const m.1) (𝟙 Δ[1]) ≫
        MonoidalClosed.uncurry (yonedaEquiv.symm e.edge ≫ (linearFunctorsOn p r s P).ι))))) :
    IsInvertibleEdge e := by
  have := hE.isIsofibration.1
  let g : Δ[1] ⟶ (linearFunctorsOn p r s P : SSet.{u}) := yonedaEquiv.symm e.edge
  let h : M ⊗ Δ[1] ⟶ E := MonoidalClosed.uncurry (g ≫ (linearFunctorsOn p r s P).ι)
  have hle : linearFunctorsOn p r s P ≤ sections s r := inf_le_left.trans inf_le_left
  have hh : h ≫ s = fst M Δ[1] ≫ r := uncurry_sections_comp (g ≫ Subcomplex.homOfLE hle)
  have hend : ∀ i : Fin 2, IsLinearFunctor p r s
      (lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h) := fun i => by
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    exact (linearFunctorsOn_vertex (g.app _ (stdSimplex.obj₀Equiv.symm i))).1
  have hinv : IsInvertibleTransformation h :=
    isInvertibleTransformation_of_underlying hE hM (hend 0) (hend 1) h rfl rfl hh h0
  have hcur := hinv.isInvertibleEdge_curry
  have hval : yonedaEquiv (MonoidalClosed.curry h) = e.edge.1 := by
    rw [show MonoidalClosed.curry h = g ≫ (linearFunctorsOn p r s P).ι from
      MonoidalClosed.curry_uncurry _, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [hval] at hcur
  obtain ⟨I⟩ := hcur
  have hf : IsInvertibleEdge (Edge.mk' (X := (ihom M).obj E) e.edge.1) :=
    isInvertibleEdge_of_edge_eq rfl ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  have hover : ((ihom M).map s).app _ (Edge.mk' (X := (ihom M).obj E) e.edge.1).edge =
      ((ihom M).obj A).σ 0 (homVertexEquiv M A r) := by
    refine (congrArg (fun φ : (sections s r : SSet.{u}) ⟶ _ => φ.app (op ⦋1⦌) ⟨e.edge.1,
      hle _ e.edge.2⟩) (fibre_ι_comp ((ihom M).map s) (homVertexEquiv M A r))).trans ?_
    exact const_app_one (A := (sections s r : SSet.{u})) _ _
  obtain ⟨e₁, he₁, hi₁⟩ := exists_invertible_fibre_edge hf hover
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    (isInvertibleEdge_inf_fullSubcomplex e.edge ?_)
  refine isInvertibleEdge_inf_fullSubcomplex
    (⟨e.edge.1, e.edge.2.1⟩ : (linearFunctors p r s : SSet.{u}) _⦋1⦌) ?_
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e₁) (Subtype.ext he₁) hi₁

end InfinityCat
