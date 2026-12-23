/-
Vertices of left fibrations up to paths in the fibres.
-/
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.DiagonalEquivalence
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LeftFibrationTransport
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.InfinityCat.UniversalMapFactor

/-!
# Vertices of left fibrations up to paths in the fibres

Two vertices of a left fibration over the same vertex of the base are equivalent over it when
their constant maps are. The targets of two edges with the same source over the same edge are
equivalent, two maps over the base that are equivalent on a vertex whose inclusion is left
anodyne are equivalent, and a map from a simplicial set with one vertex is equivalent to one with
any value equivalent to its own at the vertex.

## Main results

* `SSet.leftFibrations.areNaturallyEquivalentOver_of_edges`
* `SSet.leftFibrations.areNaturallyEquivalentOver_of_vertex`
* `InfinityCat.pathFibreProduct.exists_comp_of_diagonal_of_edge`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat (AreNaturallyEquivalentOver)
open InfinityCat.CatTransfer

noncomputable section

namespace SSet

/-- The inclusion of a vertex is a monomorphism. -/
theorem mono_const_vertex {K : SSet.{u}} (v : K _⦋0⦌) :
    Mono (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) := by
  have : ∀ m, Mono ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ K).app m) := fun m =>
    (mono_iff_injective _).2
      fun a a' _ => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact NatTrans.mono_of_mono_app _

namespace leftFibrations

variable {X B : SSet.{u}} [Quasicategory B] {q : X ⟶ B}

/-- The targets of two edges with the same source over the same edge of the base are equivalent
over it. -/
theorem areNaturallyEquivalentOver_of_edges (hq : leftFibrations q) {x y₁ y₂ : X _⦋0⦌}
    (e₁ : Edge x y₁) (e₂ : Edge x y₂) (h : q.app _ e₁.edge = q.app _ e₂.edge) :
    AreNaturallyEquivalentOver q (SSet.const y₁ : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const y₂) := by
  let H {y : X _⦋0⦌} (e : Edge x y) : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    snd _ _ ≫ SSet.yonedaEquiv.symm e.edge
  have h₁ : ∀ {y} (e : Edge x y), ι₁ ≫ H e = SSet.const y := fun {y} e => by
    rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, e.tgt_eq, (Equiv.eq_symm_apply _).2
      (yonedaEquiv_const y)]
  obtain ⟨γ, hs, ht⟩ := hq.exists_verticalPath_of_start (H e₁) (H e₂)
    (by
      simp only [H, Category.assoc, SSet.yonedaEquiv_symm_comp]
      exact congrArg (fun e => snd _ _ ≫ SSet.yonedaEquiv.symm e) h)
    (by rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, InfinityCat.ι₀_snd_yonedaEquiv_symm, e₁.src_eq,
      e₂.src_eq])
  rw [h₁] at hs ht
  refine areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (SSet.const y₁ ≫ q))
    (Q := Over.mk q) hq (γ ▷ Δ[1] ≫ VerticalPath.ev q) ?_ ?_ ?_
  · exact (VerticalPath.comp_source q γ).symm.trans hs
  · exact (VerticalPath.comp_target q γ).symm.trans ht
  · change (γ ▷ Δ[1] ≫ VerticalPath.ev q) ≫ q = fst _ _ ≫ SSet.const y₁ ≫ q
    rw [Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc,
      ← VerticalPath.source_comp, reassoc_of% hs]

omit [Quasicategory B] in
/-- An edge joins two vertices equivalent over the base. -/
theorem exists_edge_of_equivalent {x y : X _⦋0⦌}
    (h : AreNaturallyEquivalentOver q (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const y)) :
    ∃ e : Edge x y, q.app _ e.edge = B.σ 0 (q.app _ x) := by
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let E : X _⦋1⦌ := yonedaEquiv (lift (SSet.const o) (𝟙 Δ[1]) ≫ H)
  refine ⟨Edge.mk E ?_ ?_, ?_⟩
  · refine (InfinityCat.δ_one_component H o).trans ?_
    rw [h₀]
    exact InfinityCat.const_app_vertex _ _
  · refine (InfinityCat.δ_zero_component H o).trans ?_
    rw [h₁]
    exact InfinityCat.const_app_vertex _ _
  · refine (InfinityCat.app_component_eq hH o).trans (congrArg (B.σ 0) ?_)
    exact congrArg (q.app _) (InfinityCat.const_app_vertex _ _)

/-- Maps over the base that are equivalent at a vertex with left anodyne inclusion are
equivalent. -/
theorem areNaturallyEquivalentOver_of_vertex (hq : leftFibrations q) {K : SSet.{u}} (v : K _⦋0⦌)
    (hv : leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K)) {F G : K ⟶ X}
    (hFG : F ≫ q = G ≫ q)
    (h : AreNaturallyEquivalentOver q (SSet.const (F.app _ v) : (Δ[0] : SSet.{u}) ⟶ X)
      (SSet.const (G.app _ v))) :
    AreNaturallyEquivalentOver q F G := by
  have := mono_const_vertex v
  obtain ⟨-, u, h₀, h₁, hu, -⟩ := h
  let p : Over B := Over.mk (F ≫ q)
  obtain ⟨L, hL, hLu, hL₀⟩ := hq.exists_homotopy_lift (SSet.const v) (fst K Δ[1] ≫ F ≫ q) u F
    (by rw [hu, whiskerRight_fst_assoc, SSet.const_comp, ← Category.assoc (SSet.const v),
      SSet.const_comp, SSet.const_comp])
    (by rw [ι₀_fst_assoc]) (by rw [h₀, SSet.const_comp])
  obtain ⟨H, hH₀, hH₁, hH, -⟩ := hq.exists_homotopy_of_leftAnodyne _ hv (ι₁ ≫ L) G
    (by rw [← ι₁_comp_assoc, hLu, h₁, SSet.const_comp])
    (by rw [Category.assoc, hL, ι₁_fst_assoc, hFG])
  refine areNaturallyEquivalentOver_trans (isCoCartesianFibration hq)
    (areNaturallyEquivalentOver_of_overHomotopy (T := p) (Q := Over.mk q) hq L hL₀ rfl hL)
    (areNaturallyEquivalentOver_of_overHomotopy (T := p) (Q := Over.mk q) hq H hH₀ hH₁ ?_)
  refine hH.trans ?_
  rw [Category.assoc, hL, ι₁_fst_assoc]
  rfl

/-- A map from a simplicial set is equivalent over the base to one with a prescribed equivalent
value at a vertex. -/
theorem exists_app_eq (hq : leftFibrations q) {K : SSet.{u}} (v : K _⦋0⦌) (F : K ⟶ X)
    {y : X _⦋0⦌}
    (h : AreNaturallyEquivalentOver q (SSet.const (F.app _ v) : (Δ[0] : SSet.{u}) ⟶ X)
      (SSet.const y)) :
    ∃ G : K ⟶ X, G ≫ q = F ≫ q ∧ G.app _ v = y ∧ AreNaturallyEquivalentOver q F G := by
  have := mono_const_vertex v
  obtain ⟨-, u, h₀, h₁, hu, -⟩ := h
  obtain ⟨L, hL, hLu, hL₀⟩ := hq.exists_homotopy_lift (SSet.const v) (fst K Δ[1] ≫ F ≫ q) u F
    (by rw [hu, whiskerRight_fst_assoc, SSet.const_comp, ← Category.assoc (SSet.const v),
      SSet.const_comp, SSet.const_comp])
    (by rw [ι₀_fst_assoc]) (by rw [h₀, SSet.const_comp])
  refine ⟨ι₁ ≫ L, by rw [Category.assoc, hL, ι₁_fst_assoc], ?_,
    areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (F ≫ q)) (Q := Over.mk q) hq L hL₀
      rfl hL⟩
  have hv : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ≫ ι₁ ≫ L = SSet.const y := by
    rw [← ι₁_comp_assoc, hLu, h₁]
  have := congrArg yonedaEquiv hv
  rwa [SSet.const_comp, yonedaEquiv_const, yonedaEquiv_const] at this

/-- The targets of two edges over the same edge of the base with equivalent sources are
equivalent over it. -/
theorem areNaturallyEquivalentOver_of_edges_of_equivalent (hq : leftFibrations q)
    {x₁ x₂ y₁ y₂ : X _⦋0⦌} (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂)
    (h : q.app _ e₁.edge = q.app _ e₂.edge)
    (hx : AreNaturallyEquivalentOver q (SSet.const x₁ : (Δ[0] : SSet.{u}) ⟶ X)
      (SSet.const x₂)) :
    AreNaturallyEquivalentOver q (SSet.const y₁ : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const y₂) := by
  let F : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e₁.edge
  have h₀ : F.app _ (stdSimplex.obj₀Equiv.symm 0) = x₁ :=
    (InfinityCat.yonedaEquiv_symm_app_zero _).trans e₁.src_eq
  have h₁ : F.app _ (stdSimplex.obj₀Equiv.symm 1) = y₁ :=
    (InfinityCat.yonedaEquiv_symm_app_one _).trans e₁.tgt_eq
  obtain ⟨G, hG, hG₀, hFG⟩ := hq.exists_app_eq (stdSimplex.obj₀Equiv.symm 0) F (h₀.symm ▸ hx)
  let e' : Edge x₂ (G.app _ (stdSimplex.obj₀Equiv.symm 1)) := Edge.mk (SSet.yonedaEquiv G)
    (((InfinityCat.yonedaEquiv_symm_app_zero _).symm.trans
      (by rw [Equiv.symm_apply_apply])).trans hG₀)
    ((InfinityCat.yonedaEquiv_symm_app_one _).symm.trans (by rw [Equiv.symm_apply_apply]))
  have he : q.app _ e'.edge = q.app _ e₁.edge := by
    refine (SSet.yonedaEquiv_comp G q).symm.trans ?_
    rw [hG, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hy := areNaturallyEquivalentOver_comp_left
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) hFG
  rw [SSet.const_comp, SSet.const_comp, h₁] at hy
  exact areNaturallyEquivalentOver_trans (isCoCartesianFibration hq) hy
    (hq.areNaturallyEquivalentOver_of_edges e' e₂ (he.trans h))

end leftFibrations

end SSet

namespace InfinityCat.pathFibreProduct

open SSet

/-- If the diagonal of `z` is an equivalence over the base, a map from a simplicial set with one
vertex factors through `z` up to equivalence as soon as an edge leads from the image of a point to
the value at the vertex. -/
theorem exists_comp_of_diagonal_of_edge {B : SSet.{u}} [Quasicategory B] {U V T : Over B}
    {z : U ⟶ V} (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)
    (hd : IsEquivalenceOver U.hom (pathFibreProduct z z).hom (lift (𝟙 U) (𝟙 U) rfl).left)
    (φ : T ⟶ V) (t : T.left _⦋0⦌) (ht : ∀ t', t' = t) {x : U.left _⦋0⦌}
    (e : SSet.Edge (z.left.app _ x) (φ.left.app _ t)) :
    ∃ ψ : T ⟶ U, AreNaturallyEquivalentOver V.hom (ψ ≫ z).left φ.left := by
  obtain ⟨L, hL, hL₀⟩ := hU.exists_homotopy_lift₀
    (SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Δ[1] ≫
      yonedaEquiv.symm (V.hom.app _ e.edge)) (SSet.const x) (by
      rw [ι₀_snd_yonedaEquiv_symm, SSet.const_comp, ← δ_naturality_apply, e.src_eq]
      exact congrArg SSet.const (congrArg (fun f => f.app _ x) (Over.w z).symm))
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let E : U.left _⦋1⦌ := yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const o) (𝟙 Δ[1]) ≫ L)
  have hE : U.hom.app _ E = V.hom.app _ e.edge := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hL, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  have hE₀ : U.left.δ 1 E = x := by
    refine (δ_one_component L o).trans ?_
    rw [hL₀]
    exact InfinityCat.const_app_vertex _ _
  let e' : SSet.Edge (z.left.app _ x) (z.left.app _ (U.left.δ 0 E)) :=
    ((SSet.Edge.mk E hE₀ rfl : SSet.Edge x (U.left.δ 0 E))).map z.left
  have hv : AreNaturallyEquivalentOver V.hom
      (SSet.const (φ.left.app _ t) : (Δ[0] : SSet.{u}) ⟶ V.left)
      (SSet.const (z.left.app _ (U.left.δ 0 E))) :=
    hV.areNaturallyEquivalentOver_of_edges e e'
      (hE.symm.trans (congrArg (fun f => f.app _ E) (Over.w z).symm))
  obtain ⟨G, hG, hGt, hφG⟩ := hV.exists_app_eq t φ.left hv
  obtain ⟨ψ, hψ⟩ := exists_comp_areNaturallyEquivalentOver_of_diagonal hU hV hd
    (Over.homMk G (hG.trans (Over.w φ)) : T ⟶ V)
    (fun t' => ⟨U.left.δ 0 E, by rw [ht t']; exact hGt.symm⟩)
  exact ⟨ψ, CatTransfer.areNaturallyEquivalentOver_trans (leftFibrations.isCoCartesianFibration hV)
    hψ (CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hV)
      hφG)⟩

end InfinityCat.pathFibreProduct

end
