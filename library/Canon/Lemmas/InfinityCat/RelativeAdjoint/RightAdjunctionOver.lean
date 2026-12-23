import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightAdjunction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalBaseChange
import Canon.Lemmas.InfinityCat.SectionPrecomposition
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Adjunctions over a base from right adjoints on the fibres

Let `F : M ⟶ N` be a map over `B` of coCartesian fibrations over `S` that preserves coCartesian
edges and suppose that it has a right adjoint on each fibre over `S` whose counit has invertible
images in `B`.  Then the counits can be moved to arrows over degenerate edges of `B`, which are
final, so that `F` has a right adjoint relative to `B` (Lurie, *Higher algebra*, Propositions
7.3.2.5 and 7.3.2.6).

## Main results

* `InfinityCat.exists_adjunction_isOver_of_fibres`: the adjunction over `B`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)

namespace InfinityCat

namespace vertArrows

variable {M N B S : SSet.{u}} {r : N ⟶ B} {ρ : B ⟶ S} {F : M ⟶ N}

/-- An arrow over a degenerate edge of `B` that is final over `B` among the arrows out of values
of `F`, for each object: the counit of the fibre, moved along a lift of its image in `B`. -/
theorem exists_final_vertex [Quasicategory B] [Quasicategory S] [InnerFibration r]
    (hm : InfinityCat.IsIsofibration (F ≫ r)) (hq : IsCoCartesianFibration (r ≫ ρ))
    (hp : IsCoCartesianFibration (F ≫ r ≫ ρ))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ r ≫ ρ) e → IsCoCartesianEdge (r ≫ ρ) (F.app _ e))
    (n : N _⦋0⦌) [Quasicategory (fibre (F ≫ r ≫ ρ) ((r ≫ ρ).app _ n) : SSet.{u})]
    [Quasicategory (fibre (r ≫ ρ) ((r ≫ ρ).app _ n) : SSet.{u})]
    {G : (⟨(fibre (r ≫ ρ) ((r ≫ ρ).app _ n) : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨(fibre (F ≫ r ≫ ρ) ((r ≫ ρ).app _ n) : SSet.{u}), inferInstance⟩}
    (adj : Adjunction (ObjectProperty.homMk (fibreMap F rfl ((r ≫ ρ).app _ n))) G)
    (hinv : ∀ y, IsInvertibleEdge
      (((component adj.counit adj.ι₀_counit adj.ι₁_counit y).map (fibre _ _).ι).map r)) :
    ∃ z : (vertArrows r F (𝟙 N)) _⦋0⦌, (π₁ r F (𝟙 N)).app _ z = n ∧
      IsFinalOver (π₁ r F (𝟙 N)) z := by
  have := hq.1
  have := hp.1
  have := hm.2.2.1
  have : Quasicategory M := hm.1
  have : Quasicategory N := quasicategory_of_innerFibration r
  let s := (r ≫ ρ).app _ n
  let y : (fibre (r ≫ ρ) s : SSet.{u}) _⦋0⦌ := ⟨n, mem_fibre_of_app_eq (𝟙 _) (by simp [s])⟩
  let x := G.hom.app _ y
  let a : Edge ((fibreMap F rfl _).app _ x) y :=
    component adj.counit adj.ι₀_counit adj.ι₁_counit y
  let b : Edge ((F ≫ r).app _ x.1) (r.app _ n) :=
    Edge.mk (r.app _ a.edge.1) ((a.map (fibre _ _).ι).map r).src_eq
      ((a.map (fibre _ _).ι).map r).tgt_eq
  have hb : ρ.app _ b.edge = S.σ 0 s := by
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 a.edge.2
    exact hf.symm.trans
      (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => S.map r.op _) (Subsingleton.elim _ _))
  -- move the source along a lift of the image in `B`
  obtain ⟨x', f, ⟨J⟩, hf⟩ := hm.2.2.2 x.1 (r.app _ n) b
    (isInvertibleEdge_of_edge_eq (f' := b) rfl (hinv y)).nonempty_invStruct
  have hfs : (F ≫ r ≫ ρ).app _ f.edge = S.σ 0 s :=
    (congrArg (ρ.app _) hf).trans hb
  have hfi : IsInvertibleEdge f := (isInvertibleEdge_iff_edge f).2 ⟨J.ofEq rfl⟩
  obtain ⟨f₁, hf₁, hf₁i⟩ := exists_invertible_fibre_edge hfi hfs
  -- and the arrow along it
  obtain ⟨σ, hσ₂, hσ₁, hσr⟩ := (isCoCartesianEdge_of_isInvertibleEdge ‹InnerFibration r›
    (f.map F) ((isInvertibleEdge_iff_edge _).1 (hfi.map F))).exists_two_simplex (a.map (fibre _ _).ι).edge
    ((a.map (fibre _ _).ι).src_eq.trans (f.map F).src_eq.symm) (B.σ 1 b.edge)
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans hf.symm)
    (δ_comp_σ_self_apply (1 : Fin 2) _)
  let a' : Edge (F.app _ x') n := Edge.mk (N.δ 0 σ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
      ((congrArg _ hσ₂).trans (f.map F).tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans
      ((congrArg _ hσ₁).trans (a.map (fibre _ _).ι).tgt_eq))
  have ha' : r.app _ a'.edge = B.σ 0 (r.app _ n) :=
    (δ_naturality_apply r 0 σ).trans ((congrArg (B.δ 0) hσr).trans
      ((δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).trans
        (congrArg (B.σ 0) b.tgt_eq)))
  have hx' : (r.app _ (F.app _ x')) = r.app _ n := by
    rw [← a'.src_eq, δ_naturality_apply, ha']
    exact δ_comp_σ_succ_apply (0 : Fin 1) _
  obtain ⟨z, hz₀, hz₁, hza⟩ := exists_vertex (q := r) x' n a' (ha'.trans (by rw [hx']))
  refine ⟨z, hz₁, isFinalOver_of_toBase ρ ?_⟩
  have := innerFibration_π₁ (q := r ≫ ρ) (f₀ := F) (f₁ := 𝟙 N)
  let z' := (toBase (r := r) (f₀ := F) (f₁ := 𝟙 N) ρ).app _ z
  have hz₀' : (π₀ (r ≫ ρ) F (𝟙 N)).app _ z' = x' := by
    rw [← NatTrans.comp_app_apply, toBase_π₀, hz₀]
  have hz₁' : (π₁ (r ≫ ρ) F (𝟙 N)).app _ z' = n := by
    rw [← NatTrans.comp_app_apply, toBase_π₁, hz₁]
  have hza' : cylinderEdge (arrow (SSet.const (X := Δ[0]) z'))
      (stdSimplex.obj₀Equiv.symm 0) = a'.edge := by
    rw [← hza, ← SSet.const_comp, arrow_toBase]
  let x₁ : (fibre (F ≫ r ≫ ρ) s : SSet.{u}) _⦋0⦌ :=
    (fibre (F ≫ r ≫ ρ) s : SSet.{u}).δ 0 f₁
  have hx₁ : x₁.1 = x' := (congrArg (M.δ 0) hf₁).trans f.tgt_eq
  let e₁ : Edge x x₁ := Edge.mk f₁
    (Subtype.ext ((congrArg (M.δ 1) hf₁).trans f.src_eq)) rfl
  have hσs : (r ≫ ρ).app _ σ = S.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op s := by
    refine (congrArg (ρ.app _) hσr).trans ((σ_naturality_apply ρ 1 _).trans ?_)
    rw [hb]
    change (S.map (SimplexCategory.σ 1).op) ((S.map (SimplexCategory.σ 0).op) s) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun r : ⦋2⦌ ⟶ ⦋0⦌ => S.map r.op s) (Subsingleton.elim _ _)
  let σ₁ : (fibre (r ≫ ρ) s : SSet.{u}) _⦋2⦌ := ⟨σ, mem_fibre_of_app_eq _ hσs⟩
  let a₁ : Edge ((fibreMap F rfl s).app _ x₁) y :=
    Edge.mk ((fibre (r ≫ ρ) s : SSet.{u}).δ 0 σ₁)
      (Subtype.ext (a'.src_eq.trans (congrArg (F.app _) hx₁.symm))) (Subtype.ext a'.tgt_eq)
  have c : Edge.CompStruct (e₁.map (fibreMap F rfl s)) a₁ a :=
    Edge.CompStruct.mk σ₁ (Subtype.ext (hσ₂.trans (congrArg (F.app _) hf₁.symm))) rfl
      (Subtype.ext hσ₁)
  refine isFinalOver_of_isFibrewiseFinalOver
    (𝒵 := IsTransportEdge (IsCoCartesianEdge (F ≫ r ≫ ρ)) (IsCoCartesianEdge (r ≫ ρ)))
    (by
      rw [show π₁ (r ≫ ρ) F (𝟙 N) ≫ r ≫ ρ = π₀ (r ≫ ρ) F (𝟙 N) ≫ F ≫ r ≫ ρ by
        simpa using π₁_comp_eq (q := r ≫ ρ) (f₀ := F) (f₁ := 𝟙 N)]
      exact vertArrows.hasForwardTransport hp.hasForwardTransport
        (by rw [Category.id_comp]; exact hq.hasForwardTransport)
        hq.hasForwardTransport hF fun _ h => h)
    hq.hasForwardTransport
    (fun w => ⟨by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hp.1 _,
      by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hq.1 _⟩)
    (fun _ h => h.2)
    (isFibrewiseFinalOver_π₁ G.hom adj.unit adj.counit adj.ι₀_unit adj.ι₁_unit adj.ι₀_counit
      adj.ι₁_counit adj.left_triangle z' a₁ (hz₀'.trans hx₁.symm) hz₁' hza' ?_)
  -- the transpose is the inverse of the lift, by the triangle at the right adjoint
  obtain ⟨τ, τ₂, τ₀, τ₁⟩ := adj.right_triangle
  obtain ⟨t⟩ := MapEdge.nonempty_compStruct_component (a := G.hom ▷ Δ[1] ≫ adj.unit)
    (b := adj.counit ≫ G.hom) (c := fst _ _ ≫ G.hom)
    (a₀ := by rw [ι₀_comp_assoc, adj.ι₀_unit, Category.comp_id])
    (a₁ := by rw [ι₁_comp_assoc, adj.ι₁_unit])
    (b₀ := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G.hom) adj.ι₀_counit).trans (Category.assoc _ _ _)))
    (b₁ := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G.hom) adj.ι₁_counit).trans (Category.id_comp _)))
    (c₀ := by rw [ι₀_fst_assoc]) (c₁ := by rw [ι₁_fst_assoc]) τ₂ τ₀ τ₁ y
  have h₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩
  rw [MapEdge.component_fst] at h₁
  have h₂ := h₁.trans (HomotopyCategory.homMk_id _)
  have tri : HomotopyCategory.homMk (component adj.unit adj.ι₀_unit adj.ι₁_unit x).toTruncated ≫
      HomotopyCategory.homMk (a.map G.hom).toTruncated = 𝟙 _ := by
    refine Eq.trans ?_ h₂
    refine congrArg₂ (fun (p : Edge _ _) (q : Edge _ _) =>
      HomotopyCategory.homMk p.toTruncated ≫ HomotopyCategory.homMk q.toTruncated)
      (Edge.ext (congrArg SSet.yonedaEquiv ?_)) (Edge.ext ?_)
    · rw [lift_whiskerRight_assoc, SSet.const_comp]
    · exact (SSet.yonedaEquiv_comp _ _).symm
  have hc := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨c.map G.hom⟩
  have nat := homMk_component_square adj.unit adj.ι₀_unit adj.ι₁_unit e₁
  have : IsIso (HomotopyCategory.homMk e₁.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk e₁).1
      ((isInvertibleEdge_iff_edge e₁).1
        (isInvertibleEdge_of_edge_eq (f' := e₁) (rfl : (Edge.mk' f₁).edge = e₁.edge) hf₁i))
  have : IsIso (HomotopyCategory.homMk (Edge.id x).toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk _).1
      ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id x))
  refine IsIso.of_isIso_fac_left (f := HomotopyCategory.homMk e₁.toTruncated)
    (h := HomotopyCategory.homMk (Edge.id x).toTruncated) ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) nat.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans (tri.trans (HomotopyCategory.homMk_id _).symm))))

end vertArrows

open vertArrows in
/-- **A right adjoint over a base from the fibres.**  A map over `B` of coCartesian fibrations
over `S` that preserves coCartesian edges and has on each fibre a right adjoint whose counit has
invertible images in `B` has a right adjoint over `B`. -/
theorem exists_adjunction_isOver_of_fibres {M N : SSet.QCat.{u}} {B S : SSet.{u}}
    [Quasicategory B] [Quasicategory S] {r : N.obj ⟶ B} {ρ : B ⟶ S} [InnerFibration r]
    {p : M.obj ⟶ S} {q : N.obj ⟶ S} (F : M ⟶ N) (hr : r ≫ ρ = q) (hFq : F.hom ≫ q = p)
    (hm : InfinityCat.IsIsofibration (F.hom ≫ r))
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (hF : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.hom.app _ e))
    (hfib : ∀ s, ∃ (_ : Quasicategory (fibre p s : SSet.{u}))
      (_ : Quasicategory (fibre q s : SSet.{u}))
      (G : (⟨(fibre q s : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre p s : SSet.{u}), inferInstance⟩)
      (adj : Adjunction (ObjectProperty.homMk (fibreMap F.hom hFq s)) G),
      ∀ y, IsInvertibleEdge
        (((component adj.counit adj.ι₀_counit adj.ι₁_counit y).map (fibre _ _).ι).map r)) :
    ∃ (G : N ⟶ M) (adj : InfinityCat.Adjunction F G), adj.IsOver (F.hom ≫ r) r := by
  subst hr hFq
  have := hm.2.2.1
  have := innerFibration_π₁ (q := r) (f₀ := F.hom) (f₁ := 𝟙 N.obj)
  have hval : ∀ n : N.obj _⦋0⦌, ∃ z : (vertArrows r F.hom (𝟙 N.obj)) _⦋0⦌,
      (π₁ r F.hom (𝟙 N.obj)).app _ z = n ∧ IsFinalOver (π₁ r F.hom (𝟙 N.obj)) z := fun n => by
    obtain ⟨_, _, G, adj, h⟩ := hfib ((r ≫ ρ).app _ n)
    exact exists_final_vertex hm hq hp hF n adj h
  choose z hz hfin using hval
  obtain ⟨σ, hσ, hσπ⟩ := IsFinalOver.exists_extension_vertices
    (π := π₁ r F.hom (𝟙 N.obj)) z (𝟙 N.obj) hz (fun _ b _ => hfin _)
  obtain ⟨η, η₀, η₁, ηq, ⟨t, tq, t₂, t₀, t₁⟩, τ, τq, τ₂, τ₀, τ₁⟩ :=
    exists_unit_of_isFinalOver σ hσπ fun n => (hσ n).symm ▸ hfin n
  exact ⟨ObjectProperty.homMk (σ ≫ π₀ r F.hom (𝟙 N.obj)),
    { unit := η
      counit := counit σ
      ι₀_unit := η₀
      ι₁_unit := η₁
      ι₀_counit := ι₀_counit σ
      ι₁_counit := ι₁_counit hσπ
      left_triangle := ⟨t, t₂, t₀, t₁⟩
      right_triangle := ⟨τ, τ₂, τ₀, τ₁⟩ },
    rfl, source_comp_proj hσπ, ηq, counit_comp_proj hσπ,
    ⟨t, tq, t₂, t₀, t₁⟩, τ, τq, τ₂, τ₀, τ₁⟩

end InfinityCat
