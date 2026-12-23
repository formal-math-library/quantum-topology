import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.ConstantFamilyCoproducts
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.OrthogonalClosure
import Canon.Lemmas.InfinityCat.Stable.TStructureCoreflection
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.LanglandsTheory.Rigidity.MapSpaceVertices
import Canon.Lemmas.LanglandsTheory.Rigidity.NullArrows
import Canon.Lemmas.SSet.LoopSpacesDiscrete

/-!
# Discrete mapping spaces of a stable ∞-category

In a stable ∞-category let `w` be a loop of `y` such that the mapping space from `v` to `w` is
contractible.  Then all spheres of dimension at least one in the mapping space from `v` to `y`
fill.  This holds for spheres of null arrows; any other sphere is moved to one of those by
subtracting a constant one, as families of arrows out of a coproduct are pairs of families.  In particular the mapping spaces from connective to coconnective objects
of a t-structure are discrete (Lurie, *Higher algebra*, §1.2.1).

## Main results

* `LanglandsTheory.exists_filler_mapSpace_of_loop`: the spheres fill.
* `LanglandsTheory.exists_filler_mapSpace_of_tStructure`: the case of a t-structure.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {C : SSet.{u}}

/-- A pair of classes of edges composes, as constant classes, as they do. -/
theorem constCls_comp_of_homMk_comp [Quasicategory C] (K : SSet.{u}) {x y z : C _⦋0⦌}
    {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (h : HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
      HomotopyCategory.homMk c.toTruncated) :
    constCls K a ≫ constCls K b = constCls K c :=
  let ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 h
  constCls_comp s

/-- The edge between two vertices of a boundary of dimension at least two. -/
theorem boundary_edge_mem {n : ℕ} (a b : Fin (n + 3)) (hab : a ≤ b) :
    stdSimplex.edge (n + 2) a b hab ∈ (∂Δ[n + 2] : Subcomplex.{u} _).obj (op ⦋1⦌) := by
  intro hs
  have := Fintype.card_le_of_surjective _ hs
  simp at this

variable (hC : IsStableCategory C)

include hC

/-- Families of arrows out of a coproduct of two objects are pairs of families. -/
theorem existsUnique_constCls_of_coproductSquare [Quasicategory C] (K : SSet.{u})
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h₀ : IsZeroVertex C (z.app _ (unitSquareVertex 0 0)))
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    {x y Z t : C _⦋0⦌} (a : Edge x Z) (b : Edge y Z)
    (ha : z.app _ (unitSquareEdge 1 0 1 1).edge = a.edge)
    (hb : z.app _ (unitSquareEdge 0 1 1 1).edge = b.edge)
    (p : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (SimplicialCategory.sHom K C))
        (MapEdge.mapVertex (SSet.const x)) ⟶
      Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const t)))
    (q : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (SimplicialCategory.sHom K C))
        (MapEdge.mapVertex (SSet.const y)) ⟶
      Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const t))) :
    ∃! m, constCls K a ≫ m = p ∧ constCls K b ≫ m = q := by
  have := (isStableCategory_ihom K hC).quasicategory
  have hev : ∀ k : K _⦋0⦌, constFunctor K C ≫ SSet.evalAt C k = 𝟙 C := fun k => by
    rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_snd]
  refine existsUnique_desc (C := (ihom K).obj C) (z ≫ constFunctor K C) ?_ ?_
    (MapEdge.mapEdge (constEdge K a) (ι₀_constEdge a) (ι₁_constEdge a))
    (MapEdge.mapEdge (constEdge K b) (ι₀_constEdge b) (ι₁_constEdge b)) ?_ ?_ p q
  · refine isZeroVertex_of_evalAt fun k => ?_
    change IsZeroVertex C ((constFunctor K C ≫ SSet.evalAt C k).app _
      (z.app _ (unitSquareVertex 0 0)))
    rw [hev]
    exact h₀
  · rw [isPushoutSquare_iff_squareSpan] at h ⊢
    have e : (constFunctor K C).app _ (z.app _ (unitSquareVertex 1 1)) =
        MapEdge.mapVertex (SSet.const (z.app _ (unitSquareVertex 1 1))) :=
      by
        have e := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj C =>
          φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
          (const_comp_constFunctor (K := Δ[0]) (L := K) (z.app _ (unitSquareVertex 1 1)))
        simp only [const_comp, SSet.const_app_vertex] at e
        exact e
    change IsColimitCocone _ ((constFunctor K C).app _ (z.app _ (unitSquareVertex 1 1)))
    rw [e]
    have h' := h.comp_constFunctor K
    simpa only [Category.assoc] using h'
  · exact (congrArg ((constFunctor K C).app _) ha).trans (constFunctor_app_edge K a.edge)
  · exact (congrArg ((constFunctor K C).app _) hb).trans (constFunctor_app_edge K b.edge)

/-- **Spheres fill in mapping spaces into objects with contractible loops.**  If spheres of
arrows from `v` to a loop `w` of `y` fill, spheres of dimension at least one in the mapping space
from `v` to `y` fill. -/
theorem exists_filler_mapSpace_of_loop {v y w : C _⦋0⦌} (hw : InfinityCat.IsSuspension C w y)
    (hfill : ∀ n, ArrowsFill v w n) (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u}) ⟶ C.mapSpace v y) :
    ∃ σ : Δ[n + 2] ⟶ C.mapSpace v y, ∂Δ[n + 2].ι ≫ σ = β := by
  have := hC.quasicategory
  have : KanComplex (C.mapSpace v y) := SSet.kanComplex_homSpace_of_quasicategory _ _
  let : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  let W : SSet.{u} := (∂Δ[n + 2] : SSet.{u})
  let k₀ : W _⦋0⦌ := boundaryVertex (n + 1) 0
  let cl {x y : C _⦋0⦌} (e : Edge x y) : hoObj x ⟶ hoObj y :=
    HomotopyCategory.homMk e.toTruncated
  obtain ⟨F, hF, h₀₀, h₁₁⟩ := hw
  rw [suspensionDiagrams, vertex_mem_fullSubcomplex_iff_pred] at hF
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := hF
  let s := homOfVertex F
  have hpb := (hC.pullback_iff_pushout _ _ h₀₁).2 hpo
  let h := cospanCollapse ≫ s
  have hy : (cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 1) = y :=
    (cospanFirst_cospanCollapse_app_one s).trans h₁₁
  have hz : IsZeroVertex C ((cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [cospanFirst_cospanCollapse_app_zero]; exact h₁₀
  have hz' : IsZeroVertex C ((cospanSecond h).app _ (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [cospanSecond_cospanCollapse_app_zero]; exact h₀₁
  -- spheres of null homotopic arrows
  have hnull : ∀ (γ : W ⟶ C.mapSpace v y) (o : Edge v y), cl o = 0 →
      (∀ k, cl (mapSpace.edge (SSet.const k ≫ γ)) = 0) →
      MappingClass.cls γ = constCls W o := by
    intro γ o ho hγ
    obtain ⟨G, G₀, G₁, hG⟩ := exists_null_filler h (ι₀_cospanCollapse_comp s)
      ((isPullbackSquare_iff_isFinalCone s).1 hpb) hy hz hz'
      (fun n => by rw [show s.app _ (unitSquareVertex 0 0) = w from h₀₀]; exact hfill n)
      (by rw [show s.app _ (unitSquareVertex 0 0) = w from h₀₀]
          exact subsingleton_hom_of_arrowsFill_one (hfill 1))
      (MappingClass.cylinder γ) (MappingClass.ι₀_cylinder γ) (MappingClass.ι₁_cylinder γ)
      fun k => by
        rw [← edge_const_comp γ k]
        intro t p hp
        obtain rfl : t = y := p.tgt_eq.symm.trans ((congrArg (C.δ 0) hp).trans
          (mapSpace.edge (SSet.const k ≫ γ)).tgt_eq)
        rw [show p = mapSpace.edge (SSet.const k ≫ γ) from Edge.ext hp]
        exact hγ k
    let σ : Δ[n + 2] ⟶ C.mapSpace v y :=
      mapSpace.ofArrows ((β_ Δ[1] Δ[n + 2]).hom ≫ G)
        (by rw [← G₀, ← Category.assoc]; rfl) (by rw [← G₁, ← Category.assoc]; rfl)
    have hσ : ∂Δ[n + 2].ι ≫ σ = γ := mapSpace.hom_ext (by
      rw [mapSpace.arrows_comp, mapSpace.arrows_ofArrows,
        BraidedCategory.braiding_naturality_right_assoc, hG, MappingClass.cylinder,
        SymmetricCategory.symmetry_assoc])
    let v₀ : (Δ[0] : SSet.{u}) ⟶ Δ[n + 2] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
    obtain ⟨H⟩ := MappingClass.nonempty_homotopy_of_cls_eq
      ((cls_eq_constCls_simplex σ).trans (cls_from_comp _).symm)
    obtain ⟨H'⟩ := nonempty_homotopy_precomp ∂Δ[n + 2].ι H hσ
      (k' := stdSimplex.isTerminalObj₀.from W ≫ v₀ ≫ σ)
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ v₀ ≫ σ) (stdSimplex.isTerminalObj₀.hom_ext _ _)))
    refine (MappingClass.cls_eq_cls_of_homotopy H').trans ((cls_from_comp _).trans
      (constCls_eq_of_homMk_eq _ ((?_ : _ = (0 : hoObj v ⟶ _)).trans ho.symm)))
    refine (congrArg (fun g => cl (mapSpace.edge g)) (?_ : _ = SSet.const k₀ ≫ γ)).trans (hγ k₀)
    rw [← hσ, ← Category.assoc (SSet.const k₀), const_comp, const_comp]
    exact (const_comp _ _).symm.trans rfl
  -- the arrows of a sphere have one class
  have hedge : ∀ k, cl (mapSpace.edge (SSet.const k ≫ β)) =
      cl (mapSpace.edge (SSet.const k₀ ≫ β)) := by
    rintro ⟨k, hk⟩
    obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    exact (homMk_edge_eq_of_edge β (k := k₀) (SSet.Edge.mk
      ⟨stdSimplex.edge (n + 2) 0 a (Fin.zero_le a), boundary_edge_mem 0 a _⟩
      (by apply Subtype.ext; ext l; fin_cases l; rfl)
      (by apply Subtype.ext; ext l; fin_cases l; rfl))).symm
  generalize hf : mapSpace.edge (SSet.const k₀ ≫ β) = f at hedge
  -- the coproduct of `v` with itself and its shears
  obtain ⟨z, Z, a, b, hz₀, hzpo, ha, hb⟩ := exists_coproductSquare hC v v
  have hdesc : ∀ {t : C _⦋0⦌} (p q : hoObj v ⟶ hoObj t), ∃ m : Edge Z t,
      cl a ≫ cl m = p ∧ cl b ≫ cl m = q := fun p q => by
    obtain ⟨m, hm, -⟩ := existsUnique_desc z hz₀ hzpo a b ha hb p q
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    exact ⟨e, hm⟩
  have hext : ∀ {t : C _⦋0⦌} (m m' : hoObj Z ⟶ hoObj t), cl a ≫ m = cl a ≫ m' →
      cl b ≫ m = cl b ≫ m' → m = m' := fun m m' h₁ h₂ =>
    (existsUnique_desc z hz₀ hzpo a b ha hb _ _).unique ⟨h₁, h₂⟩ ⟨rfl, rfl⟩
  obtain ⟨D, hDa, hDb⟩ := hdesc (cl a + cl b) (cl b)
  obtain ⟨T, hTa, hTb⟩ := hdesc (cl a - cl b) (cl b)
  obtain ⟨q, hqa, hqb⟩ := hdesc (0 : hoObj v ⟶ hoObj y) (cl f)
  obtain ⟨o, ho⟩ := TwoCells.exists_homMk_eq (0 : hoObj v ⟶ hoObj y)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (cl a - cl b)
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (cl a + cl b)
  have hDT : cl D ≫ cl T = 𝟙 _ := hext _ _
    (by rw [← Category.assoc, hDa, Preadditive.add_comp, hTa, hTb, sub_add_cancel,
      Category.comp_id])
    (by rw [← Category.assoc, hDb, hTb, Category.comp_id])
  -- the pair of the sphere and the constant one
  obtain ⟨m, ⟨hma, hmb⟩, -⟩ :=
    existsUnique_constCls_of_coproductSquare hC W z hz₀ hzpo a b ha hb
    (MappingClass.cls β) (constCls W f)
  obtain ⟨γ, rfl⟩ := MappingClass.exists_cls_eq m
  obtain ⟨δ, hδ⟩ := MappingClass.exists_cls_eq (constCls W e ≫ MappingClass.cls γ)
  have hδ₀ : ∀ k, cl (mapSpace.edge (SSet.const k ≫ δ)) = 0 := fun k => by
    obtain ⟨f', hf'⟩ := mapSpace.edge_bijective.2 f
    have h₁ : cl a ≫ cl (mapSpace.edge (SSet.const k ≫ γ)) = cl f :=
      (homMk_comp_edge_of_constCls_comp a γ β hma k).trans (hedge k)
    have h₂ : cl b ≫ cl (mapSpace.edge (SSet.const k ≫ γ)) = cl f :=
      (homMk_comp_edge_of_constCls_comp b γ (stdSimplex.isTerminalObj₀.from W ≫ f')
        (hmb.trans (hf' ▸ (cls_from_comp f').symm)) k).trans
        (homMk_edge_eq_of_cls_eq_constCls
          ((cls_from_comp f').trans (congrArg (constCls W) hf')) k)
    refine (homMk_comp_edge_of_constCls_comp e γ δ hδ.symm k).symm.trans ?_
    exact (congrArg (fun g : hoObj v ⟶ hoObj Z => g ≫ cl (mapSpace.edge (SSet.const k ≫ γ)))
      he).trans ((Preadditive.sub_comp _ _ _).trans (by rw [h₁, h₂, sub_self]))
  have hTγ : constCls W T ≫ MappingClass.cls γ = constCls W q := by
    refine (existsUnique_constCls_of_coproductSquare hC W z hz₀ hzpo a b ha hb
      (constCls W o) (constCls W f)).unique ⟨?_, ?_⟩
      ⟨constCls_comp_of_homMk_comp W (hqa.trans ho.symm), constCls_comp_of_homMk_comp W hqb⟩
    · rw [← Category.assoc, constCls_comp_of_homMk_comp W (hTa.trans he.symm), ← hδ,
        hnull δ o ho hδ₀]
    · rw [← Category.assoc, constCls_comp_of_homMk_comp W hTb, hmb]
  obtain ⟨f', hf'⟩ := mapSpace.edge_bijective.2 f
  have hβ : MappingClass.cls β = MappingClass.cls (stdSimplex.isTerminalObj₀.from W ≫ f') := by
    rw [cls_from_comp, hf', ← hma]
    have hid : constCls W D ≫ constCls W T = 𝟙 _ :=
      (constCls_comp_of_homMk_comp W (c := Edge.id Z)
        (hDT.trans (HomotopyCategory.homMk_id _).symm)).trans (constCls_id W Z)
    rw [← Category.id_comp (MappingClass.cls γ), ← hid, Category.assoc, hTγ, ← Category.assoc,
      constCls_comp_of_homMk_comp W (hDa.trans hc.symm)]
    refine constCls_comp_of_homMk_comp W ?_
    exact (congrArg (fun g : hoObj v ⟶ hoObj Z => g ≫ cl q) hc).trans
      ((Preadditive.add_comp _ _ _ _ _ _).trans (by rw [hqa, hqb, zero_add]))
  obtain ⟨H⟩ : Nonempty (SSet.Homotopy
      (∂Δ[n + 2].ι ≫ stdSimplex.isTerminalObj₀.from Δ[n + 2] ≫ f') β) := by
    rw [show ∂Δ[n + 2].ι ≫ stdSimplex.isTerminalObj₀.from Δ[n + 2] ≫ f' =
        stdSimplex.isTerminalObj₀.from W ≫ f' from (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f') (stdSimplex.isTerminalObj₀.hom_ext _ _))]
    exact MappingClass.nonempty_homotopy_of_cls_eq hβ.symm
  obtain ⟨σ, hσ, -⟩ := SSet.exists_homotopy_extension_of_mono ∂Δ[n + 2].ι
    (stdSimplex.isTerminalObj₀.from Δ[n + 2] ≫ f') H
  exact ⟨σ, hσ⟩

omit hC in
/-- **Mapping spaces from connective to coconnective objects are discrete**: their spheres of
dimension at least one fill. -/
theorem exists_filler_mapSpace_of_tStructure {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q)
    {v y : C _⦋0⦌} (hv : v ∈ P) (hy : y ∈ Q) (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{u}) ⟶ C.mapSpace v y) :
    ∃ σ : Δ[n + 2] ⟶ C.mapSpace v y, ∂Δ[n + 2].ι ≫ σ = β :=
  have := h.isStableCategory.quasicategory
  let ⟨_, hw⟩ := exists_isSuspension_to h.isStableCategory y
  exists_filler_mapSpace_of_loop h.isStableCategory hw (h.arrowsFill hv ⟨y, hy, hw⟩) n β

end LanglandsTheory

end
