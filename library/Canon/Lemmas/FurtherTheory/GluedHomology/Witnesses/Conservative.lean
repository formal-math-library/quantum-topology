/-
Embeddings of disks that are invertible up to isotopy.
-/
import Canon.FactorizationHomology.DiskOperad.Sanity
import Canon.Lemmas.FurtherTheory.GluedHomology.GoodCover

/-!
# Embeddings of disks that are invertible up to isotopy

An embedding between disjoint unions of finitely many copies of `ℝ^n` is invertible in the
∞-category of disks of a class of manifolds exactly when it is bijective on connected components.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat FactorizationHomology

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- The isomorphism between the disks among the manifolds with a finite good cover and the disks of
a class keeps the chains of embeddings. -/
theorem val_goodCoverDiskIso_hom_app {d : SimplexCategoryᵒᵖ}
    {x : (nerve (FactorizationHomology.Mfld.{u} n)).obj d}
    (hx : (FactorizationHomology.MfldOp.ofNerve n).app d x ∈
      (FactorizationHomology.DiskOp n).obj d) {y : (nerve (Mfld P)).obj d}
    (hxy : (nerveMap (ofGoodCover allManifolds_of_isFinitaryManifold)).app d x =
      (nerveMap (Mfld.incl allManifolds_of_mem)).app d y) :
    ((goodCoverDiskIso P).hom.app d ⟨_, hx⟩).1 = (MfldOp.ofNerve P).app d y := by
  refine (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
    (MfldOp.mono_incl (allManifolds_of_mem (P := P))) d) ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (goodCoverDiskIso_hom_comp_incl (P := P)) d) ⟨_, hx⟩).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_goodCoverIncl
    (P := allManifolds n) allManifolds_of_isFinitaryManifold) d) x).trans ?_
  have h : MfldOp.ofNerve P ≫ MfldOp.incl allManifolds_of_mem =
      nerveMap (Mfld.incl allManifolds_of_mem) ≫ MfldOp.ofNerve (allManifolds n) := by
    refine (Category.assoc _ _ _).trans ((congrArg (nerveMap _ ≫ ·)
      (CoherentNerve.ofNerve_comp_mapOfEnriched (MfldOp.Fam.inclEnriched _))).trans ?_)
    rw [MfldOp.Fam.underlying_inclEnriched]
    rfl
  exact (congrArg ((MfldOp.ofNerve (allManifolds n)).app d) hxy).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app h d) y).symm

/-- The edge of an embedding between disjoint unions of finitely many copies of `ℝ^n` is invertible
in the ∞-category of disks exactly when the embedding is bijective on connected components. -/
theorem isInvertibleEdge_diskOp_iff {D N : Mfld P} (g : D ⟶ N)
    (hg : OperadicNerve.edge
      ((OperadicNerve.Fam.single fun _ _ => Mfld.injective_forget_map).map g) ∈
        (DiskOp P).obj (op ⦋1⦌)) :
    IsInvertibleEdge (Edge.mk' (X := (DiskOp P : SSet)) ⟨_, hg⟩) ↔
      Function.Bijective g.1.continuous.connectedComponentsMap := by
  obtain ⟨k, ⟨eD⟩⟩ := hg (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (0 : Fin 1)
  obtain ⟨m, ⟨eN⟩⟩ := hg (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (0 : Fin 1)
  let D' : FactorizationHomology.Mfld.{u} n := ⟨D.1, isFinitaryManifold_of_homeomorph_fin_prod eD⟩
  let N' : FactorizationHomology.Mfld.{u} n := ⟨N.1, isFinitaryManifold_of_homeomorph_fin_prod eN⟩
  let g' : D' ⟶ N' := ⟨g.1, g.2⟩
  have hD := (pt_mem_diskOp_iff D').2 ⟨k, ⟨eD⟩⟩
  have hN := (pt_mem_diskOp_iff N').2 ⟨m, ⟨eN⟩⟩
  have hx := mem_diskOp_ofNerve_app_mk₁ g' hD hN
  have he : (goodCoverDiskIso P).hom.app _ ⟨_, hx⟩ = ⟨_, hg⟩ := Subtype.ext
    ((val_goodCoverDiskIso_hom_app hx (y := ComposableArrows.mk₁ g)
      (ComposableArrows.ext₁ rfl rfl rfl)).trans
        (congrArg ((CoherentNerve.ofNerve _).app _) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))))
  have key := FactorizationHomology.isInvertibleEdge_diskOp_iff hD hN g'
  refine .trans ⟨fun h => ?_, fun ⟨E, hE, h⟩ => ?_⟩ key
  · let E : Edge (X := (FactorizationHomology.DiskOp n : SSet)) ⟨_, hD⟩ ⟨_, hN⟩ := .mk ⟨_, hx⟩
      (Subtype.ext ((SSet.δ_naturality_apply (FactorizationHomology.MfldOp.ofNerve n) (1 : Fin 2)
        (ComposableArrows.mk₁ g')).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))))
      (Subtype.ext ((SSet.δ_naturality_apply (FactorizationHomology.MfldOp.ofNerve n) (0 : Fin 2)
        (ComposableArrows.mk₁ g')).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))))
    refine ⟨E, rfl, isInvertibleEdge_of_edge_eq ?_ (h.map (goodCoverDiskIso P).inv)⟩
    change (goodCoverDiskIso P).inv.app _ ⟨_, hg⟩ = _
    rw [← he]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (goodCoverDiskIso P).hom_inv_id _) _
  · refine isInvertibleEdge_of_edge_eq ?_ (h.map (goodCoverDiskIso P).hom)
    exact (congrArg ((goodCoverDiskIso P).hom.app _) (Subtype.ext hE)).trans he

end FurtherTheory.GluedHomology
