import Canon.Bridge.Proofs.InfinityCat.BalancedRestriction.FullPart
import Canon.FactorizationHomology.Models.OpenDisks
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.ManifoldDiagram

/-!
# Two forms of the category of disks and embeddings

The disjoint unions of disks span full parts of the two forms of the category of manifolds: families
of disk unions in the official one, labelled manifolds whose labelled parts form a disk union in
that of the proofs. The equivalence of the two restricts to these parts.

## Main results

* `Published3.Links.ManifoldDiagram.diskDiagram_agree`
-/

open CategoryTheory TopologicalSpace Topology Simplicial SimplicialCategory SSet Opposite
open Canon (SegalGamma LabelledManifold diskDiagram manifoldDiagram diskIncl)
open Canon.manifoldDiagram (disks)
open Canon.RelativeNerve (mapNat)
open FactorizationHomology (MfldOp DiskOp)

noncomputable section

namespace Published3.Links.ManifoldDiagram

variable {n : ℕ} {X : SegalGamma}

section Full

/-- The relative nerve of the diagram of disk unions is a quasicategory. -/
instance quasicategory_relativeNerve_diskDiagram :
    Quasicategory (Canon.relativeNerve (diskDiagram n)) :=
  Canon.RelativeNerve.quasicategory_relativeNerve _ fun X =>
    InfinityCat.FullPart.quasicategory (X := (manifoldDiagram n).obj X) _

/-- A simplex of disk unions is determined by its image in the category of manifolds. -/
theorem mapNat_diskIncl_injective {m : SimplexCategoryᵒᵖ} :
    Function.Injective ((mapNat (diskIncl n)).app m) := by
  rintro ⟨base, fibre, compat⟩ ⟨base', fibre', compat'⟩ h
  obtain rfl : base = base' := congrArg Canon.RelativeNerve.Simplex.base h
  refine Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun j => Subtype.ext ?_))
  exact eq_of_heq (fibre_heq (s := (mapNat (diskIncl n)).app m ⟨base, fibre, compat⟩)
    (t := (mapNat (diskIncl n)).app m ⟨base, fibre', compat'⟩) h j)

/-- The inclusion of disk unions in manifolds is a monomorphism. -/
instance mono_mapNat_diskIncl : Mono (mapNat (diskIncl n)) :=
  have (m : SimplexCategoryᵒᵖ) : Mono ((mapNat (diskIncl n)).app m) :=
    (mono_iff_injective _).2 mapNat_diskIncl_injective
  NatTrans.mono_of_mono_app _

/-- The labelled manifold at a vertex of the relative nerve. -/
abbrev manifoldAt (s : Canon.RelativeNerve.Simplex (manifoldDiagram n) 0) :
    LabelledManifold n (s.base.obj 0) :=
  ForgetEnrichment.to SSet.{0} (EnrichedFunctor.obj (s.fibre 0) ⟨⟨0⟩⟩)

/-- The labelled parts at a vertex that comes from the diagram of disk unions form a disk union. -/
theorem isDisk_manifoldAt {s : Canon.RelativeNerve.Simplex (manifoldDiagram n) 0}
    (hs : s ∈ Set.range ((mapNat (diskIncl n)).app (op ⦋0⦌))) : (manifoldAt s).IsDisk := by
  obtain ⟨t, rfl⟩ := hs
  exact (t.fibre 0).2 0

/-- A simplex of the relative nerve comes from the diagram of disk unions if its vertices do. -/
theorem mem_range_mapNat {m : ℕ} (s : Canon.RelativeNerve.Simplex (manifoldDiagram n) m)
    (hs : ∀ i, s.pull (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) ∈
      Set.range ((mapNat (diskIncl n)).app (op ⦋0⦌))) :
    s ∈ Set.range ((mapNat (diskIncl n)).app (op ⦋m⦌)) := by
  have hmem : ∀ j, s.fibre j ∈ (disks n (s.base.obj j)).obj (op ⦋(j : ℕ)⦌) := fun j i => by
    let k : Fin (m + 1) := (segment j ⟨i⟩).down
    have h := congrArg (fun G : EnrichedFunctor SSet.{0}
        (SimplicialThickening (ULift.{0} (Fin (k + 1))))
        (ForgetEnrichment SSet.{0} (LabelledManifold n (s.base.obj j))) => G.obj ⟨⟨Fin.last _⟩⟩)
      (s.compat k j (segment_le j ⟨i⟩))
    exact (congrArg LabelledManifold.IsDisk h).mp
      ((isDisk_manifoldAt (hs k)).push (s.base.map (homOfLE (segment_le j ⟨i⟩))))
  exact ⟨⟨s.base, fun j => ⟨s.fibre j, hmem j⟩, fun i j h => Subtype.ext (s.compat i j h)⟩, rfl⟩

end Full

/-- The labelled parts of a family of disk unions form a disk union. -/
theorem isDisk_ofFamily {S : MfldOp.Fam.{0} n}
    (hS : ∀ i, ∃ m : ℕ, Nonempty (S.2 i ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)))
    (φ : SegalGamma.mk S.1 ⟶ X) : (ofFamily S φ).IsDisk :=
  Canon.IsDiskUnion.of_isClopen (FactorizationHomology.exists_homeomorph_sigma_fin_prod hS)
    ((ofFamily S φ).label_locallyConstant.isClopen_fiber none).compl

/-- The labelled parts of a disk union are disk unions. -/
theorem exists_homeomorph_parts {A : LabelledManifold n X} (hA : A.IsDisk) (k : Fin X.card) :
    ∃ m : ℕ, Nonempty ((parts A).2 k ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) := by
  let C : Set A.support := {x | A.label x.1 = some k}
  have hC : IsClopen C :=
    (A.label_locallyConstant.isClopen_fiber (some k)).preimage continuous_subtype_val
  obtain ⟨m, ⟨e⟩⟩ := Canon.IsDiskUnion.of_isClopen hA hC
  have h : ∀ x : (parts A).2 k, x.1 ∈ A.support := fun x h₀ =>
    Option.some_ne_none k (x.2.symm.trans h₀)
  let e' : (parts A).2 k ≃ₜ C :=
    { toFun := fun x => ⟨⟨x.1, h x⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      continuous_toFun := (continuous_subtype_val.subtype_mk h).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨m, ⟨e'.trans e⟩⟩

/-- The simplex of the relative nerve of the diagram of disk unions given by a simplex of families
of disk unions. -/
def diskSimplex {m : SimplexCategoryᵒᵖ} (σ : (DiskOp.{0} n : SSet.{1}).obj m) :
    Canon.RelativeNerve.Simplex (diskDiagram n) m.unop.len where
  base := chain σ.1
  fibre j := ⟨(fibreDiagram σ.1 j).toFunctor, fun i =>
    isDisk_ofFamily (σ.2 (SimplexCategory.const _ _ (segment j ⟨i⟩).down)) _⟩
  compat i j h := Subtype.ext (fibre_compat σ.1 i j h)

/-- The map from the official category of disks to the relative nerve of the diagram of disk
unions. -/
def toRelativeDisk (n : ℕ) : (DiskOp.{0} n : SSet.{1}) ⟶ Canon.relativeNerve (diskDiagram n) where
  app _ := ↾diskSimplex
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun σ =>
    mapNat_diskIncl_injective (relativeSimplex_map σ.1 g)

/-- An invertible edge of the category of manifolds between disk unions is one of the category of
disk unions. -/
theorem exists_isInvertibleEdge_of_mapNat {x y : (Canon.relativeNerve (diskDiagram n)) _⦋0⦌}
    (e : Edge ((mapNat (diskIncl n)).app _ x) ((mapNat (diskIncl n)).app _ y))
    (he : InfinityCat.IsInvertibleEdge e) : ∃ e' : Edge x y, InfinityCat.IsInvertibleEdge e' := by
  have hv : ∀ i, Canon.RelativeNerve.Simplex.pull (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) e.edge ∈
      Set.range ((mapNat (diskIncl n)).app (op ⦋0⦌)) := fun i => by
    fin_cases i
    · exact ⟨x, e.src_eq.symm.trans (congrArg (fun v : ⦋0⦌ ⟶ ⦋1⦌ =>
        Canon.RelativeNerve.Simplex.pull v e.edge) (SimplexCategory.eq_const_of_zero _))⟩
    · exact ⟨y, e.tgt_eq.symm.trans (congrArg (fun v : ⦋0⦌ ⟶ ⦋1⦌ =>
        Canon.RelativeNerve.Simplex.pull v e.edge) (SimplexCategory.eq_const_of_zero _))⟩
  obtain ⟨s, hs⟩ := mem_range_mapNat e.edge hv
  have hδ : ∀ i, (mapNat (diskIncl n)).app (op ⦋0⦌)
      ((Canon.relativeNerve (diskDiagram n)).δ i s) =
        (Canon.relativeNerve (manifoldDiagram n)).δ i e.edge := fun i =>
    (SSet.δ_naturality_apply _ i s).trans (congrArg _ hs)
  exact ⟨Edge.mk s (mapNat_diskIncl_injective ((hδ 1).trans e.src_eq))
    (mapNat_diskIncl_injective ((hδ 0).trans e.tgt_eq)),
      HomologyTheories.isInvertibleEdge_of_map (mapNat (diskIncl n)) mem_range_mapNat _
        (InfinityCat.isInvertibleEdge_of_edge_eq hs.symm he)⟩

/-- **Disks and embeddings.** The official symmetric monoidal category of disks is equivalent to the
relative nerve of the diagram of disk unions of the proofs, by a map over finite pointed sets that
restricts the equivalence of the two forms of the category of manifolds. -/
theorem diskDiagram_agree (n : ℕ) :
    InfinityCat.IsEquivalence (toRelativeDisk n) ∧
      toRelativeDisk n ≫ mapNat (diskIncl n) = (DiskOp.{0} n).ι ≫ toRelative n ∧
        ∀ (m : SimplexCategoryᵒᵖ) (σ : (DiskOp.{0} n : SSet.{1}).obj m),
          ((toRelativeDisk n).app m σ).base =
            ((MfldOp.proj n).app m σ.1 : ComposableArrows InfinityCat.FinPtd.{1} m.unop.len) ⋙
              InfinityCat.FinPtd.toSegal := by
  refine ⟨UniqueSimplices.isEquivalence (toRelativeDisk n) (fun d σ σ' h hv => ?_)
    (fun m τ x hx => ?_) fun y => ?_, rfl, fun _ _ => rfl⟩
  · exact Subtype.ext (eq_of_relativeSimplex_eq (congrArg ((mapNat (diskIncl n)).app d) h) fun a =>
      congrArg (fun S : (DiskOp.{0} n : SSet.{1}) _⦋0⦌ => vertexFamily S.1 ⟨0⟩)
        (hv (SimplexCategory.const _ _ a.down)))
  · obtain ⟨σ, hσ, hσ'⟩ := exists_lift ((mapNat (diskIncl n)).app _ τ) (fun v => (x v).1) fun v =>
      congrArg ((mapNat (diskIncl n)).app _) (hx v)
    exact ⟨⟨σ, (FactorizationHomology.mem_diskOp_iff_forall_vertex σ).2 fun v =>
      (hσ' v).symm ▸ (x v).2⟩, mapNat_diskIncl_injective hσ, fun v => Subtype.ext (hσ' v)⟩
  · obtain ⟨X, A, hA⟩ := exists_eq_fibreIncl ((mapNat (diskIncl n)).app (op ⦋0⦌) y)
    have he := exists_isInvertibleEdge_parts A
    rw [← hA] at he
    obtain ⟨e, he⟩ := he
    exact ⟨⟨familyVertex (parts A), (FactorizationHomology.mem_diskOp_vertex_iff _).2
      (exists_homeomorph_parts (isDisk_manifoldAt ⟨y, hA⟩))⟩,
        exists_isInvertibleEdge_of_mapNat e he⟩

end Published3.Links.ManifoldDiagram
