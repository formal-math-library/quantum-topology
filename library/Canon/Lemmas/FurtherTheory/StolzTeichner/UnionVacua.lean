import Canon.Lemmas.FurtherTheory.StolzTeichner.AddClosed
import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedOver
import Canon.Lemmas.FurtherTheory.StolzTeichner.PfaffianTorus
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# The harmonic spinors on disjoint unions

The harmonic spinors on a disjoint union of two closed surfaces over the point are pairs of harmonic
spinors.  So bases of these on the two surfaces make a basis on the union, whose determinant is the
exterior product of theirs.

## Main definitions

* `FurtherTheory.closedUnion`: the disjoint union of two closed surfaces over the point.
* `FurtherTheory.closedSpinorsEquiv`: its harmonic spinors, as pairs.

## Main results

* `FurtherTheory.Fermion.isWedge_det`: exterior products of determinants of bases.
* `FurtherTheory.exists_union_closed`: two closed surfaces have a disjoint union.
-/

open TopologicalSpace Set Module Topology
open scoped Manifold

noncomputable section

universe u

/-- The determinant of the basis of a product, on vectors of both factors. -/
theorem Module.Basis.det_prod_append {K M M' N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup M'] [Module K M'] [AddCommGroup N] [Module K N] (e : N ≃ₗ[K] M × M') {k l : ℕ}
    (b : Basis (Fin k) K M) (c : Basis (Fin l) K M') {x : Fin k → N} {y : Fin l → N}
    (hx : ∀ i, (e (x i)).2 = 0) (hy : ∀ i, (e (y i)).1 = 0) :
    (((b.prod c).map e.symm).reindex finSumFinEquiv).det (Fin.append x y) =
      b.det (fun i => (e (x i)).1) * c.det (fun i => (e (y i)).2) := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_fromBlocks_zero₁₂ _ 0,
    ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  congr 1
  ext (i | i) (j | j) <;> simp [Basis.toMatrix_apply, hx, hy]

namespace FurtherTheory

open CSManifold

variable {S : CSManifold.{0}}

open ModuleSheaf Bordism.Over

section Products

variable {S : CSManifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : Collar.OverPoint S} {B : Bordism.Over A₀ A₁}
  {C : Bordism.Over C₀ C₁} {D : Bordism.Over D₀ D₁} {w : Union B C D}
  {e : D.closedSpinors ≃ₗ[ℂ] B.closedSpinors × C.closedSpinors}
  (he : ∀ a, w.left.onSurface.IsPullback a.1 (e a).1.1 ∧
    w.right.onSurface.IsPullback a.1 (e a).2.1) {k l : ℕ} (b : Basis (Fin k) ℂ B.closedSpinors)
  (c : Basis (Fin l) ℂ C.closedSpinors)

include he in
/-- The closed spinors on a disjoint union that belong to closed spinors on its parts. -/
theorem Bordism.Over.Union.eq_prod {x : D.closedSpinors} {y : B.closedSpinors}
    {z : C.closedSpinors} (h : w.left.onSurface.IsPullback x.1 y.1)
    (h' : w.right.onSurface.IsPullback x.1 z.1) : e x = (y, z) :=
  Prod.ext (eq_of_isPullback (he x).1 h) (eq_of_isPullback (he x).2 h')

include he in
/-- The basis of the closed spinors on a disjoint union that consists of two bases has the exterior
product of their determinants as its determinant. -/
theorem Fermion.isWedge_det :
    IsWedge w b.det c.det (((b.prod c).map e.symm).reindex finSumFinEquiv).det :=
    fun x y x' y' hx hy => by
  have h₁ (i) : e (x i) = (x' i, 0) := Union.eq_prod he (hx i).1 (hx i).2
  have h₂ (i) : e (y i) = (0, y' i) := Union.eq_prod he (hy i).1 (hy i).2
  refine (Basis.det_prod_append e b c (fun i => congrArg Prod.snd (h₁ i))
    fun i => congrArg Prod.fst (h₂ i)).trans ?_
  exact congrArg₂ (b.det · * c.det ·) (funext fun i => congrArg Prod.fst (h₁ i))
    (funext fun i => congrArg Prod.snd (h₂ i))

include he in
/-- The determinants of two bases have no other exterior product. -/
theorem Fermion.IsWedge.eq_det {b : Basis (Fin k) ℂ B.closedSpinors}
    {c : Basis (Fin l) ℂ C.closedSpinors} {d : D.closedSpinors [⋀^Fin (k + l)]→ₗ[ℂ] ℂ}
    (h : IsWedge w b.det c.det d) {v : Basis (Fin (k + l)) ℂ D.closedSpinors}
    (h₁ : ∀ i, e (v (Fin.castAdd l i)) = (b i, 0)) (h₂ : ∀ i, e (v (Fin.natAdd k i)) = (0, c i)) :
    d = v.det := by
  have hp (x) (y : B.closedSpinors) (z : C.closedSpinors) (hx : e x = (y, z)) :
      w.left.onSurface.IsPullback x.1 y.1 ∧ w.right.onSurface.IsPullback x.1 z.1 := by
    have := he x
    rw [hx] at this
    exact this
  have hv : Fin.append (fun i => v (Fin.castAdd l i)) (fun i => v (Fin.natAdd k i)) = v :=
    Fin.append_castAdd_natAdd
  have h₃ := h (fun i => v (Fin.castAdd l i)) (fun i => v (Fin.natAdd k i)) b c
    (fun i => hp _ _ _ (h₁ i)) fun i => hp _ _ _ (h₂ i)
  rw [hv, b.det_self, c.det_self, one_mul] at h₃
  rw [d.eq_smul_basis_det v, h₃, one_smul]

end Products

section ClosedUnion

variable {Y : Bool → EuclideanFamily S} {M : EuclideanFamily S}
  {a : ∀ i, EuclideanFamily.Isometry (.id S) (Y i) M} (h : IsCoproduct fun i => (a i).map)
  (hY : ∀ i, IsProperMap (Y i).proj)

include h hY in
theorem isProperMap_of_isCoproduct : IsProperMap M.proj :=
  isProperMap_of_cover (fun i => (a i).map.toContinuousMap.continuous)
    M.proj.toContinuousMap.continuous (fun i => (congrArg (fun f : Hom (Y i).total S =>
      IsProperMap f) (a i).proj_comp).mpr (hY i)) fun x =>
        (h.bijective.2 x).elim fun y e => ⟨y.1, y.2, e⟩

/-- The part of a disjoint union of two closed surfaces. -/
def closedPart (i : Bool) : Bordism.Map (.id S) (closedBordism (Y i) (hY i))
    (closedBordism M (isProperMap_of_isCoproduct h hY)) :=
  closedBordismMap (a i)

theorem isUnion_closedPart : (closedPart h hY false).IsUnion (closedPart h hY true) :=
  ⟨Collar.isUnion_of_isEmpty _ _, Collar.isUnion_of_isEmpty _ _, h.bijective_sumElim
    (f := fun i => (closedPart h hY i).onSurface.toFun) (fun _ => Subtype.val_injective)
      (fun i => Subtype.range_coe.trans ((core_closedBordism (Y i) (hY i)).trans
        (congrArg ((a i).map ⁻¹' ·) (core_closedBordism M _)).symm)) fun _ _ => rfl⟩

/-- A disjoint union of two closed surfaces over the point. -/
def closedUnion : Union (closedOverPoint (Y false) (hY false)) (closedOverPoint (Y true) (hY true))
    (closedOverPoint M (isProperMap_of_isCoproduct h hY)) :=
  ⟨closedPart h hY false, closedPart h hY true, isUnion_closedPart h hY, Germ.isOver_const _ (),
    Germ.isOver_const _ ()⟩

variable (hS : S.IsPoint) (hc : ∀ c ∈ M.atlas, ∃ i,
  c.pullback (a i).map ∈ (Y i).atlas ∧ (c.domain : Set M.total.space) ⊆ range (a i).map)

include h hc hS in
/-- The harmonic spinors on a disjoint union are pairs of harmonic spinors. -/
theorem mem_harmonicSpinors_iff {b : M.total.functions ⊤} :
    b ∈ harmonicSpinors M ⊤ ↔ ∀ i, (a i).map.onGlobal b ∈ harmonicSpinors (Y i) ⊤ := by
  refine ⟨fun hb i => restrict_mem_harmonicSpinors _ ((a i).pullback_mem hS.1 hS.2.1 hb),
    fun hb => ⟨?_, fun c hcM x hx _ => ?_⟩⟩
  · have e (i) : (a i).map.onGlobal (-(M.total.functions ⊤).parity b) = (a i).map.onGlobal b := by
      rw [map_neg, (a i).map.onGlobal.map_parity, (hb i).1, neg_neg]
    exact neg_eq_iff_eq_neg.1 (((h.isUnion (W := emptyManifold 0 0) default default
      ).existsUnique_function (Subsingleton.elim _ _)).unique ⟨e false, e true⟩ ⟨rfl, rfl⟩)
  · obtain ⟨i, hi, hr⟩ := hc c hcM
    obtain ⟨y, rfl⟩ := hr hx
    obtain ⟨U, hU⟩ := h.exists_isIsoOnto i
    exact PlaneChart.IsHarmonicAt.of_pullback hU
      ((PlaneChart.isHarmonicAt_restrict_iff (U := ⊤) (map_top (Opens.comap
        (a i).map.toContinuousMap)).ge trivial).1 ((hb i).2 _ hi y hx trivial))

/-- The part of a harmonic spinor on a disjoint union. -/
def spinorPart (i : Bool) :
    (closedOverPoint M (isProperMap_of_isCoproduct h hY)).closedSpinors →ₗ[ℂ]
      (closedOverPoint (Y i) (hY i)).closedSpinors :=
  (a i).map.onGlobal.toAlgHom.toLinearMap.restrict fun _ hb =>
    (closedSpinors_closedBordism (Y i) (hY i)).ge ((mem_harmonicSpinors_iff h hS hc).1
      ((closedSpinors_closedBordism M (isProperMap_of_isCoproduct h hY)).le hb) i)

theorem spinorPart_apply (i : Bool)
    (b : (closedOverPoint M (isProperMap_of_isCoproduct h hY)).closedSpinors) :
    (spinorPart h hY hS hc i b).1 = (a i).map.onGlobal b.1 :=
  rfl

theorem bijective_spinorPart :
    Function.Bijective ((spinorPart h hY hS hc false).prod (spinorPart h hY hS hc true)) := by
  have hu := fun f g => (h.isUnion (W := emptyManifold 0 0) default default).existsUnique_function
    (f := f) (g := g) (Subsingleton.elim _ _)
  refine ⟨fun b c e => Subtype.ext ((hu _ _).unique ⟨rfl, rfl⟩ ⟨?_, ?_⟩), fun f => ?_⟩
  · exact congrArg (fun x => x.1.1) e.symm
  · exact congrArg (fun x => x.2.1) e.symm
  · refine (hu f.1.1 f.2.1).exists.elim fun b hb => ?_
    have h₁ : b ∈ harmonicSpinors M ⊤ := (mem_harmonicSpinors_iff h hS hc).2 (Bool.forall_bool.2
      ⟨(congrArg (· ∈ harmonicSpinors (Y false) ⊤) hb.1).mpr
        ((closedSpinors_closedBordism (Y false) (hY false)).le f.1.2),
        (congrArg (· ∈ harmonicSpinors (Y true) ⊤) hb.2).mpr
          ((closedSpinors_closedBordism (Y true) (hY true)).le f.2.2)⟩)
    let b' : (closedOverPoint M (isProperMap_of_isCoproduct h hY)).closedSpinors :=
      ⟨b, (closedSpinors_closedBordism M (isProperMap_of_isCoproduct h hY)).ge h₁⟩
    refine ⟨b', Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · exact (spinorPart_apply h hY hS hc false b').trans hb.1
    · exact (spinorPart_apply h hY hS hc true b').trans hb.2

/-- The harmonic spinors on a disjoint union, as pairs. -/
def closedSpinorsEquiv : (closedOverPoint M (isProperMap_of_isCoproduct h hY)).closedSpinors ≃ₗ[ℂ]
    (closedOverPoint (Y false) (hY false)).closedSpinors ×
      (closedOverPoint (Y true) (hY true)).closedSpinors :=
  .ofBijective _ (bijective_spinorPart h hY hS hc)

theorem isPullback_spinorPart (i : Bool)
    (b : (closedOverPoint M (isProperMap_of_isCoproduct h hY)).closedSpinors) :
    (closedPart h hY i).onSurface.IsPullback b.1 (spinorPart h hY hS hc i b).1 :=
  isPullback_closedBordismMap (a i) b.1

theorem isPullback_closedSpinorsEquiv
    (b : (closedOverPoint M (isProperMap_of_isCoproduct h hY)).closedSpinors) :
    (closedUnion h hY).left.onSurface.IsPullback b.1 (closedSpinorsEquiv h hY hS hc b).1.1 ∧
      (closedUnion h hY).right.onSurface.IsPullback b.1 (closedSpinorsEquiv h hY hS hc b).2.1 :=
  ⟨isPullback_spinorPart h hY hS hc false b, isPullback_spinorPart h hY hS hc true b⟩

variable {k l : ℕ} (b : Basis (Fin k) ℂ (closedOverPoint (Y false) (hY false)).closedSpinors)
  (c : Basis (Fin l) ℂ (closedOverPoint (Y true) (hY true)).closedSpinors)

/-- The basis of the harmonic spinors on a disjoint union that consists of two bases. -/
def unionBasis : Basis (Fin (k + l)) ℂ
    (closedOverPoint M (isProperMap_of_isCoproduct h hY)).closedSpinors :=
  ((b.prod c).map (closedSpinorsEquiv h hY hS hc).symm).reindex finSumFinEquiv

theorem closedSpinorsEquiv_left (i : Fin k) :
    closedSpinorsEquiv h hY hS hc (unionBasis h hY hS hc b c (Fin.castAdd l i)) = (b i, 0) := by
  simp [unionBasis]

theorem closedSpinorsEquiv_right (i : Fin l) :
    closedSpinorsEquiv h hY hS hc (unionBasis h hY hS hc b c (Fin.natAdd k i)) = (0, c i) := by
  simp [unionBasis]

end ClosedUnion

/-- Two closed surfaces over the point have a disjoint union, with the bases of both as a basis of
its harmonic spinors, whose determinant is the exterior product of theirs. -/
theorem exists_union_closed (hS : S.IsPoint) {Y Z : EuclideanFamily S} (hY : IsProperMap Y.proj)
    (hZ : IsProperMap Z.proj) {k l : ℕ}
    (b : Basis (Fin k) ℂ (closedOverPoint Y hY).closedSpinors)
    (c : Basis (Fin l) ℂ (closedOverPoint Z hZ).closedSpinors) :
    ∃ (D : Bordism.Over (emptyOver 𝓘(ℝ, Unit) Unit S) (emptyOver _ _ _))
      (w : Union (closedOverPoint Y hY) (closedOverPoint Z hZ) D)
      (d : Basis (Fin (k + l)) ℂ D.closedSpinors),
      (∀ i, w.left.onSurface.IsPullback (d (Fin.castAdd l i)).1 (b i).1 ∧
        w.right.onSurface.IsPullback (d (Fin.castAdd l i)).1 (0 : Z.total.functions ⊤)) ∧
      (∀ i, w.left.onSurface.IsPullback (d (Fin.natAdd k i)).1 (0 : Y.total.functions ⊤) ∧
        w.right.onSurface.IsPullback (d (Fin.natAdd k i)).1 (c i).1) ∧
      ∀ d', Fermion.IsWedge w b.det c.det d' ↔ d' = d.det := by
  refine (EuclideanFamily.exists_isCoproduct (Bool.rec Y Z)).elim fun M h => h.elim fun a h => ?_
  have hW : ∀ i, IsProperMap (Bool.rec Y Z i : EuclideanFamily S).proj := Bool.rec hY hZ
  have he := isPullback_closedSpinorsEquiv h.1 hW hS h.2
  have hl (i) := closedSpinorsEquiv_left h.1 hW hS h.2 b c i
  have hr (i) := closedSpinorsEquiv_right h.1 hW hS h.2 b c i
  have hp (i) (x) := isPullback_spinorPart h.1 hW hS h.2 i x
  refine ⟨_, closedUnion h.1 hW, unionBasis h.1 hW hS h.2 b c, fun i => ⟨?_, ?_⟩,
    fun i => ⟨?_, ?_⟩, fun d' => ⟨fun h => h.eq_det he hl hr, ?_⟩⟩
  · exact (congrArg (Germ.IsPullback _ _) (congrArg (fun x => x.1.1) (hl i))).mp (hp false _)
  · exact (congrArg (Germ.IsPullback _ _) (congrArg (fun x => x.2.1) (hl i))).mp (hp true _)
  · exact (congrArg (Germ.IsPullback _ _) (congrArg (fun x => x.1.1) (hr i))).mp (hp false _)
  · exact (congrArg (Germ.IsPullback _ _) (congrArg (fun x => x.2.1) (hr i))).mp (hp true _)
  · rintro rfl
    exact Fermion.isWedge_det he b c

end FurtherTheory

end
