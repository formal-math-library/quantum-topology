/-
One comparison of cells and surfaces for all boundary types.
-/
import Canon.Lemmas.Supplements.CellularModel.Proofs.CapModule
import Canon.Lemmas.FurtherNotions.CircleCap.FreeBranes
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.IncomingCircles
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.IncomingCircles
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.OpenComparison

/-!
# The cellular category and the category of chains on moduli spaces

Costello's cellular category `OC^d_Λ` and the category of chains on the moduli spaces of surfaces
have the same homology, for any two objects, by isomorphisms that respect gluing along open
boundaries, and along circles if annuli join them with open boundaries.

## Main definitions

* `FurtherNotions.OpenClosedModuli.Opening`: intervals in place of circles.
* `FurtherNotions.OpenClosedModuli.IsExtension`: the comparison of open surfaces, for all surfaces.
* `FurtherNotions.OpenClosedModuli.IsComparison`: what the isomorphisms respect.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_isComparison`: they exist if there are branes.
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension StatementNotions.OpenModuli
open OrientedSimplicialSet Set
open ChainFactorization.CellList (boundaryChain glueChain)
open FurtherNotions.CircleCap FurtherNotions.CircleCapping
open SurfaceFamily (detOrientationTheory)

universe u

noncomputable section

namespace FurtherNotions

variable {L : Type u}

/-- Without outgoing circles the thinnest strips are caps. -/
theorem CircleCapping.exists_isCapping_strip (γ : OpenBoundary L) :
    ∃ (a : OpenClosedModuli.OrientedFamily γ.1 γ.1 0) (e : _) (g : _), IsCapping a.1 e g ∧
      a.cls = (OpenClosedModuli.surfaceCategory L).strip 0 (.refl γ.1) := by
  obtain ⟨a, ha⟩ := OpenClosedModuli.OrientedFamily.exists_isThin 0 (.refl γ.1)
  have h₀ := StatementNotions.OpenModuli.OpenClosedFamily.isEmpty_closed γ
  have h : ∀ k b z, a.1.outgoing k b z = a.1.incoming k b z := fun k b z => by
    have h := ha.1.1 b ⟨k, z⟩
    rwa [OpenClosedModuli.EndPoint.map_refl] at h
  refine ⟨a, Equiv.emptySum _ _, isEmptyElim, ⟨isEmptyElim, fun _ => isEmptyElim, isEmptyElim,
    isEmptyElim, fun b p => .inr ?_, isEmptyElim, isEmptyElim, fun k b z => h (.inr k) b z⟩,
    (OpenClosedModuli.OrientedFamily.strip_eq ha).symm⟩
  obtain ⟨⟨k | k, z⟩, rfl⟩ := ha.1.2 b p
  · exact isEmptyElim k
  · exact ⟨k, z, rfl⟩

namespace OpenClosedModuli

variable {K : Type u} [Field K]

/-- **Cycles are sums of cycles** that have a degree. -/
theorem mem_of_cycles {ι : Type*} {M : ComplexFamily.{u, u} K ι} {a : ι} {p : Submodule K (M.obj a)}
    (h : ∀ {n} z, z ∈ M.deg a n → M.d a z = 0 → z ∈ p) {z : M.obj a} (hz : M.d a z = 0) :
    z ∈ p := by
  classical
  let C := GComplex.ofFamily M a
  have hsum : z = ∑ n ∈ (C.parts z).support, ClosedSector.degreePart M a n z := by
    conv_lhs => rw [← C.coe_parts z, ← DirectSum.sum_support_of (C.parts z), map_sum]
    exact Finset.sum_congr rfl fun n _ => DirectSum.coeLinearMap_of _ _ _
  rw [hsum]
  refine sum_mem fun n _ => h _ (ClosedSector.degreePart_mem n z) ?_
  rw [← sub_add_cancel n 1, ClosedSector.d_degreePart, hz, map_zero]

/-- The complex `C` with degrees raised by `k` and the differential multiplied by `(-1) ^ k`. -/
@[reducible]
def shifted (C : GComplex.{u, u} K) (k : ℤ) : GComplex.{u, u} K where
  carrier := C.carrier
  deg := (GComplex.shift C k).deg
  decomposition := (GComplex.shift C k).decomposition
  d := GComplex.koszul K k • C.d
  d_mem hx := Submodule.smul_mem _ _ ((GComplex.shift C k).d_mem hx)
  d_d x := by simp [C.d_d]

variable [CharZero K] {d : ℤ} {α β δ : OpenClosedBoundary L}

variable (K d) in
/-- Intervals in place of the circles of `α`, for cells and for surfaces. -/
structure Opening (α : OpenClosedBoundary L) where
  /-- The boundaries with intervals in place of circles. -/
  target : OpenBoundary L
  /-- The numbering of the incoming intervals. -/
  inc : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin target.1.numOpen
  /-- The numbering of the outgoing intervals. -/
  out : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin target.1.numOpen
  /-- The annuli that are glued to incoming circles of cells. -/
  annuli : ChainFactorization.SurfaceChains K d target.1 α
  /-- The caps that are glued to outgoing circles of cells. -/
  cap : ChainFactorization.SurfaceChains K d α target.1
  /-- The annuli that are glued to incoming circles of surfaces. -/
  before : OrientedFamily target.1 α 0
  /-- The annuli that are glued to outgoing circles of surfaces. -/
  after : OrientedFamily α target.1 0
  annuli_mem : annuli ∈ chainsOfDegree K d target.1 α 0
  boundaryChain_annuli : boundaryChain K d target.1 α annuli = 0
  isOpening : IsOpening (range fun k => inc (.inl k)) fun β => glueChain K d target.1 α β annuli
  isCaps_cap : ∃ b, IsCaps b (range fun k => out (.inl k)) α.numClosed cap
  isPrecapping_before : ∃ g, IsPrecapping before.1 inc g
  isCapping_after : ∃ g, IsCapping after.1 out g

namespace Opening

variable (K d) in
/-- Open boundaries stay as they are. -/
def ofOpen (b : L) (β : OpenBoundary L) : Opening K d β.1 where
  target := β
  inc := (exists_isPrecapping_strip β).choose_spec.choose
  out := (exists_isCapping_strip β).choose_spec.choose
  annuli := surfaceId K d β.1
  cap := surfaceId K d β.1
  before := (exists_isPrecapping_strip β).choose
  after := (exists_isCapping_strip β).choose
  annuli_mem := surfaceId_mem
  boundaryChain_annuli :=
    (ChainDGCategory.closed (OpenClosed K d L)).id_mem (⟨β.1⟩ : OpenClosed K d L)
  isOpening := by
    have := StatementNotions.OpenModuli.OpenClosedFamily.isEmpty_closed β
    rw [range_eq_empty, show (fun δ => glueChain K d β.1 β.1 δ (surfaceId K d β.1)) =
      fun _ => LinearMap.id from funext fun _ => LinearMap.ext surfaceId_comp]
    exact isOpening_id
  isCaps_cap := by
    have := StatementNotions.OpenModuli.OpenClosedFamily.isEmpty_closed β
    rw [range_eq_empty, β.2]
    exact ⟨b, β.1, β.2, ((isRenumbering_swap surfaceId_mem surfaceId_mem).trans
      (isRenumbering_empty _ _ _)).symm⟩
  isPrecapping_before := ⟨_, (exists_isPrecapping_strip β).choose_spec.choose_spec.choose_spec.1⟩
  isCapping_after := ⟨_, (exists_isCapping_strip β).choose_spec.choose_spec.choose_spec.1⟩

variable (K d α) in
/-- Every boundary type has intervals in place of its circles, from `b` to `b`. -/
theorem exists_opening (b : L) : ∃ A : Opening K d α, ∀ S : Set L, b ∈ S → α.branes ⊆ S →
    A.target.1.branes ⊆ S ∧ branesProj K d S A.annuli = A.annuli ∧
      branesProj K d S A.cap = A.cap := by
  let β : OpenBoundary L := ⟨⟨0, α.numClosed + α.numOpen, Fin.append (fun _ => b) α.src,
    Fin.append (fun _ => b) α.tgt⟩, rfl⟩
  have h₁ : ∀ k, β.1.src (finSumFinEquiv (.inl k)) = b ∧ β.1.tgt (finSumFinEquiv (.inl k)) = b :=
    fun k => ⟨Fin.append_left (fun _ => b) α.src k, Fin.append_left (fun _ => b) α.tgt k⟩
  have h₂ : ∀ k, β.1.src (finSumFinEquiv (.inr k)) = α.src k ∧
      β.1.tgt (finSumFinEquiv (.inr k)) = α.tgt k :=
    fun k => ⟨Fin.append_right (fun _ => b) α.src k, Fin.append_right (fun _ => b) α.tgt k⟩
  obtain ⟨ε, hε⟩ := CircleCap.exists_isCaps K d (α := α) (β := β.1) b rfl finSumFinEquiv h₁ h₂
  obtain ⟨W, g₀, hW⟩ := exists_isPrecapping (α := α) (γ := β) finSumFinEquiv
    (fun k => (h₁ k).1.trans (h₁ k).2.symm) (fun k => (h₂ k).1) fun k => (h₂ k).2
  obtain ⟨A, g, hA⟩ := exists_isCapping (α := α) (β := β) finSumFinEquiv
    (fun k => (h₁ k).1.trans (h₁ k).2.symm) (fun k => (h₂ k).1) fun k => (h₂ k).2
  obtain ⟨o⟩ := nonempty_orientation W
  obtain ⟨o'⟩ := nonempty_orientation A
  refine ⟨⟨β, finSumFinEquiv, finSumFinEquiv, CircleCap.annuli K d b finSumFinEquiv, ε, ⟨W, o⟩,
    ⟨A, o'⟩, CircleCap.annuli_mem _ b, CircleCap.boundaryChain_annuli β.2 _ b h₁ h₂,
    isOpening_annuli β.2 _ b h₁ h₂, ⟨b, hε⟩, ⟨g₀, hW⟩, ⟨g, hA⟩⟩, fun S hb hα =>
      ⟨union_subset (range_subset_iff.2 (finSumFinEquiv.forall_congr_right.1 ?_))
        (range_subset_iff.2 (finSumFinEquiv.forall_congr_right.1 ?_)),
          branesProj_annuli β.2 _ h₁ h₂ hb hα, hε.branesProj_eq hb hα⟩⟩
  · rintro (k | k)
    exacts [mem_of_eq_of_mem (h₁ k).1 hb, mem_of_eq_of_mem (h₂ k).1 (hα (.inl ⟨k, rfl⟩))]
  · rintro (k | k)
    exacts [mem_of_eq_of_mem (h₁ k).2 hb, mem_of_eq_of_mem (h₂ k).2 (hα (.inr ⟨k, rfl⟩))]

variable (A : Opening K d α) (B : Opening K d β)

/-- The boundaries with intervals in place of circles, as an object of the cellular category. -/
abbrev object : OpenClosed K d L := ⟨A.target.1⟩

/-- The annuli that are glued to incoming circles, as a chain of surfaces. -/
def surfaceAnnuli : SurfaceChains (det K d A.target.1 α) :=
  (classEquiv K d A.target.1 α).symm (chain K d A.before.cls)

/-- The annuli that are glued to outgoing circles, as a chain of surfaces. -/
def surfaceCap : SurfaceChains (det K d α A.target.1) :=
  (classEquiv K d α A.target.1).symm (chain K d A.after.cls)

theorem boundary_surfaceAnnuli : SurfaceChains.boundary _ A.surfaceAnnuli = 0 :=
  (classEquiv K d A.target.1 α).injective (by
    rw [classEquiv_boundary, surfaceAnnuli, LinearEquiv.apply_symm_apply,
      OrientedPairing.boundary_chain_zero, map_zero])

theorem boundary_surfaceCap : SurfaceChains.boundary _ A.surfaceCap = 0 :=
  (classEquiv K d α A.target.1).injective (by
    rw [classEquiv_boundary, surfaceCap, LinearEquiv.apply_symm_apply,
      OrientedPairing.boundary_chain_zero, map_zero])

/-- Intervals in place of circles on both sides, for cells. -/
def cells : ChainFactorization.SurfaceChains K d α β →ₗ[K]
    ChainFactorization.SurfaceChains K d A.target.1 B.target.1 :=
  (glueChain K d A.target.1 β B.target.1).flip B.cap ∘ₗ glueChain K d A.target.1 α β A.annuli

/-- Intervals in place of circles on both sides, for surfaces. -/
def surfaces : SurfaceChains (det K d α β) →ₗ[K]
    ((StatementNotions.OpenModuli.surfaceCategory L).hom A.target B.target).Chains K d :=
  capChains K d A.before B.after ∘ₗ (classEquiv K d α β).toLinearMap

theorem boundaryChain_cells {x : ChainFactorization.SurfaceChains K d α β}
    (hx : boundaryChain K d α β x = 0) : boundaryChain K d _ _ (A.cells B x) = 0 := by
  obtain ⟨b, h⟩ := B.isCaps_cap
  have h₁ : boundaryChain K d A.target.1 β (glueChain K d A.target.1 α β A.annuli x) = 0 := by
    rw [A.isOpening.boundary_eq, hx, map_zero]
  refine (boundaryChain_glueChain _ h.mem).trans ?_
  rw [h.boundaryChain_eq_zero, h₁, map_zero, map_zero, LinearMap.zero_apply, zero_add]
  exact smul_zero (M := K) (A := ChainFactorization.SurfaceChains K d _ _) _

/-- The surfaces whose new intervals are alone on their boundary circles. -/
abbrev part : ((StatementNotions.OpenModuli.surfaceCategory L).hom A.target B.target).Part :=
  (rimsPart A.target.1 (range fun k => B.out (.inl k)) ⊓
    entriesPart B.target.1 (range fun k => A.inc (.inl k))).surfaceClasses (detOrientationTheory L)

theorem surfaces_mem {n : ℤ} {x : SurfaceChains (det K d α β)}
    (hx : x ∈ SurfaceChains.ofDegree (det K d α β) n) : A.surfaces B x ∈
      ((StatementNotions.OpenModuli.surfaceCategory L).hom A.target B.target).ofDegree K d
        (n - β.numClosed * d) := by
  obtain ⟨_, hw⟩ := A.isPrecapping_before
  obtain ⟨_, ha⟩ := B.isCapping_after
  exact capChains_mem hw ha (mem_ofDegree_iff.1 hx)

/-- Intervals in place of circles give a quasi-isomorphism. -/
theorem exists_isHomologyIso_surfaces :
    ∃ r : SurfaceChains (det K d α β) →ₗ[K] ((A.part B).projection K d).image.carrier,
      (∀ x, (r x).1 = A.surfaces B x) ∧ IsHomologyIso (SurfaceChains.boundary (det K d α β))
        (GComplex.koszul K (β.numClosed * d) • ((A.part B).projection K d).image.d) r := by
  obtain ⟨_, hw⟩ := A.isPrecapping_before
  obtain ⟨_, ha⟩ := B.isCapping_after
  obtain ⟨r, hr, hq⟩ := IsCapPart.exists_isHomologyIso (K := K) (d := d) (w := A.before)
    (a := B.after) (k := β.numClosed * d) (isCapPart_ends A.inc B.out) hw ha
      ⟨-(β.numClosed * d), by rw [ha.degree_eq]; ring⟩
  exact ⟨r ∘ₗ (classEquiv K d α β).toLinearMap, fun x => hr _,
    IsHomologyIso.comp (.of_bijective (LinearMap.ext fun y => classEquiv_boundary y)
      (classEquiv K d α β).bijective) hq⟩

/-- Cycles of surfaces are boundaries if they are so with intervals in place of circles. -/
theorem surfaces_mem_range_iff {x : SurfaceChains (det K d α β)}
    (hx : SurfaceChains.boundary (det K d α β) x = 0) :
    A.surfaces B x ∈ LinearMap.range (boundary K d _) ↔
      x ∈ LinearMap.range (SurfaceChains.boundary (det K d α β)) := by
  obtain ⟨r, hr, hq⟩ := A.exists_isHomologyIso_surfaces B
  exact hr x ▸ ClosedSector.mem_range_iff_of_isHomologyIso (GComplex.koszul_self _) hq hx

/-- Cycles of cells are boundaries if they are so with intervals in place of circles. -/
theorem cells_mem_range_iff {x : ChainFactorization.SurfaceChains K d α β}
    (hx : boundaryChain K d α β x = 0) :
    A.cells B x ∈ LinearMap.range (boundaryChain K d _ _) ↔
      x ∈ LinearMap.range (boundaryChain K d α β) := by
  obtain ⟨b, hε⟩ := B.isCaps_cap
  obtain ⟨c, hc, hq⟩ := A.isOpening.exists_isHomologyIso A.target.2 hε
  have h : (c x).1 = A.cells B x := hc x
  exact h ▸ ClosedSector.mem_range_iff_of_isHomologyIso (GComplex.koszul_self _) hq hx

/-- Cycles of surfaces are homologous if they are so with intervals in place of circles. -/
theorem sub_mem_range_of_surfaces {x y : SurfaceChains (det K d α β)}
    (hx : SurfaceChains.boundary (det K d α β) x = 0)
    (hy : SurfaceChains.boundary (det K d α β) y = 0) {z}
    (hxz : A.surfaces B x - z ∈ LinearMap.range (boundary K d _))
    (hyz : A.surfaces B y - z ∈ LinearMap.range (boundary K d _)) :
    x - y ∈ LinearMap.range (SurfaceChains.boundary (det K d α β)) := by
  refine (A.surfaces_mem_range_iff B (by rw [map_sub, hx, hy, sub_zero])).1 ?_
  rw [map_sub, ← sub_sub_sub_cancel_right _ _ z]
  exact sub_mem hxz hyz

variable {φ : ∀ α β : OpenBoundary L, ChainFactorization.SurfaceChains K d α.1 β.1 →ₗ[K]
  ((StatementNotions.OpenModuli.surfaceCategory L).hom α β).Chains K d}

/-- **The comparison of open surfaces gives one of surfaces with circles**, which become intervals
that are alone on their boundary circles. -/
theorem exists_isHomologyIso (hφ : IsOpenComparison φ) :
    ∃ ψ : ChainFactorization.SurfaceChains K d α β →ₗ[K] SurfaceChains (det K d α β),
      (∀ {n x}, x ∈ chainsOfDegree K d α β n →
        ψ x ∈ SurfaceChains.ofDegree (det K d α β) n) ∧
      IsHomologyIso (boundaryChain K d α β) (SurfaceChains.boundary (det K d α β)) ψ ∧
      ∀ x, boundaryChain K d α β x = 0 → A.surfaces B (ψ x) - φ _ _ (A.cells B x) ∈
        LinearMap.range (boundary K d _) := by
  let P := endsProjection K d (range fun k => A.inc (.inl k)) (range fun k => B.out (.inl k))
  let Q := (A.part B).projection K d
  obtain ⟨b, hε⟩ := B.isCaps_cap
  obtain ⟨c, hc, hc'⟩ := A.isOpening.exists_isHomologyIso A.target.2 hε
  obtain ⟨r, hr, hr'⟩ := A.exists_isHomologyIso_surfaces B
  have hf := isHomologyIso_smul (isHomologyIso_image (P := P) (Q := Q)
    (hφ.isHomologyIso A.target B.target) fun x hx => hφ.proj _ _ hx) (β.numClosed * d)
  obtain ⟨u, hu, hu', hu''⟩ := exists_homologyInverse (M := moduliComplex K α β)
    (a := det K d α β) (N := (shifted Q.image (β.numClosed * d)).toFamily) (b := ()) (g := r)
    (fun {n x} hx => (congrArg (· ∈ OrientedSimplicialSet.ofDegree K d _ _) (hr x)).mpr
      (A.surfaces_mem B hx)) hr'
  refine ⟨u ∘ₗ (Q.proj.rangeRestrict ∘ₗ φ _ _ ∘ₗ (LinearMap.range P.proj).subtype) ∘ₗ c,
    fun {n x} hx => hu ?_, (hc'.comp hf).comp hu', fun x hx => ?_⟩
  · refine Q.proj_mem (hφ.mem ?_)
    exact (congrArg (· ∈ chainsOfDegree K d _ _ (n - β.numClosed * d)) (hc x)).mpr
      (glueChain_mem (A.isOpening.mem hx) hε.mem)
  · obtain ⟨y, hy⟩ := hu'' _ (d_eq_zero_of_isHomologyIso (hc'.comp hf) hx)
    have h₀ : (c x).1 = A.cells B x := hc x
    have h₁ := hφ.proj (range fun k => A.inc (.inl k)) (range fun k => B.out (.inl k))
      (A.boundaryChain_cells B hx)
    rw [← h₀, show (endsProjection K d _ _).proj (c x).1 = (c x).1 from P.mem_range.1 (c x).2] at h₁
    have h₂ : A.surfaces B (u (Q.proj.rangeRestrict (φ _ _ (c x).1))) -
        Q.proj (φ _ _ (c x).1) ∈ LinearMap.range (boundary K d _) :=
      ⟨GComplex.koszul K (β.numClosed * d) • y.1, (map_smul _ _ _).trans
        ((congrArg Subtype.val hy).trans (congrArg (· - _) (hr _)))⟩
    have h₃ := sub_mem h₂ h₁
    rw [sub_sub_sub_cancel_right] at h₃
    exact h₀ ▸ h₃

section Open

variable (b : L) (γ : OpenBoundary L)

theorem before_cls_ofOpen : (ofOpen K d b γ).before.cls =
    (OpenClosedModuli.surfaceCategory L).strip 0 (.refl γ.1) :=
  (exists_isPrecapping_strip γ).choose_spec.choose_spec.choose_spec.2

theorem after_cls_ofOpen : (ofOpen K d b γ).after.cls =
    (OpenClosedModuli.surfaceCategory L).strip 0 (.refl γ.1) :=
  (exists_isCapping_strip γ).choose_spec.choose_spec.choose_spec.2

/-- **Gluing along open boundaries** with intervals in place of circles. -/
theorem surfaces_comp (C : Opening K d δ) (y : SurfaceChains (det K d γ.1 δ))
    (x : SurfaceChains (det K d α γ.1)) : A.surfaces C (comp K d α γ.1 δ y x) =
      ((StatementNotions.OpenModuli.surfaceCategory L).comp A.target γ C.target).cross K d
        ((ofOpen K d b γ).surfaces C y) (A.surfaces (ofOpen K d b γ) x) := by
  let S := OpenClosedModuli.surfaceCategory L
  let v : (S.hom A.target.1 α).Chains K d := chain K d A.before.cls
  let u : (S.hom δ C.target.1).Chains K d := chain K d C.after.cls
  let X := classEquiv K d α γ.1 x
  let Y := classEquiv K d γ.1 δ y
  have h₁ : (ofOpen K d b γ).surfaces C y =
      (openMap γ C.target).mapChains K d ((S.comp γ.1 δ C.target.1).cross K d u Y) := by
    refine congrArg (fun z => (openMap γ C.target).mapChains K d
      ((S.comp γ.1 δ C.target.1).cross K d u z)) ?_
    refine (congrArg (fun w => (S.comp γ.1 γ.1 δ).cross K d Y (chain K d w))
      (before_cls_ofOpen b γ)).trans (S.comp_stripChain_refl Y)
  have h₂ : A.surfaces (ofOpen K d b γ) x =
      (openMap A.target γ).mapChains K d ((S.comp A.target.1 α γ.1).cross K d X v) := by
    refine congrArg ((openMap A.target γ).mapChains K d) ?_
    exact (congrArg (fun w => (S.comp A.target.1 γ.1 γ.1).cross K d (chain K d w) _)
      (after_cls_ofOpen b γ)).trans (S.stripChain_refl_comp _)
  rw [h₁, h₂, ← Supplements.CellularModel.mapChains_openMap_cross]
  refine congrArg ((openMap A.target C.target).mapChains K d) ?_
  refine (congrArg (fun z => (S.comp A.target.1 δ C.target.1).cross K d u
    ((S.comp A.target.1 α δ).cross K d z v)) (classEquiv_comp y x)).trans ?_
  exact (congrArg _ (S.comp_cross_assoc Y X v)).trans (S.comp_cross_assoc u Y _).symm

theorem surfaces_comp_annuli (C : Opening K d δ) (y : SurfaceChains (det K d α δ)) :
    (ofOpen K d b A.target).surfaces C (comp K d A.target.1 α δ y A.surfaceAnnuli) =
      A.surfaces C y := by
  let S := OpenClosedModuli.surfaceCategory L
  refine congrArg (fun z => (openMap A.target C.target).mapChains K d
    ((S.comp A.target.1 δ C.target.1).cross K d (chain K d C.after.cls) z)) ?_
  refine (congrArg (fun w => (S.comp A.target.1 A.target.1 δ).cross K d _ (chain K d w))
    (before_cls_ofOpen b A.target)).trans ((S.comp_stripChain_refl _).trans
      ((classEquiv_comp _ _).trans ?_))
  exact congrArg _ (LinearEquiv.apply_symm_apply _ _)

theorem surfaces_comp_cap (C : Opening K d δ) (x : SurfaceChains (det K d δ α)) :
    C.surfaces (ofOpen K d b A.target) (comp K d δ α A.target.1 A.surfaceCap x) =
      C.surfaces A x := by
  let S := OpenClosedModuli.surfaceCategory L
  refine congrArg ((openMap C.target A.target).mapChains K d) ?_
  refine (congrArg (fun w => (S.comp C.target.1 A.target.1 A.target.1).cross K d (chain K d w) _)
    (after_cls_ofOpen b A.target)).trans ((S.stripChain_refl_comp _).trans ?_)
  refine (congrArg (fun z => (S.comp C.target.1 δ A.target.1).cross K d z _)
    ((classEquiv_comp _ _).trans (congrArg (fun z => (S.comp δ α A.target.1).cross K d z _)
      (LinearEquiv.apply_symm_apply _ _)))).trans ?_
  exact S.comp_cross_assoc _ _ _

include b in
/-- Cycles of surfaces are boundaries if they are so after gluing annuli to the circles. -/
theorem comp_mem_range_iff {x : SurfaceChains (det K d α β)}
    (hx : SurfaceChains.boundary (det K d α β) x = 0) :
    comp K d A.target.1 α B.target.1 (comp K d α β B.target.1 B.surfaceCap x) A.surfaceAnnuli ∈
        LinearMap.range (SurfaceChains.boundary _) ↔
      x ∈ LinearMap.range (SurfaceChains.boundary (det K d α β)) := by
  let C := ChainDGCategory.closed (OpenClosedChains K d L)
  have h : SurfaceChains.boundary _ (comp K d A.target.1 α B.target.1
      (comp K d α β B.target.1 B.surfaceCap x) A.surfaceAnnuli) = 0 :=
    C.comp_mem (X := ⟨A.target.1⟩) (Y := ⟨α⟩) (Z := ⟨B.target.1⟩) _ _ A.boundary_surfaceAnnuli
      (C.comp_mem (X := ⟨α⟩) (Y := ⟨β⟩) (Z := ⟨B.target.1⟩) _ _ hx B.boundary_surfaceCap)
  have h' := (A.surfaces_comp_annuli b (ofOpen K d b B.target) _).trans (B.surfaces_comp_cap b A x)
  exact ((ofOpen K d b A.target).surfaces_mem_range_iff (ofOpen K d b B.target) h).symm.trans
    (h' ▸ A.surfaces_mem_range_iff B hx)

variable {φ : ∀ α β : OpenBoundary L, ChainFactorization.SurfaceChains K d α.1 β.1 →ₗ[K]
  ((StatementNotions.OpenModuli.surfaceCategory L).hom α β).Chains K d}

/-- **Annuli at incoming circles** in a comparison of cells and surfaces. -/
theorem sub_comp_annuli_mem {C : Opening K d δ} {g : ChainFactorization.SurfaceChains K d α δ}
    {y : SurfaceChains (det K d A.target.1 δ)} {z : SurfaceChains (det K d α δ)}
    (hy : SurfaceChains.boundary _ y = 0) (hz : SurfaceChains.boundary _ z = 0)
    (h : (ofOpen K d b A.target).surfaces C y - φ _ _ ((ofOpen K d b A.target).cells C
      (glueChain K d A.target.1 α δ A.annuli g)) ∈ LinearMap.range (boundary K d _))
    (h' : A.surfaces C z - φ _ _ (A.cells C g) ∈ LinearMap.range (boundary K d _)) :
    y - comp K d A.target.1 α δ z A.surfaceAnnuli ∈ LinearMap.range (SurfaceChains.boundary _) := by
  refine (ofOpen K d b A.target).sub_mem_range_of_surfaces C hy ?_ h ?_
  · exact (ChainDGCategory.closed (OpenClosedChains K d L)).comp_mem (X := ⟨A.target.1⟩) (Y := ⟨α⟩)
      (Z := ⟨δ⟩) A.surfaceAnnuli z A.boundary_surfaceAnnuli hz
  · rw [surfaces_comp_annuli]
    exact (congrArg (fun x => A.surfaces C z - φ A.target C.target
      (glueChain K d A.target.1 δ C.target.1 x C.cap) ∈ LinearMap.range (boundary K d _))
        (surfaceId_comp (glueChain K d A.target.1 α δ A.annuli g))).mpr h'

/-- **Annuli at outgoing circles** in a comparison of cells and surfaces. -/
theorem sub_comp_cap_mem {C : Opening K d δ} {f : ChainFactorization.SurfaceChains K d δ α}
    {y : SurfaceChains (det K d δ A.target.1)} {z : SurfaceChains (det K d δ α)}
    (hy : SurfaceChains.boundary _ y = 0) (hz : SurfaceChains.boundary _ z = 0)
    (h : C.surfaces (ofOpen K d b A.target) y - φ _ _ (C.cells (ofOpen K d b A.target)
      (glueChain K d δ α A.target.1 f A.cap)) ∈ LinearMap.range (boundary K d _))
    (h' : C.surfaces A z - φ _ _ (C.cells A f) ∈ LinearMap.range (boundary K d _)) :
    y - comp K d δ α A.target.1 A.surfaceCap z ∈ LinearMap.range (SurfaceChains.boundary _) := by
  refine C.sub_mem_range_of_surfaces (ofOpen K d b A.target) hy ?_ h ?_
  · exact (ChainDGCategory.closed (OpenClosedChains K d L)).comp_mem (X := ⟨δ⟩) (Y := ⟨α⟩)
      (Z := ⟨A.target.1⟩) z A.surfaceCap hz A.boundary_surfaceCap
  · rw [surfaces_comp_cap]
    exact (congrArg (fun x => C.surfaces A z - φ C.target A.target x ∈
      LinearMap.range (boundary K d _))
        ((glueChain_id _).trans (glueChain_assoc _ _ _).symm)).mpr h'

end Open

end Opening

variable (b : L)
  (φ : ∀ α β : OpenBoundary L, ChainFactorization.SurfaceChains K d α.1 β.1 →ₗ[K]
    ((StatementNotions.OpenModuli.surfaceCategory L).hom α β).Chains K d)
  (A : ∀ α, Opening K d α)
  (ψ : ∀ α β, ChainFactorization.SurfaceChains K d α β →ₗ[K] SurfaceChains (det K d α β))

/-- The maps `ψ` extend the comparison `φ` of open surfaces to surfaces with circles: they agree
with `φ` up to boundaries when the intervals `A` take the place of circles. -/
structure IsExtension : Prop where
  isOpenComparison : IsOpenComparison φ
  eq_ofOpen (α : OpenBoundary L) : A α.1 = .ofOpen K d b α
  mem {α β n} {x : ChainFactorization.SurfaceChains K d α β} :
    x ∈ chainsOfDegree K d α β n → ψ α β x ∈ SurfaceChains.ofDegree (det K d α β) n
  isHomologyIso α β :
    IsHomologyIso (boundaryChain K d α β) (SurfaceChains.boundary (det K d α β)) (ψ α β)
  surfaces {α β x} : boundaryChain K d α β x = 0 → (A α).surfaces (A β) (ψ α β x) -
    φ _ _ ((A α).cells (A β) x) ∈ LinearMap.range (boundary K d _)

variable (K d) in
/-- **The comparison of open surfaces extends** to surfaces with circles. -/
theorem exists_isExtension : ∃ φ A ψ, IsExtension (K := K) (d := d) b φ A ψ := by
  obtain ⟨φ, hφ⟩ := exists_isOpenComparison K d L
  have key (α : OpenClosedBoundary L) : ∃ A : Opening K d α, ∀ h : α.numClosed = 0,
      A = .ofOpen K d b ⟨α, h⟩ := by
    by_cases h : α.numClosed = 0
    · exact ⟨.ofOpen K d b ⟨α, h⟩, fun _ => rfl⟩
    · exact ⟨(Opening.exists_opening K d α b).choose, fun h' => absurd h' h⟩
  choose A hA using key
  choose ψ h₁ h₂ h₃ using fun α β => (A α).exists_isHomologyIso (A β) hφ
  exact ⟨φ, A, ψ, hφ, fun α => hA α.1 α.2, h₁ _ _, h₂, h₃ _ _ _⟩

/-- The maps `φ` compare the dg structure `C` of the cellular category with the dg structure `D` of
the chains on moduli spaces.  They are isomorphisms on homology and keep degrees.  Up to boundaries
they respect the composition of cycles at objects without circles.  They also respect the gluing of
cycles along the circles of any object `Y` if one of the two surfaces is glued to the circles by way
of annuli between the circles and open boundaries. -/
structure IsComparison (C : ChainDGCategory K (OpenClosed K d L))
    (D : ChainDGCategory K (OpenClosedChains K d L)) (φ : ∀ X Y : OpenClosed K d L,
      (X ⟶ Y) →ₗ[K] ((⟨X.boundary⟩ : OpenClosedChains K d L) ⟶ ⟨Y.boundary⟩)) : Prop where
  isHomologyIso X Y : IsHomologyIso (C.d X Y) (D.d _ _) (φ X Y)
  mem X Y n : ∀ f ∈ C.homDeg X Y n, φ X Y f ∈ D.homDeg _ _ n
  comp X Y Z f g : Y.boundary.numClosed = 0 → C.d X Y f = 0 → C.d Y Z g = 0 →
    φ X Z (f ≫ g) - φ X Y f ≫ φ Y Z g ∈ LinearMap.range (D.d _ _)
  circles Y : ∃ A : Opening K d Y.boundary,
    (∀ X Z f g, C.d X A.object f = 0 → C.d Y Z g = 0 →
      φ X Z ((f ≫ A.annuli) ≫ g) - (φ X A.object f ≫ A.surfaceAnnuli) ≫ φ Y Z g ∈
        LinearMap.range (D.d _ _)) ∧
    ∀ X Z f g, C.d X Y f = 0 → C.d A.object Z g = 0 →
      φ X Z (f ≫ A.cap ≫ g) - φ X Y f ≫ A.surfaceCap ≫ φ A.object Z g ∈ LinearMap.range (D.d _ _)

variable {b φ A ψ}

namespace IsExtension

variable (H : IsExtension b φ A ψ)

include H

/-- **Extensions respect gluing along open boundaries**, up to boundaries. -/
theorem areHomologous_comp {X Y Z : OpenClosed K d L} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hY : Y.boundary.numClosed = 0) (hf : ChainDGCategory.d X Y f = 0)
    (hg : ChainDGCategory.d Y Z g = 0) :
    let Φ (X Y : OpenClosed K d L) : (X ⟶ Y) →ₗ[K] ((⟨X.boundary⟩ : OpenClosedChains K d L) ⟶
      ⟨Y.boundary⟩) := ψ X.boundary Y.boundary
    AreHomologous (Φ X Z (f ≫ g)) (Φ X Y f ≫ Φ Y Z g) := by
  intro Φ
  refine mem_of_cycles (M := CellChains K d L) (a := (Y.boundary, Z.boundary))
    (p := (LinearMap.range (ChainDGCategory.d _ _)).comap (Φ X Z ∘ₗ Linear.leftComp K Z f -
      Linear.leftComp K _ (Φ X Y f) ∘ₗ Φ Y Z)) (fun {q} (g : Y ⟶ Z)
        (hq : g ∈ ChainDGCategory.homDeg Y Z q) (hg : ChainDGCategory.d Y Z g = 0) => ?_) hg
  let γ : OpenBoundary L := ⟨Y.boundary, hY⟩
  let S := StatementNotions.OpenModuli.surfaceCategory L
  have e : A γ.1 = .ofOpen K d b γ := H.eq_ofOpen γ
  have hd {X Y : OpenClosed K d L} {f : X ⟶ Y} (hf : ChainDGCategory.d X Y f = 0) :
      SurfaceChains.boundary (det K d X.boundary Y.boundary) (ψ X.boundary Y.boundary f) = 0 :=
    d_eq_zero_of_isHomologyIso (H.isHomologyIso _ _) hf
  have hfg : ChainDGCategory.d X Z (f ≫ g) = 0 := by
    rw [ChainDGCategory.d_comp f hq, hf, hg, Limits.comp_zero, Limits.zero_comp, smul_zero,
      add_zero]
  obtain ⟨_, hε⟩ := (A Z.boundary).isCaps_cap
  let a := (A X.boundary).target
  let c := (A Z.boundary).target
  let x := glueChain K d a.1 X.boundary γ.1 (A X.boundary).annuli f
  let y := glueChain K d γ.1 Z.boundary c.1 g (A Z.boundary).cap
  let F : S.object K d a ⟶ S.object K d γ :=
    (A X.boundary).surfaces (.ofOpen K d b γ) (ψ X.boundary γ.1 f)
  let G : S.object K d γ ⟶ S.object K d c :=
    (Opening.ofOpen K d b γ).surfaces (A Z.boundary) (ψ γ.1 Z.boundary g)
  have hx : boundaryChain K d a.1 γ.1 x = 0 :=
    ((A X.boundary).isOpening.boundary_eq _ f).trans ((congrArg _ hf).trans (map_zero _))
  have e₂ : (Opening.ofOpen K d b γ).cells (A Z.boundary) g = y :=
    congrArg (fun z => glueChain K d _ _ _ z _) (surfaceId_comp g)
  have hy : boundaryChain K d γ.1 c.1 y = 0 :=
    e₂ ▸ (Opening.ofOpen K d b γ).boundaryChain_cells (A Z.boundary) hg
  have p₁ : AreHomologous F (φ a γ x) := by
    have h := H.surfaces (α := X.boundary) (β := γ.1) hf
    rw [e] at h
    have e' : (A X.boundary).cells (.ofOpen K d b γ) f = x := glueChain_id x
    rw [e'] at h
    exact h
  have p₂ : AreHomologous G (φ γ c y) := by
    have h := H.surfaces (α := γ.1) (β := Z.boundary) hg
    rw [e, e₂] at h
    exact h
  have p₃ : AreHomologous (X := S.object K d a) (Y := S.object K d c)
      ((A X.boundary).surfaces (A Z.boundary) (ψ X.boundary Z.boundary (f ≫ g)))
      (φ a c (glueChain K d a.1 γ.1 c.1 x y)) := by
    have h := H.surfaces (α := X.boundary) (β := Z.boundary) hfg
    have e' : (A X.boundary).cells (A Z.boundary) (f ≫ g) = glueChain K d a.1 γ.1 c.1 x y :=
      (congrArg (fun z => glueChain K d _ _ _ z _) ((A X.boundary).isOpening.glue hY f g)).trans
        (glueChain_assoc _ _ _)
    rw [e'] at h
    exact h
  have p₄ : AreHomologous (X := S.object K d a) (Y := S.object K d c)
      (φ a c (glueChain K d a.1 γ.1 c.1 x y)) (F ≫ G) := by
    have hφx : ChainDGCategory.d (S.object K d a) (S.object K d γ) (φ a γ x) = 0 :=
      d_eq_zero_of_isHomologyIso (H.isOpenComparison.isHomologyIso a γ) hx
    have hφy : ChainDGCategory.d (S.object K d γ) (S.object K d c) (φ γ c y) = 0 :=
      d_eq_zero_of_isHomologyIso (H.isOpenComparison.isHomologyIso γ c) hy
    have hF : ChainDGCategory.d _ _ F = 0 := by
      obtain ⟨k, hk⟩ := p₁
      have h := (congrArg (ChainDGCategory.d (S.object K d a) (S.object K d γ)) hk).symm.trans
        (ChainDGCategory.d_d k)
      rwa [map_sub, hφx, sub_zero] at h
    have hq' := glueChain_mem hq hε.mem
    exact AreHomologous.trans (H.isOpenComparison.glue hx hq' hy) (AreHomologous.trans
      (.comp_left hF p₂) (.comp_right p₁ (H.isOpenComparison.mem hq') hφy)).symm
  let u : (⟨X.boundary⟩ : OpenClosedChains K d L) ⟶ ⟨Y.boundary⟩ := ψ X.boundary Y.boundary f
  let v : (⟨Y.boundary⟩ : OpenClosedChains K d L) ⟶ ⟨Z.boundary⟩ := ψ Y.boundary Z.boundary g
  have hu : ChainDGCategory.d _ _ u = 0 := hd hf
  have hv : ChainDGCategory.d _ _ v = 0 := hd hg
  have hv' : v ∈ ChainDGCategory.homDeg _ _ q := H.mem hq
  have huv : ChainDGCategory.d _ _ (u ≫ v) = 0 := by
    rw [ChainDGCategory.d_comp u hv', hu, hv, Limits.comp_zero, Limits.zero_comp, smul_zero,
      add_zero]
  refine ((A X.boundary).surfaces_mem_range_iff (A Z.boundary)
    (x := ψ X.boundary Z.boundary (f ≫ g) - comp K d X.boundary γ.1 Z.boundary
      (ψ γ.1 Z.boundary g) (ψ X.boundary γ.1 f)) ((map_sub _ _ _).trans
        ((congrArg₂ (fun z w : SurfaceChains (det K d X.boundary Z.boundary) => z - w)
          (hd hfg) huv).trans (sub_zero _)))).1 ?_
  rw [map_sub, (A X.boundary).surfaces_comp b γ]
  exact AreHomologous.trans p₃ p₄

/-- **Extensions respect annuli at incoming circles**, up to boundaries. -/
theorem sub_comp_annuli_mem {g : ChainFactorization.SurfaceChains K d α δ}
    (hg : boundaryChain K d α δ g = 0) :
    ψ (A α).target.1 δ (glueChain K d (A α).target.1 α δ (A α).annuli g) -
      comp K d (A α).target.1 α δ (ψ α δ g) (A α).surfaceAnnuli ∈
        LinearMap.range (SurfaceChains.boundary (det K d (A α).target.1 δ)) := by
  have hg' : boundaryChain K d (A α).target.1 δ
      (glueChain K d (A α).target.1 α δ (A α).annuli g) = 0 :=
    ((A α).isOpening.boundary_eq _ g).trans ((congrArg _ hg).trans (map_zero _))
  have h := H.surfaces hg'
  rw [H.eq_ofOpen (A α).target] at h
  exact (A α).sub_comp_annuli_mem b (d_eq_zero_of_isHomologyIso (H.isHomologyIso _ _) hg')
    (d_eq_zero_of_isHomologyIso (H.isHomologyIso _ _) hg) h (H.surfaces hg)

/-- **Extensions respect annuli at outgoing circles**, up to boundaries. -/
theorem sub_comp_cap_mem {f : ChainFactorization.SurfaceChains K d δ α}
    (hf : boundaryChain K d δ α f = 0) :
    ψ δ (A α).target.1 (glueChain K d δ α (A α).target.1 f (A α).cap) -
      comp K d δ α (A α).target.1 (A α).surfaceCap (ψ δ α f) ∈
        LinearMap.range (SurfaceChains.boundary (det K d δ (A α).target.1)) := by
  have hf' : boundaryChain K d δ (A α).target.1
      (glueChain K d δ α (A α).target.1 f (A α).cap) = 0 :=
    (ChainDGCategory.closed (OpenClosed K d L)).comp_mem (X := ⟨δ⟩) (Y := ⟨α⟩)
      (Z := (A α).object) f (A α).cap hf (A α).isCaps_cap.choose_spec.boundaryChain_eq_zero
  have h := H.surfaces hf'
  rw [H.eq_ofOpen (A α).target] at h
  exact (A α).sub_comp_cap_mem b (d_eq_zero_of_isHomologyIso (H.isHomologyIso _ _) hf')
    (d_eq_zero_of_isHomologyIso (H.isHomologyIso _ _) hf) h (H.surfaces hf)

/-- Extensions compare the two categories. -/
theorem isComparison : IsComparison (@OpenClosed.chainDGCategory K _ _ d L)
    (@OpenClosedChains.chainDGCategory K _ _ d L) fun X Y => ψ X.boundary Y.boundary := by
  let Φ (X Y : OpenClosed K d L) : (X ⟶ Y) →ₗ[K] ((⟨X.boundary⟩ : OpenClosedChains K d L) ⟶
    ⟨Y.boundary⟩) := ψ X.boundary Y.boundary
  have hΦ {X Y : OpenClosed K d L} {f : X ⟶ Y} (hf : ChainDGCategory.d X Y f = 0) :
      ChainDGCategory.d _ _ (Φ X Y f) = 0 := d_eq_zero_of_isHomologyIso (H.isHomologyIso _ _) hf
  refine ⟨fun X Y => H.isHomologyIso _ _, fun X Y n f hf => H.mem hf,
    fun X Y Z f g hY hf hg => H.areHomologous_comp hY hf hg, fun Y => ⟨A Y.boundary,
      fun X Z f g hf hg => ?_, fun X Z f g hf hg => ?_⟩⟩
  · let B := A Y.boundary
    let t : B.object ⟶ Y := B.annuli
    let s : (⟨B.target.1⟩ : OpenClosedChains K d L) ⟶ ⟨Y.boundary⟩ := B.surfaceAnnuli
    have h : AreHomologous (Φ B.object Z (t ≫ g)) (s ≫ Φ Y Z g) := H.sub_comp_annuli_mem hg
    suffices AreHomologous (Φ X Z ((f ≫ t) ≫ g)) ((Φ X B.object f ≫ s) ≫ Φ Y Z g) from this
    rw [Category.assoc, Category.assoc]
    exact (H.areHomologous_comp (Y := B.object) B.target.2 hf
      ((ChainDGCategory.closed _).comp_mem t g B.boundaryChain_annuli hg)).trans
        (.comp_left (hΦ hf) h)
  · let B := A Y.boundary
    let t : Y ⟶ B.object := B.cap
    let s : (⟨Y.boundary⟩ : OpenClosedChains K d L) ⟶ ⟨B.target.1⟩ := B.surfaceCap
    have h : AreHomologous (Φ X B.object (f ≫ t)) (Φ X Y f ≫ s) := H.sub_comp_cap_mem hf
    suffices AreHomologous (Φ X Z (f ≫ t ≫ g)) (Φ X Y f ≫ s ≫ Φ B.object Z g) from this
    rw [← Category.assoc, ← Category.assoc]
    refine (H.areHomologous_comp (Y := B.object) B.target.2 ((ChainDGCategory.closed _).comp_mem f t
      hf B.isCaps_cap.choose_spec.boundaryChain_eq_zero) hg).trans ?_
    rw [AreHomologous, ← Preadditive.sub_comp]
    refine mem_of_cycles (M := CellChains K d L) (a := (B.target.1, Z.boundary))
      (p := (LinearMap.range (ChainDGCategory.d _ _)).comap (Linear.leftComp K _
        (Φ X B.object (f ≫ t) - Φ X Y f ≫ s) ∘ₗ Φ B.object Z))
          (fun {q} (g : B.object ⟶ Z) hq hg => ?_) hg
    have h' : AreHomologous (Φ X B.object (f ≫ t) ≫ Φ B.object Z g)
      ((Φ X Y f ≫ s) ≫ Φ B.object Z g) := h.comp_right (H.mem hq) (hΦ hg)
    rwa [AreHomologous, ← Preadditive.sub_comp] at h'

end IsExtension

variable (K d L) in
/-- **Cells and surfaces have the same homology**, between any two boundaries and compatibly with
gluing along open boundaries, and along circles by way of annuli that end at open boundaries. -/
theorem exists_isComparison [Nonempty L] : ∃ φ, IsComparison
    (@OpenClosed.chainDGCategory K _ _ d L) (@OpenClosedChains.chainDGCategory K _ _ d L) φ :=
  let ⟨b⟩ := ‹Nonempty L›
  let ⟨_, _, _, h⟩ := exists_isExtension K d b
  ⟨_, h.isComparison⟩

/-- **The complexes of morphisms of the cellular category** have the homology of the chains on the
moduli spaces of surfaces. -/
theorem exists_isHomologyIso_hom [Nonempty L] (X Y : OpenClosed K d L) :
    ∃ φ : (X ⟶ Y) →ₗ[K] SurfaceChains (det K d X.boundary Y.boundary),
      IsHomologyIso (OpenClosed.chainDGCategory.d X Y) (SurfaceChains.boundary _) φ :=
  let ⟨_, h⟩ := exists_isComparison L K d
  ⟨_, h.isHomologyIso X Y⟩

end OpenClosedModuli

end FurtherNotions

end
