/-
Capping surfaces as caps in the category of chains on moduli spaces.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CapDegree
import Canon.Lemmas.FurtherNotions.CircleCapping.CappingExists
import Canon.Lemmas.FurtherNotions.CircleCapping.CappingUnion
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.CapHomology
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenChains
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.AllCaps
import Canon.FurtherNotions.OpenClosedModuli.OpenInclusion

/-!
# Caps in the category of chains on moduli spaces

Composition with an annulus for each circle and the thinnest strips identifies the chains on the
moduli spaces of surfaces with outgoing circles with those of open surfaces whose new boundaries are
alone on their boundary circles.  The cellular category has caps with the same rims.

## Main definitions

* `FurtherNotions.CircleCapping.IsCapChain`: the chain of a capping surface.

## Main results

* `FurtherNotions.CircleCapping.IsCapChain.isModuliCap`
* `FurtherNotions.CircleCapping.isModuliCap_tensorHom`
* `FurtherNotions.CircleCapping.exists_isCapChain_isCaps`: every boundary type has caps of both kinds.
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension Set Simplicial
open DGSymmetricMonoidalCategory StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

open OpenClosedModuli (OpenClosedChains classEquiv classEquiv_boundary classEquiv_comp
  classEquiv_union det equiv_open mem_ofDegree_iff nonempty_orientation openMap)

variable {K : Type u} [Field K] {d : ℤ} {L : Type u} {α α' : OpenClosedBoundary L}
  {β β' : OpenBoundary L} {J : Set (Fin β.1.numOpen)} {J' : Set (Fin β'.1.numOpen)}

/-- The chain `x` is a capping surface, whose new open boundaries are those in `J`. -/
def IsCapChain (J : Set (Fin β.1.numOpen)) (x : SurfaceChains (det K d α β.1)) : Prop :=
  ∃ (a : OpenClosedModuli.OrientedFamily α β.1 0) (e : _) (g : _), IsCapping a.1 e g ∧
    range (fun k => e (.inl k)) = J ∧
      classEquiv K d α β.1 x = OrientedSimplicialSet.chain K d a.cls

section Chains

variable {x : SurfaceChains (det K d α β.1)} {x' : SurfaceChains (det K d α' β'.1)}

/-- Unions of capping surfaces. -/
theorem IsCapChain.union (h : IsCapChain J x) (h' : IsCapChain J' x') :
    IsCapChain (β := β.union β') (unionRims J J')
      (OpenClosedModuli.union K d α β.1 α' β'.1 x x') := by
  obtain ⟨a, e, g, ha, rfl, hx⟩ := h
  obtain ⟨a', e', g', ha', rfl, hx'⟩ := h'
  obtain ⟨z, hz⟩ := OpenClosedModuli.OrientedFamily.exists_isUnion a a'
  obtain ⟨e'', g'', h, hr⟩ := ha.union ha' hz.choose_spec.choose_spec.choose
  refine ⟨z, e'', g'', h, hr, ?_⟩
  rw [classEquiv_union, hx, hx']
  refine (OrientedPairing.cross_vertex_right _ a.cls a'.cls (𝟙 _)).trans ?_
  refine congrArg _ ((congrArg (((OpenClosedModuli.surfaceCategory L).union α β.1 α' β'.1).toFun 0
    a.cls) ?_).trans (OpenClosedModuli.OrientedFamily.union_cls hz))
  exact CategoryTheory.Functor.map_id_apply _ _ _

/-- Every boundary type has a capping surface. -/
theorem exists_isCapChain (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen)
    (hc : ∀ k, β.1.src (e (.inl k)) = β.1.tgt (e (.inl k)))
    (he : ∀ k, β.1.src (e (.inr k)) = α.src k ∧ β.1.tgt (e (.inr k)) = α.tgt k) :
    ∃ x : SurfaceChains (det K d α β.1), IsCapChain (range fun k => e (.inl k)) x := by
  obtain ⟨A, g, hA⟩ := exists_isCapping e hc (fun k => (he k).1) fun k => (he k).2
  obtain ⟨o⟩ := nonempty_orientation A
  exact ⟨(classEquiv K d α β.1).symm (OrientedSimplicialSet.chain K d
    (OpenClosedModuli.OrientedFamily.cls ⟨A, o⟩)), ⟨A, o⟩, e, g, hA, rfl,
      LinearEquiv.apply_symm_apply _ _⟩

theorem IsCapChain.mem (h : IsCapChain J x) :
    x ∈ SurfaceChains.ofDegree (det K d α β.1) (-(α.numClosed * d)) := by
  obtain ⟨a, e, g, ha, -, hx⟩ := h
  have h := OrientedSimplicialSet.chain_mem (K := K) (d := d) a.cls
  rw [OpenClosedModuli.OrientedFamily.degree_cls, ha.degree_eq, ← hx,
    show (0 : ℕ) + d * -α.numClosed = -(α.numClosed * d) by push_cast; ring] at h
  exact mem_ofDegree_iff.2 h

theorem IsCapChain.boundary_eq_zero (h : IsCapChain J x) :
    SurfaceChains.boundary (det K d α β.1) x = 0 := by
  obtain ⟨a, e, g, -, -, hx⟩ := h
  refine (classEquiv K d α β.1).injective ?_
  rw [classEquiv_boundary, hx, map_zero]
  exact OrientedPairing.boundary_chain_zero _

variable [CharZero K]

/-- **Capping surfaces are caps.** -/
theorem IsCapChain.isModuliCap (h : IsCapChain J x) :
    IsModuliCap (i := OpenClosedChains.openInclusion K d L) (b := ⟨α⟩) J (α.numClosed * d) x := by
  refine ⟨h.mem, h.boundary_eq_zero, fun c => ?_⟩
  obtain ⟨a, e, g, ha, rfl, hx⟩ := h
  obtain ⟨r, hr, hr'⟩ := ha.exists_isHomologyIso (γ := c.boundary) (K := K)
    (d := d) (k := α.numClosed * d) ⟨-(α.numClosed * d), by rw [ha.degree_eq]; ring⟩
  refine ⟨r ∘ₗ (classEquiv K d c.boundary.1 α).toLinearMap, fun y z hz => ?_,
    IsHomologyIso.comp (.of_bijective (LinearMap.ext fun y => ?_)
      (classEquiv K d c.boundary.1 α).bijective) hr'⟩
  swap
  · exact classEquiv_boundary y
  have h₁ := (hr (classEquiv K d c.boundary.1 α y)).trans (congrArg ((openMap c.boundary β).mapChains
    K d) ((congrArg (fun v => ((OpenClosedModuli.surfaceCategory L).comp c.boundary.1 α β.1).cross
      K d v (classEquiv K d c.boundary.1 α y)) hx.symm).trans (classEquiv_comp x y).symm))
  refine h₁.trans (Eq.trans ?_ (Category.comp_id _).symm)
  exact (congrArg (fun v => (openMap c.boundary β).mapChains K d (classEquiv K d _ _ v))
    hz.symm).trans (equiv_open K d z).symm

variable (K d α) in
/-- **Every boundary type has caps**, by surfaces and by cells, with the same rims. -/
theorem exists_isCapChain_isCaps (b : L) : ∃ (β : OpenBoundary L) (J : Set (Fin β.1.numOpen))
    (x : SurfaceChains (det K d α β.1)) (y : ChainFactorization.SurfaceChains K d α β.1),
      IsCapChain J x ∧ CircleCap.IsCaps b J α.numClosed y := by
  let β : OpenBoundary L := ⟨⟨0, α.numClosed + α.numOpen, Fin.append (fun _ => b) α.src,
    Fin.append (fun _ => b) α.tgt⟩, rfl⟩
  have h₁ : ∀ k, β.1.src (finSumFinEquiv (.inl k)) = b ∧ β.1.tgt (finSumFinEquiv (.inl k)) = b :=
    fun k => ⟨Fin.append_left (fun _ => b) α.src k, Fin.append_left (fun _ => b) α.tgt k⟩
  have h₂ : ∀ k, β.1.src (finSumFinEquiv (.inr k)) = α.src k ∧
      β.1.tgt (finSumFinEquiv (.inr k)) = α.tgt k :=
    fun k => ⟨Fin.append_right (fun _ => b) α.src k, Fin.append_right (fun _ => b) α.tgt k⟩
  obtain ⟨x, hx⟩ := exists_isCapChain (K := K) (d := d) (α := α) (β := β) finSumFinEquiv
    (fun k => (h₁ k).1.trans (h₁ k).2.symm) h₂
  obtain ⟨y, hy⟩ := CircleCap.exists_isCaps K d (α := α) (β := β.1) b rfl finSumFinEquiv h₁ h₂
  exact ⟨β, _, x, y, hx, hy⟩

end Chains

variable [CharZero K] {b b' : OpenClosedChains K d L}
  {x : b ⟶ (OpenClosedChains.openInclusion K d L).obj ⟨β⟩}
  {x' : b' ⟶ (OpenClosedChains.openInclusion K d L).obj ⟨β'⟩}

/-- Unions of capping surfaces are caps. -/
theorem isModuliCap_tensorHom (hx : IsCapChain (α := b.boundary) J x)
    (hx' : IsCapChain (α := b'.boundary) J' x') :
    IsModuliCap (b := tensorObj b b') (β := β.union β') (unionRims J J')
      (b.boundary.numClosed * d + b'.boundary.numClosed * d)
        (tensorHom x x' ≫ (OpenClosedChains.openInclusion K d L).μ ⟨β⟩ ⟨β'⟩) := by
  have h := (hx.union hx').isModuliCap
  rw [show ((b.boundary.union b'.boundary).numClosed : ℤ) * d =
    b.boundary.numClosed * d + b'.boundary.numClosed * d by
      rw [← add_mul, ← Nat.cast_add]; rfl] at h
  exact (Category.comp_id (tensorHom x x')).symm ▸ h

end FurtherNotions.CircleCapping

end
