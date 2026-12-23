/-
Serre duality for line bundles that are pulled back to nodal curves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FrameForms

/-!
# Serre duality

Let `φ` be a map of a nodal curve `C` to the sphere.  Two disjoint finite sets `S` and `T` of smooth
points that meet every component give a cover of `C` by two affine open sets, the complements.  The
cohomology `H¹(C, φ^* O(l))` is that of the cover: the sections over the intersection, modulo the
sums of sections over the two sets.  It is dual to the space of the regular differentials with
values in `φ^* O(-l)`, by the sum of the residues at `T`.

## Main definitions

* `GromovWitten.FixedMaps.lineCohomology`: the cohomology of the cover.
* `GromovWitten.FixedMaps.residuePairing`: the sum of the residues.

## Main results

* `GromovWitten.FixedMaps.serreDuality`
-/

open Filter Set Topology Module RiemannSurface StableMappingClass.Moduli TopologicalRecursion
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ}

/-- The **cohomology `H¹(C, φ^* O(l))`** of the cover of a nodal curve `C` by the complements of two
sets `S` and `T` of points: the sections over the intersection, which have poles in `S` and `T`,
modulo the sums of sections over the two open sets. -/
abbrev lineCohomology (node : κ → Y × Y) (φ : Y → OnePoint ℂ) (l : ℤ) (S T : Set Y) : Type _ :=
  polarSections node φ l (S ∪ T) ⧸ (polarSections node φ l S ⊔ polarSections node φ l T).submoduleOf
    (polarSections node φ l (S ∪ T))

variable [Finite κ] {S T : Finset Y}

variable (node φ l) in
/-- The **sum of the residues** at the points of `T` of the products of the sections of `φ^* O(l)`
with poles in `R` and the regular differentials with values in `φ^* O(-l)`. -/
def residuePairing (hφ : Continuous φ) (hT : Disjoint (branches node) T) (R : Set Y) :
    polarSections node φ l R →ₗ[ℂ] Dual ℂ (lineForms node φ (-l)) :=
  LinearMap.mk₂ ℂ (fun v θ => ∑ x ∈ T, residueAt (lineProduct φ v.1 θ.1) x)
    (fun v w θ => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      add_mul _ _ _)).trans (residue_add
        (meromorphicAt_lineProduct hφ v.2 θ.2 (disjoint_right.1 hT hx))
        (meromorphicAt_lineProduct hφ w.2 θ.2 (disjoint_right.1 hT hx)))).trans
          Finset.sum_add_distrib)
    (fun c v θ => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      mul_assoc _ _ _)).trans (residue_const_mul
        (meromorphicAt_lineProduct hφ v.2 θ.2 (disjoint_right.1 hT hx)) c)).trans
          (Finset.mul_sum _ _ _).symm)
    (fun v θ η => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      mul_add _ _ _)).trans (residue_add
        (meromorphicAt_lineProduct hφ v.2 θ.2 (disjoint_right.1 hT hx))
        (meromorphicAt_lineProduct hφ v.2 η.2 (disjoint_right.1 hT hx)))).trans
          Finset.sum_add_distrib)
    fun c v θ => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      mul_left_comm _ _ _)).trans (residue_const_mul
        (meromorphicAt_lineProduct hφ v.2 θ.2 (disjoint_right.1 hT hx)) c)).trans
          (Finset.mul_sum _ _ _).symm

theorem residuePairing_apply (hφ : Continuous φ) (hT : Disjoint (branches node) T) {R : Set Y}
    (v : polarSections node φ l R) (θ : lineForms node φ (-l)) :
    residuePairing node φ l hφ hT R v θ = ∑ x ∈ T, residueAt (lineProduct φ v.1 θ.1) x :=
  rfl

section Duality

variable [CompactSpace Y] (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
  (hn : ∀ k, φ (node k).1 = φ (node k).2)
  (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
  (hT : Disjoint (branches node) T) (hST : Disjoint S T)

include hn hinj hST in
/-- **The sections over `C ∖ (S ∪ T)` that are orthogonal to all regular differentials** are sums of
sections over `C ∖ S` and `C ∖ T`. -/
theorem ker_residuePairing : LinearMap.ker (residuePairing node φ l hφ.continuous hT (S ∪ T)) =
    (polarSections node φ l S ⊔ polarSections node φ l T).submoduleOf
      (polarSections node φ l (S ∪ T)) := by
  classical
  have hfin : (branches node).Finite := (finite_range _).union (finite_range _)
  refine le_antisymm (fun v hv => ?_) fun v hv => ?_
  · obtain ⟨s, Q, hs, hQ⟩ := exists_isLineFrame hφ l hfin
    set A : Finset Y := hfin.toFinset ∪ Q ∪ T
    have hA : branches node ∪ Q ⊆ A := by
      rw [Finset.coe_union, Finset.coe_union, hfin.coe_toFinset]
      exact subset_union_left
    have hTA : T ⊆ A := Finset.subset_union_right
    have hvm : ∀ x, _root_.MeromorphicAt (v.1 (frameAt φ x) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      fun x => ((v.2.1 _ x).1 (ne_framePole_frameAt φ x)).1
    have hg : (fun x z => if x ∈ T then v.1 (frameAt φ x) ((chartAt ℂ x).symm z) *
        (s (frameAt φ x) ((chartAt ℂ x).symm z))⁻¹ else 0 : Y → ℂ → ℂ) ∈ meromorphicGerms A :=
      fun x _ => by
        by_cases hx : x ∈ T
        · simp only [if_pos hx]
          exact (hvm x).mul (hs.meromorphicAt hφ.continuous x).inv
        · simp only [if_neg hx]
          exact MeromorphicAt.const 0 _
    have hgv : ∀ x ∈ T, ∀ᶠ z in 𝓝[≠] chartAt ℂ x x, (if x ∈ T then v.1 (frameAt φ x)
        ((chartAt ℂ x).symm z) * (s (frameAt φ x) ((chartAt ℂ x).symm z))⁻¹ else 0) *
          s (frameAt φ x) ((chartAt ℂ x).symm z) = v.1 (frameAt φ x) ((chartAt ℂ x).symm z) :=
      fun x hx => by
        filter_upwards [hs.eventually_ne_zero hφ.continuous x] with z hz
        rw [if_pos hx, inv_mul_cancel_right₀ hz]
    obtain ⟨u, hu, huv⟩ := hs.exists_polarSection hφ hn hQ hA hinj hTA (g := ⟨_, hg⟩)
      (fun x hx => funext fun z => if_neg hx) fun θ => by
        rw [germPairing_apply, ← Finset.sum_subset hTA fun x _ hx => ?_]
        · refine Eq.trans ?_ (LinearMap.congr_fun (LinearMap.mem_ker.1 hv) θ)
          refine Finset.sum_congr rfl fun x hx => (hs.residueAt_lineProduct hφ hn hQ hA v.2 θ
            (hTA hx) (disjoint_right.1 hT hx) (hg x (hTA hx)) (c := 0) ?_).symm
          exact tendsto_const_nhds.congr' ((hgv x hx).mono fun z hz => (sub_eq_zero.2 hz.symm).symm)
        · simp only [if_neg hx, zero_mul]
          exact residue_eq_zero_of_analyticAt analyticAt_const
    choose! c hc using huv
    have hnT : ∀ {x}, x ∈ branches node → x ∉ T := fun hx => disjoint_left.1 hT hx
    have hvu := sub_mem v.2 (polarSections_mono (subset_union_right (s := (S : Set Y))) hu)
    -- take the poles in `T` away
    have hL : ∀ x ∈ (T : Set Y) \ S, Tendsto ((v.1 - u) (frameAt φ x)) (𝓝[≠] x)
        (𝓝 (if x ∈ T then -c x else (v.1 - u) (frameAt φ x) x)) := fun x hx => by
      rw [if_pos (Finset.mem_coe.1 hx.1)]
      refine ((hc x hx.1).neg.comp (tendsto_chartAt_punctured x)).congr' ?_
      filter_upwards [(tendsto_chartAt_punctured x).eventually (hgv x hx.1),
        mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))]
        with y h1 h2
      simp only [(chartAt ℂ x).left_inv h2] at h1
      simp only [Function.comp_apply, neg_sub, (chartAt ℂ x).left_inv h2, h1, Pi.sub_apply]
    obtain ⟨a, ha, hav⟩ := exists_mem_polarSections hφ hn T.finite_toSet S.finite_toSet
      (fun b y hy hb => ((hvu.1 b y).1 hb).2 fun h => hy h.symm) hvu.2.1
      (fun x _ => ((hvu.1 _ x).1 (ne_framePole_frameAt φ x)).1) hL (fun y hy => if_neg hy)
      fun k => by
        rw [if_neg (hnT (.inl ⟨k, rfl⟩)), if_neg (hnT (.inr ⟨k, rfl⟩)), frameAt_congr (hn k),
          hvu.2.2]
    refine Submodule.mem_sup.2 ⟨a, ha, v.1 - a, ?_, add_sub_cancel _ _⟩
    refine mem_polarSections_congr hφ.continuous T.finite_toSet.isClosed
      (sub_mem v.2 (polarSections_mono subset_union_left ha)) hu fun b y hy hb => ?_
    rw [Pi.sub_apply, Pi.sub_apply, hav b y hy hb, Pi.sub_apply, Pi.sub_apply, sub_sub_cancel]
  · have := Fintype.ofFinite κ
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 hv)
    have h1 : residuePairing node φ l hφ.continuous hT (S ∪ T)
        ⟨a, polarSections_mono subset_union_left ha⟩ = 0 := LinearMap.ext fun θ =>
      Finset.sum_eq_zero fun x hx => by
        have hxx : (chartMem x).1.symm (chartAt ℂ x x) = x :=
          (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
        refine residue_eq_zero_of_analyticAt (analyticAt_lineProduct ha.2.1 θ.2 hφ.continuous
          (e := chartMem x) (mem_chart_target ℂ x) ?_ ?_)
        · rw [hxx]
          exact disjoint_right.1 hT hx
        · rw [hxx]
          filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds
            fun h => Finset.disjoint_left.1 hST h hx] with y hy b hb using ((ha.1 b y).1 hb).2 hy
    have h2 : residuePairing node φ l hφ.continuous hT (S ∪ T)
        ⟨b, polarSections_mono subset_union_right hb⟩ = 0 := LinearMap.ext fun θ =>
      sum_residueAt_lineProduct hφ.continuous hn hinj hT hb θ.2
    rw [LinearMap.mem_ker, ← add_zero (0 : Dual ℂ _)]
    nth_rw 1 [← h1]
    rw [← h2, ← map_add]
    exact congrArg _ (Subtype.ext hab.symm)

include hn hinj hST in
/-- **Every linear form on the regular differentials** is a sum of residues. -/
theorem residuePairing_surjective (hSc : ∀ y, ∃ x ∈ S, x ∈ connectedComponent y)
    (hTc : ∀ y, ∃ x ∈ T, x ∈ connectedComponent y) :
    Function.Surjective (residuePairing node φ l hφ.continuous hT (S ∪ T)) := by
  classical
  have hfin : (branches node).Finite := (finite_range _).union (finite_range _)
  obtain ⟨s, Q, hs, hQ⟩ := exists_isLineFrame hφ l hfin
  set A : Finset Y := hfin.toFinset ∪ Q ∪ (S ∪ T)
  have hA : branches node ∪ Q ⊆ A := by
    rw [Finset.coe_union, Finset.coe_union, hfin.coe_toFinset]
    exact subset_union_left
  have hSTA : S ∪ T ⊆ A := Finset.subset_union_right
  have hTA : T ⊆ A := Finset.subset_union_right.trans hSTA
  intro p
  obtain ⟨P, rfl⟩ := LinearMap.dualMap_surjective_of_injective (hs.toForms_injective hφ hn hQ hA) p
  obtain ⟨g, hgT, hg⟩ := exists_germPairing_eq hTc hTA P
  obtain ⟨h, hhS, hh⟩ := exists_germPairing_eq hSc (Finset.subset_union_left.trans hSTA) (-P)
  obtain ⟨v, hv, hvg⟩ := hs.exists_polarSection hφ hn hQ hA hinj hSTA (g := g + h)
    (fun x hx => by
      rw [Finset.mem_union, not_or] at hx
      exact (congrArg₂ (· + ·) (hgT x hx.2) (hhS x hx.1)).trans (add_zero 0))
    fun θ => by rw [map_add, hg, hh, add_neg_cancel, LinearMap.zero_apply]
  choose! c hc using hvg
  rw [Finset.coe_union] at hv
  refine ⟨⟨v, hv⟩, LinearMap.ext fun θ => ?_⟩
  rw [LinearMap.dualMap_apply, ← hg, germPairing_apply, residuePairing_apply,
    ← Finset.sum_subset hTA fun x _ hx => ?_]
  · refine Finset.sum_congr rfl fun x hx => hs.residueAt_lineProduct hφ hn hQ hA hv θ (hTA hx)
      (disjoint_right.1 hT hx) (g.2 x (hTA hx)) (c := c x) ?_
    refine (hc x (Finset.mem_union_right _ hx)).congr fun z => ?_
    have h1 : (g + h).1 x = g.1 x + h.1 x := rfl
    rw [h1, hhS x (Finset.disjoint_right.1 hST hx), add_zero]
  · rw [hgT x hx]
    simp only [Pi.zero_apply, zero_mul]
    exact residue_eq_zero_of_analyticAt analyticAt_const

/-- **Serre duality** for the line bundle `φ^* O(l)` on a nodal curve `C`: if the disjoint sets `S`
and `T` meet every component, `H¹(C, φ^* O(l))` is the dual of the space of the regular
differentials with values in `φ^* O(-l)`. -/
def serreDuality (hSc : ∀ y, ∃ x ∈ S, x ∈ connectedComponent y)
    (hTc : ∀ y, ∃ x ∈ T, x ∈ connectedComponent y) :
    lineCohomology node φ l S T ≃ₗ[ℂ] Dual ℂ (lineForms node φ (-l)) :=
  (Submodule.quotEquivOfEq _ _ (ker_residuePairing hφ hn hinj hT hST).symm).trans
    ((residuePairing node φ l hφ.continuous hT (S ∪ T)).quotKerEquivOfSurjective
      (residuePairing_surjective hφ hn hinj hT hST hSc hTc))

/-- The duality is the sum of the residues. -/
theorem serreDuality_mk (hSc : ∀ y, ∃ x ∈ S, x ∈ connectedComponent y)
    (hTc : ∀ y, ∃ x ∈ T, x ∈ connectedComponent y) (v : polarSections node φ l (S ∪ T : Set Y))
    (θ : lineForms node φ (-l)) :
    serreDuality hφ hn hinj hT hST hSc hTc (Submodule.Quotient.mk v) θ =
      ∑ x ∈ T, residueAt (lineProduct φ v.1 θ.1) x :=
  rfl

end Duality

end GromovWitten.FixedMaps
