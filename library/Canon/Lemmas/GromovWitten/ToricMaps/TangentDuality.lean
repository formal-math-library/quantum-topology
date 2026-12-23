/-
Serre duality for the tangent bundle of a toric threefold that is pulled back to a nodal curve.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.PolarParts
import Canon.Lemmas.GromovWitten.ToricMaps.TangentFormSpace

/-!
# Serre duality for the pulled back tangent bundle

Let `f` be a map of a nodal curve `C` to the toric threefold `X` of a triangulation.  Two disjoint
finite sets `S` and `T` of smooth points that meet every component give a cover of `C` by two affine
open sets, the complements.  The cohomology `H¹(C, f^*TX)` is that of the cover: the sections over
the intersection, modulo the sums of sections over the two sets.  It is dual to the space of the
regular differentials with values in `f^*T^*X`, by the sum of the residues at `T`.

## Main definitions

* `GromovWitten.ToricTriangulation.tangentCohomology`: the cohomology of the cover.
* `GromovWitten.ToricTriangulation.tangentPairing`: the sum of the residues.

## Main results

* `GromovWitten.ToricTriangulation.tangentDuality`
-/

open Filter Set Topology Module RiemannSurface StableMappingClass.Moduli TopologicalRecursion
open scoped Manifold

noncomputable section

/-- A meromorphic function that has no residue after multiplication by any power of the coordinate
is zero. -/
theorem TopologicalRecursion.eventuallyEq_zero_of_residue {φ : ℂ → ℂ} {c : ℂ}
    (hφ : _root_.MeromorphicAt φ c) (h : ∀ k : ℤ, residue (fun z => (z - c) ^ k * φ z) c = 0) :
    φ =ᶠ[𝓝[≠] c] 0 := by
  by_contra hne
  obtain ⟨G, hG, hG0, hGφ⟩ := (meromorphicOrderAt_ne_top_iff hφ).1
    fun h' => hne (meromorphicOrderAt_eq_top_iff.1 h')
  refine hG0 ?_
  rw [← residue_div_sub hG, ← h (-(meromorphicOrderAt φ c).untop₀ - 1)]
  refine residue_congr ?_
  filter_upwards [hGφ, self_mem_nhdsWithin] with z hz hzc
  have hzc' : z - c ≠ 0 := sub_ne_zero.2 hzc
  rw [hz, smul_eq_mul, ← mul_assoc, ← zpow_add₀ hzc', sub_add_eq_add_sub, neg_add_cancel, zero_sub,
    zpow_neg_one, div_eq_inv_mul]

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [RiemannSurface Y] {node : κ → Y × Y} {f : Y → X.ComplexPoints}

/-- The **cohomology `H¹(C, f^*TX)`** of the cover of a nodal curve `C` by the complements of two
sets `S` and `T` of points: the sections over the intersection, which have poles in `S` and `T`,
modulo the sums of sections over the two open sets. -/
abbrev tangentCohomology (node : κ → Y × Y) (f : Y → X.ComplexPoints) (S T : Set Y) : Type _ :=
  polarTangents node f (S ∪ T) ⧸ (polarTangents node f S ⊔ polarTangents node f T).submoduleOf
    (polarTangents node f (S ∪ T))

variable [Finite κ] {S T : Finset Y}

/-- The coefficients of a regular differential in the frame at a smooth point are holomorphic. -/
theorem analyticAt_chartAt_of_mem_tangentForms (hf : Continuous f) (θ : tangentForms node f) {x : Y}
    (hx : x ∉ branches node) (i : Fin 3) :
    AnalyticAt ℂ (θ.1 (triangleAt (f x)) i (chartMem x)) (chartAt ℂ x x) := by
  have hxx := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  exact analyticAt_of_mem_tangentForms hf θ.2 i (mem_chart_target ℂ x) (by rwa [hxx])
    (hxx.symm ▸ mem_source_triangleAt (f x))

variable (node f) in
/-- The **sum of the residues** at the points of `T` of the products of germs of sections of `f^*TX`
and the regular differentials with values in `f^*T^*X`. -/
def tangentGermPairing (hf : Continuous f) (hT : Disjoint (branches node) T) :
    (Fin 3 → meromorphicGerms T) →ₗ[ℂ] Dual ℂ (tangentForms node f) :=
  have h {u : Fin 3 → meromorphicGerms T} {θ : tangentForms node f} {x : Y} (hx : x ∈ T) :
      _root_.MeromorphicAt (fun z => ∑ i, (u i).1 x z * θ.1 (triangleAt (f x)) i (chartMem x) z)
        (chartAt ℂ x x) := MeromorphicAt.fun_sum fun i _ => ((u i).2 x hx).mul
    (analyticAt_chartAt_of_mem_tangentForms hf θ (disjoint_right.1 hT hx) i).meromorphicAt
  LinearMap.mk₂ ℂ (fun u θ => ∑ x ∈ T, residue (fun z => ∑ i, (u i).1 x z *
      θ.1 (triangleAt (f x)) i (chartMem x) z) (chartAt ℂ x x))
    (fun _ _ _ => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      (Finset.sum_congr rfl fun _ _ => add_mul _ _ _).trans Finset.sum_add_distrib)).trans
        (residue_add (h hx) (h hx))).trans Finset.sum_add_distrib)
    (fun c _ _ => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _).trans (Finset.mul_sum _ _ _).symm)).trans
        (residue_const_mul (h hx) c)).trans (Finset.mul_sum _ _ _).symm)
    (fun _ _ _ => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      (Finset.sum_congr rfl fun _ _ => mul_add _ _ _).trans Finset.sum_add_distrib)).trans
        (residue_add (h hx) (h hx))).trans Finset.sum_add_distrib)
    fun c _ _ => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans
        (Finset.mul_sum _ _ _).symm)).trans (residue_const_mul (h hx) c)).trans
          (Finset.mul_sum _ _ _).symm

theorem tangentGermPairing_apply (hf : Continuous f) (hT : Disjoint (branches node) T)
    (u : Fin 3 → meromorphicGerms T) (θ : tangentForms node f) :
    tangentGermPairing node f hf hT u θ = ∑ x ∈ T, residue (fun z => ∑ i, (u i).1 x z *
      θ.1 (triangleAt (f x)) i (chartMem x) z) (chartAt ℂ x x) :=
  rfl

/-- Germs without poles are orthogonal to the regular differentials. -/
theorem tangentGermPairing_eq_zero (hf : Continuous f) (hT : Disjoint (branches node) T)
    {u : Fin 3 → meromorphicGerms T}
    (hu : ∀ x ∈ T, ∀ i, ∃ c, Tendsto ((u i).1 x) (𝓝[≠] chartAt ℂ x x) (𝓝 c)) :
    tangentGermPairing node f hf hT u = 0 := by
  refine LinearMap.ext fun θ => Finset.sum_eq_zero fun x hx => ?_
  have h1 (i) := ((u i).2 x hx).meromorphicOrderAt_nonneg_iff.1
    ((tendsto_nhds_iff_meromorphicOrderAt_nonneg ((u i).2 x hx)).1 (hu x hx i))
  choose H hH hHu using h1
  refine (residue_congr ?_).trans (residue_eq_zero_of_analyticAt
    (Finset.univ.analyticAt_fun_sum fun i _ => (hH i).mul
      (analyticAt_chartAt_of_mem_tangentForms hf θ (disjoint_right.1 hT hx) i)))
  filter_upwards [eventually_all.2 hHu] with z hz
  exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (hz i)

/-- **Every linear form on the regular differentials** is a sum of residues. -/
theorem tangentGermPairing_surjective [CompactSpace Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f) (hT : Disjoint (branches node) T)
    (hTc : ∀ y, ∃ x ∈ T, x ∈ connectedComponent y) :
    Function.Surjective (tangentGermPairing node f hf.continuous hT) := by
  classical
  have := finite_tangentForms (node := node) hf
  refine LinearMap.flip_injective_iff₂.1 ((injective_iff_map_eq_zero _).2 fun θ hθ => Subtype.ext
    (eq_zero_of_eventually_eq_zero hf hTc θ.2 fun t ht i => eventuallyEq_zero_of_residue
      (analyticAt_chartAt_of_mem_tangentForms hf.continuous θ
        (disjoint_right.1 hT ht) i).meromorphicAt fun k => ?_))
  let g : meromorphicGerms T := ⟨Pi.single t fun z => (z - chartAt ℂ t t) ^ k, fun x _ => by
    obtain rfl | hxt := eq_or_ne x t
    · rw [Pi.single_eq_same]
      fun_prop
    · rw [Pi.single_eq_of_ne hxt]
      exact MeromorphicAt.const 0 _⟩
  have hg (x z) : ∑ j, ((Pi.single i g : Fin 3 → meromorphicGerms T) j).1 x z *
      θ.1 (triangleAt (f x)) j (chartMem x) z = g.1 x z * θ.1 (triangleAt (f x)) i (chartMem x) z :=
    (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by simp [hj]).trans (by simp)
  have h1 := LinearMap.congr_fun hθ (Pi.single i g)
  rw [LinearMap.flip_apply, tangentGermPairing_apply,
    Finset.sum_eq_single_of_mem t ht fun x _ hxt => ?_] at h1
  · simp only [hg] at h1
    simpa [g] using h1
  · simp only [hg, g, Pi.single_eq_of_ne hxt, Pi.zero_apply, zero_mul]
    exact residue_eq_zero_of_analyticAt analyticAt_const

variable (T) in
/-- The **germs** of a section with poles, in the frames at the points of `T`. -/
def germsAt (R : Set Y) : polarTangents node f R →ₗ[ℂ] Fin 3 → meromorphicGerms T where
  toFun v i := ⟨fun x => v.1 (triangleAt (f x)) i ∘ (chartAt ℂ x).symm,
    fun x _ => ((v.2.1 _ i x).1 (mem_source_triangleAt (f x))).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (node f) in
/-- The **sum of the residues** at the points of `T` of the products of the sections of `f^*TX` with
poles in `R` and the regular differentials with values in `f^*T^*X`. -/
def tangentPairing (hf : Continuous f) (hT : Disjoint (branches node) T) (R : Set Y) :
    polarTangents node f R →ₗ[ℂ] Dual ℂ (tangentForms node f) :=
  tangentGermPairing node f hf hT ∘ₗ germsAt T R

theorem tangentPairing_apply (hf : Continuous f) (hT : Disjoint (branches node) T) {R : Set Y}
    (v : polarTangents node f R) (θ : tangentForms node f) :
    tangentPairing node f hf hT R v θ = ∑ x ∈ T, residueAt (tangentProduct f v.1 θ.1) x := by
  refine Finset.sum_congr rfl fun x _ => residue_congr ?_
  have hxx := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  exact nhdsWithin_le_nhds (tangentProduct_eventuallyEq (e := chartMem x) v.2.2.1 θ.2 hf
    (mem_chart_target ℂ x) (hxx.symm ▸ mem_source_triangleAt (f x))).symm

section Duality

variable [CompactSpace Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
  (hn : ∀ k, f (node k).1 = f (node k).2)
  (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
  (hT : Disjoint (branches node) T) (hST : Disjoint S T)

include hn hinj hST in
/-- **The sections over `C ∖ (S ∪ T)` that are orthogonal to all regular differentials** are sums of
sections over `C ∖ S` and `C ∖ T`. -/
theorem ker_tangentPairing : LinearMap.ker (tangentPairing node f hf.continuous hT (S ∪ T)) =
    (polarTangents node f S ⊔ polarTangents node f T).submoduleOf
      (polarTangents node f (S ∪ T)) := by
  classical
  refine le_antisymm (fun v hv => ?_) fun v hv => ?_
  · obtain ⟨u, hu, huv⟩ := exists_polarTangent hf hn hinj (R := T)
      (u := fun x i => (germsAt T _ v i).1 x) (fun x hx i => (germsAt T _ v i).2 x hx)
      fun θ hθ => LinearMap.congr_fun hv ⟨θ, hθ⟩
    choose! c hc using huv
    have hnT : ∀ {x}, x ∈ branches node → x ∉ T := fun hx => disjoint_left.1 hT hx
    have hvu := sub_mem v.2 (polarTangents_mono (subset_union_right (s := (S : Set Y))) hu)
    -- take the poles in `T` away
    have hL : ∀ x ∈ (T : Set Y) \ S, ∀ i, Tendsto ((v.1 - u) (triangleAt (f x)) i) (𝓝[≠] x)
        (𝓝 (if x ∈ T then -c x i else (v.1 - u) (triangleAt (f x)) i x)) := fun x hx i => by
      rw [if_pos (Finset.mem_coe.1 hx.1)]
      refine ((hc x hx.1 i).neg.comp (tendsto_chartAt_punctured x)).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_source.mem_nhds
        (mem_chart_source ℂ x))] with y hy
      simp [germsAt, (chartAt ℂ x).left_inv hy]
    obtain ⟨a, ha, hav⟩ := exists_mem_polarTangents hf hn T.finite_toSet S.finite_toSet
      (fun σ i y hy hσ => ((hvu.1 σ i y).1 hσ).2 fun h => hy h.symm) hvu.2.1
      (fun x _ i => ((hvu.1 _ i x).1 (mem_source_triangleAt _)).1) hL
      (fun y hy => funext fun i => if_neg hy) fun k => funext fun i => by
        rw [if_neg (hnT (.inl ⟨k, rfl⟩)), if_neg (hnT (.inr ⟨k, rfl⟩)), hn k, hvu.2.2]
    refine Submodule.mem_sup.2 ⟨a, ha, v.1 - a, ?_, add_sub_cancel _ _⟩
    refine mem_polarTangents_congr hf.continuous T.finite_toSet.isClosed
      (sub_mem v.2 (polarTangents_mono subset_union_left ha)) hu fun σ i y hy hσ => ?_
    simp only [Pi.sub_apply, hav σ i y hy hσ, sub_sub_cancel]
  · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 hv)
    have h1 : tangentPairing node f hf.continuous hT (S ∪ T)
        ⟨a, polarTangents_mono subset_union_left ha⟩ = 0 :=
      tangentGermPairing_eq_zero hf.continuous hT fun x hx i =>
        ⟨_, (((ha.1 _ i x).1 (mem_source_triangleAt _)).2
          fun h => Finset.disjoint_left.1 hST h hx).continuousAt.tendsto.comp
            ((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds)⟩
    have h2 : tangentPairing node f hf.continuous hT (S ∪ T)
        ⟨b, polarTangents_mono subset_union_right hb⟩ = 0 := LinearMap.ext fun θ =>
      (tangentPairing_apply hf.continuous hT _ θ).trans
        (sum_residueAt_tangentProduct hf.continuous hn hinj hT hb θ.2)
    rw [LinearMap.mem_ker, ← add_zero (0 : Dual ℂ _)]
    nth_rw 1 [← h1]
    rw [← h2, ← map_add]
    exact congrArg _ (Subtype.ext hab.symm)

include hn hinj hST in
/-- **Every linear form on the regular differentials** is a sum of residues of a section. -/
theorem tangentPairing_surjective (hS : Disjoint (branches node) S)
    (hSc : ∀ y, ∃ x ∈ S, x ∈ connectedComponent y) (hTc : ∀ y, ∃ x ∈ T, x ∈ connectedComponent y) :
    Function.Surjective (tangentPairing node f hf.continuous hT (S ∪ T)) := by
  classical
  intro p
  obtain ⟨g, hg⟩ := tangentGermPairing_surjective hf hT hTc p
  obtain ⟨h, hh⟩ := tangentGermPairing_surjective hf hS hSc (-p)
  obtain ⟨v, hv, hvg⟩ := exists_polarTangent hf hn hinj (R := S ∪ T)
    (u := fun x i => if x ∈ T then (g i).1 x else (h i).1 x) (fun x hx i => by
      split_ifs with hxT
      exacts [(g i).2 x hxT, (h i).2 x ((Finset.mem_union.1 hx).resolve_right hxT)])
    fun θ hθ => by
      rw [Finset.sum_union hST, ← neg_add_cancel (p ⟨θ, hθ⟩), ← LinearMap.neg_apply, ← hh, ← hg]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx => ?_)
        (Finset.sum_congr rfl fun x hx => ?_)
      · simp only [if_neg (Finset.disjoint_left.1 hST hx)]
      · simp only [if_pos hx]
  rw [Finset.coe_union] at hv
  refine ⟨⟨v, hv⟩, ?_⟩
  rw [← hg, ← sub_eq_zero, tangentPairing, LinearMap.comp_apply, ← map_sub]
  refine tangentGermPairing_eq_zero hf.continuous hT fun x hx i => ?_
  obtain ⟨c, hc⟩ := hvg x (Finset.mem_union_right _ hx) i
  rw [if_pos hx] at hc
  exact ⟨c, hc⟩

/-- **Serre duality** for the tangent bundle of a toric threefold `X`, pulled back to a nodal curve
`C`: if the disjoint sets `S` and `T` of smooth points meet every component, `H¹(C, f^*TX)` is the
dual of the space of the regular differentials with values in `f^*T^*X`. -/
def tangentDuality (hS : Disjoint (branches node) S)
    (hSc : ∀ y, ∃ x ∈ S, x ∈ connectedComponent y) (hTc : ∀ y, ∃ x ∈ T, x ∈ connectedComponent y) :
    tangentCohomology node f S T ≃ₗ[ℂ] Dual ℂ (tangentForms node f) :=
  (Submodule.quotEquivOfEq _ _ (ker_tangentPairing hf hn hinj hT hST).symm).trans
    ((tangentPairing node f hf.continuous hT (S ∪ T)).quotKerEquivOfSurjective
      (tangentPairing_surjective hf hn hinj hT hST hS hSc hTc))

/-- The duality is the sum of the residues. -/
theorem tangentDuality_mk (hS : Disjoint (branches node) S)
    (hSc : ∀ y, ∃ x ∈ S, x ∈ connectedComponent y) (hTc : ∀ y, ∃ x ∈ T, x ∈ connectedComponent y)
    (v : polarTangents node f (S ∪ T : Set Y)) (θ : tangentForms node f) :
    tangentDuality hf hn hinj hT hST hS hSc hTc (Submodule.Quotient.mk v) θ =
      ∑ x ∈ T, residueAt (tangentProduct f v.1 θ.1) x :=
  tangentPairing_apply hf.continuous hT v θ

end Duality

end GromovWitten.ToricTriangulation
