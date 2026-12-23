/-
The genus of a curve that is glued from two maps with poles.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GluedMap
import Canon.Lemmas.GromovWitten.VirtualClass.LogOrder
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# The genus of a glued curve

When a curve with a map `f` is glued from two polar maps along `n` circles, the sum of `2 g - 2`
over the components is that of the two curves and `2 n`.  Where `f` is not constant this is the
degree of `d log f`, which has simple poles at the `2 n` centres of the discs that are removed; the
components where `f` is constant are not changed.

## Main results

* `GromovWitten.IsGlued.negEuler_eq`: the sum of `2 g - 2`.
* `GromovWitten.IsGlued.sum_genus_add_card`: the sum of the genera and the number of components.
-/

open Filter Function Set OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint GromovWitten.FixedMaps
open Topology
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {n : ℕ} {μ : Fin n → ℕ} {C : NodalCurve 0} {φ : C.carrier → OnePoint ℂ} {P Q : PolarMap μ}
  {R : ℝ} {D : Fin n → ℂ → P.curve.carrier} {E : Fin n → ℂ → Q.curve.carrier}
  {j : P.curve.carrier → C.carrier} {k : Q.curve.carrier → C.carrier}

/-- Where a polar map is given by roots it is not constant, and the differential of its logarithm
has no zeros or poles but the marks. -/
theorem PolarMap.IsRoots.notMem_constPart (hR : 1 < R) (hD : P.IsRoots R D) {x : P.curve.carrier}
    (hx : sphereInv (P.toFun x) ∈ sphereDisc R) :
    x ∉ constPart P.toFun ∧ (x ∉ range P.curve.mark → logOrder P.toFun x = 0) := by
  obtain ⟨i, u, hu, rfl⟩ := hD.exists_apply_eq x hx
  have hμ := (hD.pos hR i).ne'
  have hd := hD.isLocalDiffeomorphAt i u hu
  have he : P.toFun ∘ D i =ᶠ[𝓝 u] fun v => sphereInv ((v ^ μ i : ℂ) : OnePoint ℂ) := by
    filter_upwards [(isOpen_rootDisc _ _).mem_nhds hu] with v hv using hD.toFun_apply i v hv
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [mem_constPart_iff P.mdifferentiable, ← hd.map_nhds_eq', eventually_map] at h
    have hfin : {v : ℂ | v ^ μ i = u ^ μ i}.Finite :=
      (Polynomial.nthRoots (μ i) (u ^ μ i)).toFinset.finite_toSet.subset fun v hv => by
        simpa [Polynomial.mem_nthRoots (hD.pos hR i)] using hv
    refine infinite_of_mem_nhds u ?_ hfin
    filter_upwards [h, he] with v hv hev
    rw [comp_apply, hv, hD.toFun_apply i u hu] at hev
    exact OnePoint.coe_injective (sphereInvHomeomorph.injective hev.symm)
  · have hu0 : u ≠ 0 := fun h0 => h (by rw [h0, hD.apply_zero]; exact mem_range_self i)
    rw [← logOrder_comp hd, logOrder_congr he,
      logOrder_sphereInv (f := fun v : ℂ => ((v ^ μ i : ℂ) : OnePoint ℂ)), logOrder_pow hμ hu0]
    exact CFT.mdifferentiable_coe_onePoint.comp
      (differentiable_id.pow (μ i)).mdifferentiable

/-- The left side of a glued curve. -/
theorem IsGlued.apply_mem_constPart (hR : 1 < R) (h : IsGlued φ P Q R D E j k) {x : P.curve.carrier}
    (hx : P.toFun x ∈ sphereDisc R) : (j x ∈ constPart φ ↔ x ∈ constPart P.toFun) ∧
      logOrder φ (j x) = logOrder P.toFun x := by
  have hd := h.isLocalDiffeomorphAt_left x hx
  have he := h.comp_eventuallyEq hx
  refine ⟨?_, by rw [← logOrder_comp hd, logOrder_congr he]⟩
  rw [mem_constPart_iff (h.mdifferentiable hR), mem_constPart_iff P.mdifferentiable,
    ← hd.map_nhds_eq', eventually_map]
  refine eventually_congr ?_
  filter_upwards [he] with y hy
  rw [← comp_apply (f := φ) (g := j), hy, h.apply_left x hx]

/-- The total order on the left side. -/
theorem PolarMap.IsRoots.finsum_logOrder (hR : 1 < R) (hD : P.IsRoots R D) :
    negEuler P.curve.carrier + n = ∑ᶠ x ∈ (constPart P.toFun)ᶜ ∩ {x | P.toFun x ∈ sphereDisc R},
      logOrder P.toFun x + negEuler (constPart P.toFun) := by
  obtain ⟨h1, h2⟩ := negEuler_eq_finsum_add P.mdifferentiable
  have h3 := finsum_mem_inter_add_sdiff' {x | P.toFun x ∈ sphereDisc R}
    (f := logOrder P.toFun) (s := (constPart P.toFun)ᶜ) h1
  have hmark : ∀ i, P.toFun (P.curve.mark i) = (∞ : OnePoint ℂ) := fun i =>
    (P.toFun_eq_infty_iff _).2 (mem_range_self i)
  have h4 : ∑ᶠ x ∈ (constPart P.toFun)ᶜ \ {x | P.toFun x ∈ sphereDisc R}, logOrder P.toFun x =
      ∑ᶠ x ∈ range P.curve.mark, logOrder P.toFun x := by
    refine finsum_mem_inter_support_eq' _ _ _ fun x hx => ⟨fun h => by_contra fun hm => ?_, ?_⟩
    · exact hx ((hD.notMem_constPart hR ((mem_sphereDisc_or hR _).resolve_left h.2)).2 hm)
    · rintro ⟨i, rfl⟩
      refine ⟨(hD.notMem_constPart hR ?_).1, fun h => infty_notMem_sphereDisc (R := R) ?_⟩
      · rw [hmark, sphereInv_infty, coe_mem_sphereDisc, norm_zero]
        exact one_pos.trans hR
      · exact hmark i ▸ h
  have h5 : ∑ᶠ _ : Fin n, (-1 : ℤ) = -n := by
    rw [finsum_eq_sum_of_fintype]
    simp
  rw [finsum_mem_range P.curve.injective_mark, finsum_congr fun i =>
    logOrder_eq_neg_one (by rw [hmark, coordinate_infty]), h5] at h4
  rw [h2, ← h3, h4]
  ring

/-- The components on which the map is constant lie on one side. -/
theorem PolarMap.IsRoots.mem_sphereDisc (hR : 1 < R) (hD : P.IsRoots R D) {x : P.curve.carrier}
    (hx : x ∈ constPart P.toFun) :
    P.toFun x ∈ sphereDisc R ∧ sphereInv (P.toFun x) ∉ sphereDisc R := by
  have h : sphereInv (P.toFun x) ∉ sphereDisc R := fun h => (hD.notMem_constPart hR h).1 hx
  exact ⟨(mem_sphereDisc_or hR _).resolve_right h, h⟩

/-- The components on the left side where the map is constant are open in the glued curve. -/
theorem IsGlued.isOpenEmbedding_constPart (hR : 1 < R) (hD : P.IsRoots R D)
    (h : IsGlued φ P Q R D E j k) : IsOpenEmbedding fun x : constPart P.toFun => j x := by
  have hm : ∀ x : constPart P.toFun, map (fun x : constPart P.toFun => j x) (𝓝 x) = 𝓝 (j x) :=
    fun x => by
      rw [← (h.isLocalDiffeomorphAt_left x (hD.mem_sphereDisc hR x.2).1).map_nhds_eq',
        ← (isClopen_constPart P.toFun).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq, map_map]
      rfl
  refine .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun x => (hm x).le) (fun x y hxy => ?_)
    (isOpenMap_iff_nhds_le.2 fun x => (hm x).ge)
  exact Subtype.ext
    (h.bijOn_left.injOn (hD.mem_sphereDisc hR x.2).1 (hD.mem_sphereDisc hR y.2).1 hxy)

/-- **The genus of a glued curve.**  Gluing along `n` circles adds `2 n` to the sum of `2 g - 2`
over the components. -/
theorem IsGlued.negEuler_eq (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (h : IsGlued φ P Q R D E j k) :
    negEuler C.carrier = negEuler P.curve.carrier + negEuler Q.curve.carrier + 2 * n := by
  have hφ := h.mdifferentiable hR
  obtain ⟨h1, h2⟩ := negEuler_eq_finsum_add hφ
  have h3 := finsum_mem_inter_add_sdiff' {x | φ x ∈ sphereDisc R}
    (f := logOrder φ) (s := (constPart φ)ᶜ) h1
  have hinv : constPart (fun x => sphereInv (φ x)) = constPart φ := ext fun x =>
    forall₂_congr fun y _ => sphereInvHomeomorph.injective.eq_iff
  have hl : ∀ x, logOrder (fun x => sphereInv (φ x)) x = logOrder φ x := fun x =>
    logOrder_sphereInv hφ
  -- the two sides
  have hleft : ∀ {P Q : PolarMap μ} {D E j k} {φ : C.carrier → OnePoint ℂ},
      IsGlued φ P Q R D E j k →
      ∑ᶠ x ∈ (constPart P.toFun)ᶜ ∩ {x | P.toFun x ∈ sphereDisc R}, logOrder P.toFun x =
        ∑ᶠ x ∈ (constPart φ)ᶜ ∩ {x | φ x ∈ sphereDisc R}, logOrder φ x :=
      fun {P Q D E j k φ} h => by
    refine finsum_mem_eq_of_bijOn j ⟨fun x hx => ⟨?_, ?_⟩,
      h.bijOn_left.injOn.mono inter_subset_right, fun y hy => ?_⟩
      fun x hx => (h.apply_mem_constPart hR hx.2).2.symm
    · exact fun hc => hx.1 ((h.apply_mem_constPart hR hx.2).1.1 hc)
    · exact h.bijOn_left.mapsTo hx.2
    · obtain ⟨x, hx, rfl⟩ := h.bijOn_left.surjOn hy.2
      exact ⟨x, ⟨fun hc => hy.1 ((h.apply_mem_constPart hR hx).1.2 hc), hx⟩, rfl⟩
  have h4 := hleft h
  have h5 : ∑ᶠ x ∈ (constPart Q.toFun)ᶜ ∩ {x | Q.toFun x ∈ sphereDisc R}, logOrder Q.toFun x =
      ∑ᶠ x ∈ (constPart φ)ᶜ \ {x | φ x ∈ sphereDisc R}, logOrder φ x := by
    rw [hleft h.symm, hinv]
    simp only [hl]
    refine finsum_mem_inter_support_eq' _ _ _ fun x hx => ⟨fun hx1 => ⟨hx1.1, fun hx2 => hx ?_⟩,
      fun hx1 => ⟨hx1.1, (mem_sphereDisc_or hR _).resolve_left hx1.2⟩⟩
    obtain ⟨y, hy, rfl⟩ := h.bijOn_left.surjOn hx2
    rw [(h.apply_mem_constPart hR hy).2]
    refine (hD.notMem_constPart hR ?_).2 fun hm => ?_
    · rw [← h.apply_left y hy]
      exact hx1.2
    · exact infty_notMem_sphereDisc (R := R) ((P.toFun_eq_infty_iff y).2 hm ▸ hy)
  have h6 : negEuler (constPart φ) =
      negEuler (constPart P.toFun) + negEuler (constPart Q.toFun) := by
    have := finite_connectedComponents_constPart P.toFun
    have := finite_connectedComponents_constPart Q.toFun
    have := finite_connectedComponents_constPart φ
    have hj : ∀ x ∈ constPart P.toFun, j x ∈ constPart φ := fun x hx =>
      (h.apply_mem_constPart hR (hD.mem_sphereDisc hR hx).1).1.2 hx
    have hk : ∀ x ∈ constPart Q.toFun, k x ∈ constPart φ := fun x hx => hinv ▸
      (h.symm.apply_mem_constPart hR (hE.mem_sphereDisc hR hx).1).1.2 hx
    have hval := (isClopen_constPart φ).isOpen.isOpenEmbedding_subtypeVal
    refine negEuler_eq_add (i := fun x : constPart P.toFun => ⟨j x, hj x x.2⟩)
      (j := fun x : constPart Q.toFun => ⟨k x, hk x x.2⟩)
      ((IsOpenEmbedding.of_comp_iff _ hval).1 (h.isOpenEmbedding_constPart hR hD))
      ((IsOpenEmbedding.of_comp_iff _ hval).1 (h.symm.isOpenEmbedding_constPart hR hE))
      (fun a b hab => ?_) fun y => ?_
    · have h1 : j a = k b := congrArg Subtype.val hab
      refine (hD.mem_sphereDisc hR a.2).2 ?_
      rw [← h.apply_left a (hD.mem_sphereDisc hR a.2).1, h1]
      exact h.bijOn_right.mapsTo (hE.mem_sphereDisc hR b.2).1
    · rcases mem_sphereDisc_or hR (φ y) with hy | hy
      · obtain ⟨x, hx, hxy⟩ := h.bijOn_left.surjOn hy
        exact Or.inl ⟨⟨x, (h.apply_mem_constPart hR hx).1.1 (hxy ▸ y.2)⟩, Subtype.ext hxy⟩
      · obtain ⟨x, hx, hxy⟩ := h.bijOn_right.surjOn hy
        refine Or.inr ⟨⟨x, (h.symm.apply_mem_constPart hR hx).1.1 ?_⟩, Subtype.ext hxy⟩
        rw [hinv, hxy]
        exact y.2
  have h7 := hD.finsum_logOrder hR
  have h8 := hE.finsum_logOrder hR
  linarith

/-- **The genera of a glued curve**, in terms of the numbers of components. -/
theorem IsGlued.sum_genus_add_card (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (h : IsGlued φ P Q R D E j k) :
    (∑ᶠ K : ConnectedComponents C.carrier, Surface.genus {x // ConnectedComponents.mk x = K}) +
        Nat.card (ConnectedComponents P.curve.carrier) +
          Nat.card (ConnectedComponents Q.curve.carrier) =
      (∑ᶠ K : ConnectedComponents P.curve.carrier,
        Surface.genus {x // ConnectedComponents.mk x = K}) +
        (∑ᶠ K : ConnectedComponents Q.curve.carrier,
          Surface.genus {x // ConnectedComponents.mk x = K}) +
          Nat.card (ConnectedComponents C.carrier) + n := by
  have := finite_connectedComponents P.curve.carrier
  have := finite_connectedComponents Q.curve.carrier
  have := finite_connectedComponents C.carrier
  have h1 := h.negEuler_eq hR hD hE
  rw [negEuler_eq_sub, negEuler_eq_sub, negEuler_eq_sub] at h1
  omega

end GromovWitten
