/-
Outer structures of a decomposing surface do not depend on the positive normal.
-/
import Canon.Lemmas.Sutured.Decomposition.Move
import Canon.Lemmas.Sutured.Decomposition.Outer.NormalPart

/-!
# Independence of the normal of a decomposing surface

A `Spin^c` structure is outer when one of its fields is nowhere opposite to one positive normal.
Here the normal is shown not to matter, also when the boundary of the surface crosses the annuli:
a positive normal gives no outer structure at all, because it is opposite to every field somewhere
on the boundary, or exactly the same ones as any other.  Where the surface meets the annuli upright,
as in the pictures of the source, the normal may moreover point in or out of `M` there.

A field that avoids one normal also avoids one that points into `M` in the open annuli.  On the
surface it is turned towards that normal, the more the farther away from the boundary, until it has
a positive normal part.

## Main results

* `FurtherTheory.SuturedOuter.isOuter_iff_exists_field`: every positive normal that is not opposite
  to the fields along the boundary gives the same outer structures.
* `FurtherTheory.SuturedOuter.forall_opposite_or_isOuter_iff`: every other positive normal gives
  none.
* `FurtherTheory.SuturedOuter.isOuter_iff_exists_field_of_upright`: upright surfaces.
-/

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.SuturedOuter

open Sutured Sutured.SuturedManifold Sutured.DecomposingSurface

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ)

/-- The normal part is additive. -/
theorem normalPart_add (x : S.Surface) (a b : TangentSpace (𝓡∂ 3) (S.tube (x, 0))) :
    S.normalPart x (a + b) = S.normalPart x a + S.normalPart x b := by
  rw [normalPart, map_add]
  rfl

variable {S}

/-- A vector on the positive side of the surface is not zero. -/
theorem ne_zero_of_pos {x : S.Surface} {a : TangentSpace (𝓡∂ 3) (S.tube (x, 0))}
    (ha : 0 < S.normalPart x a) : a ≠ 0 := by
  rintro rfl
  have := S.normalPart_smul x 0 0
  rw [zero_mul, smul_zero] at this
  exact ha.ne' this

/-- The segment between two vectors on the positive side of the surface misses zero. -/
theorem segment_ne_zero {x : S.Surface} {a b : TangentSpace (𝓡∂ 3) (S.tube (x, 0))}
    (ha : 0 < S.normalPart x a) (hb : 0 < S.normalPart x b) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (1 - r) • a + r • b ≠ 0 := by
  refine ne_zero_of_pos ?_
  rw [normalPart_add, normalPart_smul, normalPart_smul]
  rcases hr.1.eq_or_lt with rfl | h
  · linarith
  · nlinarith [hr.2, mul_pos h hb, mul_nonneg (sub_nonneg.2 hr.2) ha.le]

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- A vector that points neither out of `M` nor into it is tangent to the boundary. -/
theorem apply_zero_eq_zero {q : M} (hq : q ∈ (𝓡∂ 3).boundary M) {a : E3}
    (h : ¬ Manifold.IsOutwardPointing (𝓡∂ 3) q a)
    (h' : ¬ Manifold.IsOutwardPointing (𝓡∂ 3) q (-a)) : a 0 = 0 := by
  refine le_antisymm (not_lt.1 fun hlt => h' ?_) (not_lt.1 fun hlt => h ?_)
  · refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hq, ?_⟩
    show (-a) 0 < 0
    rw [PiLp.neg_apply]
    linarith
  · exact (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hq, hlt⟩

/-- Off the annuli a vector with the boundary condition is not tangent to the boundary. -/
theorem apply_zero_ne_zero (hT : γ.tori = ∅) {q : M} (hq : q ∈ (𝓡∂ 3).boundary M)
    (hA : q ∉ γ.annuli) {w : TangentSpace (𝓡∂ 3) q} (hw : γ.IsBoundaryVector q w) :
    @id E3 w 0 ≠ 0 := by
  intro h0
  rcases (γ.mem_rPlus_or_rMinus_or_annuli hT hq).resolve_right hA with h | h
  · exact ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 (hw.1 ⟨h, hA⟩)).2.ne h0
  · have := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 (hw.2.1 ⟨h, hA⟩)).2
    change (-(@id E3 w)) 0 < 0 at this
    rw [PiLp.neg_apply, h0] at this
    linarith

/-- At a boundary point of the surface a field with the boundary condition that is not opposite to
the positive normal `ν'` is in no convex combination with `ν'` and a positive normal that points
into `M` in the open annuli zero. -/
theorem cone_ne_zero (hT : γ.tori = ∅)
    {μ ν' : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))}
    (hμ : S.IsPositiveNormal μ) (hν' : S.IsPositiveNormal ν') {x : S.Surface}
    (hx : x ∈ (𝓡∂ 2).boundary S.Surface) (hμA : S.tube (x, 0) ∉ γ.surfaceR → 0 < @id E3 (μ x) 0)
    {w : TangentSpace (𝓡∂ 3) (S.tube (x, 0))} (hw : γ.IsBoundaryVector _ w) (hw0 : w ≠ 0)
    (hne : ¬ IsPositiveMultiple w (-ν' x)) {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • ν' x + s • ((1 - r) • μ x + r • w) ≠ 0 := by
  intro h0
  have hb : S.tube (x, 0) ∈ (𝓡∂ 3).boundary M := (S.isDecomposingTube.2.2.2.1 (x, 0)).2 hx
  have hν'0 : ν' x ≠ 0 := ne_zero_of_pos (hν'.normalPart_pos x)
  obtain ⟨hout, htan, hedge⟩ := hμ.2.2 x hx
  obtain ⟨hout', htan', hedge'⟩ := hν'.2.2 x hx
  set m : E3 := μ x with hm
  set n : E3 := ν' x with hn
  set u : E3 := w with hu
  have e0 : (1 - s) • n + s • ((1 - r) • m + r • u) = 0 := h0
  have hm0 : 0 ≤ m 0 := not_lt.1 fun h =>
    hout ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hb, h⟩)
  have hn0 : 0 ≤ n 0 := not_lt.1 fun h =>
    hout' ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hb, h⟩)
  have hcoord : (1 - s) * n 0 + s * ((1 - r) * m 0 + r * u 0) = 0 := by
    have := congrArg (fun w : E3 => w 0) e0
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] using this
  -- without the field there are only positive normals
  have hsr : 0 < s * r := by
    refine (mul_nonneg hs.1 hr.1).lt_of_ne fun h => ?_
    refine segment_ne_zero (hν'.normalPart_pos x) (hμ.normalPart_pos x) hs ?_
    show (1 - s) • n + s • m = 0
    rcases mul_eq_zero.1 h.symm with h | h
    · rw [h] at e0 ⊢
      simpa using e0
    · rw [h] at e0
      simpa using e0
  by_cases hA : S.tube (x, 0) ∈ γ.annuli
  · obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 hA
    obtain ⟨c, hc, hcw⟩ := hw.2.2 i z t ht he
    by_cases hR : S.tube (x, 0) ∈ γ.surfaceR
    · -- on an edge the normals run along it and the field across it
      have ht' : t = 1 ∨ t = -1 := by
        rcases hR with h | h
        · exact Or.inl (le_antisymm ht.2 ((γ.mem_rPlus_iff i _).1 (he.symm ▸ h)))
        · exact Or.inr (le_antisymm ((γ.mem_rMinus_iff i _).1 (he.symm ▸ h)) ht.1)
      obtain ⟨k, hk⟩ := hedge i z t ht' he
      obtain ⟨k', hk'⟩ := hedge' i z t ht' he
      refine γ.mfderiv_collar_vertical_ne_smul i z t
        (-((1 - s) * k' + s * (1 - r) * k) / (s * r * c)) ?_
      set H : E3 := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ)
      set V : E3 := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ)
      have h1 : m = k • H := hk
      have h2 : n = k' • H := hk'
      have h3 : u = c • V := hcw
      rw [h1, h2, h3] at e0
      have h4 : (s * r * c) • V = -((1 - s) * k' + s * (1 - r) * k) • H := by
        linear_combination (norm := module) e0
      have h5 : (s * r * c) ≠ 0 := (mul_pos hsr hc).ne'
      show V = _
      rw [div_eq_inv_mul, mul_smul, ← h4, smul_smul, inv_mul_cancel₀ h5, one_smul]
    · -- in the open annulus only the inward normal leaves the boundary
      have hu0 : u 0 = 0 := by
        rw [show u = _ from hcw, PiLp.smul_apply, smul_eq_mul]
        refine mul_eq_zero_of_right _ ?_
        have hcv : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun s : ℝ => γ.collar i (z, s) :=
          (γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
        exact Manifold.mfderiv_apply_zero_eq_zero ((hcv t).mdifferentiableAt (by simp))
          BoundarylessManifold.isInteriorPoint (γ.collar_subset i (mem_range_self _)) _
      have hm1 : 0 < m 0 := hμA hR
      have hr1 : s * (1 - r) = 0 := by
        have h1 := mul_nonneg (sub_nonneg.2 hs.2) hn0
        have h2 := mul_nonneg hs.1 (sub_nonneg.2 hr.2)
        rw [hu0] at hcoord
        have h3 : s * (1 - r) * m 0 ≤ 0 := by nlinarith
        nlinarith
      have hr2 : r = 1 := by
        have := (mul_eq_zero.1 hr1).resolve_left fun h => by simp [h] at hsr
        linarith
      refine (not_isPositiveMultiple_neg_iff hw0 hν'0).1 hne s hs ?_
      show (1 - s) • n + s • u = 0
      rw [hr2] at e0
      simpa using e0
  · -- off the annuli both normals are tangent to the boundary
    have hR : S.tube (x, 0) ∈ γ.surfaceR :=
      (γ.mem_rPlus_or_rMinus_or_annuli hT hb).resolve_right hA
    rw [apply_zero_eq_zero hb hout (htan ⟨hR, hA⟩), apply_zero_eq_zero hb hout' (htan' ⟨hR, hA⟩)]
      at hcoord
    refine apply_zero_ne_zero hT hb hA hw ?_
    have : s * r * u 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hsr.ne'

/-- The field `ν` along the surface is tangent to the boundary of `M` along the curves of the
surface in `R(γ)`, off the annuli. -/
def IsTangentOffAnnuli (ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))) : Prop :=
  ∀ x ∈ (𝓡∂ 2).boundary S.Surface, S.tube (x, 0) ∉ γ.annuli →
    ¬ Manifold.IsOutwardPointing (𝓡∂ 3) (S.tube (x, 0)) (ν x) ∧
      ¬ Manifold.IsOutwardPointing (𝓡∂ 3) (S.tube (x, 0)) (-ν x)

/-- Let the vector `w` with the boundary condition be on the negative side of the surface at no
point of the annuli.  Then it is in no convex combination zero with vectors on the positive side
that are tangent to the boundary of `M` off the annuli. -/
theorem cone_ne_zero_of_upright (hT : γ.tori = ∅)
    {μ ν' : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))}
    (hμ : ∀ x, 0 < S.normalPart x (μ x)) (hν' : ∀ x, 0 < S.normalPart x (ν' x))
    (hμt : IsTangentOffAnnuli μ) (hν't : IsTangentOffAnnuli ν') {x : S.Surface}
    (hx : x ∈ (𝓡∂ 2).boundary S.Surface) {w : TangentSpace (𝓡∂ 3) (S.tube (x, 0))}
    (hw : γ.IsBoundaryVector _ w) (hw0 : w ≠ 0)
    (hup : S.tube (x, 0) ∈ γ.annuli → 0 ≤ S.normalPart x w) {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • ν' x + s • ((1 - r) • μ x + r • w) ≠ 0 := by
  have hb : S.tube (x, 0) ∈ (𝓡∂ 3).boundary M := (S.isDecomposingTube.2.2.2.1 (x, 0)).2 hx
  intro h0
  have h1 := congrArg (S.normalPart x) h0
  rw [normalPart_add, normalPart_smul, normalPart_smul, normalPart_add, normalPart_smul,
    normalPart_smul, show S.normalPart x 0 = 0 by
      have := S.normalPart_smul x 0 0
      rwa [zero_mul, smul_zero] at this] at h1
  have a1 := mul_nonneg (sub_nonneg.2 hs.2) (hν' x).le
  have a2 := mul_nonneg hs.1 (mul_nonneg (sub_nonneg.2 hr.2) (hμ x).le)
  by_cases hA : S.tube (x, 0) ∈ γ.annuli
  · have a3 := mul_nonneg hs.1 (mul_nonneg hr.1 (hup hA))
    have hs1 : 1 - s = 0 := by
      refine (mul_eq_zero.1 (le_antisymm ?_ a1)).resolve_right (hν' x).ne'
      linarith
    have hs2 : s = 1 := by linarith
    rw [hs2, one_mul] at a2 a3
    rw [hs2, sub_self, zero_mul, zero_add, one_mul] at h1
    have hr1 : 1 - r = 0 := by
      refine (mul_eq_zero.1 (le_antisymm ?_ a2)).resolve_right (hμ x).ne'
      linarith
    have hr2 : r = 1 := by linarith
    rw [hs2, hr2] at h0
    exact hw0 (by simpa using h0)
  · set m : E3 := μ x
    set n : E3 := ν' x
    set u : E3 := w
    have e0 : (1 - s) • n + s • ((1 - r) • m + r • u) = 0 := h0
    have h2 : (1 - s) * n 0 + s * ((1 - r) * m 0 + r * u 0) = 0 := by
      have := congrArg (fun w : E3 => w 0) e0
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] using this
    rw [apply_zero_eq_zero hb (hμt x hx hA).1 (hμt x hx hA).2,
      apply_zero_eq_zero hb (hν't x hx hA).1 (hν't x hx hA).2] at h2
    have h3 : s * r = 0 := by
      have : s * r * u 0 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (apply_zero_ne_zero hT hb hA hw)
    refine segment_ne_zero (hν' x) (hμ x) hs ?_
    show (1 - s) • n + s • m = 0
    rcases mul_eq_zero.1 h3 with h | h
    · rw [h] at e0 ⊢
      simpa using e0
    · rw [h] at e0
      simpa using e0

/-- The surface meets the annuli *upright*: there the height direction is tangent to the surface or
points to its positive side. -/
def IsUpright (S : DecomposingSurface γ) : Prop :=
  ∀ x ∈ (𝓡∂ 2).boundary S.Surface, S.tube (x, 0) ∈ γ.annuli →
    ∀ w, γ.IsBoundaryVector (S.tube (x, 0)) w → 0 ≤ S.normalPart x w

variable (S) in
/-- The surface is a closed subset of `M`. -/
theorem isClosedEmbedding_carrier : IsClosedEmbedding fun x : S.Surface => S.tube (x, 0) :=
  Continuous.isClosedEmbedding
    (S.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const))
    fun _ _ e => congrArg Prod.fst (S.isDecomposingTube.2.1.injective e)

variable (S) in
/-- A continuous function on the surface that vanishes on its boundary extends to a continuous
function on `M` that vanishes on the boundary of `M`. -/
theorem exists_extension {f : S.Surface → ℝ} (hf : Continuous f)
    (h0 : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, f x = 0) :
    ∃ g : M → ℝ, Continuous g ∧ (∀ x, g (S.tube (x, 0)) = f x) ∧
      ∀ q ∈ (𝓡∂ 3).boundary M, g q = 0 := by
  have hpc := isClosedEmbedding_carrier S
  set p₀ : S.Surface → M := fun x => S.tube (x, 0)
  have hb : IsClosed ((𝓡∂ 3).boundary M) := (𝓡∂ 3).isClosed_boundary (M := M) (n := ∞) (by simp)
  have he : ∀ x, extend p₀ f 0 (p₀ x) = f x := hpc.injective.extend_apply _ _
  have heb : ∀ q ∈ (𝓡∂ 3).boundary M, extend p₀ f 0 q = 0 := fun q hq => by
    by_cases hr : ∃ x, p₀ x = q
    · obtain ⟨x, rfl⟩ := hr
      rw [he, h0 x ((S.isDecomposingTube.2.2.2.1 (x, 0)).1 hq)]
    · exact extend_apply' _ _ _ hr
  have hc : ContinuousOn (extend p₀ f 0) (range p₀ ∪ (𝓡∂ 3).boundary M) := by
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr heb) hpc.isClosed_range hb
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hf.comp hpc.isEmbedding.toHomeomorph.symm.continuous).congr ?_
    rintro ⟨_, x, rfl⟩
    exact (congrArg f (hpc.isEmbedding.toHomeomorph.symm_apply_apply x)).trans (he x).symm
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hpc.isClosed_range.union hb)
    ⟨_, hc.domRestrict⟩
  have hgf : ∀ q ∈ range p₀ ∪ (𝓡∂ 3).boundary M, g q = extend p₀ f 0 q := fun q hq => by
    simpa using DFunLike.congr_fun hg ⟨q, hq⟩
  exact ⟨g, g.continuous, fun x => (hgf _ (Or.inl (mem_range_self x))).trans (he x),
    fun q hq => (hgf q (Or.inr hq)).trans (heb q hq)⟩

/-- At an interior point there is no boundary condition. -/
theorem isBoundaryVector_of_notMem {q : M} (hq : q ∉ (𝓡∂ 3).boundary M)
    (w : TangentSpace (𝓡∂ 3) q) : γ.IsBoundaryVector q w :=
  ⟨fun h => absurd (γ.boundary_eq ▸ Or.inl (Or.inl (Or.inl h.1))) hq,
    fun h => absurd (γ.boundary_eq ▸ Or.inl (Or.inl (Or.inr h.1))) hq,
    fun i _ _ _ e => absurd (e ▸ γ.collar_subset i (mem_range_self _)) hq⟩

/-- Let the field `v` be nowhere opposite to the transverse field `μ` on the positive side of the
surface, and let no convex combination of `v`, `μ` and another such field `ν'` be zero over the
boundary of the surface.  Then `v` is homologous to a field that is nowhere opposite to `ν'`. -/
theorem exists_field_of_forall_ne_zero {v : ∀ p : M, TangentSpace (𝓡∂ 3) p}
    (hv : γ.IsBoundaryCompatible v)
    {μ ν' : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))}
    (hμc : Continuous fun x => (⟨S.tube (x, 0), μ x⟩ : TangentBundle (𝓡∂ 3) M))
    (hμp : ∀ x, 0 < S.normalPart x (μ x))
    (hμv : ∀ x, ¬ IsPositiveMultiple (v (S.tube (x, 0))) (-μ x))
    (hν'c : Continuous fun x => (⟨S.tube (x, 0), ν' x⟩ : TangentBundle (𝓡∂ 3) M))
    (hν'p : ∀ x, 0 < S.normalPart x (ν' x))
    (hb : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • ν' x + s • ((1 - r) • μ x + r • v (S.tube (x, 0))) ≠ 0) :
    ∃ (v' : ∀ p : M, TangentSpace (𝓡∂ 3) p) (hv' : γ.IsBoundaryCompatible v'),
      Spinc.mk γ v' hv' = Spinc.mk γ v hv ∧
        ∀ x, ¬ IsPositiveMultiple (v' (S.tube (x, 0))) (-ν' x) := by
  have hpc := isClosedEmbedding_carrier S
  set p₀ : S.Surface → M := fun x => S.tube (x, 0)
  have hp₀ : Continuous p₀ := hpc.continuous
  have : T2Space S.Surface := hpc.isEmbedding.t2Space
  have hvS : Continuous fun x => (⟨p₀ x, v (p₀ x)⟩ : TangentBundle (𝓡∂ 3) M) := hv.1.comp hp₀
  -- along the surface the field is turned towards `μ` away from the boundary
  have hw : Continuous fun z : ℝ × S.Surface =>
      (⟨p₀ z.2, (1 - z.1) • μ z.2 + z.1 • v (p₀ z.2)⟩ : TangentBundle (𝓡∂ 3) M) :=
    Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × S.Surface => p₀ z.2)
      (hμc.comp continuous_snd) (hvS.comp continuous_snd) (by fun_prop) (by fun_prop)
  have hQ : Continuous fun z : ℝ × ℝ × S.Surface => (⟨p₀ z.2.2, (1 - z.2.1) • ν' z.2.2 +
      z.2.1 • ((1 - z.1) • μ z.2.2 + z.1 • v (p₀ z.2.2))⟩ : TangentBundle (𝓡∂ 3) M) :=
    Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × S.Surface => p₀ z.2.2)
      (hν'c.comp (continuous_snd.comp continuous_snd))
      (hw.comp (f := fun z : ℝ × ℝ × S.Surface => (z.1, z.2.2)) (by fun_prop))
      (by fun_prop) (by fun_prop)
  obtain ⟨ρ, hρ, hρI, hρ1, hρne⟩ := Manifold.exists_cutoff_tangent_ne_zero
    (A := (𝓡∂ 2).boundary S.Surface)
    (Q := fun r s x => (1 - s) • ν' x + s • ((1 - r) • μ x + r • v (p₀ x)))
    ((𝓡∂ 2).isClosed_boundary (M := S.Surface) (n := ∞) (by simp)) hQ
    (fun s hs x h => segment_ne_zero (hν'p x) (hμp x) hs (by simpa using h))
    fun r hr s hs x hx => hb x hx r hr s hs
  -- `μ` and the weight on all of `M`
  obtain ⟨n, hn, hnμ⟩ : ∃ n : ∀ q : M, TangentSpace (𝓡∂ 3) q,
      Continuous (fun q => (⟨q, n q⟩ : TangentBundle (𝓡∂ 3) M)) ∧ ∀ x, n (p₀ x) = μ x := by
    obtain ⟨n, hn, hnμ⟩ := Manifold.exists_continuous_tangent_extension (I := 𝓡∂ 3) (M := M)
      (X := M) (p := id) continuous_id hpc.isClosed_range
      (σ := fun q => (extend p₀ (fun x => (show E3 from μ x)) 0 q : E3)) (by
        rw [continuousOn_iff_continuous_domRestrict]
        refine (hμc.comp hpc.isEmbedding.toHomeomorph.symm.continuous).congr ?_
        rintro ⟨_, x, rfl⟩
        exact (congrArg (fun y => (⟨p₀ y, μ y⟩ : TangentBundle (𝓡∂ 3) M))
          (hpc.isEmbedding.toHomeomorph.symm_apply_apply x)).trans
            (congrArg (TotalSpace.mk (p₀ x)) (hpc.injective.extend_apply _ _ x).symm))
    exact ⟨n, hn, fun x => (hnμ _ (mem_range_self x)).trans (hpc.injective.extend_apply _ _ x)⟩
  obtain ⟨g, hg, hgρ, hg0⟩ := exists_extension S (f := fun x => 1 - ρ x) (by fun_prop)
    fun x hx => by rw [hρ1 x hx, sub_self]
  have hP : Continuous fun z : ℝ × ℝ × M => (⟨z.2.2, (1 - z.2.1 * (z.1 * g z.2.2)) • v z.2.2 +
      (z.2.1 * (z.1 * g z.2.2)) • n z.2.2⟩ : TangentBundle (𝓡∂ 3) M) :=
    Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × M => z.2.2)
      (hv.1.comp (continuous_snd.comp continuous_snd))
      (hn.comp (continuous_snd.comp continuous_snd)) (by fun_prop) (by fun_prop)
  obtain ⟨θ, hθ, -, hθ1, hθne⟩ := Manifold.exists_cutoff_tangent_ne_zero (p := id)
    (A := range p₀) (Q := fun r s q => (1 - s * (r * g q)) • v q + (s * (r * g q)) • n q)
    hpc.isClosed_range hP (fun s _ q h => hv.2.1 q (by simpa using h)) (by
      rintro r hr s hs _ ⟨x, rfl⟩ h
      have hgI : g (p₀ x) ∈ Icc (0 : ℝ) 1 := by
        rw [hgρ]
        exact ⟨sub_nonneg.2 (hρI x).2, sub_le_self _ (hρI x).1⟩
      have h1 : s * (r * g (p₀ x)) ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hs.1 (mul_nonneg hr.1 hgI.1),
          mul_le_one₀ hs.2 (mul_nonneg hr.1 hgI.1) (mul_le_one₀ hr.2 hgI.1 hgI.2)⟩
      refine (not_isPositiveMultiple_neg_iff (hv.2.1 _) (ne_zero_of_pos (hμp x))).1 (hμv x)
        (1 - s * (r * g (p₀ x))) ⟨sub_nonneg.2 h1.2, sub_le_self _ h1.1⟩ ?_
      rw [sub_sub_cancel, ← hnμ, add_comm]
      exact h)
  let F : ℝ → ∀ q : M, TangentSpace (𝓡∂ 3) q := fun s q =>
    (1 - s * (θ q * g q)) • v q + (s * (θ q * g q)) • n q
  have hF : Continuous fun a : ℝ × M => (⟨a.2, F a.1 a.2⟩ : TangentBundle (𝓡∂ 3) M) :=
    hP.comp (f := fun a : ℝ × M => (θ a.2, a.1, a.2)) (by fun_prop)
  have hFb : ∀ s q, γ.IsBoundaryVector q (F s q) := fun s q => by
    by_cases hq : q ∈ (𝓡∂ 3).boundary M
    · have : F s q = v q := by simp [F, hg0 q hq]
      exact this ▸ hv.2.2.1 q
    · exact isBoundaryVector_of_notMem hq _
  have hF1 : γ.IsBoundaryCompatible (F 1) :=
    ⟨hF.comp (f := fun q => (1, q)) (by fun_prop), hθne 1 ⟨zero_le_one, le_rfl⟩, hFb 1, hv.2.2.2⟩
  refine ⟨F 1, hF1, (Quot.sound fun y _ => ⟨F, hF.continuousOn, fun s hs q _ =>
    ⟨hθne s hs q, hFb s q⟩, fun q _ => ⟨by simp [F], rfl⟩⟩).symm, fun x => ?_⟩
  refine (not_isPositiveMultiple_neg_iff (hF1.2.1 _) (ne_zero_of_pos (hν'p x))).2
    fun s hs h => hρne s hs x ?_
  rw [← h]
  simp only [F, one_mul]
  rw [hθ1 _ (mem_range_self x), one_mul, hgρ, hnμ, sub_sub_cancel, add_comm (ρ x • _)]

/-- **Independence of the normal.**  Let `ν'` be a positive normal that is not opposite to the
boundary condition along the boundary of the surface.  A structure is outer exactly when one of its
fields is nowhere opposite to `ν'`. -/
theorem isOuter_iff_exists_field
    {ν' : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))} (hν' : S.IsPositiveNormal ν')
    (hb : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, ∀ w, γ.IsBoundaryVector (S.tube (x, 0)) w →
      ¬ IsPositiveMultiple w (-ν' x)) (s : γ.Spinc) :
    S.IsOuter s ↔ ∃ (v : ∀ p : M, TangentSpace (𝓡∂ 3) p) (hv : γ.IsBoundaryCompatible v),
      Spinc.mk γ v hv = s ∧ ∀ x, ¬ IsPositiveMultiple (v (S.tube (x, 0))) (-ν' x) := by
  refine ⟨?_, fun ⟨v, hv, e, h⟩ => ⟨v, hv, e, ν', hν', h⟩⟩
  rintro ⟨v, hv, rfl, ν, hν, hνv⟩
  obtain ⟨μ, hμ, -, hμv, hμA⟩ := S.exists_isPositiveNormal_inward hv.2.2.2 hv.1 hv.2.1 hν hνv
  exact exists_field_of_forall_ne_zero hv hμ.1 hμ.normalPart_pos
    (fun x => (not_isPositiveMultiple_neg_iff (hv.2.1 _) (ne_zero_of_pos (hμ.normalPart_pos x))).2
      (hμv x)) hν'.1 hν'.normalPart_pos fun x hx r hr s hs =>
        cone_ne_zero hv.2.2.2 hμ hν' hx (hμA x hx) (hv.2.2.1 _) (hv.2.1 _)
          (hb x hx _ (hv.2.2.1 _)) hr hs

/-- A positive normal is opposite somewhere to every field with the boundary condition, or the
structures with a field nowhere opposite to it are exactly the outer ones. -/
theorem forall_opposite_or_isOuter_iff
    {ν' : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))} (hν' : S.IsPositiveNormal ν') :
    (∀ v : ∀ p : M, TangentSpace (𝓡∂ 3) p, γ.IsBoundaryCompatible v →
        ∃ x, IsPositiveMultiple (v (S.tube (x, 0))) (-ν' x)) ∨
      ∀ s : γ.Spinc, S.IsOuter s ↔
        ∃ (v : ∀ p : M, TangentSpace (𝓡∂ 3) p) (hv : γ.IsBoundaryCompatible v),
          Spinc.mk γ v hv = s ∧ ∀ x, ¬ IsPositiveMultiple (v (S.tube (x, 0))) (-ν' x) := by
  by_cases h : ∃ v : ∀ p : M, TangentSpace (𝓡∂ 3) p, γ.IsBoundaryCompatible v ∧
      ∀ x, ¬ IsPositiveMultiple (v (S.tube (x, 0))) (-ν' x)
  · obtain ⟨v, hv, hne⟩ := h
    exact Or.inr (isOuter_iff_exists_field hν' fun x hx w hw =>
      not_isPositiveMultiple_of_boundary hv.2.2.2 hν' hx (hv.2.2.1 _) hw (hne x))
  · push Not at h
    exact Or.inl h

/-- For an upright surface a normal may also point in or out of `M` in the annuli: every field `ν'`
on the positive side of the surface that is tangent to the boundary of `M` off the annuli gives the
same outer structures. -/
theorem isOuter_iff_exists_field_of_upright (hS : IsUpright S)
    {ν' : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))}
    (hc : Continuous fun x => (⟨S.tube (x, 0), ν' x⟩ : TangentBundle (𝓡∂ 3) M))
    (hp : ∀ x, 0 < S.normalPart x (ν' x)) (ht : IsTangentOffAnnuli ν') (s : γ.Spinc) :
    S.IsOuter s ↔ ∃ (v : ∀ p : M, TangentSpace (𝓡∂ 3) p) (hv : γ.IsBoundaryCompatible v),
      Spinc.mk γ v hv = s ∧ ∀ x, ¬ IsPositiveMultiple (v (S.tube (x, 0))) (-ν' x) := by
  have tangent : ∀ {ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))},
      γ.tori = ∅ → S.IsPositiveNormal ν → IsTangentOffAnnuli ν := fun hT hν x hx hA =>
    ⟨(hν.2.2 x hx).1, (hν.2.2 x hx).2.1 ⟨(γ.mem_rPlus_or_rMinus_or_annuli hT
      ((S.isDecomposingTube.2.2.2.1 (x, 0)).2 hx)).resolve_right hA, hA⟩⟩
  constructor
  · rintro ⟨v, hv, rfl, ν, hν, hνv⟩
    exact exists_field_of_forall_ne_zero hv hν.1 hν.normalPart_pos hνv hc hp fun x hx r hr s hs =>
      cone_ne_zero_of_upright hv.2.2.2 hν.normalPart_pos hp (tangent hv.2.2.2 hν) ht hx
        (hv.2.2.1 _) (hv.2.1 _) (fun hA => hS x hx hA _ (hv.2.2.1 _)) hr hs
  · rintro ⟨v, hv, rfl, hνv⟩
    have hf := S.isPositiveNormal_fibreVelocity
    obtain ⟨v', hv', e, h⟩ := exists_field_of_forall_ne_zero hv hc hp hνv hf.1 hf.normalPart_pos
      fun x hx r hr s hs => cone_ne_zero_of_upright hv.2.2.2 hp hf.normalPart_pos ht
        (tangent hv.2.2.2 hf) hx (hv.2.2.1 _) (hv.2.1 _) (fun hA => hS x hx hA _ (hv.2.2.1 _)) hr hs
    exact ⟨v', hv', e, _, hf, h⟩

end FurtherTheory.SuturedOuter
