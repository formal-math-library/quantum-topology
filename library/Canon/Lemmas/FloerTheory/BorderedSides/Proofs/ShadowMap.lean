/-
The surface of a diagram at a middle level seen on the start of the bordism.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.MiddleLevel
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Shadows on the start

When the surface of a diagram is the middle level of a height with one maximum and its α-circles
are what comes from the saddles below, the columns bring the surface without these circles down
to the start without the feet.  The map is a local diffeomorphism.

## Main definitions

* `FloerTheory.BorderedSides.IsShadow`: the map down the columns.

## Main results

* `FloerTheory.BorderedSides.exists_isShadow`: it exists.
* `FloerTheory.BorderedSides.IsShadow.injOn`, `image_eq`, `isLocalDiffeomorphAt`: its properties.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BorderedFloer Canon

noncomputable section

namespace FloerTheory.BorderedSides

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N}
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier} {e : H.Surface → W.carrier}
  {sh : H.Surface → M.carrier}

/-- Off the α-circles the point `e x` is the landing of `sh x`. -/
def IsShadow (H : AnalyticBorderedDiagram Z) (W : BordismB M N) (f : W.carrier → ℝ)
    (δ low c : ℝ) (Θ : ℝ → W.carrier → W.carrier) (e : H.Surface → W.carrier)
    (sh : H.Surface → M.carrier) : Prop :=
  ∀ x ∉ ⋃ i, range (H.alpha i),
    sh x ∉ columnFeet W f δ low Θ ∧ column W f δ c Θ c (sh x) = e x

/-- The α-circles together are closed. -/
theorem isClosed_alphas (H : AnalyticBorderedDiagram Z) :
    IsClosed (⋃ i, range (H.alpha i)) :=
  isClosed_iUnion_of_finite fun i =>
    (isCompact_range (H.circle_spec.2.1 i).1.contMDiff.continuous).isClosed

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)
  (hr : range e = {q | f q = c})
  (ha : (e '' ⋃ i, range (H.alpha i)) = {q | f q = c ∧
    ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧ f p = low ∧ Tendsto (fun t => Θ t q) atBot (𝓝 p)})

include F hr ha in
/-- **The shadow exists.** -/
theorem exists_isShadow [Nonempty M.carrier] (he : Injective e) :
    ∃ sh, IsShadow H W f δ low c Θ e sh := by
  have key : ∀ x, ∃ m, x ∉ (⋃ i, range (H.alpha i)) →
      m ∉ columnFeet W f δ low Θ ∧ column W f δ c Θ c m = e x := fun x => by
    by_cases hx : x ∈ ⋃ i, range (H.alpha i)
    · exact ⟨Classical.arbitrary _, fun h => absurd hx h⟩
    obtain ⟨m, hm, hme⟩ := F.exists_column_eq (q := e x) (hr.le (mem_range_self x))
      fun p hp hpl hlim => hx <| by
        obtain ⟨y, hy, hye⟩ := ha.ge ⟨hr.le (mem_range_self x), p, hp, hpl, hlim⟩
        exact he hye ▸ hy
    exact ⟨m, fun _ => ⟨hm, hme⟩⟩
  exact ⟨fun x => (key x).choose, fun x hx => (key x).choose_spec hx⟩

namespace IsShadow

variable (h : IsShadow H W f δ low c Θ e sh)

include h

omit [IsEmpty N.carrier] in
/-- The shadow is injective off the α-circles. -/
theorem injOn (he : Injective e) : InjOn sh (⋃ i, range (H.alpha i))ᶜ := fun x hx y hy hxy =>
  he (by rw [← (h x hx).2, hxy, (h y hy).2])

include F hr ha in
/-- It covers the start without the feet. -/
theorem image_eq : sh '' (⋃ i, range (H.alpha i))ᶜ = (columnFeet W f δ low Θ)ᶜ := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx => (h x hx).1) fun m hm => ?_
  obtain ⟨x, hx⟩ := hr.ge (F.f_column_middle hm)
  have hxA : x ∉ ⋃ i, range (H.alpha i) := fun hxA => by
    obtain ⟨-, p, -, hp, hlim⟩ := ha.le (mem_image_of_mem e hxA)
    exact F.not_tendsto_column hm ⟨F.middle_pos, le_rfl⟩ hp (hx ▸ hlim)
  refine ⟨x, hxA, congrArg Subtype.val (F.isEmbedding_column.injective
    (a₁ := ⟨sh x, (h x hxA).1⟩) (a₂ := ⟨m, hm⟩) ((h x hxA).2.trans hx))⟩

include F in
/-- Near a point off the α-circles the base is the flowed surface. -/
theorem collarBase_eq {x : H.Surface} (hx : x ∉ ⋃ i, range (H.alpha i)) :
    collarBase W δ (sh x) = Sutured.levelPoint (fun q => f q - c) Θ (δ / 2 - c) (e x) := by
  rw [← (h x hx).2, (F.levelPoint_landing (h x hx).1).2]

include F in
/-- **The shadow is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ e)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x)) {x : H.Surface}
    (hx : x ∉ ⋃ i, range (H.alpha i)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ sh x := by
  set A := (⋃ i, range (H.alpha i))ᶜ
  have hA : IsOpen A := (isClosed_alphas H).isOpen_compl
  set g : W.carrier → ℝ := fun q => f q - c
  have hsm : ∀ y ∈ A, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (fun y => collarBase W δ (sh y)) y := by
    intro y hy
    have hq : f (column W f δ c Θ c (sh y)) = c := F.f_column_middle (h y hy).1
    obtain ⟨hex, -⟩ := F.levelPoint_landing (h y hy).1
    rw [(h y hy).2] at hq hex
    refine ContMDiffAt.congr_of_eventuallyEq ?_
      (mem_of_superset (hA.mem_nhds hy) fun z hz => h.collarBase_eq F hz)
    exact (F.flow.contMDiffAt_levelPoint (F.middle_mem_interior hq) (F.field_middle hq) hex).comp
      (f := fun z => (δ / 2 - c, e z)) y (contMDiffAt_const.prodMk (hs y))
  have hsh : ∀ y ∈ A, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ sh y := by
    intro y hy
    obtain ⟨Φ, hΦ, hΦe⟩ := W.isLocalDiffeomorph_inCollar (Manifold.halfLineMk (δ / 2), sh y)
    have hmem : collarBase W δ (sh y) ∈ Φ.target := by
      rw [show collarBase W δ (sh y) = Φ (Manifold.halfLineMk (δ / 2), sh y) from hΦe hΦ]
      exact Φ.map_source hΦ
    refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_snd.comp y
      ((Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hmem)).comp y (hsm y hy))) ?_
    have hcs : ∀ᶠ z in 𝓝 y, collarBase W δ (sh z) ∈ Φ.target :=
      (hsm y hy).continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hmem)
    filter_upwards [hcs] with z hz
    have h1 : W.inCollar (Φ.symm (collarBase W δ (sh z))) = collarBase W δ (sh z) := by
      exact (hΦe (Φ.map_target hz)).trans (Φ.right_inv hz)
    exact (Prod.ext_iff.1 (W.injective_inCollar h1)).2.symm
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) sh x) := by
    have hd := F.middle_mem_domain (h x hx).1 ⟨F.middle_pos.le, le_rfl⟩
    have hcol : MDifferentiableAt (𝓡 2) (𝓡∂ 3) (fun m => column W f δ c Θ c m) (sh x) :=
      ((F.contMDiffAt_column hd F.middle_pos).comp (f := fun m => ((c, m) : ℝ × M.carrier))
        (sh x) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have hev : (fun m => column W f δ c Θ c m) ∘ sh =ᶠ[𝓝 x] e :=
      mem_of_superset (hA.mem_nhds hx) fun z hz => (h z hz).2
    have hinj : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) sh x) := fun a b hab => hi x <| by
      have h1 := hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓡∂ 3)
      rw [mfderiv_comp x hcol ((hsh x hx).mdifferentiableAt (by simp))] at h1
      exact (DFunLike.congr_fun h1 a).symm.trans
        ((congrArg (mfderiv (𝓡 2) (𝓡∂ 3) _ (sh x)) hab).trans (DFunLike.congr_fun h1 b))
    let L : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) sh x
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : ℂ →ₗ[ℝ] E2)) (by simp [Complex.finrank_real_complex])).1 hinj⟩
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (eventually_of_mem (hA.mem_nhds hx) hsh) hbij

end IsShadow

end FloerTheory.BorderedSides

end
