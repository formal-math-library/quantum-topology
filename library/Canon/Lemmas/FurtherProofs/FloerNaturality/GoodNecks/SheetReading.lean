/-
Readings of a disc in a symmetric product by the coordinates of one sheet and of the other points.
-/
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointLocal
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.BlockSpread

/-!
# Readings by a sheet

Near a tuple with a simple point, coordinates of the other points and of this one are coordinates of
the symmetric product.  Where the path is in these coordinates the product of a family of structures
with `i`, they give a reading of every disc with an invariant block.

## Main definitions

* `FurtherProofs.FloerNaturality.IsBlockChart`: such coordinates.

## Main results

* `FurtherProofs.FloerNaturality.IsBlockChart.exists_isReading`: the reading.
-/

open Set Filter Topology SymmetricProductSpace HeegaardFloer
open FloerAnalysis FloerAnalysis.GLUB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {m : ℕ}

/-- The derivative of adding a point to a tuple. -/
abbrev appendDeriv (z : SymmetricProductSpace S m × S) : (Fin m → ℂ) × ℂ →L[ℝ] (Fin (m + 1) → ℂ) :=
  mfderiv ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (m + 1) → ℂ) appendPoint z

/-- The tuple with given coordinates of one point and of the others. -/
def tupleOf (φ : OpenPartialHomeomorph (SymmetricProductSpace S m) (Fin m → ℂ))
    (ψ : OpenPartialHomeomorph S ℂ) (z : (Fin m → ℂ) × ℂ) : SymmetricProductSpace S (m + 1) :=
  appendPoint (φ.symm z.1, ψ.symm z.2)

/-- Coordinates `ψ` of one point and `φ` of the others in which the path `J` is the product of the
family `K` with `i`. -/
structure IsBlockChart
    (J : EndomorphismPath 𝓘(ℝ, Fin (m + 1) → ℂ) (SymmetricProductSpace S (m + 1)))
    (φ : OpenPartialHomeomorph (SymmetricProductSpace S m) (Fin m → ℂ))
    (ψ : OpenPartialHomeomorph S ℂ)
    (K : ℝ × (Fin m → ℂ) × ℂ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)) : Prop where
  others_mem : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin m → ℂ) ∞ (SymmetricProductSpace S m)
  point_mem : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S
  notMem : ∀ y ∈ φ.source, ∀ e ∈ ψ.source, e ∉ points y
  contDiffOn : ContDiffOn ℝ ∞ K (Icc (0 : ℝ) 1 ×ˢ φ.target ×ˢ ψ.target)
  intertwines : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ φ.target ×ˢ ψ.target, ∀ (v : Fin m → ℂ) (τ : ℂ),
    flatPath J s (tupleOf φ ψ q) (flatDeriv (tupleOf φ ψ) q (v, τ)) =
      flatDeriv (tupleOf φ ψ) q (K (s, q) v, Complex.I * τ)

namespace IsBlockChart

variable {J : EndomorphismPath 𝓘(ℝ, Fin (m + 1) → ℂ) (SymmetricProductSpace S (m + 1))}
  {φ : OpenPartialHomeomorph (SymmetricProductSpace S m) (Fin m → ℂ)}
  {ψ : OpenPartialHomeomorph S ℂ}
  {K : ℝ × (Fin m → ℂ) × ℂ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Tuples with a point off the others have one such decomposition. -/
theorem injOn_appendPoint (h : ∀ y ∈ φ.source, ∀ e ∈ ψ.source, e ∉ points y) :
    InjOn appendPoint (φ.source ×ˢ ψ.source) := by
  rintro ⟨y, e⟩ ⟨hy, he⟩ ⟨y', e'⟩ ⟨hy', he'⟩ hyy
  have h1 := congrArg points hyy
  rw [points_appendPoint, points_appendPoint] at h1
  have h2 : e = e' := (Multiset.mem_cons.1 (h1 ▸ Multiset.mem_cons_self e _)).resolve_right
    (h y' hy' e he)
  subst h2
  exact Prod.ext (SymmetricProductSpace.ext ((Multiset.cons_inj_right e).1 h1)) rfl

/-- The coordinates are smooth. -/
theorem contMDiffAt_tupleOf (h : IsBlockChart J φ ψ K) {z : (Fin m → ℂ) × ℂ}
    (hz : z ∈ φ.target ×ˢ ψ.target) :
    ContMDiffAt 𝓘(ℝ, (Fin m → ℂ) × ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) ∞ (tupleOf φ ψ) z := by
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas h.others_mem).contMDiffAt
    (φ.open_target.mem_nhds hz.1)
  have h2 := (contMDiffOn_symm_of_mem_maximalAtlas
    (mem_maximalAtlas_real h.point_mem)).contMDiffAt (ψ.open_target.mem_nhds hz.2)
  exact (contMDiffAt_appendPoint_real (φ.symm z.1, ψ.symm z.2)).comp z
    ((h1.comp z contDiffAt_fst.contMDiffAt).prodMk (h2.comp z contDiffAt_snd.contMDiffAt))

/-- The charts are differentiable both ways. -/
theorem mdifferentiable (h : IsBlockChart J φ ψ K) :
    φ.MDifferentiable 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) ∧ ψ.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
  ⟨⟨(contMDiffOn_of_mem_maximalAtlas h.others_mem).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas h.others_mem).mdifferentiableOn (by simp)⟩,
    ⟨(contMDiffOn_of_mem_maximalAtlas
        (mem_maximalAtlas_real h.point_mem)).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas
        (mem_maximalAtlas_real h.point_mem)).mdifferentiableOn (by simp)⟩⟩

/-- The derivative of the coordinates through those of the charts. -/
theorem flatDeriv_tupleOf (h : IsBlockChart J φ ψ K) {z : (Fin m → ℂ) × ℂ}
    (hz : z ∈ φ.target ×ˢ ψ.target) (v : Fin m → ℂ) (τ : ℂ) :
    flatDeriv (tupleOf φ ψ) z (v, τ) = appendDeriv (φ.symm z.1, ψ.symm z.2)
      ((mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) φ.symm z.1 v : Fin m → ℂ),
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm z.2 τ : ℂ)) := by
  obtain ⟨hφ, hψ⟩ := h.mdifferentiable
  have h1 := (hφ.mdifferentiableAt_symm hz.1).hasMFDerivAt
  have h2 := (hψ.mdifferentiableAt_symm hz.2).hasMFDerivAt
  have h3 := ((contMDiffAt_appendPoint_real (S := S) (φ.symm z.1, ψ.symm z.2)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h4 := (HasMFDerivAt.comp z (f := Prod.fst) h1
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).hasMFDerivAt).prodMk
      (HasMFDerivAt.comp z (f := Prod.snd) h2 (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).hasMFDerivAt)
  have h5 := (HasMFDerivAt.comp z (g := appendPoint) h3 h4).mfderiv
  exact ContinuousLinearMap.ext_iff.1 h5 (v, τ)

/-- The family of structures is smooth at inner times. -/
theorem contDiffAt (h : IsBlockChart J φ ψ K) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {z : (Fin m → ℂ) × ℂ} (hz : z ∈ φ.target ×ˢ ψ.target) : ContDiffAt ℝ ∞ K (s, z) :=
  h.contDiffOn.contDiffAt (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    ((φ.open_target.prod ψ.open_target).mem_nhds hz))

/-- The derivative of the coordinates is injective. -/
theorem injective_flatDeriv_tupleOf (h : IsBlockChart J φ ψ K) {z : (Fin m → ℂ) × ℂ}
    (hz : z ∈ φ.target ×ˢ ψ.target) :
    Function.Injective (flatDeriv (E := Fin (m + 1) → ℂ) (tupleOf φ ψ) z) := by
  obtain ⟨hφ, hψ⟩ := h.mdifferentiable
  rintro ⟨v, τ⟩ ⟨v', τ'⟩ he
  have he' := (h.flatDeriv_tupleOf hz v τ).symm.trans (he.trans (h.flatDeriv_tupleOf hz v' τ'))
  have h1 := (bijective_mfderiv_appendPoint_real (p := (φ.symm z.1, ψ.symm z.2))
    (h.notMem _ (φ.map_target hz.1) _ (ψ.map_target hz.2))).1 he'
  exact Prod.ext ((hφ.symm.mfderiv_bijective hz.1).1 (congrArg Prod.fst h1))
    ((hψ.symm.mfderiv_bijective hz.2).1 (congrArg Prod.snd h1))

/-- **The reading of a map by the coordinates of one sheet and of the other points.** -/
theorem exists_isReading (h : IsBlockChart J φ ψ K) {u : ℝ × ℝ → SymmetricProductSpace S (m + 1)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (m + 1) → ℂ) ∞ u openStrip) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ openStrip) {x : SymmetricProductSpace S m} {e : S} (hx : x ∈ φ.source)
    (he : e ∈ ψ.source) (hxe : appendPoint (x, e) = u q₀) :
    ∃ (O : Set (ℝ × ℝ)) (v : ℝ × ℝ → SymmetricProductSpace S m) (b : ℝ × ℝ → S), q₀ ∈ O ∧
      v q₀ = x ∧ b q₀ = e ∧ (∀ q ∈ O, v q ∈ φ.source ∧ b q ∈ ψ.source ∧
        appendPoint (v q, b q) = u q) ∧ ContinuousOn v O ∧ ContinuousOn b O ∧
      IsDiscReading J u (tupleOf φ ψ) (fun q => (φ (v q), ψ (b q))) (blockPath K) O := by
  have hN : IsOpen (φ.source ×ˢ ψ.source) := φ.open_source.prod ψ.open_source
  have : Nonempty (SymmetricProductSpace S m × S) := ⟨(x, e)⟩
  let a : OpenPartialHomeomorph (SymmetricProductSpace S m × S) (SymmetricProductSpace S (m + 1)) :=
    OpenPartialHomeomorph.ofContinuousOpen (injOn_appendPoint h.notMem).toPartialEquiv
      continuous_appendPoint.continuousOn isOpenMap_appendPoint hN
  have ha : ∀ z, a z = appendPoint z := fun _ => rfl
  have has : a.source = φ.source ×ˢ ψ.source := rfl
  set O : Set (ℝ × ℝ) := openStrip ∩ u ⁻¹' a.target with hO
  have hOo : IsOpen O := hu.continuousOn.isOpen_inter_preimage isOpen_openStrip a.open_target
  have hmem : ∀ q ∈ O, a.symm (u q) ∈ φ.source ×ˢ ψ.source := fun q hq => a.map_target hq.2
  have hval : ∀ q ∈ O, appendPoint (a.symm (u q)) = u q := fun q hq => a.right_inv hq.2
  have hc : ContinuousOn (fun q => a.symm (u q)) O :=
    a.continuousOn_symm.comp (hu.continuousOn.mono inter_subset_left) fun q hq => hq.2
  have hq₀t : a.symm (u q₀) = (x, e) := by
    rw [← hxe]
    exact a.left_inv (show (x, e) ∈ a.source from ⟨hx, he⟩)
  have hq₀O : q₀ ∈ O := ⟨hq₀, by
    rw [mem_preimage, ← hxe]
    exact a.map_source (show (x, e) ∈ a.source from ⟨hx, he⟩)⟩
  refine ⟨O, fun q => (a.symm (u q)).1, fun q => (a.symm (u q)).2, hq₀O, congrArg Prod.fst hq₀t,
    congrArg Prod.snd hq₀t, fun q hq => ⟨(hmem q hq).1, (hmem q hq).2, hval q hq⟩, hc.fst, hc.snd,
    ?_⟩
  have htgt : ∀ q ∈ O, (φ (a.symm (u q)).1, ψ (a.symm (u q)).2) ∈ φ.target ×ˢ ψ.target :=
    fun q hq => ⟨φ.map_source (hmem q hq).1, ψ.map_source (hmem q hq).2⟩
  have hT : IsOpen (φ.target ×ˢ ψ.target) := φ.open_target.prod ψ.open_target
  refine ⟨hOo, inter_subset_left, fun q hq => ?_, fun q hq => ?_, fun q hq =>
    h.injective_flatDeriv_tupleOf (htgt q hq), fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, ℂ)) ∞
        (fun q => a.symm (u q)) q := by
      refine contMDiffAt_of_appendPoint_comp (hc.continuousAt (hOo.mem_nhds hq))
        (h.notMem _ (hmem q hq).1 _ (hmem q hq).2) ?_
      exact (hu.contMDiffAt (isOpen_openStrip.mem_nhds hq.1)).congr_of_eventuallyEq
        (eventually_of_mem (hOo.mem_nhds hq) hval)
    have h2 := ((contMDiffOn_of_mem_maximalAtlas h.others_mem).contMDiffAt
      (φ.open_source.mem_nhds (hmem q hq).1)).comp q h1.fst
    have h3 := ((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_real h.point_mem)).contMDiffAt
      (ψ.open_source.mem_nhds (hmem q hq).2)).comp q h1.snd
    exact (h2.contDiffAt.prodMk h3.contDiffAt).contDiffWithinAt
  · filter_upwards [hT.mem_nhds (htgt q hq)] with z hz using h.contMDiffAt_tupleOf hz
  · rw [tupleOf, φ.left_inv (hmem q hq).1, ψ.left_inv (hmem q hq).2]
    exact hval q hq
  · exact contDiffAt_blockPath (h.contDiffAt hq.1.1 (htgt q hq))
  · filter_upwards [hT.mem_nhds (htgt q hq)] with z hz η
    have h1 := h.intertwines q.1 (Ioo_subset_Icc_self hq.1.1) z hz η.1 η.2
    simpa [blockPath] using h1

end IsBlockChart

end FurtherProofs.FloerNaturality

end
