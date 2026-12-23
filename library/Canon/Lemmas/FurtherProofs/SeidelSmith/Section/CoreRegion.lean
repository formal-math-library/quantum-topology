/-
Holomorphic coordinates near the core of two subsets.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.Core
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.ProductPath

/-!
# Coordinates near a core

Near the core of two subsets the retraction and two normal coordinates, whose product is the
function `a`, are holomorphic coordinates.

## Main definitions and results

* `SeidelSmith.IsNormalRegion`, `SeidelSmith.IsCore`: the coordinates, and cores that have them.
* `SeidelSmith.IsCore.exists_isNormalRegion`: coordinates near finitely many points.
* `SeidelSmith.IsNormalRegion.isNormalMap`: normal maps for other structures.
-/

open Filter Set Metric HeegaardFloer FloerAnalysis Manifold
open scoped ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

variable (m d) in
/-- Over `N` the map `π` and the two functions `z` are holomorphic coordinates, in which `z = 0` is
the submanifold `j` and `a` is the product of the two functions; on the tangent vectors of `T` this
product is definite. -/
structure IsNormalRegion (j : C(Z, X)) (π : X → Z) (a : X → ℂ) (T : Set X) (z : X → ℂ × ℂ)
    (N : Set X) : Prop where
  isProductRegion : IsProductRegion m d π z N
  mem_range_iff : ∀ x ∈ N, x ∈ range j ↔ z x = 0
  apply_eq : ∀ x ∈ N, a x = (z x).1 * (z x).2
  eq_zero : ∀ x ∈ N ∩ range j, ∀ v ∈ tangentVectors (d := d) T x,
    (derivAt z x v : ℂ × ℂ).1 * (derivAt z x v : ℂ × ℂ).2 = 0 → (derivAt z x v : ℂ × ℂ) = 0

variable (m d) in
/-- The submanifold `j` is holomorphic, and near it there are holomorphic coordinates whose product
is `a`. -/
structure IsCore (j : C(Z, X)) (π : X → Z) (a : X → ℂ) (V Tα Tβ : Set X) : Prop
    extends IsCoreRetraction m d j π a V Tα Tβ where
  intertwinesPaths : IntertwinesPaths j (complexStructurePath (d := m) Z)
    (complexStructurePath (d := d) X)
  isHolomorphicForOn : IsHolomorphicForOn (complexStructurePath (d := d) X) a V
  exists_coordinates : ∀ ζ, j ζ ∈ V → ∃ (z : X → ℂ × ℂ) (N : Set X), j ζ ∈ N ∧ N ⊆ V ∧
    IsNormalRegion m d j π a Tα z N

variable {j : C(Z, X)} {π : X → Z} {a : X → ℂ} {V T Tα Tβ N : Set X} {z : X → ℂ × ℂ}

/-- The coordinates are differentiable. -/
theorem IsNormalRegion.hasMFDerivAt (h : IsNormalRegion m d j π a T z N) {x : X} (hx : x ∈ N) :
    HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ × ℂ) z x (derivAt z x) :=
  ((h.isProductRegion.contMDiffOn_snd.contMDiffAt
    (h.isProductRegion.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt

/-- The coordinates are holomorphic. -/
theorem IsNormalRegion.derivAt_I_smul (h : IsNormalRegion m d j π a T z N) {x : X} (hx : x ∈ N)
    (v : Fin d → ℂ) :
    (derivAt z x (Complex.I • v : Fin d → ℂ) : ℂ × ℂ) = Complex.I • derivAt z x v :=
  congrArg Prod.snd (h.isProductRegion.pairDeriv_I_smul x hx v)

/-- Coordinates may be given near each point. -/
theorem isNormalRegion_of_locally (h : ∀ x ∈ N, ∃ (z' : X → ℂ × ℂ) (N' : Set X), x ∈ N' ∧ N' ⊆ N ∧
    EqOn z z' N' ∧ IsNormalRegion m d j π a T z' N') : IsNormalRegion m d j π a T z N := by
  choose! z' N' hx hN hz h using h
  have hn : ∀ x ∈ N, N' x ∈ 𝓝 x := fun x hxN => (h x hxN).isProductRegion.isOpen.mem_nhds (hx x hxN)
  have hev : ∀ x ∈ N, z =ᶠ[𝓝 x] z' x := fun x hxN => eventually_of_mem (hn x hxN) (hz x hxN)
  have hd : ∀ x ∈ N, (derivAt z x : (Fin d → ℂ) →L[ℝ] ℂ × ℂ) = derivAt (z' x) x := fun x hxN =>
    (hev x hxN).mfderiv_eq
  have hp : ∀ x ∈ N, (pairDeriv π z x : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ) × (ℂ × ℂ)) =
      pairDeriv π (z' x) x := fun x hxN => congrArg (ContinuousLinearMap.prod _) (hd x hxN)
  refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hxN => mem_of_superset (hn x hxN) (hN x hxN),
    fun x hxN => ((h x hxN).isProductRegion.contMDiffOn_fst.contMDiffAt
      (hn x hxN)).contMDiffWithinAt,
    fun x hxN => (((h x hxN).isProductRegion.contMDiffOn_snd.contMDiffAt
      (hn x hxN)).congr_of_eventuallyEq (hev x hxN)).contMDiffWithinAt, fun x hxN => ?_,
    fun x hxN => ?_⟩, fun x hxN => ?_, fun x hxN => ?_, fun x hxN => ?_⟩
  · rw [hp x hxN]
    exact (h x hxN).isProductRegion.isInvertible x (hx x hxN)
  · rw [hp x hxN]
    exact (h x hxN).isProductRegion.pairDeriv_I_smul x (hx x hxN)
  · rw [(hev x hxN).self_of_nhds]
    exact (h x hxN).mem_range_iff x (hx x hxN)
  · rw [(hev x hxN).self_of_nhds]
    exact (h x hxN).apply_eq x (hx x hxN)
  · have h1 := (h x hxN.1).eq_zero x ⟨hx x hxN.1, hxN.2⟩
    rwa [← hd x hxN.1] at h1

/-- Coordinates may be restricted to open subsets. -/
theorem IsNormalRegion.mono (h : IsNormalRegion m d j π a T z N) {N' : Set X} (ho : IsOpen N')
    (hN : N' ⊆ N) : IsNormalRegion m d j π a T z N' where
  isProductRegion :=
    { isOpen := ho
      contMDiffOn_fst := h.isProductRegion.contMDiffOn_fst.mono hN
      contMDiffOn_snd := h.isProductRegion.contMDiffOn_snd.mono hN
      isInvertible := fun x hx => h.isProductRegion.isInvertible x (hN hx)
      pairDeriv_I_smul := fun x hx => h.isProductRegion.pairDeriv_I_smul x (hN hx) }
  mem_range_iff x hx := h.mem_range_iff x (hN hx)
  apply_eq x hx := h.apply_eq x (hN hx)
  eq_zero x hx := h.eq_zero x ⟨hN hx.1, hx.2⟩

/-- **Coordinates near finitely many points** of the core. -/
theorem IsCore.exists_isNormalRegion [T2Space X] (h : IsCore m d j π a V Tα Tβ) {P : Set Z}
    (hP : P.Finite) (hPV : ∀ ζ ∈ P, j ζ ∈ V) : ∃ (z : X → ℂ × ℂ) (N : Set X), MapsTo j P N ∧
      N ⊆ V ∧ IsNormalRegion m d j π a Tα z N := by
  obtain rfl | ⟨ζ₀, -⟩ := P.eq_empty_or_nonempty
  · exact ⟨0, ∅, by simp, empty_subset V, isNormalRegion_of_locally fun x hx => hx.elim⟩
  have : Nonempty Z := ⟨ζ₀⟩
  choose! z N hj hN hz using fun ζ (hζ : ζ ∈ P) => h.exists_coordinates ζ (hPV ζ hζ)
  obtain ⟨U, hU, hd⟩ := (hP.image j).t2_separation
  set N' : Set X := {x | ∃ ζ ∈ P, x ∈ N ζ ∩ U (j ζ)} with hN'
  choose! c hcP hcN using fun x (hx : x ∈ N') => hx
  have hc : ∀ ζ ∈ P, ∀ x ∈ N ζ ∩ U (j ζ), c x = ζ := fun ζ hζ x hx => by
    have hx' : x ∈ N' := ⟨ζ, hζ, hx⟩
    exact h.isSmoothEmbedding.isEmbedding.injective (hd.elim (mem_image_of_mem j (hcP x hx'))
      (mem_image_of_mem j hζ) (not_disjoint_iff.2 ⟨x, (hcN x hx').2, hx.2⟩))
  refine ⟨fun x => z (c x) x, N', fun ζ hζ => ⟨ζ, hζ, hj ζ hζ, (hU _).1⟩, ?_,
    isNormalRegion_of_locally fun x hx => ?_⟩
  · rintro x ⟨ζ, hζ, hx⟩
    exact hN ζ hζ hx.1
  · obtain ⟨ζ, hζ, hxζ⟩ := hx
    exact ⟨z ζ, N ζ ∩ U (j ζ), hxζ, fun y hy => ⟨ζ, hζ, hy⟩, fun y hy =>
        congrArg (fun ζ => z ζ y) (hc ζ hζ y hy),
      (hz ζ hζ).mono ((hz ζ hζ).isProductRegion.isOpen.inter (hU _).2) inter_subset_left⟩

/-- Where the coordinates are holomorphic for a path of structures, they are a normal map. -/
theorem IsNormalRegion.isNormalMap (h : IsNormalRegion m d j π a T z N)
    (hr : IsCoreRetraction m d j π a V Tα Tβ) (hN : N ⊆ V) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsHolomorphicForOn J z N) : IsNormalMap m J j T mulForm a z N where
  isOpen := h.isProductRegion.isOpen
  contMDiffOn := h.isProductRegion.contMDiffOn_snd
  isHolomorphicForOn := hJ
  mem_range_iff := h.mem_range_iff
  apply_eq := h.apply_eq
  exists_mfderiv_eq ζ hζ v hv := by
    set w : Fin m → ℂ := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π (j ζ) v
    have hζN := h.isProductRegion.isOpen.mem_nhds hζ
    have h1 : z ∘ j =ᶠ[𝓝 ζ] fun _ => 0 := by
      filter_upwards [j.continuous.continuousAt.preimage_mem_nhds hζN] with ζ' hζ'
        using (h.mem_range_iff _ hζ').1 (mem_range_self ζ')
    have hz := ((h.isProductRegion.contMDiffOn_snd.contMDiffAt hζN).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have hj := ((hr.isSmoothEmbedding.contMDiff ζ).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := ContinuousLinearMap.ext_iff.1 (hasMFDerivAt_unique
      ((hz.comp ζ hj).congr_of_eventuallyEq h1.symm) (hasMFDerivAt_const (0 : ℂ × ℂ) ζ)) w
    exact ⟨w, (h.isProductRegion.isInvertible (j ζ) hζ).injective
      (Prod.ext (hr.mfderiv_mfderiv (hN hζ) w) (h2.trans hv.symm))⟩
  eq_zero := h.eq_zero

end SeidelSmith
