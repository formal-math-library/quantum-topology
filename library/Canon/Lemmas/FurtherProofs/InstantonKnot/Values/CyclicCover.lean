/-
The cyclic coverings of a closed manifold with a map to the circle.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CoveringGenus
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Cyclic coverings

A map of a closed manifold to the circle has cyclic coverings, whose points are the points of the
manifold with a root of the value of the map.

## Main definitions

* `InstantonKnot.CyclicCover k τ`: the covering with `k` sheets.

## Main results

* `InstantonKnot.CyclicCover.connectedSpace`: it is connected if the map has a section.
* `InstantonKnot.CyclicCover.exists_isOfType`: the coverings of closed surfaces.
* `InstantonKnot.CyclicCover.isLocalDiffeomorph_proj`: the projection is a local diffeomorphism.
* `InstantonKnot.CyclicCover.contMDiff_root`: the root is smooth.
-/

open Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The powers of the coordinate of the circle are local diffeomorphisms. -/
theorem isLocalDiffeomorph_circle_pow (k : ℕ) [NeZero k] :
    IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun z : Circle => z ^ k := fun z => by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (Manifold.isLocalDiffeomorph_circleExp t)
    (Manifold.isLocalDiffeomorph_circleExp_mul (Nat.cast_ne_zero.2 (NeZero.ne k)) t)
    (.of_forall fun s => (Circle.exp_natCast_mul s k).symm)

variable {Y : Type} [TopologicalSpace Y]

/-- The points of `Y` with a `k`-th root of the value of the map `τ` to the circle. -/
def CyclicCover (k : ℕ) (τ : C(Y, Circle)) : Type := {p : Y × Circle // p.2 ^ k = τ p.1}

namespace CyclicCover

variable {k : ℕ} {τ : C(Y, Circle)}

instance : TopologicalSpace (CyclicCover k τ) :=
  inferInstanceAs (TopologicalSpace {p : Y × Circle // p.2 ^ k = τ p.1})

/-- The projection. -/
def proj (p : CyclicCover k τ) : Y := p.1.1

/-- The root. -/
def root (p : CyclicCover k τ) : Circle := p.1.2

theorem root_pow (p : CyclicCover k τ) : p.root ^ k = τ p.proj := p.2

theorem ext {p q : CyclicCover k τ} (h : p.proj = q.proj) (h' : p.root = q.root) : p = q :=
  Subtype.ext (Prod.ext h h')

theorem continuous_proj : Continuous (proj : CyclicCover k τ → Y) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_root : Continuous (root : CyclicCover k τ → Circle) :=
  continuous_snd.comp continuous_subtype_val

instance [T2Space Y] : T2Space (CyclicCover k τ) :=
  inferInstanceAs (T2Space {p : Y × Circle // p.2 ^ k = τ p.1})

instance [CompactSpace Y] : CompactSpace (CyclicCover k τ) :=
  isCompact_iff_compactSpace.1
    (isClosed_eq (continuous_snd.pow k) (τ.continuous.comp continuous_fst)).isCompact

theorem surjective_proj [NeZero k] : Surjective (proj : CyclicCover k τ → Y) := fun y => by
  obtain ⟨r, hr⟩ := Circle.exp_surjective (τ y)
  refine ⟨⟨(y, Circle.exp (r / k)), ?_⟩, rfl⟩
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne k)), hr]

variable [CompactSpace Y] [T2Space Y] [NeZero k]

/-- The covering is regular: the roots of unity turn it. -/
theorem exists_isQuotientCoveringMap :
    ∃ (G : Type) (_ : Group G) (_ : MulAction G (CyclicCover k τ)), Nat.card G = k ∧
      IsQuotientCoveringMap (proj : CyclicCover k τ → Y) G := by
  let G := rootsOfUnity k Circle
  have : Finite G := inferInstance
  let act : MulAction G (CyclicCover k τ) :=
    { smul := fun ζ p => ⟨(p.1.1, (ζ : Circleˣ) * p.1.2), by
        have h1 : ((ζ : Circleˣ) : Circle) ^ k = 1 := (mem_rootsOfUnity' k _).1 ζ.2
        rw [mul_pow, h1, one_mul]
        exact p.2⟩
      one_smul := fun p => Subtype.ext (Prod.ext rfl (one_mul _))
      mul_smul := fun ζ ξ p => Subtype.ext (Prod.ext rfl (mul_assoc _ _ _)) }
  have : ContinuousConstSMul G (CyclicCover k τ) := ⟨fun ζ => Continuous.subtype_mk
    (continuous_proj.prodMk (continuous_const.mul continuous_root)) _⟩
  have : IsCancelSMul G (CyclicCover k τ) := ⟨fun ζ ξ p h =>
    Subtype.ext (Units.ext (mul_right_cancel (congrArg root h)))⟩
  have hq : IsQuotientMap (proj : CyclicCover k τ → Y) :=
    continuous_proj.isClosedMap.isQuotientMap continuous_proj surjective_proj
  refine ⟨G, inferInstance, act, by rw [Nat.card_congr (rootsOfUnityCircleEquiv k).toEquiv,
    Complex.card_rootsOfUnity], hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul
      fun {p q} => ⟨fun h => ⟨⟨toUnits (p.root / q.root), (mem_rootsOfUnity' k _).2 ?_⟩, ?_⟩, ?_⟩⟩
  · rw [val_toUnits_apply, div_pow, root_pow, root_pow, h, div_self']
  · exact ext h.symm (div_mul_cancel _ _)
  · rintro ⟨ζ, rfl⟩
    rfl

theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj : CyclicCover k τ → Y) := by
  obtain ⟨G, _, _, -, h⟩ := exists_isQuotientCoveringMap (k := k) (τ := τ)
  exact h.isCoveringMap.isLocalHomeomorph

/-- The covering is connected if the map to the circle has a section. -/
theorem connectedSpace [ConnectedSpace Y] {c : Circle → Y} (hc : Continuous c)
    (hcτ : ∀ ζ, τ (c ζ) = ζ) : ConnectedSpace (CyclicCover k τ) := by
  have : Nonempty (CyclicCover k τ) := surjective_proj.nonempty
  let γ : Circle → CyclicCover k τ := fun ζ => ⟨(c (ζ ^ k), ζ), (hcτ _).symm⟩
  have hγ : Continuous γ := ((hc.comp (continuous_pow k)).prodMk continuous_id).subtype_mk _
  have h1 : ∀ s : Set (CyclicCover k τ), IsClopen s → s.Nonempty → ∃ ζ, γ ζ ∈ s := by
    intro s hs hne
    have h2 : IsClopen (proj '' s) :=
      ⟨continuous_proj.isClosedMap _ hs.1, isLocalHomeomorph_proj.isOpenMap _ hs.2⟩
    obtain ⟨p, hp, hp1⟩ := (isClopen_iff.1 h2).resolve_left (hne.image _).ne_empty ▸ mem_univ (c 1)
    refine ⟨p.root, (?_ : γ p.root = p) ▸ hp⟩
    exact ext (by rw [show (γ p.root).proj = c (p.root ^ k) from rfl, root_pow, hp1, hcτ]) rfl
  have : PreconnectedSpace (CyclicCover k τ) := preconnectedSpace_iff_clopen.2 fun s hs => by
    by_contra! h
    obtain ⟨ζ, hζ⟩ := h1 s hs h.1
    obtain ⟨ξ, hξ⟩ := h1 sᶜ hs.compl (nonempty_compl.2 h.2)
    rcases isClopen_iff.1 (hs.preimage hγ) with h3 | h3
    · exact (h3 ▸ hζ : ζ ∈ (∅ : Set Circle))
    · exact hξ (h3 ▸ mem_univ ξ : ξ ∈ γ ⁻¹' s)
  exact ⟨inferInstance⟩

/-- The covering of a closed surface. -/
theorem exists_isOfType {g : ℕ} (hY : Surface.IsOfType Y (g + 1) 0 0) {c : Circle → Y}
    (hc : Continuous c) (hcτ : ∀ ζ, τ (c ζ) = ζ) :
    Surface.IsOfType (CyclicCover k τ) (k * g + 1) 0 0 := by
  have := hY.connectedSpace
  have := connectedSpace (k := k) hc hcτ
  obtain ⟨G, _, _, hG, h⟩ := exists_isQuotientCoveringMap (k := k) (τ := τ)
  have : Finite G := Nat.finite_of_card_ne_zero (hG.trans_ne (NeZero.ne k))
  obtain ⟨g', h1, h2⟩ := exists_isOfType_of_isQuotientCoveringMap hY h
  rw [hG] at h2
  push_cast at h2
  obtain rfl : g' = k * g + 1 := by zify; linarith
  exact h1

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  [ChartedSpace H Y]

instance : ChartedSpace H (CyclicCover k τ) := isLocalHomeomorph_proj.pullbackChartedSpace

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]

instance : IsManifold I ∞ (CyclicCover k τ) :=
  isLocalHomeomorph_proj.isManifold_pullbackChartedSpace I ∞

variable (I) in
theorem isLocalDiffeomorph_proj : IsLocalDiffeomorph I I ∞ (proj : CyclicCover k τ → Y) :=
  isLocalHomeomorph_proj.isLocalDiffeomorph_pullbackChartedSpace I ∞

theorem contMDiff_root (hτ : ContMDiff I (𝓡 1) ∞ τ) :
    ContMDiff I (𝓡 1) ∞ (root : CyclicCover k τ → Circle) := by
  rw [← (isLocalDiffeomorph_circle_pow k).contMDiff_comp_iff_left continuous_root]
  exact (hτ.comp (isLocalDiffeomorph_proj I).contMDiff).congr root_pow

end Smooth

end CyclicCover

end FurtherProofs.InstantonKnot
