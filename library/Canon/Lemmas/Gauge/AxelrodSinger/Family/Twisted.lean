/-
Twisted forms on open sets of pairs of points.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Forms
import Canon.Lemmas.Gauge.AxelrodSinger.Family.ParallelUnique
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# Twisted forms on pairs of points

A form on pairs of points with values in `ad P ⊠ ad P` is an equivariant family of forms with
values in bilinear forms; read along two parallel sections its components are real forms.  It is
given by forms on the members of a cover, each read along its pair of sections, that agree where
they overlap.

## Main definitions and results

* `Gauge.AxelrodSinger.twist a b`: the change of a bilinear form by two elements of the group.
* `Gauge.AxelrodSinger.pairComponent`: a component along two sections.
* `Gauge.AxelrodSinger.IsTwistedOn`, `Gauge.AxelrodSinger.IsTwistedDerivOn`: forms smooth on a set
  and their derivatives.
* `Gauge.AxelrodSinger.exists_twisted_of_local`: the forms from local ones.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The value of bilinear forms on two vectors. -/
def componentAt (ξ ζ : E) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ ζ).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ)

@[simp]
theorem componentAt_apply (ξ ζ : E) (A : E →L[ℝ] E →L[ℝ] ℝ) : componentAt ξ ζ A = A ξ ζ := rfl

/-- The bilinear form `(ξ, ζ) ↦ A (S ξ) (T ζ)`, as a linear map of `A`. -/
def bilinearComp (S T : E →L[ℝ] E) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)
      ((ContinuousLinearMap.compL ℝ E E ℝ).flip T)).comp
    ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)).flip S)

@[simp]
theorem bilinearComp_apply (S T : E →L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] ℝ) (ξ ζ : E) :
    bilinearComp S T A ξ ζ = A (S ξ) (T ζ) := rfl

end Linear

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {k : ℕ}

theorem adjointMap_mul (g h : G) (ξ : E) :
    adjointMap I (g * h) ξ = adjointMap I g (adjointMap I h ξ) :=
  LieGroup.adjoint_mul_apply I g h ξ

variable (I) in
/-- The action of two elements of the group on bilinear forms on the Lie algebra. -/
def twist (a b : G) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  bilinearComp (adjointMap I a) (adjointMap I b)

theorem twist_apply (a b : G) (A : E →L[ℝ] E →L[ℝ] ℝ) (ξ ζ : E) :
    twist I a b A ξ ζ = A (adjointMap I a ξ) (adjointMap I b ζ) := rfl

/-- The component along `ξ ⊗ ζ` of a form on pairs, read along two sections. -/
def pairComponent
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (s t : M → P.E) (ξ ζ : E) :
    (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin k]→L[ℝ] ℝ :=
  fun z => (componentAt ξ ζ).compContinuousAlternatingMap (L (s z.1) (t z.2))

variable (I) in
/-- The family `L` is equivariant in both points. -/
def IsEquivariantPair
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) : Prop :=
  ∀ (a b : G) (p q : P.E) (v : Fin k → E₃ × E₃) (ξ ζ : E),
    L (op a • p) (op b • q) v ξ ζ =
      L p q v (adjointMap I a ξ) (adjointMap I b ζ)

variable (Θ : P.flatConnections I I' hP)

/-- The family `L` is a twisted form on the open set `O` of pairs: it is equivariant and its
components along parallel sections are smooth there. -/
structure IsTwistedOn (O : Set (M × M))
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) : Prop where
  /-- Equivariance. -/
  equivariant : IsEquivariantPair I L
  /-- Smoothness. -/
  smooth : ∀ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s → IsParallelSection Θ W t →
    ∀ ξ ζ : E,
      Manifold.IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) ((U ×ˢ W) ∩ O) (pairComponent L s t ξ ζ)

/-- The form `D` is the twisted derivative of `L` on the set `O` of pairs. -/
def IsTwistedDerivOn (O : Set (M × M))
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin (k + 1)]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) : Prop :=
  ∀ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s → IsParallelSection Θ W t →
    ∀ ξ ζ : E, ∀ z ∈ (U ×ˢ W) ∩ O,
      Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) (pairComponent L s t ξ ζ) z =
        pairComponent D s t ξ ζ z

variable {Θ} {O : Set (M × M)}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Components along sections that differ by two elements. -/
theorem IsEquivariantPair.pairComponent_eq (hL : IsEquivariantPair I L) {s t s' t' : M → P.E}
    {a b : G} {z : M × M} (hs : s' z.1 = op a • s z.1) (ht : t' z.2 = op b • t z.2) (ξ ζ : E) :
    pairComponent L s' t' ξ ζ z =
      pairComponent L s t (adjointMap I a ξ) (adjointMap I b ζ) z := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  show L (s' z.1) (t' z.2) v ξ ζ = _
  rw [hs, ht]
  exact hL a b _ _ v ξ ζ

/-- **Components reduce to a cover.**  A property of the components at a point that holds for one
pair of sections at each point of `O` and is insensitive to changes near the point holds for
all. -/
theorem IsEquivariantPair.smooth_of_local (hL : IsEquivariantPair I L)
    (h : ∀ z ∈ O, ∃ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s ∧
      IsParallelSection Θ W t ∧ z.1 ∈ U ∧ z.2 ∈ W ∧ ∃ O' ∈ 𝓝 z, IsOpen O' ∧ ∀ ξ ζ : E,
        Manifold.IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) O' (pairComponent L s t ξ ζ)) :
    IsTwistedOn Θ O L := by
  refine ⟨hL, fun U W s t hs ht ξ ζ z hz => ?_⟩
  obtain ⟨U₀, W₀, s₀, t₀, hs₀, ht₀, h1, h2, O', hO', hO'o, hsm⟩ := h z hz.2
  obtain ⟨a, ha⟩ := exists_eventually_smul_eq hs₀ hs h1 hz.1.1
  obtain ⟨b, hb⟩ := exists_eventually_smul_eq ht₀ ht h2 hz.1.2
  obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1
    (((continuous_fst.tendsto z).eventually ha).and
      (((continuous_snd.tendsto z).eventually hb).and
        (hO'o.eventually_mem (mem_of_mem_nhds hO'))))
  exact ((hsm (adjointMap I a ξ) (adjointMap I b ζ)).mono
    fun w hw => (hN w hw).2.2).congr hNo
      (fun w hw => hL.pairComponent_eq (hN w hw).1 (hN w hw).2.1 ξ ζ) z hzN

/-- A derivative may be checked along one pair of sections at each point. -/
theorem IsEquivariantPair.derivOn_of_local (hL : IsEquivariantPair I L)
    {D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin (k + 1)]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)} (hD : IsEquivariantPair I D)
    (h : ∀ z ∈ O, ∃ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s ∧
      IsParallelSection Θ W t ∧ z.1 ∈ U ∧ z.2 ∈ W ∧ ∀ ξ ζ : E,
        Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) (pairComponent L s t ξ ζ) z =
          pairComponent D s t ξ ζ z) :
    IsTwistedDerivOn Θ O L D := by
  intro U W s t hs ht ξ ζ z hz
  obtain ⟨U₀, W₀, s₀, t₀, hs₀, ht₀, h1, h2, hd⟩ := h z hz.2
  obtain ⟨a, ha⟩ := exists_eventually_smul_eq hs₀ hs h1 hz.1.1
  obtain ⟨b, hb⟩ := exists_eventually_smul_eq ht₀ ht h2 hz.1.2
  have hev := ((continuous_fst.tendsto z).eventually ha).and
    ((continuous_snd.tendsto z).eventually hb)
  rw [Manifold.extDeriv_congr_of_eventuallyEq
      (η' := pairComponent L s₀ t₀ (adjointMap I a ξ) (adjointMap I b ζ))
      (hev.mono fun w hw => hL.pairComponent_eq hw.1 hw.2 ξ ζ),
    hD.pairComponent_eq ha.self_of_nhds hb.self_of_nhds ξ ζ]
  exact hd _ _

omit [IsManifold (𝓡 3) ∞ M] in
/-- The values of a form given on overlapping members through changes of sections do not depend
on the member. -/
theorem twist_mul (a a' b b' : G) (A : E →L[ℝ] E →L[ℝ] ℝ) :
    twist I (a * a') (b * b') A = twist I a' b' (twist I a b A) := by
  refine ContinuousLinearMap.ext fun ξ => ContinuousLinearMap.ext fun ζ => ?_
  rw [twist_apply, twist_apply, twist_apply, adjointMap_mul, adjointMap_mul]

/-- **Twisted forms from local ones.**  Forms on the members of an open cover of `O`, each read
along a pair of sections, whose values on the overlaps correspond under the changes of the
sections, are the components of one equivariant family. -/
theorem exists_twisted_of_local {κ : Type*} (O : Set (M × M)) (Oκ : κ → Set (M × M))
    (Uκ Wκ : κ → Set M) (sκ tκ : κ → M → P.E)
    (hs : ∀ i, IsParallelSection Θ (Uκ i) (sκ i)) (ht : ∀ i, IsParallelSection Θ (Wκ i) (tκ i))
    (hOκ : ∀ i, Oκ i ⊆ Uκ i ×ˢ Wκ i)
    (F : κ → M × M → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (hF : ∀ i j, ∀ z ∈ O, z ∈ Oκ i → z ∈ Oκ j → ∀ a b : G, sκ j z.1 = op a • sκ i z.1 →
      tκ j z.2 = op b • tκ i z.2 → F j z = (twist I a b).compContinuousAlternatingMap (F i z)) :
    ∃ L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ),
      IsEquivariantPair I L ∧ ∀ i, ∀ z ∈ O, z ∈ Oκ i → L (sκ i z.1) (tκ i z.2) = F i z := by
  classical
  have hproj : ∀ i (z : M × M), z ∈ Oκ i → P.proj (sκ i z.1) = z.1 ∧ P.proj (tκ i z.2) = z.2 :=
    fun i z hz => ⟨((hs i).2.2 _ (hOκ i hz).1).1, ((ht i).2.2 _ (hOκ i hz).2).1⟩
  let d : P.E → P.E → G := fun p q =>
    if h : P.proj p = P.proj q then (P.exists_smul_eq h).choose else 1
  have hd : ∀ p q, P.proj p = P.proj q → op (d p q) • p = q := fun p q h => by
    simp only [d, dif_pos h]
    exact (P.exists_smul_eq h).choose_spec
  let L : P.E → P.E → (E₃ × E₃) [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := fun p q =>
    if h : ∃ i, ((P.proj p, P.proj q) : M × M) ∈ Oκ i ∧ (P.proj p, P.proj q) ∈ O then
      (twist I (d (sκ h.choose (P.proj p)) p) (d (tκ h.choose (P.proj q)) q)
        ).compContinuousAlternatingMap (F h.choose (P.proj p, P.proj q))
    else 0
  refine ⟨L, fun a b p q v ξ ζ => ?_, fun i z hzO hz => ?_⟩
  · have hp : P.proj (op a • p) = P.proj p := P.proj_smul _ _
    have hq : P.proj (op b • q) = P.proj q := P.proj_smul _ _
    simp only [L, hp, hq]
    by_cases h : ∃ i, ((P.proj p, P.proj q) : M × M) ∈ Oκ i ∧ (P.proj p, P.proj q) ∈ O
    · rw [dif_pos h, dif_pos h]
      obtain ⟨h1, h2⟩ := hproj _ _ h.choose_spec.1
      set i := h.choose
      have key : ∀ (σ r : P.E) (g : G), P.proj σ = P.proj r → d σ (op g • r) = d σ r * g := by
        intro σ r g hσ
        refine P.smul_left_injective σ ?_
        show op (d σ (op g • r)) • σ = op (d σ r * g) • σ
        rw [hd _ _ (hσ.trans (P.proj_smul _ _).symm), op_mul, mul_smul, hd _ _ hσ]
      rw [key _ p a h1, key _ q b h2]
      show twist I _ _ (F i _ v) ξ ζ = twist I _ _ (F i _ v) _ _
      rw [twist_mul]
      exact twist_apply _ _ _ ξ ζ
    · rw [dif_neg h, dif_neg h]
      rfl
  · obtain ⟨h1, h2⟩ := hproj i z hz
    have h : ∃ j, ((P.proj (sκ i z.1), P.proj (tκ i z.2)) : M × M) ∈ Oκ j ∧
        (P.proj (sκ i z.1), P.proj (tκ i z.2)) ∈ O := by
      rw [h1, h2]
      exact ⟨i, hz, hzO⟩
    have hc := h.choose_spec
    simp only [L, dif_pos h]
    generalize h.choose = j at hc ⊢
    simp only [h1, h2] at hc ⊢
    obtain ⟨h3, h4⟩ := hproj j z hc.1
    exact (hF j i z hzO hc.1 hz _ _ (hd _ _ (h3.trans h1.symm)).symm
      (hd _ _ (h4.trans h2.symm)).symm).symm

end Gauge.AxelrodSinger

end
