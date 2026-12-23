/-
The Wess–Zumino–Witten lines along smooth families of extensions.
-/
import Canon.FurtherTheory.InvariantLine
import Canon.Lemmas.FurtherTheory.ChernSimons.BorderedIndex
import Canon.Lemmas.FurtherTheory.ChernSimons.GaugeForm
import Canon.Lemmas.FurtherTheory.ChernSimons.PairCylinderForms
import Canon.Lemmas.FurtherTheory.ChernSimons.SecondHomology

/-!
# Values along smooth families of extensions

Two smooth families of maps from a surface to a compact simply connected Lie group with the same
boundary values are bounded by chains that sweep out the families, so the ratio of the values of
the elements of the Wess–Zumino–Witten lines at the two families is smooth. The integrals of
`⟨a ∧ dg g⁻¹⟩` along smooth families of one-forms and maps are smooth as well.

## Main results

* `FurtherTheory.WessZuminoWitten.exists_contDiff_phase`
* `FurtherTheory.BorderedField.contDiff_chainIntegral_section`,
  `FurtherTheory.BorderedField.contDiff_chainIntegral_maurerCartan`
-/

open Manifold Manifold.SmoothSimplex ChernSimons LieGroup
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory

section Sweep

variable {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  {EN HN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {K : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ : V → Y → N}
  (hΓ : ContMDiff (𝓘(ℝ, V).prod J) K ∞ fun z : V × Y => Γ z.1 z.2)

include hΓ

/-- The map `(v, (s, x)) ↦ Γ (s v) x`. -/
theorem contMDiff_sweep :
    ContMDiff (𝓘(ℝ, V).prod (𝓘(ℝ, ℝ).prod J)) K ∞
      fun z : V × (ℝ × Y) => Γ (z.2.1 • z.1) z.2.2 :=
  hΓ.comp (((contMDiff_fst.comp contMDiff_snd).smul contMDiff_fst).prodMk
    (contMDiff_snd.comp contMDiff_snd))

/-- The chain swept out by a family of maps from the parameter `0` to `v`. -/
def swept (v : V) (k : ℕ) (y : SmoothSimplex J Y k →₀ ℤ) : SmoothSimplex K N (k + 1) →₀ ℤ :=
  pushChain (f := fun w : ℝ × Y => Γ (w.1 • v) w.2)
    ((contMDiff_sweep hΓ).comp (contMDiff_const.prodMk contMDiff_id)) (k + 1)
      (crossOne k (Finsupp.single unitPath 1) y)

/-- The boundary of the chain swept out by a family of maps. -/
theorem chainBoundary_swept [IsManifold J ∞ Y] [IsManifold K ∞ N] (v : V)
    (y : SmoothSimplex J Y 2 →₀ ℤ) :
    chainBoundary 2 (swept hΓ v 2 y) =
      pushChain (f := Γ v) (hΓ.comp (contMDiff_const.prodMk contMDiff_id)) 2 y -
        pushChain (f := Γ 0) (hΓ.comp (contMDiff_const.prodMk contMDiff_id)) 2 y -
        swept hΓ v 1 (chainBoundary 1 y) := by
  rw [swept, chainBoundary_pushChain, eq_sub_of_add_eq (chainBoundary_crossOne_two unitPath y),
    map_sub, map_sub, pushChain_pushChain, pushChain_pushChain]
  refine congrArg (· - _) (congrArg₂ (· - ·) (pushChain_congr _ _ (fun x => ?_) 2 y)
    (pushChain_congr _ _ (fun x => ?_) 2 y))
  · show Γ (unitPath.1 (stdSimplex.vertex 1) • v) x = Γ v x
    rw [unitPath_vertex_one, one_smul]
  · show Γ (unitPath.1 (stdSimplex.vertex 0) • v) x = Γ 0 x
    rw [unitPath_vertex_zero, zero_smul]

/-- Families with the same values on the image of a map sweep out the same chains of it. -/
theorem swept_pushChain_congr {Γ' : V → Y → N}
    (hΓ' : ContMDiff (𝓘(ℝ, V).prod J) K ∞ fun z : V × Y => Γ' z.1 z.2)
    {ES HS : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {L : ModelWithCorners ℝ ES HS} {S : Type} [TopologicalSpace S] [ChartedSpace HS S] {i : S → Y}
    (hi : ContMDiff L J ∞ i) (h : ∀ v x, Γ v (i x) = Γ' v (i x)) (v : V) (k : ℕ)
    (z : SmoothSimplex L S k →₀ ℤ) :
    swept hΓ v k (pushChain hi k z) = swept hΓ' v k (pushChain hi k z) := by
  have hid : pushChain (f := id) (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) contMDiff_id 1
      (Finsupp.single unitPath (1 : ℤ)) = Finsupp.single unitPath 1 :=
    pushChain_eq_self contMDiff_id (fun _ => rfl) 1 _
  rw [swept, swept, ← hid, crossOne_pushChain, pushChain_pushChain, pushChain_pushChain]
  exact pushChain_congr _ _ (fun x => h _ _) _ _

end Sweep

/-- The integral of a form over the swept out chain is smooth in the parameters. -/
theorem contDiff_chainIntegral_swept {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace HY Y] [IsManifold J ∞ Y] {EN HN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {K : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold K ∞ N] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Γ : V → Y → N}
    (hΓ : ContMDiff (𝓘(ℝ, V).prod J) K ∞ fun z : V × Y => Γ z.1 z.2) {k : ℕ}
    {α : (x : N) → TangentSpace K x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hα : IsSmoothForm K α)
    (y : SmoothSimplex J Y k →₀ ℤ) :
    ContDiff ℝ ∞ fun v => chainIntegral K α (swept hΓ v k y) :=
  contDiff_chainIntegral_pushChain_slice (contMDiff_sweep hΓ) hα _

namespace WessZuminoWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (P : LieGroup.InvariantQuadraticForm I G)
  {W : BorderedField I G}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The ratio of the values of elements of the lines at two smooth families of extensions is
smooth. -/
theorem exists_contDiff_phase {Γ Γ' : V → W.carrier → G}
    (hΓ : ContMDiff (𝓘(ℝ, V).prod W.IY) I ∞ fun z : V × W.carrier => Γ z.1 z.2)
    (hΓ' : ContMDiff (𝓘(ℝ, V).prod W.IY) I ∞ fun z : V × W.carrier => Γ' z.1 z.2)
    (h : ∀ v x, Γ v (W.incl x) = Γ' v (W.incl x)) :
    ∃ t : V → ℝ, ContDiff ℝ ∞ t ∧ ∀ (v : V) (γ : W.circles.carrier → G)
      (κ : line P W.orientation W.incl γ) (Γ₀ Γ₁ : Extension I W.IY W.incl γ),
        Γ₀.1 = Γ v → Γ₁.1 = Γ' v → κ.1 Γ₁ = phase (t v) * κ.1 Γ₀ := by
  obtain ⟨i⟩ := W.nonempty_index
  have hs : ∀ v, ContMDiff W.IY I ∞ (Γ v) := fun v =>
    hΓ.comp (contMDiff_const.prodMk contMDiff_id)
  have hs' : ∀ v, ContMDiff W.IY I ∞ (Γ' v) := fun v =>
    hΓ'.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨c, hc⟩ := SecondHomology.exists_chainBoundary_eq_of_simplyConnected (I := I)
    (pushChain (hs 0) 2 i.surface.chain - pushChain (hs' 0) 2 i.surface.chain) (by
      rw [map_sub, chainBoundary_pushChain, chainBoundary_pushChain, i.chainBoundary_surface,
        pushChain_pushChain, pushChain_pushChain, sub_eq_zero]
      exact pushChain_congr _ _ (h 0) 1 _)
  refine ⟨fun v => chainIntegral I (form P) (c + swept hΓ v 2 i.surface.chain -
    swept hΓ' v 2 i.surface.chain), ?_, fun v γ κ Γ₀ Γ₁ h₀ h₁ => κ.2 Γ₀ Γ₁ i.surface _ ?_⟩
  · simp only [map_add, map_sub]
    exact (contDiff_const.add (contDiff_chainIntegral_swept hΓ (isSmoothForm_form P) _)).sub
      (contDiff_chainIntegral_swept hΓ' (isSmoothForm_form P) _)
  · rw [map_sub, map_add, hc, chainBoundary_swept, chainBoundary_swept, i.chainBoundary_surface,
      swept_pushChain_congr hΓ hΓ' W.contMDiff_incl h,
      pushChain_congr Γ₀.2.1 (hs v) (congrFun h₀), pushChain_congr Γ₁.2.1 (hs' v) (congrFun h₁)]
    abel

variable {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold J ∞ Y]

omit [T2Space G] [CompactSpace G] [SimplyConnectedSpace G] in
/-- The integral of `⟨a ∧ dg g⁻¹⟩` is smooth in the parameters, for the slices of a one-form and of
a map on the product with the parameters. -/
theorem contDiff_chainIntegral_gaugeForm_slice
    {A : (p : V × Y) → TangentSpace (𝓘(ℝ, V).prod J) p [⋀^Fin 1]→L[ℝ] E}
    (hA : IsSmoothForm (𝓘(ℝ, V).prod J) A) {g : V → Y → G}
    (hg : ContMDiff (𝓘(ℝ, V).prod J) I ∞ fun z : V × Y => g z.1 z.2)
    (c : SmoothSimplex J Y 2 →₀ ℤ) :
    ContDiff ℝ ∞ fun v => chainIntegral J
      (gaugeForm P (pullback J (𝓘(ℝ, V).prod J) (fun x : Y => (v, x)) A) (g v)) c := by
  refine (congrArg (ContDiff ℝ ∞) (funext fun v => ?_)).mp
    ((isSmoothFormFamily_slices (isSmoothForm_gaugeForm P hA hg)).contDiff_chainIntegral c)
  have hv : MDifferentiable J (𝓘(ℝ, V).prod J) fun x : Y => (v, x) :=
    (contMDiff_const.prodMk contMDiff_id).mdifferentiable (n := ∞) (by simp)
  exact congrArg (fun μ => chainIntegral J μ c)
    (pullback_gaugeForm P A (hg.mdifferentiable (by simp)) hv)

end WessZuminoWitten

namespace BorderedField

open WessZuminoWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {W : BorderedField I G} (P : LieGroup.InvariantQuadraticForm I G)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The integral of `⟨q^*η ∧ dg g⁻¹⟩` is smooth in the parameters of smooth families. -/
theorem contDiff_chainIntegral_section {η : V → W.bundle.connections I W.IQ W.isSmooth}
    {r : V → BoundarySection W} (h : IsSmoothFamily η r)
    {q : ∀ v, Section (withData W (η v) (r v))}
    (hq : ContMDiff (𝓘(ℝ, V).prod W.IY) W.IQ ∞ (fun z : V × W.carrier =>
      @id W.bundle.E (q z.1 z.2))) {g : V → W.carrier → G}
    (hg : ContMDiff (𝓘(ℝ, V).prod W.IY) I ∞ fun z : V × W.carrier => g z.1 z.2)
    (c : SmoothSimplex W.IY W.carrier 2 →₀ ℤ) :
    ContDiff ℝ ∞ fun v => chainIntegral W.IY (gaugeForm P (q v).form (g v)) c := by
  let A : ∀ p : V × W.carrier, TangentSpace (𝓘(ℝ, V).prod W.IY) p →L[ℝ] GroupLieAlgebra I G :=
    fun p => (η p.1).1 (q p.1 p.2) ∘L mfderiv (𝓘(ℝ, V).prod W.IY) W.IQ
      (fun z : V × W.carrier => @id W.bundle.E (q z.1 z.2)) p
  have hA : IsSmoothForm (𝓘(ℝ, V).prod W.IY) (oneForm A) := by
    refine isSmoothForm_oneForm ?_
    have h1 := hq.contMDiff_tangentMap (m := ∞) (by simp)
    have h2 : ContMDiff (𝓘(ℝ, V).prod W.IY).tangent 𝓘(ℝ, V) ∞
        fun w : TangentBundle (𝓘(ℝ, V).prod W.IY) (V × W.carrier) => w.1.1 :=
      contMDiff_fst.comp (Bundle.contMDiff_proj _)
    exact h.1.comp (h2.prodMk h1)
  refine (congrArg (ContDiff ℝ ∞) (funext fun v => ?_)).mp
    (contDiff_chainIntegral_gaugeForm_slice P hA hg c)
  refine congrArg (fun a => chainIntegral W.IY (gaugeForm P a (g v)) c) ?_
  funext y
  refine ContinuousAlternatingMap.ext fun u => ?_
  have hv : MDifferentiableAt W.IY (𝓘(ℝ, V).prod W.IY) (fun x : W.carrier => (v, x)) y :=
    (contMDiff_const.prodMk contMDiff_id).mdifferentiable (n := ∞) (by simp) y
  have hc := mfderiv_comp (f := fun x : W.carrier => (v, x)) (I := W.IY)
    (g := fun z : V × W.carrier => @id W.bundle.E (q z.1 z.2)) y
    ((hq (v, y)).mdifferentiableAt (by simp)) hv
  exact congrArg ((η v).1 (q v y)) (DFunLike.congr_fun hc (u 0)).symm

/-- The integral of `⟨Γ⁻¹dΓ ∧ dg g⁻¹⟩` is smooth in the parameters of smooth families. -/
theorem contDiff_chainIntegral_maurerCartan {Γ g : V → W.carrier → G}
    (hΓ : ContMDiff (𝓘(ℝ, V).prod W.IY) I ∞ fun z : V × W.carrier => Γ z.1 z.2)
    (hg : ContMDiff (𝓘(ℝ, V).prod W.IY) I ∞ fun z : V × W.carrier => g z.1 z.2)
    (c : SmoothSimplex W.IY W.carrier 2 →₀ ℤ) :
    ContDiff ℝ ∞ fun v => chainIntegral W.IY
      (gaugeForm P (pullback W.IY I (Γ v) (leftMaurerCartan I)) (g v)) c := by
  refine (congrArg (ContDiff ℝ ∞) (funext fun v => ?_)).mp
    (contDiff_chainIntegral_gaugeForm_slice P (isSmoothForm_maurerCartan.pullback hΓ) hg c)
  have hv : MDifferentiable W.IY (𝓘(ℝ, V).prod W.IY) fun x : W.carrier => (v, x) :=
    (contMDiff_const.prodMk contMDiff_id).mdifferentiable (n := ∞) (by simp)
  exact congrArg (fun a => chainIntegral W.IY (gaugeForm P a (g v)) c)
    (pullback_comp (hΓ.mdifferentiable (by simp)) hv (leftMaurerCartan I)).symm

end BorderedField

end FurtherTheory
