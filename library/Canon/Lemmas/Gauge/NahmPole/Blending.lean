/-
Fields on the interior that are changed to a model near a boundary point.
-/
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.ExtensionChange
import Canon.Lemmas.FurtherNotions.NahmPole.GlobalGaugeCloseness
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Blending fields with a model near the boundary

Near a boundary point fields `(A, Φ)` on the interior are replaced by a model, with a cut-off
function.  If `y` times the model is smooth up to the boundary, or on a blow-up of the charts, then
this holds for the new fields there, and if the model is close to the fields then so are the new
ones.  Finitely many such steps treat the whole boundary.

## Main definitions

* `ComparisonTheorems.IteratedEdge.ChartSpaces W E`: spaces over some charts, such as their blow-ups.
* `ComparisonTheorems.IteratedEdge.ExtendsNear 𝒮 F p`: `y A` and `y Φ` extend smoothly near `p`.
* `ComparisonTheorems.IteratedEdge.IsBlend F F' ψ j A₀ Φ₀ χ`: the fields `F'` are
  `(1 - χ) F + χ (A₀, Φ₀)`.

## Main results

* `ComparisonTheorems.IteratedEdge.IsBlend.extendsNear`: the new fields extend.
* `ComparisonTheorems.IteratedEdge.IsBlend.isClose`: the new fields are close to the old ones.
-/

open Set Filter KapustinWitten FurtherNotions.NahmPole
open scoped Manifold ContDiff Bundle Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace ComparisonTheorems.IteratedEdge

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (W E) in
/-- Some charts of `W` and spaces over their domains, such as the domains themselves or their
blow-ups along a link, to which the changes of these charts lift. -/
structure ChartSpaces where
  /-- The charts. -/
  charts : Set (OpenPartialHomeomorph W (EuclideanHalfSpace 4))
  /-- The map to the coordinates. -/
  toCoord : E → Coord
  /-- The space over a chart. -/
  space : OpenPartialHomeomorph W (EuclideanHalfSpace 4) → Set E
  charts_subset : charts ⊆ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W
  contDiff_toCoord : ContDiff ℝ ∞ toCoord
  mapsTo : ∀ φ, MapsTo toCoord (space φ) (domain φ)
  subset_closure : ∀ φ, space φ ⊆ closure (space φ ∩ {q | 0 < toCoord q 3})
  exists_lift : ∀ φ ∈ charts, ∀ ψ ∈ charts, ∀ q ∈ space φ, param φ (toCoord q) ∈ ψ.source →
    ∃ (τ : E → E) (U : Set E), IsOpen U ∧ q ∈ U ∧ ContDiffOn ℝ ∞ τ (U ∩ space φ) ∧
      ∀ r ∈ U ∩ space φ, param φ (toCoord r) ∈ ψ.source ∧ τ r ∈ space ψ ∧
        toCoord (τ r) = coords ψ (param φ (toCoord r))

variable (W) in
/-- All charts, with their domains. -/
def ChartSpaces.plain : ChartSpaces W Coord where
  charts := IsManifold.maximalAtlas (𝓡∂ 4) ∞ W
  toCoord := id
  space := domain
  charts_subset := subset_rfl
  contDiff_toCoord := contDiff_id
  mapsTo _ := mapsTo_id _
  subset_closure _ := domain_subset_closure
  exists_lift φ hφ ψ hψ z hz hs := by
    obtain ⟨U, hU, hzU, hsub⟩ := mem_nhdsWithin.1 (overlap_mem_nhdsWithin hφ hz hs)
    exact ⟨coords ψ ∘ param φ, U, hU, hzU, (contDiffOn_coords_param hφ hψ).mono hsub, fun r hr =>
      ⟨(hsub hr).2, coords_mem_domain (hsub hr).2, rfl⟩⟩

/-- The part over `U` of the space over a chart. -/
def ChartSpaces.over (𝒮 : ChartSpaces W E) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
    (U : Set W) : Set E :=
  𝒮.space φ ∩ {q | param φ (𝒮.toCoord q) ∈ U}

variable {𝒮 : ChartSpaces W E}

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The part over an open set is relatively open. -/
theorem ChartSpaces.exists_isOpen_over (hφ : φ ∈ 𝒮.charts) {U : Set W} (hU : IsOpen U) :
    ∃ V, IsOpen V ∧ 𝒮.over φ U = V ∩ 𝒮.space φ := by
  obtain ⟨V, hV, hVe⟩ := continuousOn_iff'.1 ((contMDiffOn_param
    (𝒮.charts_subset hφ)).continuousOn.comp 𝒮.contDiff_toCoord.continuous.continuousOn
      (𝒮.mapsTo φ)) U hU
  exact ⟨V, hV, (inter_comm _ _).trans hVe⟩

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F F' : Fields P} {i j : P.ι} {p : W}

/-- Near the point `p` the components of `y A` and `y Φ` extend smoothly to the spaces over the
charts. -/
def ExtendsNear (𝒮 : ChartSpaces W E) (F : Fields P) (p : W) : Prop :=
  ∃ U : Set W, IsOpen U ∧ p ∈ U ∧ ∀ φ ∈ 𝒮.charts, ∀ i : P.ι, φ.source ⊆ P.baseSet i →
    HasExtension F φ i ∞ 𝒮.toCoord (𝒮.over φ U)

/-- One chart is enough. -/
theorem extendsNear_of_chart (hψ : ψ ∈ 𝒮.charts) (hj : ψ.source ⊆ P.baseSet j) {U : Set W}
    (hU : IsOpen U) (hp : p ∈ U) (hUψ : U ⊆ ψ.source)
    (h : HasExtension F ψ j ∞ 𝒮.toCoord (𝒮.over ψ U)) : ExtendsNear 𝒮 F p := by
  refine ⟨U, hU, hp, fun φ hφ i hi => hasExtension_of_local (𝒮.charts_subset hφ) le_rfl hi
    𝒮.contDiff_toCoord (fun q hq => 𝒮.mapsTo φ hq.1) ?_ fun q hq _ => ?_⟩
  · obtain ⟨V, hV, hVe⟩ := 𝒮.exists_isOpen_over hφ hU
    rw [hVe, inter_assoc]
    exact fun q hq => hV.inter_closure ⟨hq.1, 𝒮.subset_closure φ hq.2⟩
  · obtain ⟨τ, V, hV, hqV, hτ, hmap⟩ := 𝒮.exists_lift φ hφ ψ hψ q hq.1 (hUψ hq.2)
    refine ⟨V, hV, hqV, h.change le_rfl (𝒮.charts_subset hφ) (𝒮.charts_subset hψ) hi hj
      𝒮.contDiff_toCoord (fun r hr => 𝒮.mapsTo φ hr.2.1) (hτ.mono fun r hr => ⟨hr.1, hr.2.1⟩)
        fun r hr => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hmap r ⟨hr.1, hr.2.1⟩
    exact ⟨h1, ⟨h2, by rw [mem_ofPred_eq, h3, param_coords h1]; exact hr.2.2⟩, h3⟩

/-- Fields that extend smoothly near the boundary points of a chart extend over the chart. -/
theorem hasExtension_of_extendsNear (hφ : φ ∈ 𝒮.charts) (hi : φ.source ⊆ P.baseSet i)
    (h : ∀ p ∈ φ.source, p ∈ (𝓡∂ 4).boundary W → ExtendsNear 𝒮 F p) :
    HasExtension F φ i ∞ 𝒮.toCoord (𝒮.space φ) := by
  refine hasExtension_of_local (𝒮.charts_subset hφ) le_rfl hi 𝒮.contDiff_toCoord (𝒮.mapsTo φ)
    (𝒮.subset_closure φ) fun q hq h0 => ?_
  have hz := 𝒮.mapsTo φ hq
  obtain ⟨U, hU, hqU, h⟩ := h _ (param_mem_source hz) (by
    rw [← ModelWithCorners.compl_interior, mem_compl_iff,
      param_mem_interior_iff (𝒮.charts_subset hφ) hz, h0]
    exact lt_irrefl 0)
  obtain ⟨V, hV, hVe⟩ := 𝒮.exists_isOpen_over hφ hU
  exact ⟨V, hV, (hVe ▸ ⟨hq, hqU⟩ : q ∈ V ∩ 𝒮.space φ).1, hVe ▸ h φ hφ i hi⟩

/-- Fields that extend to the domains of the charts extend to all spaces over them. -/
theorem ExtendsNear.of_plain (h : ExtendsNear (.plain W) F p) : ExtendsNear 𝒮 F p := by
  obtain ⟨U, hU, hp, h⟩ := h
  refine ⟨U, hU, hp, fun φ hφ i hi => ?_⟩
  obtain ⟨A, Φ, hA, hΦ, h⟩ := h φ (𝒮.charts_subset hφ) i hi
  have hm : MapsTo 𝒮.toCoord (𝒮.over φ U) ((ChartSpaces.plain W).over φ U) := fun q hq =>
    ⟨𝒮.mapsTo φ hq.1, hq.2⟩
  exact ⟨A ∘ 𝒮.toCoord, Φ ∘ 𝒮.toCoord, hA.comp 𝒮.contDiff_toCoord.contDiffOn hm,
    hΦ.comp 𝒮.contDiff_toCoord.contDiffOn hm, fun q hq => h _ (hm hq)⟩

/-- The fields `F'` are `(1 - χ) F + χ (A₀, Φ₀)` in the chart `ψ` and the trivialisation `j`, and
`F` off the support of `χ`. -/
structure IsBlend (F F' : Fields P) (ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (j : P.ι)
    (A₀ Φ₀ : Coord → Fin 4 → 𝔸) (χ : W → ℝ) : Prop where
  eq_add : ∀ z ∈ domain ψ, 0 < z 3 →
    F'.connectionIn ψ j z = (1 - χ (param ψ z)) • F.connectionIn ψ j z + χ (param ψ z) • A₀ z ∧
      F'.higgsIn ψ j z = (1 - χ (param ψ z)) • F.higgsIn ψ j z + χ (param ψ z) • Φ₀ z
  eq_of_notMem : ∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, ∀ i : P.ι, ∀ z ∈ domain φ,
    param φ z ∉ tsupport χ → F'.connectionIn φ i z = F.connectionIn φ i z ∧
      F'.higgsIn φ i z = F.higgsIn φ i z

/-- The model only matters where `y > 0`. -/
theorem IsBlend.congr {A₀ Φ₀ A₁ Φ₁ : Coord → Fin 4 → 𝔸} {χ : W → ℝ}
    (hb : IsBlend F F' ψ j A₀ Φ₀ χ)
    (h : ∀ z ∈ domain ψ, 0 < z 3 → A₀ z = A₁ z ∧ Φ₀ z = Φ₁ z) : IsBlend F F' ψ j A₁ Φ₁ χ :=
  ⟨fun z hz hy => (h z hz hy).1 ▸ (h z hz hy).2 ▸ hb.eq_add z hz hy, hb.eq_of_notMem⟩

/-- On a space `S` mapped to the coordinates by `β`, the functions `y f` extend smoothly. -/
def ScaledExtends (β : E → Coord) (S : Set E) (f : Coord → Fin 4 → 𝔸) : Prop :=
  ∃ f₁ : E → Fin 4 → 𝔸, ContDiffOn ℝ ∞ f₁ S ∧ ∀ q ∈ S, 0 < β q 3 → f₁ q = β q 3 • f (β q)

/-- Extensions restrict. -/
theorem ScaledExtends.mono {β : E → Coord} {S T : Set E} {f : Coord → Fin 4 → 𝔸}
    (h : ScaledExtends β S f) (hT : T ⊆ S) : ScaledExtends β T f :=
  h.imp fun _ h => ⟨h.1.mono hT, fun q hq => h.2 q (hT hq)⟩

variable {A₀ Φ₀ : Coord → Fin 4 → 𝔸} {χ : W → ℝ}

/-- **Blending with a smooth model** keeps a smooth extension and gives one where `χ = 1`. -/
theorem IsBlend.extendsNear (hb : IsBlend F F' ψ j A₀ Φ₀ χ) (hj : ψ.source ⊆ P.baseSet j)
    (hχ : ContMDiff (𝓡∂ 4) 𝓘(ℝ) ∞ χ) (hs : tsupport χ ⊆ ψ.source)
    (hm : p ∈ tsupport χ → ψ ∈ 𝒮.charts ∧ ∃ U, IsOpen U ∧ p ∈ U ∧
      ScaledExtends 𝒮.toCoord (𝒮.over ψ U) A₀ ∧ ScaledExtends 𝒮.toCoord (𝒮.over ψ U) Φ₀)
    (h : ExtendsNear 𝒮 F p ∨ ∀ᶠ x in 𝓝 p, χ x = 1) : ExtendsNear 𝒮 F' p := by
  by_cases hp : p ∈ tsupport χ
  · obtain ⟨hψ, U, hU, hpU, ⟨A₁, hA₁, hA⟩, Φ₁, hΦ₁, hΦ⟩ := hm hp
    obtain ⟨V, hV, hpV, B, C, hB, hC, hBC⟩ : ∃ V, IsOpen V ∧ p ∈ V ∧ ∃ B C : E → Fin 4 → 𝔸,
        ContDiffOn ℝ ∞ B (𝒮.over ψ V) ∧ ContDiffOn ℝ ∞ C (𝒮.over ψ V) ∧
        ∀ q ∈ 𝒮.over ψ V, 0 < 𝒮.toCoord q 3 →
          (1 - χ (param ψ (𝒮.toCoord q))) • B q = 𝒮.toCoord q 3 •
            (1 - χ (param ψ (𝒮.toCoord q))) • F.connectionIn ψ j (𝒮.toCoord q) ∧
          (1 - χ (param ψ (𝒮.toCoord q))) • C q = 𝒮.toCoord q 3 •
            (1 - χ (param ψ (𝒮.toCoord q))) • F.higgsIn ψ j (𝒮.toCoord q) := by
      rcases h with ⟨V, hV, hpV, h⟩ | h
      · obtain ⟨B, C, hB, hC, h⟩ := h ψ hψ j hj
        exact ⟨V, hV, hpV, B, C, hB, hC, fun q hq hy => ⟨by rw [(h q hq hy).1, smul_comm],
          by rw [(h q hq hy).2, smul_comm]⟩⟩
      · obtain ⟨V, hVe, hV, hpV⟩ := eventually_nhds_iff.1 h
        exact ⟨V, hV, hpV, 0, 0, contDiffOn_const, contDiffOn_const, fun q hq _ => by
          simp [hVe _ hq.2]⟩
    set O := U ∩ V ∩ ψ.source
    have hUO : 𝒮.over ψ O ⊆ 𝒮.over ψ U := fun q hq => ⟨hq.1, hq.2.1.1⟩
    have hVO : 𝒮.over ψ O ⊆ 𝒮.over ψ V := fun q hq => ⟨hq.1, hq.2.1.2⟩
    have hc : ContDiffOn ℝ ∞ (fun q => χ (param ψ (𝒮.toCoord q))) (𝒮.over ψ O) :=
      ((hχ.comp_contMDiffOn (contMDiffOn_param (𝒮.charts_subset hψ))).contDiffOn.comp
        𝒮.contDiff_toCoord.contDiffOn (𝒮.mapsTo ψ)).mono inter_subset_left
    have hc' := (contDiffOn_const (c := (1 : ℝ))).sub hc
    refine extendsNear_of_chart hψ hj ((hU.inter hV).inter ψ.open_source) ⟨⟨hpU, hpV⟩, hs hp⟩
      inter_subset_right ⟨_, _, (hc'.smul (hB.mono hVO)).add (hc.smul (hA₁.mono hUO)),
        (hc'.smul (hC.mono hVO)).add (hc.smul (hΦ₁.mono hUO)), fun q hq hy => ?_⟩
    obtain ⟨e1, e2⟩ := hb.eq_add _ (𝒮.mapsTo ψ hq.1) hy
    obtain ⟨e3, e4⟩ := hBC q (hVO hq) hy
    rw [e1, e2, smul_add, smul_add, ← e3, ← e4]
    exact ⟨congrArg (_ + ·) (by rw [Pi.smul_apply', hA q (hUO hq) hy, smul_comm]),
      congrArg (_ + ·) (by rw [Pi.smul_apply', hΦ q (hUO hq) hy, smul_comm])⟩
  · obtain ⟨U, hU, hpU, h⟩ := h.resolve_right fun h => hp <| subset_tsupport χ <| by
      rw [Function.mem_support, h.self_of_nhds]
      exact one_ne_zero
    refine ⟨U ∩ (tsupport χ)ᶜ, hU.inter (isClosed_tsupport χ).isOpen_compl, ⟨hpU, hp⟩,
      fun φ hφ i hi => ?_⟩
    obtain ⟨A, Φ, hA, hΦ, he⟩ := h φ hφ i hi
    have hsub : 𝒮.over φ (U ∩ (tsupport χ)ᶜ) ⊆ 𝒮.over φ U := fun q hq => ⟨hq.1, hq.2.1⟩
    refine ⟨A, Φ, hA.mono hsub, hΦ.mono hsub, fun q hq hy => ?_⟩
    obtain ⟨e1, e2⟩ := hb.eq_of_notMem φ (𝒮.charts_subset hφ) i _ (𝒮.mapsTo φ hq.1) hq.2.2
    rw [e1, e2]
    exact he q (hsub hq) hy

/-- **Blending with a close model keeps fields close.**  Let the model differ from the fields `F₀`
by `O(y^(ε-1))` in the chart.  Then so do the fields blended with it, if they did before. -/
theorem IsBlend.isClose [CompactSpace W] [T2Space W] {F₀ : Fields P} {ε : ℝ}
    (hb : IsBlend F F' ψ j A₀ Φ₀ χ) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hj : ψ.source ⊆ P.baseSet j) (hχ : Continuous χ) (hs : tsupport χ ⊆ ψ.source)
    (hm : ∀ S, IsCompact S → S ⊆ domain ψ → ∃ C : ℝ, ∀ z ∈ S, 0 < z 3 → ∀ μ,
      ‖A₀ z μ - F₀.connectionIn ψ j z μ‖ ≤ C * z 3 ^ (ε - 1) ∧
        ‖Φ₀ z μ - F₀.higgsIn ψ j z μ‖ ≤ C * z 3 ^ (ε - 1)) (h : IsClose ε F₀ F) :
    IsClose ε F₀ F' := by
  have hS : IsCompact (coords ψ '' tsupport χ) := (isClosed_tsupport
    χ).isCompact.image_of_continuousOn ((contMDiffOn_coords hψ).continuousOn.mono hs)
  have hSd : coords ψ '' tsupport χ ⊆ domain ψ := by
    rintro _ ⟨x, hx, rfl⟩
    exact coords_mem_domain (hs hx)
  obtain ⟨C, hC⟩ := hm _ hS hSd
  obtain ⟨D, hD⟩ := h ψ hψ j hj _ hS hSd
  obtain ⟨B, hB⟩ := (isCompact_univ (X := W)).exists_bound_of_continuousOn hχ.continuousOn
  refine h.trans (isClose_of_components (C := |B| * (C + D)) hψ hj hS hSd
    (fun φ hφ i z hz hzS => hb.eq_of_notMem φ hφ i z hz fun hm =>
      hzS ⟨coords ψ (param φ z), ⟨param φ z, hm, rfl⟩, param_coords (hs hm)⟩) fun z hz hy μ => ?_)
  have key : ∀ {a b b₀ : 𝔸}, ‖a - b₀‖ ≤ C * z 3 ^ (ε - 1) → ‖b - b₀‖ ≤ D * z 3 ^ (ε - 1) →
      ‖(1 - χ (param ψ z)) • b + χ (param ψ z) • a - b‖ ≤ |B| * (C + D) * z 3 ^ (ε - 1) := by
    intro a b b₀ h1 h2
    rw [show (1 - χ (param ψ z)) • b + χ (param ψ z) • a - b =
      χ (param ψ z) • ((a - b₀) - (b - b₀)) by module, norm_smul, mul_assoc, add_mul]
    exact mul_le_mul ((hB _ (mem_univ _)).trans (le_abs_self B))
      ((norm_sub_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _) (abs_nonneg B)
  obtain ⟨e1, e2⟩ := hb.eq_add z (hSd hz) hy
  rw [e1, e2]
  exact ⟨key (hC z hz hy μ).1 (hD z hz hy μ).1, key (hC z hz hy μ).2 (hD z hz hy μ).2⟩

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A property of the points of a compact set that can be had near every point, keeping what there
is already, can be had everywhere. -/
theorem exists_forall_of_steps {X Y : Type*} [TopologicalSpace X] {B : Set X} (hB : IsCompact B)
    {Inv : Y → Prop} {Good : Y → X → Prop}
    (h : ∀ x ∈ B, ∃ U ∈ 𝓝 x, ∀ y, Inv y → ∃ y', Inv y' ∧ (∀ p ∈ B, Good y p → Good y' p) ∧
      ∀ p ∈ B ∩ U, Good y' p) {y : Y} (hy : Inv y) : ∃ y', Inv y' ∧ ∀ p ∈ B, Good y' p := by
  have key : ∀ y, Inv y → ∃ y', Inv y' ∧ (∀ p ∈ B, Good y p → Good y' p) ∧
      ∀ p ∈ B ∩ B, Good y' p := by
    refine hB.induction_on (p := fun S => ∀ y, Inv y → ∃ y', Inv y' ∧
      (∀ p ∈ B, Good y p → Good y' p) ∧ ∀ p ∈ B ∩ S, Good y' p)
      (fun y hy => ⟨y, hy, fun _ _ => id, fun p hp => hp.2.elim⟩) (fun S T hST hT y hy => ?_)
      (fun S T hS hT y hy => ?_) fun x hx => ?_
    · obtain ⟨y', h1, h2, h3⟩ := hT y hy
      exact ⟨y', h1, h2, fun p hp => h3 p ⟨hp.1, hST hp.2⟩⟩
    · obtain ⟨y₁, h1, h2, h3⟩ := hS y hy
      obtain ⟨y₂, k1, k2, k3⟩ := hT y₁ h1
      exact ⟨y₂, k1, fun p hp hg => k2 p hp (h2 p hp hg), fun p hp =>
        hp.2.elim (fun hs => k2 p hp.1 (h3 p ⟨hp.1, hs⟩)) fun ht => k3 p ⟨hp.1, ht⟩⟩
    · obtain ⟨U, hU, h⟩ := h x hx
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, h⟩
  obtain ⟨y', h1, -, h3⟩ := key y hy
  exact ⟨y', h1, fun p hp => h3 p ⟨hp, hp⟩⟩

/-- A smooth function with support in a given neighbourhood of a point that is one near it. -/
theorem exists_cutoff [CompactSpace W] [T2Space W] {U : Set W} (hU : IsOpen U) {x : W}
    (hx : x ∈ U) : ∃ χ : W → ℝ, ContMDiff (𝓡∂ 4) 𝓘(ℝ) ∞ χ ∧ tsupport χ ⊆ U ∧
      ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, χ y = 1 := by
  obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hx)
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (𝓡∂ 4)
    (isClosed_singleton (x := x)) (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hK))
  rw [nhdsSet_singleton] at h1
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 h1
  refine ⟨χ, χ.contMDiff, (closure_minimal (fun y hy => ?_) hKc).trans hKU, V, hVo, hxV, hV⟩
  by_contra hyK
  exact hy (h0 y hyK)

end ComparisonTheorems.IteratedEdge

end
