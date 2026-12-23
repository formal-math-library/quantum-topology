/-
The value of framed tangles with disks on top of each other and side by side.
-/
import Canon.Lemmas.Kirby.DiskValue.Directions
import Canon.Lemmas.Kirby.DiskValue.Parts
import Canon.Lemmas.Kirby.DiskValue.Seam
import Canon.Lemmas.Kirby.DiskValue.TangleRibbons
import Canon.Lemmas.Kirby.EmbeddedTangle.TwoParts
import Canon.Lemmas.FurtherNotions.KirbyStack.Row
import Canon.Lemmas.RibbonGraph.EvalLaws.JuxtaposeValue
import Canon.Lemmas.RibbonGraph.Pushdown.WindowModel

/-!
# The value of juxtapositions

Two framed tangles with disks, which have values, are put on top of each other or side by side.  The
result has the composite of the values, or their tensor product.

## Main definitions

* `Kirby.DiskValue.IsPartPair`: a change of two coordinates of the box, and of the cube.

## Main results

* `Kirby.DiskValue.HasVal.stack`, `Kirby.DiskValue.HasVal.halves`: values of juxtapositions.
* `Kirby.CubeTangle.IsStack.hasVal`, `Kirby.CubeTangle.IsHalves.hasVal`: the same for Kirby tangles
  in the cube.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB TangleB Manifold
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace Kirby.DiskValue

/-- Affine increasing changes of the last two coordinates. -/
theorem isPart_of_forall {ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) (hc : 0 < c) (hd : 0 ≤ d) (hcd : c + d ≤ 1)
    (h : ∀ x, ψ x = (x.1, a * x.2.1 + b, c * x.2.2 + d)) : IsPart ψ := by
  obtain rfl : ψ = fun x => (x.1, a * x.2.1 + b, c * x.2.2 + d) := funext h
  have hder : ∀ x v : ℝ × ℝ × ℝ, fderiv ℝ (fun x : ℝ × ℝ × ℝ => (x.1, a * x.2.1 + b,
      c * x.2.2 + d)) x v = (v.1, a * v.2.1, c * v.2.2) := fun x v => by
    have h1 := hasFDerivAt_id (𝕜 := ℝ) x
    exact DFunLike.congr_fun (h1.fst.prodMk (((h1.snd.fst.const_mul a).add_const b).prodMk
      ((h1.snd.snd.const_mul c).add_const d))).fderiv v
  refine ⟨by fun_prop, fun x y e => ?_, ?_, fun x => ?_, d, c, hc, fun x => add_comm _ _⟩
  · simp only [Prod.mk.injEq, add_left_inj, mul_right_inj' ha.ne', mul_right_inj' hc.ne'] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  · rintro x ⟨⟨h1, h2, h3⟩, h4, h5⟩
    refine ⟨⟨h1, ?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith
  · simp only [hder]
    simp [det3, ha, hc]

theorem toCube_mem_openCube_iff {p : ℝ × ℝ × ℝ} : toCube p ∈ openCube ↔ p ∈ openBox 1 1 := by
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
    simp only [toCube] at h1 h2 h3 h4 h5 h6
    exact ⟨h3, h4, by linarith, by linarith, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨⟨?_, ?_⟩, h1, h2⟩, h5, h6⟩ <;> simp only [toCube] <;> linarith

/-- A map `φ` of the box which changes two coordinates, and the same map of the cube. -/
structure IsPartPair (φ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  isPartMap : CubeTangle.IsPartMap φ
  isPart : IsPart ψ
  toCube_apply : ∀ q, toCube (φ q) = ψ (toCube q)

/-- The retraction onto the lower half. -/
theorem isPartPair_lower :
    IsPartPair (fun q => (q.1, q.2.1, q.2.2 / 2)) (RibbonGraphB.squeeze false) where
  isPartMap := CubeTangle.isPartMap_lower
  isPart := isPart_of_forall one_pos le_rfl (by norm_num) one_half_pos le_rfl (by norm_num)
    fun x => by simp [RibbonGraphB.squeeze, level, div_eq_inv_mul]
  toCube_apply q := by simp [toCube, RibbonGraphB.squeeze, level]

/-- The retraction onto the upper half. -/
theorem isPartPair_upper :
    IsPartPair (fun q => (q.1, q.2.1, (q.2.2 + 1) / 2)) (RibbonGraphB.squeeze true) where
  isPartMap := CubeTangle.isPartMap_upper
  isPart := isPart_of_forall one_pos le_rfl (by norm_num) one_half_pos one_half_pos.le
    (by norm_num) fun x => by
      simp [RibbonGraphB.squeeze, level]
      ring
  toCube_apply q := by simp [toCube, RibbonGraphB.squeeze, level, add_comm]

/-- The retraction onto the left half. -/
theorem isPartPair_left :
    IsPartPair (fun q => (q.1 / 2, q.2)) (Block.tube fun _ => Block.lHalf) where
  isPartMap := CubeTangle.isPartMap_left
  isPart := isPart_of_forall one_half_pos le_rfl (by norm_num) one_pos le_rfl (by norm_num)
    fun x => by
      rw [RibbonDiagramB.tube_lHalf_eq]
      simp [RibbonGraphB.planarMap, div_eq_inv_mul]
  toCube_apply q := by
    rw [RibbonDiagramB.tube_lHalf_eq]
    simp [toCube, RibbonGraphB.planarMap]

/-- The retraction onto the right half. -/
theorem isPartPair_right :
    IsPartPair (fun q => ((q.1 + 1) / 2, q.2)) (Block.tube fun _ => Block.rHalf) where
  isPartMap := CubeTangle.isPartMap_right
  isPart := isPart_of_forall one_half_pos one_half_pos.le (by norm_num) one_pos le_rfl (by norm_num)
    fun x => by
      rw [RibbonDiagramB.tube_rHalf_eq]
      simp [RibbonGraphB.planarMap]
      ring
  toCube_apply q := by
    rw [RibbonDiagramB.tube_rHalf_eq]
    simp [toCube, RibbonGraphB.planarMap]
    ring

/-- The lower and the upper half meet in their common boundary. -/
theorem squeeze_ne_squeeze {p q : ℝ × ℝ × ℝ} (h : p.2.2 < 1 ∨ 0 < q.2.2) (hp : p.2.2 ≤ 1)
    (hq : 0 ≤ q.2.2) : RibbonGraphB.squeeze false p ≠ RibbonGraphB.squeeze true q := fun e => by
  have h1 : (0 + p.2.2) / 2 = (1 + q.2.2) / 2 := by
    simpa [RibbonGraphB.squeeze, level] using congrArg (·.2.2) e
  rcases h with h | h <;> linarith

/-- The left and the right half meet in their common boundary. -/
theorem tube_lHalf_ne {p q : ℝ × ℝ × ℝ} (h : p.2.1 < 1 ∨ 0 < q.2.1) (hp : p.2.1 ≤ 1)
    (hq : 0 ≤ q.2.1) : Block.tube (fun _ => Block.lHalf) p ≠ Block.tube (fun _ => Block.rHalf) q :=
  fun e => by
    rw [RibbonDiagramB.tube_lHalf_eq, RibbonDiagramB.tube_rHalf_eq] at e
    have h1 : p.2.1 / 2 = 1 / 2 + q.2.1 / 2 := congrArg (·.2.1) e
    rcases h with h | h <;> linarith

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {A B A₁ B₁ A₂ B₂ : Boundary E.Obj} {D R : Diagram A B}
  {D₁ R₁ : Diagram A₁ B₁} {D₂ R₂ : Diagram A₂ B₂} {𝒟 𝒟₁ 𝒟₂ : Set (Set (ℝ × ℝ × ℝ))}
  {φ₁ φ₂ ψ₁ ψ₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Θ₁ Θ₂ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {a c a₁ c₁ a₂ c₂ : ℕ} {T : FramedTangleB a c} {T₁ : FramedTangleB a₁ c₁}
  {T₂ : FramedTangleB a₂ c₂}

/-- The disks of a diagram with windows lie in the cube. -/
theorem IsRinged.subset_openCube (h : IsRinged D R 𝒟) {Δ : Set (ℝ × ℝ × ℝ)} (hΔ : Δ ∈ 𝒟) :
    Δ ⊆ openCube := by
  obtain ⟨-, -, n, Δ', Ω, X, F, rfl, -, -, h⟩ := h
  obtain ⟨i, rfl⟩ := hΔ
  obtain ⟨-, hw, -⟩ := h i
  obtain ⟨r, hr, e, -⟩ := hw.disk
  rw [e]
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
  have h1 := hr.2
  have h2 := hr.1
  have h3 : (x.1 - 1 / 2) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [sq_nonneg (x.2.1 - 1 / 2)]
  have h4 : (x.2.1 - 1 / 2) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [sq_nonneg (x.1 - 1 / 2)]
  obtain ⟨h5, h6⟩ := abs_le.1 (abs_le_of_sq_le_sq h3 (by norm_num))
  obtain ⟨h7, h8⟩ := abs_le.1 (abs_le_of_sq_le_sq h4 (by norm_num))
  refine hw.mem_openCube x ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-- **Two parts of a framed tangle with disks.**  The tangle `T` consists of two parts.  If these
are carried to diagrams `D₁` and `D₂`, and rings take the place of the disks there, the tangle is
carried to the diagram which consists of both. -/
theorem exists_isRinged_of_parts (h₁ : IsPartPair φ₁ ψ₁) (h₂ : IsPartPair φ₂ ψ₂)
    (hne : ∀ p ∈ openCube, ∀ q ∈ Icc 0 1, ψ₁ p ≠ ψ₂ q)
    (hne' : ∀ p ∈ Icc 0 1, ∀ q ∈ openCube, ψ₁ p ≠ ψ₂ q)
    (hT : halfPlanes T = pushPair φ₁ '' halfPlanes T₁ ∪ pushPair φ₂ '' halfPlanes T₂)
    (H₁ : IsSupportedFamily (openBox 1 1) Θ₁) (H₂ : IsSupportedFamily (openBox 1 1) Θ₂)
    (f₁ : framedPoints D₁.figure = pushPair (toCube ∘ Θ₁ 1) '' halfPlanes T₁)
    (f₂ : framedPoints D₂.figure = pushPair (toCube ∘ Θ₂ 1) '' halfPlanes T₂)
    (r₁ : IsRinged D₁ R₁ ((toCube ∘ Θ₁ 1 '' ·) '' 𝒟₁))
    (r₂ : IsRinged D₂ R₂ ((toCube ∘ Θ₂ 1 '' ·) '' 𝒟₂))
    (hD : D.figure = D₁.figure.map ψ₁ ⊔ D₂.figure.map ψ₂)
    (hR : R.figure = R₁.figure.map ψ₁ ⊔ R₂.figure.map ψ₂) :
    ∃ Θ, IsSupportedFamily (openBox 1 1) Θ ∧
      framedPoints D.figure = pushPair (toCube ∘ Θ 1) '' halfPlanes T ∧
        IsRinged D R ((toCube ∘ Θ 1 '' ·) '' ((φ₁ '' ·) '' 𝒟₁ ∪ (φ₂ '' ·) '' 𝒟₂)) := by
  have hS : openBox 1 1 ⊆ toCube ⁻¹' Icc 0 1 := fun p hp =>
    openCube_subset_Icc (toCube_mem_openCube_iff.2 hp)
  obtain ⟨Θ, hΘ, e₁, e₂⟩ := CubeTangle.exists_isSupportedFamily_parts h₁.isPartMap h₂.isPartMap hS
    (by
      rintro q hq ⟨p, hp, e⟩
      refine hne' _ hq _ (toCube_mem_openCube_iff.2 hp) ?_
      rw [← h₁.toCube_apply, ← h₂.toCube_apply, e])
    (by
      rintro q hq ⟨p, hp, e⟩
      refine hne _ (toCube_mem_openCube_iff.2 hp) _ hq ?_
      rw [← h₁.toCube_apply, ← h₂.toCube_apply, e]) H₁ H₂
  have hc : Differentiable ℝ toCube := contDiff_toCube.differentiable (by simp)
  have hd {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : IsSupportedFamily (openBox 1 1) Θ) :
      Differentiable ℝ (Θ 1) := (h.contDiff 1).differentiable (by simp)
  have key {φ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : IsPartPair φ ψ) {Θ' : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
      (H : IsSupportedFamily (openBox 1 1) Θ') {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
      (e : toCube q.1 ∈ Icc 0 1 →
        pushPair (Θ 1) (pushPair φ q) = pushPair φ (pushPair (Θ' 1) q))
      (hq : toCube (Θ' 1 q.1) ∈ Icc 0 1) : pushPair (toCube ∘ Θ 1) (pushPair φ q) =
        pushPair ψ (pushPair (toCube ∘ Θ' 1) q) := by
    have h1 : pushPair toCube ∘ pushPair φ = pushPair ψ ∘ pushPair toCube := by
      rw [← pushPair_comp (h.isPartMap.exists_inverse.1.differentiable (by simp)) hc,
        ← pushPair_comp hc (h.isPart.contDiff.differentiable (by simp)),
        show toCube ∘ φ = ψ ∘ toCube from funext h.toCube_apply]
    rw [pushPair_comp (hd hΘ) hc, pushPair_comp (hd H) hc, comp_apply, comp_apply, e ?_]
    · exact congrFun h1 _
    by_cases h2 : q.1 ∈ openBox 1 1
    · exact hS h2
    · rwa [H.eq_of_notMem 1 h2] at hq
  have hm {A B : Boundary E.Obj} {D : Diagram A B} {a c : ℕ} {T : FramedTangleB a c}
      {Θ' : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
      (h : framedPoints D.figure = pushPair (toCube ∘ Θ' 1) '' halfPlanes T)
      {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ halfPlanes T) : toCube (Θ' 1 q.1) ∈ Icc 0 1 := by
    obtain ⟨z, hz, e⟩ := h.ge (mem_image_of_mem _ hq)
    have h1 : z.1 = toCube (Θ' 1 q.1) := congrArg Prod.fst e
    exact h1 ▸ D.mem_Icc_of_mem_figure.1 z hz
  refine ⟨Θ, hΘ, ?_, ?_⟩
  · rw [hT, hD, image_union, image_image, image_image]
    refine (image_union _ _ _).trans (congrArg₂ _ ?_ ?_)
    · rw [image_congr fun q hq => key h₁ H₁ (e₁ q) (hm f₁ hq), ← image_image, ← f₁]
      exact framedPoints_map _ _
    · rw [image_congr fun q hq => key h₂ H₂ (e₂ q) (hm f₂ hq), ← image_image, ← f₂]
      exact framedPoints_map _ _
  · have hk {φ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : IsPartPair φ ψ) {A B : Boundary E.Obj}
        {D R : Diagram A B} {Θ' : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {𝒟 : Set (Set (ℝ × ℝ × ℝ))}
        (H : IsSupportedFamily (openBox 1 1) Θ') (r : IsRinged D R ((toCube ∘ Θ' 1 '' ·) '' 𝒟))
        (e : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), toCube q.1 ∈ Icc 0 1 →
          pushPair (Θ 1) (pushPair φ q) = pushPair φ (pushPair (Θ' 1) q)) :
        (toCube ∘ Θ 1 '' ·) '' ((φ '' ·) '' 𝒟) = (ψ '' ·) '' ((toCube ∘ Θ' 1 '' ·) '' 𝒟) := by
      rw [image_image, image_image]
      refine image_congr fun Δ hΔ => ?_
      rw [image_image, image_image]
      refine image_congr fun p hp => congrArg Prod.fst (key h H (e (p, 0)) ?_)
      exact openCube_subset_Icc (r.subset_openCube (mem_image_of_mem _ hΔ) (mem_image_of_mem _ hp))
    rw [image_union, hk h₁ H₁ r₁ e₁, hk h₂ H₂ r₂ e₂]
    exact r₁.sup r₂ h₁.isPart h₂.isPart hne hne' hD hR

/-- The ends of a diagram of a framed tangle. -/
theorem mem_image_fst_pts_iff {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : IsSupportedFamily (openBox 1 1) Θ) (h0 : D.graph.coupons = 0)
    (f : framedPoints D.figure = pushPair (toCube ∘ Θ 1) '' halfPlanes T) (top : Bool) (x : ℝ) :
    ((1 / 2 : ℝ), x) ∈ Prod.fst '' (if top then B else A).pts ↔ (x, 0, level top) ∈ T.carrier := by
  have h1 : toCube (x, 0, level top) = (1 / 2, x, level top) := by simp [toCube]
  have h2 : (x, (0 : ℝ), level top) ∉ openBox 1 1 := fun h => by
    have := h.2.2.2.2
    cases top <;> simp [level] at this
  have h3 : (1 / 2, x, level top) ∈ D.support ↔ (x, 0, level top) ∈ T.carrier := by
    have h4 : D.support = Prod.fst '' framedPoints D.figure := by
      ext p
      rw [D.mem_support_iff_figure, D.coupons_eq_zero_iff_figure.1 h0, image_image]
      simp
    rw [h4, f, ← CubeTangle.image_fst_halfPlanes, image_image]
    constructor
    · rintro ⟨q, hq, e⟩
      have e' : toCube (Θ 1 q.1) = toCube (x, 0, level top) := e.trans h1.symm
      have h5 : Θ 1 q.1 = (x, 0, level top) := by
        simp only [toCube, Prod.mk.injEq] at e'
        exact Prod.ext e'.2.1 (Prod.ext (by linarith [e'.1]) e'.2.2)
      refine ⟨q, hq, ?_⟩
      rw [← h5, hΘ.eq_of_notMem 1 fun h => h2 (h5 ▸ hΘ.mapsTo 1 h)]
    · rintro ⟨q, hq, e⟩
      refine ⟨q, hq, ?_⟩
      show toCube (Θ 1 q.1) = _
      rw [e, hΘ.eq_of_notMem 1 h2, h1]
  rw [← h3]
  constructor
  · rintro ⟨a, ha, e⟩
    have := D.pt_mem_support top ha
    rwa [show a.1.1 = 1 / 2 from congrArg Prod.fst e, show a.1.2 = x from congrArg Prod.snd e]
      at this
  · intro h
    obtain ⟨a, ha, e⟩ := D.exists_pt_of_mem_support top h rfl
    exact ⟨a, ha, (Prod.ext (congrArg (·.1) e) (congrArg (·.2.1) e)).symm⟩

/-- **Framed tangles with disks on top of each other.** -/
theorem HasVal.stack {k l m : ℕ} {v₁ : KirbyTangleCat.mk k ⟶ .mk l}
    {v₂ : KirbyTangleCat.mk l ⟶ .mk m} (h₁ : HasVal E T₁ 𝒟₁ v₁) (h₂ : HasVal E T₂ 𝒟₂ v₂)
    (hT : halfPlanes T = pushPair (fun q => (q.1, q.2.1, q.2.2 / 2)) '' halfPlanes T₁ ∪
      pushPair (fun q => (q.1, q.2.1, (q.2.2 + 1) / 2)) '' halfPlanes T₂)
    (hs : ∀ x, (x, 0, 1) ∈ T₁.carrier ↔ (x, 0, 0) ∈ T₂.carrier) :
    HasVal E T (((fun q => (q.1, q.2.1, q.2.2 / 2)) '' ·) '' 𝒟₁ ∪
      ((fun q => (q.1, q.2.1, (q.2.2 + 1) / 2)) '' ·) '' 𝒟₂) (v₁ ≫ v₂) := by
  obtain ⟨Θ₁, A₁, B₁, hA₁, hB₁, D₁, R₁, H₁, f₁, r₁, e₁⟩ := h₁
  obtain ⟨Θ₂, A₂, B₂, hA₂, hB₂, D₂, R₂, H₂, f₂, r₂, e₂⟩ := h₂
  have hseam : Prod.fst '' B₁.pts = Prod.fst '' A₂.pts := by
    have h1 (x) := mem_image_fst_pts_iff H₁ r₁.1 f₁ true x
    have h2 (x) := mem_image_fst_pts_iff H₂ r₂.1 f₂ false x
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      have e : a.1 = (1 / 2, a.1.2) := Prod.ext (hB₁ a ha).1 rfl
      rw [e]
      exact (h2 _).2 ((hs _).1 ((h1 _).1 (e ▸ mem_image_of_mem _ ha)))
    · rintro ⟨a, ha, rfl⟩
      have e : a.1 = (1 / 2, a.1.2) := Prod.ext (hA₂ a ha).1 rfl
      rw [e]
      exact (h1 _).2 ((hs _).2 ((h2 _).1 (e ▸ mem_image_of_mem _ ha)))
  obtain ⟨A, M, B, D₁', D₂', hA, hM, hB, n₁, n₂, c₁, c₂, g₁, g₂⟩ :=
    exists_seam D₁ D₂ r₁.1 r₂.1 r₁.2.1 r₂.2.1 hA₁ hB₁ hA₂ hB₂ hseam
  obtain ⟨R₁', r₁', e₁'⟩ := r₁.exists_redirected n₁ c₁ g₁ hA₁ hB₁ hA hM
  obtain ⟨R₂', r₂', e₂'⟩ := r₂.exists_redirected n₂ c₂ g₂ hA₂ hB₂ hM hB
  obtain ⟨D, hD⟩ := D₁'.exists_isStack D₂'
  obtain ⟨R, hR⟩ := R₁'.exists_isStack R₂'
  obtain ⟨Θ, hΘ, f, r⟩ := exists_isRinged_of_parts isPartPair_lower isPartPair_upper
    (fun p hp q hq => squeeze_ne_squeeze (Or.inl hp.2.2) hp.2.2.le hq.1.2.2)
    (fun p hp q hq => squeeze_ne_squeeze (Or.inr hq.2.1) hp.2.2.2 hq.2.1.le) hT H₁ H₂
    (g₁.trans f₁) (g₂.trans f₂) r₁' r₂' (Prod.ext hD.1 hD.2) (Prod.ext hR.1 hR.2)
  refine ⟨Θ, A, B, hA, hB, D, R, hΘ, f, r, ?_⟩
  rw [hR.presentedVal_eq _ hA hM hB, ← incl_comp]
  exact arrow_mk_comp_congr (e₁'.trans e₁) (e₂'.trans e₂)

/-- The value of a juxtaposition of two diagrams is the product of the values, as an arrow. -/
theorem arrow_mk_presentedVal_of_isTensor {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [RightRigidCategory V] [IsStrict V] [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V]
    {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ) {A B A' B' : Boundary V} {F : Diagram A B}
    {G : Diagram A' B'} {H : Diagram (A.tensor A') (B.tensor B')} (hT : F.IsTensor G H)
    (hA : A.IsCentred) (hB : B.IsCentred) (hA' : A'.IsCentred) (hB' : B'.IsCentred) :
    Arrow.mk (H.presentedVal hθ (hA.tensor hA') (hB.tensor hB')) =
      Arrow.mk (F.presentedVal hθ hA hB ⊗ₘ G.presentedVal hθ hA' hB') := by
  have : MonoidalLinear ℤ V :=
    { whiskerLeft_smul := fun X _ _ r f => (tensorLeft X).map_zsmul
      smul_whiskerRight := fun r _ _ f X => (tensorRight X).map_zsmul }
  obtain ⟨e1, e2⟩ := KirbyStack.exists_tensorListAppend_eq (A.pointList.map Boundary.ptObj)
    (A'.pointList.map Boundary.ptObj)
  obtain ⟨e3, e4⟩ := KirbyStack.exists_tensorListAppend_eq (B.pointList.map Boundary.ptObj)
    (B'.pointList.map Boundary.ptObj)
  rw [hT.presentedVal_eq ℤ hθ hA hB hA' hB', Boundary.evalObjTensor, Boundary.evalObjTensor, e2, e4]
  simp

/-- **Framed tangles with disks side by side.** -/
theorem HasVal.halves {k l k' l' : ℕ} {v₁ : KirbyTangleCat.mk k ⟶ .mk l}
    {v₂ : KirbyTangleCat.mk k' ⟶ .mk l'} (h₁ : HasVal E T₁ 𝒟₁ v₁) (h₂ : HasVal E T₂ 𝒟₂ v₂)
    (hT : halfPlanes T = pushPair (fun q => (q.1 / 2, q.2)) '' halfPlanes T₁ ∪
      pushPair (fun q => ((q.1 + 1) / 2, q.2)) '' halfPlanes T₂) :
    HasVal E T
      (((fun q => (q.1 / 2, q.2)) '' ·) '' 𝒟₁ ∪ ((fun q => ((q.1 + 1) / 2, q.2)) '' ·) '' 𝒟₂)
      (v₁ ⊗ₘ v₂ : KirbyTangleCat.mk (k + k') ⟶ .mk (l + l')) := by
  obtain ⟨Θ₁, A₁, B₁, hA₁, hB₁, D₁, R₁, H₁, f₁, r₁, e₁⟩ := h₁
  obtain ⟨Θ₂, A₂, B₂, hA₂, hB₂, D₂, R₂, H₂, f₂, r₂, e₂⟩ := h₂
  obtain ⟨D, hD⟩ := D₁.exists_isTensor D₂
  obtain ⟨R, hR⟩ := R₁.exists_isTensor R₂
  obtain ⟨Θ, hΘ, f, r⟩ := exists_isRinged_of_parts isPartPair_left isPartPair_right
    (fun p hp q hq => tube_lHalf_ne (Or.inl hp.1.2.2) hp.1.2.2.le hq.1.2.1)
    (fun p hp q hq => tube_lHalf_ne (Or.inr hq.1.2.1) hp.2.2.1 hq.1.2.1.le) hT H₁ H₂ f₁ f₂ r₁ r₂
    hD hR
  refine ⟨Θ, _, _, hA₁.tensor hA₂, hB₁.tensor hB₂, D, R, hΘ, f, r, ?_⟩
  rw [arrow_mk_presentedVal_of_isTensor _ hR hA₁ hB₁ hA₂ hB₂]
  refine (congrArg₂ (fun f g : Arrow E.Obj => Arrow.mk (f.hom ⊗ₘ g.hom)) e₁ e₂).trans ?_
  exact congrArg Arrow.mk (incl_tensorHom v₁ v₂)

end Kirby.DiskValue

namespace Kirby.CubeTangle

open DiskValue

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {X Y Z X₁ Y₁ X₂ Y₂ : Finset ℝ} {k l m k' l' : ℕ}

/-- **The value of a vertical juxtaposition** is the composite of the values. -/
theorem IsStack.hasVal {K₁ : CubeTangle X Z} {K₂ : CubeTangle Z Y} {K : CubeTangle X Y}
    (h : K₁.IsStack K₂ K) {v₁ : KirbyTangleCat.mk k ⟶ .mk l} {v₂ : KirbyTangleCat.mk l ⟶ .mk m}
    (h₁ : HasVal E K₁.toKirbyTangle.toFramedTangleB K₁.disks v₁)
    (h₂ : HasVal E K₂.toKirbyTangle.toFramedTangleB K₂.disks v₂) :
    HasVal E K.toKirbyTangle.toFramedTangleB K.disks (v₁ ≫ v₂) := by
  rw [h.2]
  exact h₁.stack h₂ (halfPlanes_eq_of_hasPart isPartMap_lower isPartMap_upper h.hasPart_lower
    h.hasPart_upper) fun x => (K₁.mem_target_iff x).symm.trans (K₂.mem_source_iff x)

/-- **The value of two Kirby tangles in the halves of the cube** is the tensor product of the
values. -/
theorem IsHalves.hasVal {K₁ : CubeTangle X₁ Y₁} {K₂ : CubeTangle X₂ Y₂} {K : CubeTangle X Y}
    (h : K₁.IsHalves K₂ K) {v₁ : KirbyTangleCat.mk k ⟶ .mk l} {v₂ : KirbyTangleCat.mk k' ⟶ .mk l'}
    (h₁ : HasVal E K₁.toKirbyTangle.toFramedTangleB K₁.disks v₁)
    (h₂ : HasVal E K₂.toKirbyTangle.toFramedTangleB K₂.disks v₂) :
    HasVal E K.toKirbyTangle.toFramedTangleB K.disks
      (v₁ ⊗ₘ v₂ : KirbyTangleCat.mk (k + k') ⟶ .mk (l + l')) := by
  rw [h.2]
  exact h₁.halves h₂ (halfPlanes_eq_of_hasPart isPartMap_left isPartMap_right h.hasPart_left
    h.hasPart_right)

end Kirby.CubeTangle

end
