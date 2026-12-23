/-
The roots of the isomorphism of canonical bundles form a double cover.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ChartPoints
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LineBundle
import Canon.Manifold.SpinCovering
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The double cover of a family of charts

Nonzero sections of the two spin structures identify the double cover with the square roots of a
function.
-/

open Bundle Topology Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ} {L : LagrangianPair n}

namespace LZeroChartFamily

variable {d : ℕ} (F : LZeroChartFamily L d)

/-- The homomorphism of a point of the double cover. -/
def rootAt (p : F.rootCover) : spinHom L (F.zeroPoint p.1.1, F.graphPoint p.1.1) :=
  p.2.1 ▸ p.1.2.snd

theorem mk_rootAt (p : F.rootCover) :
    (⟨(F.zeroPoint p.1.1, F.graphPoint p.1.1), F.rootAt p⟩ :
      TotalSpace (ℂ →L[ℂ] ℂ) (spinHom L)) = p.1.2 := by
  have h : ∀ (x : L.fst.carrier × L.snd.carrier) (e : p.1.2.proj = x),
      (⟨x, e ▸ p.1.2.snd⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (spinHom L)) = p.1.2 := by
    rintro _ rfl; rfl
  exact h _ p.2.1

/-- The point of the double cover given by a root. -/
def mkRoot (z : F.base) (ψ : spinHom L (F.zeroPoint z, F.graphPoint z))
    (h : (F.chart z.1.1).IsRoot ⟨_, ψ⟩) : F.rootCover :=
  ⟨(z, ⟨_, ψ⟩), rfl, h⟩

theorem isRoot_rootAt (p : F.rootCover) : (F.chart p.1.1.1.1).IsRoot ⟨_, F.rootAt p⟩ :=
  (F.mk_rootAt p).symm ▸ p.2.2

theorem mkRoot_rootAt (p : F.rootCover) : F.mkRoot p.1.1 (F.rootAt p) (F.isRoot_rootAt p) = p :=
  Subtype.ext (Prod.ext rfl (F.mk_rootAt p))

/-- Nonzero continuous families of elements of the two spin structures over an open set. -/
structure IsFrame (W : Set F.base) (s₀ : ∀ z, L.fst.spin.fibre (F.zeroPoint z))
    (s₁ : ∀ z, L.snd.spin.fibre (F.graphPoint z)) : Prop where
  ne_zero₀ : ∀ z ∈ W, s₀ z ≠ 0
  ne_zero₁ : ∀ z ∈ W, s₁ z ≠ 0
  continuousAt₀ : ∀ z ∈ W, ContinuousAt (fun z => TotalSpace.mk' ℂ (F.zeroPoint z) (s₀ z)) z
  continuousAt₁ : ∀ z ∈ W, ContinuousAt (fun z => TotalSpace.mk' ℂ (F.graphPoint z) (s₁ z)) z

/-- The function whose square roots are the points of the double cover. -/
def squareRatio (s₀ : ∀ z, L.fst.spin.fibre (F.zeroPoint z))
    (s₁ : ∀ z, L.snd.spin.fibre (F.graphPoint z))
    (z : F.base) : ℂ :=
  L.fst.spin.square (F.zeroPoint z) (s₀ z) (F.frame F.zeroPoint z) /
    L.snd.spin.square (F.graphPoint z) (s₁ z) (F.frame F.graphPoint z)

/-- The square of a continuous family is continuous on the standard frame. -/
theorem continuousAt_square {Λ : SpinLagrangian L.isSymplectic} (g : C(F.base, Λ.carrier))
    (hg : ∀ z₀ : F.base, ∀ z ∈ F.base,
      ContMDiffAt 𝓘(ℂ, Coord d × Coord n) 𝓘(ℂ, Coord n) ω (F.extend g z₀) z)
    {s : ∀ z, Λ.spin.fibre (g z)} {z : F.base}
    (hs : ContinuousAt (fun z => TotalSpace.mk' ℂ (g z) (s z)) z) :
    ContinuousAt (fun z => Λ.spin.square (g z) (s z) (F.frame g z)) z := by
  have h : ContinuousAt (fun z => (⟨(⟨g z, s z⟩, fun i => ⟨g z, F.frame g z i⟩), fun _ => rfl⟩ :
      {p : TotalSpace ℂ Λ.spin.fibre × (Fin n → TangentBundle 𝓘(ℂ, Coord n) Λ.carrier) //
        ∀ i, (p.2 i).proj = p.1.proj})) z := by
    refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
    exact hs.prodMk (continuousAt_pi.2 fun i => (F.continuous_frame g hg i).continuousAt)
  exact ContinuousAt.comp (f := fun z => (⟨(⟨g z, s z⟩, fun i => ⟨g z, F.frame g z i⟩),
    fun _ => rfl⟩ : {p : TotalSpace ℂ Λ.spin.fibre ×
      (Fin n → TangentBundle 𝓘(ℂ, Coord n) Λ.carrier) // ∀ i, (p.2 i).proj = p.1.proj}))
    Λ.spin.continuous_square.continuousAt h

namespace IsFrame

variable {F} {W : Set F.base} {s₀ : ∀ z, L.fst.spin.fibre (F.zeroPoint z)}
  {s₁ : ∀ z, L.snd.spin.fibre (F.graphPoint z)} (h : F.IsFrame W s₀ s₁)
include h

theorem square₀_ne_zero {z : F.base} (hz : z ∈ W) :
    L.fst.spin.square (F.zeroPoint z) (s₀ z) (F.frame F.zeroPoint z) ≠ 0 :=
  F.square_frame_ne_zero (F.projectionDeriv_zeroPoint z) (h.ne_zero₀ z hz)

theorem square₁_ne_zero {z : F.base} (hz : z ∈ W) :
    L.snd.spin.square (F.graphPoint z) (s₁ z) (F.frame F.graphPoint z) ≠ 0 :=
  F.square_frame_ne_zero (F.projectionDeriv_graphPoint z) (h.ne_zero₁ z hz)

theorem squareRatio_ne_zero {z : F.base} (hz : z ∈ W) : F.squareRatio s₀ s₁ z ≠ 0 :=
  div_ne_zero (h.square₀_ne_zero hz) (h.square₁_ne_zero hz)

theorem continuousAt_squareRatio {z : F.base} (hz : z ∈ W) :
    ContinuousAt (F.squareRatio s₀ s₁) z :=
  (F.continuousAt_square F.zeroPoint (fun z₀ _ => F.contMDiffAt_zeroPoint z₀)
    (h.continuousAt₀ z hz)).div (F.continuousAt_square F.graphPoint
      (fun z₀ _ => F.contMDiffAt_graphPoint z₀) (h.continuousAt₁ z hz)) (h.square₁_ne_zero hz)

/-- The roots send the first section to a square root of the function times the second one. -/
theorem isRoot_iff_sq {z : F.base} (hz : z ∈ W)
    {ψ : spinHom L (F.zeroPoint z, F.graphPoint z)} {t : ℂ} (ht : ψ (s₀ z) = t • s₁ z) :
    (F.chart z.1.1).IsRoot ⟨_, ψ⟩ ↔ t ^ 2 = F.squareRatio s₀ s₁ z := by
  rw [F.isRoot_iff, squareRatio, eq_div_iff (h.square₁_ne_zero hz)]
  have e : L.snd.spin.square (F.graphPoint z) (t • s₁ z) (F.frame F.graphPoint z) =
      t ^ 2 * L.snd.spin.square (F.graphPoint z) (s₁ z) (F.frame F.graphPoint z) := by
    rw [L.snd.spin.square_smul]; rfl
  refine ⟨fun H => ?_, fun H s => ?_⟩
  · rw [← e, ← H (s₀ z)]
    exact congrArg (fun u => L.snd.spin.square (F.graphPoint z) u (F.frame F.graphPoint z)) ht.symm
  · rw [← lineRatio_smul_self s (h.ne_zero₀ z hz)]
    set c := lineRatio _ s (s₀ z)
    have e₀ : L.fst.spin.square (F.zeroPoint z) (c • s₀ z) (F.frame F.zeroPoint z) =
        c ^ 2 * L.fst.spin.square (F.zeroPoint z) (s₀ z) (F.frame F.zeroPoint z) := by
      rw [L.fst.spin.square_smul]; rfl
    have e₁ : L.snd.spin.square (F.graphPoint z) (c • (t • s₁ z)) (F.frame F.graphPoint z) =
        c ^ 2 * L.snd.spin.square (F.graphPoint z) (t • s₁ z) (F.frame F.graphPoint z) := by
      rw [L.snd.spin.square_smul]; rfl
    rw [e₀, ← H, ← e, ← e₁, ← ht]
    exact congrArg (fun u => L.snd.spin.square (F.graphPoint z) u (F.frame F.graphPoint z))
      (map_smul ψ c (s₀ z))

end IsFrame

end LZeroChartFamily

/-- Continuity of a family of elements of a pulled back line bundle. -/
theorem CanonicalRoot.continuousAt_pullback_iff {Λ : Type} [TopologicalSpace Λ]
    [ChartedSpace (Coord n) Λ] [IsManifold 𝓘(ℂ, Coord n) ω Λ] (S : CanonicalRoot n Λ) {B W : Type}
    [TopologicalSpace B] [TopologicalSpace W] (f : C(B, Λ)) {b : W → B}
    {s : ∀ w, S.pullback f (b w)} {w₀ : W} :
    ContinuousAt (fun w => TotalSpace.mk' ℂ (E := S.pullback f) (b w) (s w)) w₀ ↔
      ContinuousAt b w₀ ∧ ContinuousAt (fun w => TotalSpace.mk' ℂ (E := S.fibre) (f (b w)) (s w))
        w₀ :=
  ((inducing_pullbackTotalSpaceEmbedding (F := ℂ) (E := S.fibre) f).continuousAt_iff
    (f := fun w => TotalSpace.mk' ℂ (E := S.pullback f) (b w) (s w))).trans
      ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

/-- The homomorphism which sends a given nonzero element to a given element. -/
def spinHomOf {x : L.fst.carrier × L.snd.carrier} (u : L.fst.spin.fibre x.1)
    (v : L.snd.spin.fibre x.2) :
    spinHom L x :=
  lineHom (L.fst.spin.pullback ContinuousMap.fst) (L.snd.spin.pullback ContinuousMap.snd) u v

theorem spinHomOf_apply {x : L.fst.carrier × L.snd.carrier} {u : L.fst.spin.fibre x.1} (hu : u ≠ 0)
    (v : L.snd.spin.fibre x.2) : spinHomOf u v u = v :=
  lineHom_apply (E₁ := L.fst.spin.pullback ContinuousMap.fst)
    (E₂ := L.snd.spin.pullback ContinuousMap.snd) (x := x) hu v

/-- A homomorphism is determined by its value on a nonzero element. -/
theorem spinHom_ext {x : L.fst.carrier × L.snd.carrier} {u : L.fst.spin.fibre x.1} (hu : u ≠ 0)
    {φ ψ : spinHom L x} (h : φ u = ψ u) : φ = ψ :=
  hom_ext_of_ne_zero (E₁ := L.fst.spin.pullback ContinuousMap.fst)
    (E₂ := L.snd.spin.pullback ContinuousMap.snd) (x := x) hu h

/-- Continuity of a family of homomorphisms, from a nonzero family of elements. -/
theorem continuousAt_spinHom {Y : Type} [TopologicalSpace Y] {b : Y → L.fst.carrier × L.snd.carrier}
    {ψ : ∀ y, spinHom L (b y)} {u : ∀ y, L.fst.spin.fibre (b y).1}
    {v : ∀ y, L.snd.spin.fibre (b y).2}
    {y₀ : Y} (hb : ContinuousAt b y₀)
    (hu : ContinuousAt (fun y => TotalSpace.mk' ℂ (b y).1 (u y)) y₀) (h0 : u y₀ ≠ 0)
    (hv : ContinuousAt (fun y => TotalSpace.mk' ℂ (b y).2 (v y)) y₀) (h : ∀ y, ψ y (u y) = v y) :
    ContinuousAt (fun y => TotalSpace.mk' (ℂ →L[ℂ] ℂ) (E := spinHom L) (b y) (ψ y)) y₀ := by
  obtain rfl : (fun y => ψ y (u y)) = v := funext h
  exact continuousAt_hom_of_apply (E₁ := L.fst.spin.pullback ContinuousMap.fst)
    (E₂ := L.snd.spin.pullback ContinuousMap.snd) (b := b) (v := u)
    ((L.fst.spin.continuousAt_pullback_iff _).2 ⟨hb, hu⟩) h0
    ((L.snd.spin.continuousAt_pullback_iff _).2 ⟨hb, hv⟩)

namespace LZeroChartFamily

variable {d : ℕ} (F : LZeroChartFamily L d)

/-- The coordinate of a point of the double cover for sections of the two spin structures. -/
def rootCoord (s₀ : ∀ z, L.fst.spin.fibre (F.zeroPoint z))
    (s₁ : ∀ z, L.snd.spin.fibre (F.graphPoint z))
    (p : F.rootCover) : ℂ :=
  lineRatio L.snd.spin.fibre (F.rootAt p (s₀ p.1.1) : L.snd.spin.fibre (F.graphPoint p.1.1))
    (s₁ p.1.1)

namespace IsFrame

variable {F} {W : Set F.base} {s₀ : ∀ z, L.fst.spin.fibre (F.zeroPoint z)}
  {s₁ : ∀ z, L.snd.spin.fibre (F.graphPoint z)} (h : F.IsFrame W s₀ s₁)
include h

theorem rootAt_apply {p : F.rootCover} (hp : p.1.1 ∈ W) :
    F.rootAt p (s₀ p.1.1) = F.rootCoord s₀ s₁ p • s₁ p.1.1 :=
  (lineRatio_smul_self _ (h.ne_zero₁ _ hp)).symm

theorem rootCoord_sq {p : F.rootCover} (hp : p.1.1 ∈ W) :
    F.rootCoord s₀ s₁ p ^ 2 = F.squareRatio s₀ s₁ p.1.1 :=
  (h.isRoot_iff_sq hp (h.rootAt_apply hp)).1 (F.isRoot_rootAt p)

theorem continuousAt_rootCoord {p : F.rootCover} (hp : p.1.1 ∈ W) :
    ContinuousAt (F.rootCoord s₀ s₁) p := by
  have hz : ContinuousAt (fun p : F.rootCover => p.1.1) p := by fun_prop
  have hb : ContinuousAt (fun p : F.rootCover => (F.zeroPoint p.1.1, F.graphPoint p.1.1)) p :=
    (F.zeroPoint.continuous.continuousAt.comp hz).prodMk
      (F.graphPoint.continuous.continuousAt.comp hz)
  have hψ : ContinuousAt (fun p : F.rootCover => TotalSpace.mk' (ℂ →L[ℂ] ℂ)
      (E := spinHom L) (F.zeroPoint p.1.1, F.graphPoint p.1.1) (F.rootAt p)) p := by
    rw [show (fun p : F.rootCover => TotalSpace.mk' (ℂ →L[ℂ] ℂ) (E := spinHom L)
      (F.zeroPoint p.1.1, F.graphPoint p.1.1) (F.rootAt p)) = fun p => p.1.2 from
        funext F.mk_rootAt]
    fun_prop
  have hs : ContinuousAt (fun p : F.rootCover => TotalSpace.mk' ℂ
      (E := L.fst.spin.pullback ContinuousMap.fst) (F.zeroPoint p.1.1, F.graphPoint p.1.1)
        (s₀ p.1.1)) p :=
    (L.fst.spin.continuousAt_pullback_iff _).2 ⟨hb,
      (h.continuousAt₀ _ hp).comp (f := fun p : F.rootCover => p.1.1) hz⟩
  have := hψ.clm_bundle_apply (F₁ := ℂ) (F₂ := ℂ) hs
  exact continuousAt_lineRatio ((L.snd.spin.continuousAt_pullback_iff _).1 this).2
    ((h.continuousAt₁ _ hp).comp (f := fun p : F.rootCover => p.1.1) hz) (h.ne_zero₁ _ hp)

/-- The point of the double cover with a given coordinate. -/
def root {z : F.base} (hz : z ∈ W) {t : ℂ} (ht : t ^ 2 = F.squareRatio s₀ s₁ z) : F.rootCover :=
  F.mkRoot z (spinHomOf (s₀ z) (t • s₁ z))
    ((h.isRoot_iff_sq hz (spinHomOf_apply (h.ne_zero₀ z hz) _)).2 ht)

theorem rootCoord_root {z : F.base} (hz : z ∈ W) {t : ℂ} (ht : t ^ 2 = F.squareRatio s₀ s₁ z) :
    F.rootCoord s₀ s₁ (h.root hz ht) = t :=
  (congrArg (fun u => lineRatio L.snd.spin.fibre u (s₁ z))
    (spinHomOf_apply (x := (F.zeroPoint z, F.graphPoint z)) (h.ne_zero₀ z hz) (t • s₁ z))).trans
    (lineRatio_smul t (h.ne_zero₁ z hz))

theorem root_rootCoord {p : F.rootCover} (hp : p.1.1 ∈ W) :
    h.root hp (h.rootCoord_sq hp) = p := by
  have e : spinHomOf (s₀ p.1.1) (F.rootCoord s₀ s₁ p • s₁ p.1.1) = F.rootAt p :=
    spinHom_ext (h.ne_zero₀ _ hp)
      ((spinHomOf_apply (h.ne_zero₀ _ hp) _).trans (h.rootAt_apply hp).symm)
  exact Subtype.ext (Prod.ext rfl ((congrArg (TotalSpace.mk _) e).trans (F.mk_rootAt p)))

theorem continuous_root {Y : Type} [TopologicalSpace Y] {b : Y → F.base} {t : Y → ℂ}
    (hb : Continuous b) (ht : Continuous t) (hW : ∀ y, b y ∈ W)
    (hr : ∀ y, t y ^ 2 = F.squareRatio s₀ s₁ (b y)) : Continuous fun y => h.root (hW y) (hr y) := by
  refine Continuous.subtype_mk (hb.prodMk (continuous_iff_continuousAt.2 fun y => ?_)) _
  exact continuousAt_spinHom (b := fun y => (F.zeroPoint (b y), F.graphPoint (b y)))
    ((F.zeroPoint.continuous.comp hb).prodMk (F.graphPoint.continuous.comp hb)).continuousAt
    ((h.continuousAt₀ _ (hW y)).comp (f := b) hb.continuousAt) (h.ne_zero₀ _ (hW y))
    (continuousAt_line_smul ht.continuousAt
      ((h.continuousAt₁ _ (hW y)).comp (f := b) hb.continuousAt))
    fun y => spinHomOf_apply (h.ne_zero₀ _ (hW y)) _

/-- Over the open set the double cover is that of the square roots of the function. -/
def homeomorph : {p : F.rootCover // p.1.1 ∈ W} ≃ₜ
    {q : W × ℂ // q.2 ^ 2 = F.squareRatio s₀ s₁ q.1} where
  toFun p := ⟨(⟨p.1.1.1, p.2⟩, F.rootCoord s₀ s₁ p.1), h.rootCoord_sq p.2⟩
  invFun q := ⟨h.root q.1.1.2 q.2, q.1.1.2⟩
  left_inv p := Subtype.ext (h.root_rootCoord p.2)
  right_inv q := Subtype.ext (Prod.ext rfl (h.rootCoord_root q.1.1.2 q.2))
  continuous_toFun := ((by fun_prop : Continuous fun p : {p : F.rootCover // p.1.1 ∈ W} =>
      (⟨p.1.1.1, p.2⟩ : W)).prodMk (continuous_iff_continuousAt.2 fun p =>
        (h.continuousAt_rootCoord p.2).comp continuous_subtype_val.continuousAt)).subtype_mk _
  continuous_invFun := (h.continuous_root (b := fun q : {q : W × ℂ // q.2 ^ 2 =
    F.squareRatio s₀ s₁ q.1} => q.1.1.1) (by fun_prop) (by fun_prop) _ _).subtype_mk _

end IsFrame

/-- Both spin structures have nonzero sections near every point. -/
theorem exists_isFrame (z₀ : F.base) :
    ∃ (W : Set F.base) (s₀ : ∀ z, L.fst.spin.fibre (F.zeroPoint z))
    (s₁ : ∀ z, L.snd.spin.fibre (F.graphPoint z)), IsOpen W ∧ z₀ ∈ W ∧ F.IsFrame W s₀ s₁ := by
  obtain ⟨s₀, U₀, hU₀, h₀, hs₀⟩ := exists_section L.fst.spin.fibre (F.zeroPoint z₀)
  obtain ⟨s₁, U₁, hU₁, h₁, hs₁⟩ := exists_section L.snd.spin.fibre (F.graphPoint z₀)
  exact ⟨F.zeroPoint ⁻¹' U₀ ∩ F.graphPoint ⁻¹' U₁, fun z => s₀ _, fun z => s₁ _,
    (hU₀.preimage F.zeroPoint.continuous).inter (hU₁.preimage F.graphPoint.continuous), ⟨h₀, h₁⟩,
    fun z hz => (hs₀ _ hz.1).1, fun z hz => (hs₁ _ hz.2).1,
    fun z hz => (hs₀ _ hz.1).2.comp F.zeroPoint.continuous.continuousAt,
    fun z hz => (hs₁ _ hz.2).2.comp F.graphPoint.continuous.continuousAt⟩

end LZeroChartFamily

/-- The square roots of a nonzero function with a continuous branch form a product. -/
def sqrtHomeomorph {W : Type} [TopologicalSpace W] {r g : W → ℂ} (hg : Continuous g)
    (h0 : ∀ w, g w ≠ 0) (hr : ∀ w, g w ^ 2 = r w) :
    {q : W × ℂ // q.2 ^ 2 = r q.1} ≃ₜ W × {t : ℂ // t ^ 2 = 1} where
  toFun q := (q.1.1, ⟨q.1.2 / g q.1.1, by
    rw [div_pow, q.2, hr, div_self (hr q.1.1 ▸ pow_ne_zero 2 (h0 _))]⟩)
  invFun q := ⟨(q.1, q.2.1 * g q.1), by rw [mul_pow, q.2.2, hr, one_mul]⟩
  left_inv q := Subtype.ext (Prod.ext rfl (div_mul_cancel₀ _ (h0 _)))
  right_inv q := Prod.ext rfl (Subtype.ext (mul_div_cancel_right₀ _ (h0 _)))
  continuous_toFun := (by fun_prop : Continuous fun q : {q : W × ℂ // q.2 ^ 2 = r q.1} =>
    q.1.1).prodMk ((Continuous.div (by fun_prop) (by fun_prop) fun q => h0 _).subtype_mk _)
  continuous_invFun := by fun_prop

/-- The signs. -/
theorem setOf_sq_eq_one : {t : ℂ | t ^ 2 = 1} = {1, -1} := by
  ext t; simp

namespace LZeroChartFamily

variable {d : ℕ} (F : LZeroChartFamily L d)

/-- Every point of the base is evenly covered by two sheets. -/
theorem isEvenlyCovered (z₀ : F.base) :
    IsEvenlyCovered (fun p : F.rootCover => p.1.1) z₀ {t : ℂ // t ^ 2 = 1} := by
  obtain ⟨W, s₀, s₁, hW, hz₀, h⟩ := F.exists_isFrame z₀
  have hr₀ := h.squareRatio_ne_zero hz₀
  obtain ⟨c, hc⟩ : ∃ c, c ^ 2 = F.squareRatio s₀ s₁ z₀ :=
    ⟨Complex.exp (Complex.log (F.squareRatio s₀ s₁ z₀) / 2), by
      rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero' ℂ),
        Complex.exp_log hr₀]⟩
  have hr : ContinuousOn (fun z => F.squareRatio s₀ s₁ z / F.squareRatio s₀ s₁ z₀) W := fun z hz =>
    ((h.continuousAt_squareRatio hz).div_const _).continuousWithinAt
  obtain ⟨V, hV, hVW⟩ := (continuousOn_iff'.1 hr) _ Complex.isOpen_slitPlane
  have hz₀V : z₀ ∈ V ∩ W := by
    rw [← hVW]
    refine ⟨?_, hz₀⟩
    simp only [mem_preimage, div_self hr₀]
    exact Complex.one_mem_slitPlane
  have hslit : ∀ z : ↥(V ∩ W), F.squareRatio s₀ s₁ z / F.squareRatio s₀ s₁ z₀ ∈
      Complex.slitPlane := fun z => (hVW.symm.subset z.2).1
  have h' : F.IsFrame (V ∩ W) s₀ s₁ :=
    ⟨fun z hz => h.ne_zero₀ z hz.2, fun z hz => h.ne_zero₁ z hz.2,
      fun z hz => h.continuousAt₀ z hz.2, fun z hz => h.continuousAt₁ z hz.2⟩
  have hfin : Finite {t : ℂ // t ^ 2 = 1} :=
    (show {t : ℂ | t ^ 2 = 1}.Finite by rw [setOf_sq_eq_one]; exact toFinite _).to_subtype
  obtain ⟨g, hg, hg₀, hgr⟩ : ∃ g : ↥(V ∩ W) → ℂ, Continuous g ∧ (∀ z, g z ≠ 0) ∧
      ∀ z, g z ^ 2 = F.squareRatio s₀ s₁ z := by
    refine ⟨fun z => c * Complex.exp
      (Complex.log (F.squareRatio s₀ s₁ z / F.squareRatio s₀ s₁ z₀) / 2), ?_, fun z => ?_,
      fun z => ?_⟩
    · exact continuous_const.mul (Complex.continuous_exp.comp
        (((hr.mono inter_subset_right).domRestrict.clog hslit).div_const 2))
    · exact mul_ne_zero (fun h0 => hr₀ (by rw [← hc, h0]; norm_num)) (Complex.exp_ne_zero _)
    · rw [mul_pow, hc, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero' ℂ),
        Complex.exp_log (div_ne_zero (h.squareRatio_ne_zero z.2.2) hr₀), mul_div_cancel₀ _ hr₀]
  exact ⟨inferInstance, V ∩ W, hz₀V, hV.inter hW, (hV.inter hW).preimage (by fun_prop),
    h'.homeomorph.trans (sqrtHomeomorph hg hg₀ hgr), fun p => rfl⟩

/-- The roots of the isomorphism of canonical bundles form a double cover. -/
theorem isDoubleCovering : IsDoubleCovering fun p : F.rootCover => p.1.1 := by
  refine ⟨fun z => (F.isEvenlyCovered z).to_isEvenlyCovered_preimage, fun z => ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (F.isEvenlyCovered z).fiberHomeomorph.toEquiv]
  show Nat.card {t : ℂ | t ^ 2 = 1} = 2
  rw [setOf_sq_eq_one, Nat.card_coe_set_eq, ncard_pair]
  norm_num

end LZeroChartFamily

end FurtherTheory.LagrangianFloer

end
