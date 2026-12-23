/-
A turned coupon does not join two cylinders.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.BeadedComposite
import Canon.Lemmas.FurtherTheory.GraphHQFT.WoundCoupon

/-!
# A turned coupon joins no cylinders

Two cylinders over a surface with one marked point, each with one vertical arc, are the halves of
the cylinder with two vertical arcs and a coupon between them, one half of which is turned a full
turn about its middle line.  But this coupon does not join them, as its framing is not that of the
arcs.

## Main definitions

* `FurtherTheory.GraphHQFT.lowerWound`, `FurtherTheory.GraphHQFT.upperWound`: both halves.

## Main results

* `FurtherTheory.GraphHQFT.isEmpty_junction_wound`: the turned coupon joins no cylinders.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

open DefectTQFT.SurfaceModel (toProd_sub cylGluing sub)

variable {M : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2} {i : ℝ × ℝ → M.M}
  (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i))
  (h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism)
  (top : Bool) {X : Type*} [TopologicalSpace X] {x : X} {G A : Type} [CommGroup G] [CommGroup A]
  (φ : FundamentalGroup.Concat X x ≃* G) (a : A) (f : C(M.M, X)) (hf : ∀ m ∈ M.basepoints, f m = x)

/-- The cylinder with one arc is the lower half of the cylinder with a turned coupon. -/
def lowerWound (s : ℚˣ) (c : ℚ) :
    (strandLine φ a (isThick_core hi) (core_notMem h) f hf).Part (woundLine hi h top φ a f hf c)
      ⟨_, rfl⟩ (cylGluing _ M).j₀ where
  isClosedEmbedding := (cylGluing _ M).isClosedEmbedding₀
  contMDiff := (cylGluing _ M).contMDiff₀
  isPreserving := (cylGluing _ M).isPreserving₀
  keepsBoundary := keepsBoundary_gluing₀ (cylGluing _ M)
  mapsTo_points := mapsTo_empty _ _
  map := ⟨_, rfl⟩
  arc _ := (0 : Fin 2)
  coupon c := c.elim0
  isPart := ⟨fun c => c.elim0, fun c => c.elim0,
    fun _ _ hp => (seam_arc_false (isThick_core hi) (core_notMem h) hp).imp
      fun _ => And.imp_right <| And.imp_right <| Or.imp_right fun h => ⟨true,
        upright_mem_boundary _, sub_upright_mem (.inl rfl) (by norm_num [level]), h⟩,
    fun w _ hw => congrArg f
      ((congrArg (fun w => (pair (M := M) w).2) hw).trans (toProd_sub _ M 0 (.inl rfl) w.1).2)⟩
  colourIso _ _ _ _ _ _ _ := PointedSkel.scalarIso rfl s
  colourIso_detour := by
    intros
    ext
    exact PointedSkel.hom_ext (show (s : ℚ) = 1 * (s * 1) by ring)
  colourIso_detour' := by
    intros
    ext
    exact PointedSkel.hom_ext (show (s : ℚ) = s * (1 * 1) by ring)
  hom_eq := fun {_ _ c} => c.elim0

/-- The cylinder with one arc is the upper half of the cylinder with a turned coupon. -/
def upperWound (s : ℚˣ) (c : ℚ) :
    (strandLine φ a (isThick_core hi) (core_notMem h) f hf).Part (woundLine hi h top φ a f hf c)
      ⟨_, rfl⟩ (cylGluing _ M).j₁ where
  isClosedEmbedding := (cylGluing _ M).isClosedEmbedding₁
  contMDiff := (cylGluing _ M).contMDiff₁
  isPreserving := (cylGluing _ M).isPreserving₁
  keepsBoundary := keepsBoundary_gluing₁ (cylGluing _ M)
  mapsTo_points := mapsTo_empty _ _
  map := ⟨_, rfl⟩
  arc _ := (1 : Fin 2)
  coupon c := c.elim0
  isPart := ⟨fun c => c.elim0, fun c => c.elim0,
    fun _ _ hp => (seam_arc_true (isThick_core hi) (core_notMem h) hp).imp
      fun _ => And.imp_right <| And.imp_right <| Or.imp_right fun h => ⟨false,
        upright_mem_boundary _, sub_upright_mem (.inr rfl) (by norm_num [level]), h⟩,
    fun w _ hw => congrArg f ((congrArg (fun w => (pair (M := M) w).2) hw).trans
      (toProd_sub _ M (1 / 2) (.inr rfl) w.1).2)⟩
  colourIso _ _ _ _ _ _ _ := PointedSkel.scalarIso rfl s
  colourIso_detour := by
    intros
    ext
    exact PointedSkel.hom_ext (show (s : ℚ) = 1 * (s * 1) by ring)
  colourIso_detour' := by
    intros
    ext
    exact PointedSkel.hom_ext (show (s : ℚ) = s * (1 * 1) by ring)
  hom_eq := fun {_ _ c} => c.elim0

variable {φ a f hf}

/-- **A turned coupon joins no cylinders.**  The halves of the cylinder with a coupon, one half of
which is turned a full turn about its middle line, are not joined by it. -/
theorem isEmpty_junction_wound {s u : ℚˣ} {c : ℚ} {g : (woundLine hi h top φ a f hf c).mapClass.Rep}
    (F₀ : (strandLine φ a (isThick_core hi) (core_notMem h) f hf).Part
      (woundLine hi h top φ a f hf c) g (cylGluing _ M).j₀)
    (F₁ : (strandLine φ a (isThick_core hi) (core_notMem h) f hf).Part
      (woundLine hi h top φ a f hf c) g (cylGluing _ M).j₁)
    (b : (pin (isThick_core hi) (core_notMem h) φ a f hf).marks) :
    IsEmpty (ColouredCobordism.Junction (Q := woundLine hi h top φ a f hf c)
      (strand (isThick_core hi) (core_notMem h) φ a f hf s)
      (strand (isThick_core hi) (core_notMem h) φ a f hf u) (cylGluing _ M) F₀ F₁ b) := by
  refine ⟨fun J => ?_⟩
  have hc z := woundSeam_coupon_halfway hi h top z
  have hu : halfway top ∈ Ioo (0 : ℝ) 1 := by cases top <;> norm_num [halfway, level]
  obtain ⟨D, hD, h'⟩ := (isThick_core hi).exists_hasMFDerivAt
    (t := 5 / 12 + 1 / 6 * halfway top) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have key {c t' : ℝ} (hc' : c = 0 ∨ c = 1 / 2) (ht' : t' ∈ Icc (0 : ℝ) 1) :
      let d (z : ℝ) : M.cylinderCobordism.toCobordism.W :=
        sub PUnit.unit M c (1 / 2) (upright M (third (core i)) (1 / 2, t', z))
      (woundSeam hi h top).coupon (0 : Fin 1) (1 / 2, halfway top, 0) = d 0 →
        ¬ SameRay ℝ (velocity fun z => (woundSeam hi h top).coupon (0 : Fin 1)
          (1 / 2, halfway top, z)) (velocity d) := by
    intro d h₀ hr
    have hd z := sub_slice (M := M) hc' ht' rfl (third (core i) (1 / 2, z))
    have ht := congrArg (fun w => (pair (M := M) w).1) ((hc 0).symm.trans (h₀.trans (hd 0)))
    have hd z := (hd z).trans (congrArg₂ M.slice ht.symm (third_half z))
    have hn : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ => -z) 0 (-.id ℝ ℝ) :=
      (hasFDerivAt_id (0 : ℝ)).neg.hasMFDerivAt
    have hv := HasMFDerivAt.comp (0 : ℝ) (neg_zero (G := ℝ) ▸ h') hn
    have v₀ := (congrArg velocity (funext hc)).trans (congrArg (· 1) hv.mfderiv)
    have v₁ := (congrArg velocity (funext hd)).trans (congrArg (· 1) h'.mfderiv)
    have hr : SameRay ℝ (D 1) (D (-1)) := (v₁ ▸ v₀ ▸ hr).symm
    exact hD (eq_zero_of_sameRay_self_neg (R := ℝ) (map_neg D 1 ▸ hr))
  cases top
  · obtain ⟨t', ht', h₀, hr⟩ := J.bottom_eq (halfway false) (by norm_num [halfway, level])
    exact key (.inl rfl) ht' h₀ hr
  · obtain ⟨t', ht', h₀, hr⟩ := J.top_eq (halfway true) (by norm_num [halfway, level])
    exact key (.inr rfl) ht' h₀ hr

end FurtherTheory.GraphHQFT
