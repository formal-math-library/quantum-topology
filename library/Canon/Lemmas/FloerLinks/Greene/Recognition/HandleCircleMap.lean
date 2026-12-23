/-
Maps to the circle on a piece with a two-handle.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.Setting
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension

/-!
# Maps to the circle on a piece with a two-handle

Winding numbers of closed curves on the circle are linear in the exponents, and a map of a piece
to the circle that does not wind on the attaching curve of a two-handle extends over the handle.

## Main results

* `FloerLinks.Greene.HasWinding.zpow_mul_zpow`: linearity.
* `FloerLinks.Greene.exists_circleMap_handle`: the extension.
-/

open Metric Set Topology
open scoped Real unitInterval

noncomputable section

namespace FloerLinks.Greene

/-- Winding numbers are linear in the exponents. -/
theorem HasWinding.zpow_mul_zpow {f g : ℝ → Circle} {a b : ℤ} (hf : HasWinding f a)
    (hg : HasWinding g b) (m n : ℤ) :
    HasWinding (fun t => f t ^ m * g t ^ n) (m * a + n * b) := by
  obtain ⟨F, hFc, hF, hF2⟩ := hf
  obtain ⟨G, hGc, hG, hG2⟩ := hg
  refine ⟨fun t => m * F t + n * G t, by fun_prop, fun t => ?_, ?_⟩
  · rw [Circle.exp_add, Circle.exp_intCast_mul, Circle.exp_intCast_mul, hF, hG]
  · simp only [hF2, hG2]
    push_cast
    ring

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

/-- A map of a piece to the circle that does not wind on the middle curve of the annulus extends
over a two-handle attached along the annulus. -/
theorem exists_circleMap_handle {H : Set Y} {a : ℝ → ℝ → Y} {g : H → X}
    {d : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X} (h : IsHandleAttached H a g d)
    (φ : C(H, Circle)) (κ : C(ℝ × Icc (-1 : ℝ) 1, H)) (hκ : ∀ t x, (κ (t, x) : Y) = a t x)
    (hper : ∀ t x, κ (t + 2 * π, x) = κ (t, x))
    (hz : HasWinding (fun t => φ (κ (t, ⟨0, by norm_num⟩))) 0) :
    ∃ Φ : C(↥(range g ∪ range d), Circle), ∀ y, Φ ⟨g y, Or.inl ⟨y, rfl⟩⟩ = φ y := by
  let E : C(ℝ × Icc (-1 : ℝ) 1, Circle × Icc (-1 : ℝ) 1) :=
    ⟨Prod.map Circle.exp id, Circle.exp.continuous.prodMap continuous_id⟩
  have hq : IsQuotientMap E :=
    (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id).isQuotientMap
      (Circle.exp.continuous.prodMap continuous_id)
      (Circle.exp_surjective.prodMap Function.surjective_id)
  have hfac : Function.FactorsThrough (φ.comp κ) E := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ hp
    obtain ⟨ht, rfl⟩ := Prod.ext_iff.1 hp
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 ht
    have hP : Function.Periodic (fun s => κ (s, x)) (2 * π) := fun s => hper s x
    exact congrArg φ ((hP.int_mul m) t')
  -- the map on the round part of the handle
  obtain ⟨f, hf⟩ : ∃ f : C(Circle × Icc (-1 : ℝ) 1, Circle),
      ∀ t x, f (Circle.exp t, x) = φ (κ (t, x)) :=
    ⟨hq.lift (φ.comp κ) hfac, fun t x =>
      congrArg (fun F : C(ℝ × Icc (-1 : ℝ) 1, Circle) => F (t, x)) (hq.lift_comp (φ.comp κ) hfac)⟩
  -- a logarithm of it
  obtain ⟨l, hlc, hl, hl2⟩ := hz
  obtain ⟨ψ, hψ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero
    (f := f.comp ⟨fun v => (v, ⟨0, by norm_num⟩), by fun_prop⟩)
    (Circle.degree_eq_of_lift (F := l) hlc (fun t => by rw [hl]; exact (hf _ _).symm) (t := 0)
      (by rw [zero_add, hl2]))
  have hsx : ∀ p : I × (Circle × Icc (-1 : ℝ) 1), (p.1 : ℝ) * p.2.2 ∈ Icc (-1 : ℝ) 1 := fun p => by
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have h2 := p.2.2.2.1
    have h3 := p.2.2.2.2
    constructor <;> nlinarith
  let G : C(I × (Circle × Icc (-1 : ℝ) 1), Circle) :=
    f.comp ⟨fun p => (p.2.1, ⟨(p.1 : ℝ) * p.2.2, hsx p⟩),
      (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk (by fun_prop) _)⟩
  have hG0 : ∀ p, G (0, p) = Circle.exp ((ψ.comp ContinuousMap.fst) p) := fun p => by
    refine Eq.trans ?_ (hψ p.1)
    exact congrArg f (Prod.ext rfl (Subtype.ext (by simp)))
  set L := Circle.isCoveringMap_exp.liftHomotopy G _ hG0
  have hL : ∀ p, Circle.exp (L (1, p)) = f p := fun p => by
    refine (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G _ hG0) (1, p)).trans ?_
    exact congrArg f (Prod.ext rfl (Subtype.ext (by simp)))
  -- the map on the handle
  let e : Circle × Icc (-1 : ℝ) 1 → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 :=
    fun p => (⟨(p.1 : ℂ), mem_closedBall_zero_iff.2 p.1.norm_coe.le⟩, p.2)
  have he : IsClosedEmbedding e :=
    Continuous.isClosedEmbedding (by fun_prop) fun p p' (hpp : e p = e p') =>
      Prod.ext (Circle.ext
        (congrArg (fun q : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 => (q.1 : ℂ)) hpp))
        (congrArg (fun q : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 => q.2) hpp)
  obtain ⟨Λ, hΛ⟩ := ContinuousMap.exists_extension' he
    (⟨fun p => L (1, p), by fun_prop⟩ : C(Circle × Icc (-1 : ℝ) 1, ℝ))
  let F : C(closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1, Circle) :=
    Circle.exp.comp ⟨Λ, Λ.continuous⟩
  have hF : ∀ (t : ℝ) (x : Icc (-1 : ℝ) 1) (z : closedBall (0 : ℂ) 1),
      (z : ℂ) = Circle.exp t → F (z, x) = φ (κ (t, x)) := fun t x z hzt => by
    have hz : (z, x) = e (Circle.exp t, x) := Prod.ext (Subtype.ext hzt) rfl
    rw [← hf, ← hL, hz]
    exact congrArg Circle.exp (congrFun hΛ (Circle.exp t, x))
  -- gluing
  let P : Set X := range g ∪ range d
  let q : C(↥H ⊕ closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1, P) :=
    ⟨Sum.elim (fun y => ⟨g y, Or.inl ⟨y, rfl⟩⟩) fun z => ⟨d z, Or.inr ⟨z, rfl⟩⟩,
      (h.isClosedEmbedding_piece.continuous.subtype_mk _).sumElim
        (h.isClosedEmbedding_handle.continuous.subtype_mk _)⟩
  have hq' : IsQuotientMap q := by
    have hg : IsClosedMap fun y : H => (⟨g y, Or.inl ⟨y, rfl⟩⟩ : P) :=
      h.isClosedEmbedding_piece.isClosedMap.codRestrict _
    have hd : IsClosedMap fun z => (⟨d z, Or.inr ⟨z, rfl⟩⟩ : P) :=
      h.isClosedEmbedding_handle.isClosedMap.codRestrict _
    refine (hg.sumElim hd).isQuotientMap q.continuous ?_
    rintro ⟨x, ⟨y, rfl⟩ | ⟨z, rfl⟩⟩
    exacts [⟨Sum.inl y, rfl⟩, ⟨Sum.inr z, rfl⟩]
  have hcross : ∀ (y : H) z, g y = d z → φ y = F z := fun y z hyz => by
    obtain ⟨t, hy, hzt⟩ := h.meet y z.1 z.2 hyz
    rw [show z = (z.1, z.2) from rfl, hF t z.2 z.1 hzt, show y = κ (t, z.2) from
      Subtype.ext (hy.trans (hκ t z.2).symm)]
  have hfac' : Function.FactorsThrough (Sum.elim φ F) q := by
    rintro (y | z) (y' | z') hxy
    · exact congrArg φ (h.isClosedEmbedding_piece.injective (congrArg Subtype.val hxy))
    · exact hcross y z' (congrArg Subtype.val hxy)
    · exact (hcross y' z (congrArg Subtype.val hxy).symm).symm
    · exact congrArg F (h.isClosedEmbedding_handle.injective (congrArg Subtype.val hxy))
  refine ⟨hq'.lift ⟨Sum.elim φ F, φ.continuous.sumElim F.continuous⟩ hfac', fun y => ?_⟩
  exact congrArg (fun T : C(↥H ⊕ closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1, Circle) => T (Sum.inl y))
    (hq'.lift_comp ⟨Sum.elim φ F, φ.continuous.sumElim F.continuous⟩ hfac')

end FloerLinks.Greene

end
