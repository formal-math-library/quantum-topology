/-
Static necks which go round the three changes of the example.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.TimeMap
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckParity
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusFloerSlice
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TripleStep

/-!
# Static necks in the example

A neck in the cylinder over the slice of the example goes round the three changes, so it is found in
the example.  The outside of the neck does not see the changes, and its parity is even.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleStep.exists_isLevelNeck`
-/

open scoped Manifold ContDiff Quaternion
open Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open GaugeAnalysis.CubePages SingularInstanton
open InstantonKnot.Join (earlyEnd)
open SingularCube Orbifold OrbifoldSpace Bordism SliceType

instance : Nontrivial torusFloer.homology := by
  have h1 : torusFloer.boundary = 0 := AddMonoidHom.ext fun c => Finsupp.ext fun y =>
    (ofMatrix_apply _ c y).trans (Finset.sum_eq_zero fun x _ => by
      rw [differential_torusFloer]
      exact mul_zero _)
  obtain ⟨s⟩ : Nonempty torusFloer.Generator := inferInstance
  refine ⟨classOf torusFloer.boundary ⟨.single s 1, DFunLike.congr_fun h1 _⟩, 0, fun h => ?_⟩
  obtain ⟨y, hy⟩ := classOf_eq_zero_iff.1 h
  exact Finsupp.single_ne_zero.2 one_ne_zero (hy.symm.trans (DFunLike.congr_fun h1 y))

variable {Q : SaddleEquations} {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
  {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
  {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)} {K : FloerSlice}
  {c : OpenPartialHomeomorph (ℝ × K.Space) (ℝ × torusFloer.Space)}
  {n : ℝ × K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × torusFloer.Space → ℝ} {β δ μ : ℝ}

/-- The cylinder is found in the example off the changes. -/
private theorem IsTripleStep.exists_agreesAlong_add (hG : IsTripleStep Q B S τ G j) (μ : ℝ) :
    ∃ k : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D),
      k.source = {p | p.1 + μ ∈ Icc (τ 2) (τ 0 + 1) → p.2 ∉ B '' closedBall 0 1} ∧
      (∀ p, k p = (p.1 + μ, p.2)) ∧
      torusSlice.bundle.cylinder.AgreesAlong G.toMetricBundle k := by
  obtain ⟨i, hi, hiv, hiA⟩ := torusSlice.bundle.toMetricBundle.exists_agreesAlong_time
    (u := fun q => q.1 + μ) (contMDiff_fst.add contMDiff_const) fun q => by simp
  refine ⟨i.trans j, ?_, fun p => ?_, hiA.trans ⟨hG.isIdentification.toIsIdentification.isPositive,
    hG.isIdentification.isCovered⟩⟩
  · ext p
    have h1 : i p ∈ j.source ↔ (p.1 + μ ∈ Icc (τ 2) (τ 0 + 1) → p.2 ∉ B '' closedBall 0 1) := by
      rw [hiv, hG.source_eq]
      rfl
    exact ⟨fun hp => h1.1 hp.2, fun hp => ⟨hi.ge trivial, h1.2 hp⟩⟩
  · exact (hG.apply_eq _).trans (hiv p)

/-- **A static neck in the example** which goes round the changes.  Its outside is even. -/
theorem IsTripleStep.exists_isLevelNeck (hG : IsTripleStep Q B S τ G j)
    (h : IsInnerNeck torusFloer K c n f β δ) (hK : K.IsEven)
    (hf : ∀ t ∈ Icc (τ 2) (τ 0 + 1), ∀ y ∈ B '' closedBall 0 1, f (t - μ, y) ≤ -1) :
    ∃ d : OpenPartialHomeomorph (ℝ × K.Space) (ConeManifold D),
      IsLevelNeck G K d n (fun x => f (x.1 - μ, x.2)) ∧ ∀ {b : ℝ}, β + |μ| ≤ b →
        ∀ {Z : Bordism (Sum.elim (fun _ : Unit => torusFloer) fun _ : Unit => K)
          (Sum.elim (fun _ : Unit => torusFloer) noSlice)} {a V},
          Z.IsPart G (univ ∩ {x | 0 < f (x.1 - μ, x.2)})
            (Sum.rec (fun _ p => (p.1 - b, p.2)) fun _ => earlyEnd d)
            (Sum.rec (fun _ p => (p.1 + b, p.2)) fun k => k.elim)
            (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ p => n ((1 - p.1)⁻¹, p.2))
            (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun k => k.elim) a V → Z.HasParity 0 := by
  obtain ⟨k, hk, hkv, hkA⟩ := hG.exists_agreesAlong_add μ
  have hks (p : ℝ × torusSlice.Slice) (hp : -1 < f p) : p ∈ k.source := by
    rw [hk]
    intro h1 h2
    have h3 := hf _ h1 _ h2
    rw [add_sub_cancel_right] at h3
    exact hp.not_ge h3
  have hfk (x : ℝ × CircleSphere) : f ((k x).1 - μ, (k x).2) = f x :=
    (congrArg (fun y : ℝ × CircleSphere => f (y.1 - μ, y.2)) (hkv x)).trans
      (congrArg f (Prod.ext (add_sub_cancel_right _ _) rfl))
  have h1 : IsLevelNeck torusFloer.bundle.cylinder K c n f :=
    ⟨h.isMark, h.source_eq, h.continuous, h.apply_neck, h.mem_target⟩
  have hfc : Continuous fun x : ConeManifold D => f (x.1 - μ, x.2) :=
    h.continuous.comp (f := fun x : ℝ × CircleSphere => (x.1 - μ, x.2)) (by fun_prop)
  have h2 := h1.trans (F' := G) (j := k) hkA.isPositive (fun _ _ _ => rfl) hkA.isCovered
    (fun x hx => hks x (h1.mem_Ioo hx).1) hfc (fun x _ => ?_) fun y hy => ?_
  · refine ⟨_, h2, fun {b} hb {Z a V} hZ => ?_⟩
    have hkt (x : ℝ × CircleSphere) (hx : -1 < f (x.1 - μ, x.2)) :
        x ∈ k.target ∧ k.symm x = (x.1 - μ, x.2) := by
      have h3 := hks _ hx
      have h4 : k (x.1 - μ, x.2) = x := (hkv _).trans (Prod.ext (sub_add_cancel _ _) rfl)
      exact ⟨h4 ▸ k.map_source h3, (congrArg k.symm h4.symm).trans (k.left_inv h3)⟩
    have h3 := hZ.trans hkA.symm.isPositive (S := fun _ => .refl ℝ ℍ[ℝ]) (fun _ _ _ => rfl)
      hkA.symm.isCovered fun x hx => (hkt x (by linarith [show 0 < f (x.1 - μ, x.2) from hx.2])).1
    have h4 : k.symm '' (univ ∩ {x | 0 < f (x.1 - μ, x.2)}) = {x | 0 < f x} := by
      refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx => ?_
      · have h4 : 0 < f (x.1 - μ, x.2) := hx.2
        exact h4.trans_eq (congrArg f (hkt x (by linarith)).2.symm)
      · have h4 : 0 < f x := hx
        exact ⟨k x, ⟨trivial, h4.trans_eq (hfk x).symm⟩, k.left_inv (hks x (by linarith))⟩
    have hend {s t : ℝ} {y : CircleSphere} (ht : β ≤ t - μ ∨ t - μ ≤ -β) (hs : t - μ = s) :
        k.symm (t, y) = (s, y) := by
      have h5 := h.one_le (le_abs'.2 ht.symm) y
      exact (hkt (t, y) (by linarith)).2.trans (Prod.ext hs rfl)
    have hearly (p : ℝ × K.Space) (hp : p.1 < -1) :
        k.symm (earlyEnd (c.trans k) p) = earlyEnd c p := by
      have h5 : (1 - p.1)⁻¹ ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [inv_pos.2 (by linarith : 0 < 1 - p.1)],
          inv_lt_one_of_one_lt₀ (by linarith)⟩
      exact k.left_inv (hks _ ((h1.apply_neck _ _ h5).symm ▸ h5.1))
    rw [h4] at h3
    have h5 := h3.of_eqOn (g := Sum.rec (fun _ p => (p.1 - (b + μ), p.2)) fun _ => earlyEnd c)
      (g' := Sum.rec (fun _ p => (p.1 + (b - μ), p.2)) fun k => k.elim)
      (l := Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ p => n ((1 - p.1)⁻¹, p.2))
      (l' := Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun k => k.elim)
      (Sum.rec (fun _ p hp => hend (t := p.1 - b) (.inr (by linarith [neg_abs_le μ])) (by ring))
        fun _ => hearly)
      (Sum.rec (fun _ p hp => hend (t := p.1 + b) (.inl (by linarith [le_abs_self μ])) (by ring))
        fun k => k.elim) (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)
      (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim)
    exact h.hasParity hK (h.isOuter_of_le (b := b + μ) (b' := b - μ) (by linarith [neg_abs_le μ])
      (by linarith [le_abs_self μ]) ⟨_, _, h5⟩)
  · exact hfk x
  · exact ⟨(y.1 - μ, y.2), h1.mem_target _ hy, (hkv _).trans (Prod.ext (sub_add_cancel _ _) rfl)⟩

end FurtherProofs.SkeinTriangle
