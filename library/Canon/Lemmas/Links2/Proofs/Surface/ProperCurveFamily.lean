import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.CurveFamilies
import Canon.Skein.MultiCurve.DehnThurston

/-!
# Proper families of curves and simple curve systems

`Canon.MarkedSurface.IsProperCurveFamily` is about smooth curves in a marked surface without its
marked points: disjoint embedded loops and arcs, the arcs with their ends on the boundary and
transverse to it. `SimpleCurveSystem` is the topological notion: disjoint embedded loops and arcs,
the arcs with their ends on boundary components that carry a marked point. A finite family of smooth
immersed curves, transverse to the boundary at the ends, is proper exactly when its curves are the
components of a simple curve system.

## Main result

* `Published2.Links.ProperCurveFamily.isProperCurveFamily_iff`: the smooth case of simple curve
  systems is that of proper families.
-/

open Set Function Canon Canon.MarkedSurface
open scoped Manifold ContDiff

namespace Published2.Links.ProperCurveFamily

variable {S : MarkedSurface} {ι : Type*} {a : ι → Bool} {γ : ι → ℝ → S.punctured}

/-- A point of the surface without its marked points is a boundary point of it exactly when it is
one of the whole surface. -/
theorem isBoundaryPoint_punctured_iff {x : S.punctured} :
    (𝓡∂ 2).IsBoundaryPoint x ↔ (x : S.carrier) ∈ (𝓡∂ 2).boundary S.carrier :=
  (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val

/-- A parameter of a loop or an arc of a simple curve system, in terms of the kind of the curve. -/
theorem dom_eq {α β : Type*} (c : α ⊕ β) : CurveDiagram.dom c = paramDomain c.isLeft := by
  cases c <;> rfl

/-- The curves of a proper family whose arcs end on boundary components with a marked point form a
simple curve system. -/
theorem exists_simpleCurveSystem [Finite ι] (h : IsProperCurveFamily a γ)
    (hends : ∀ i, a i = true → ∀ b, ∃ m ∈ S.marked,
      (γ i (endParam b) : S.carrier) ∈ connectedComponentIn ((𝓡∂ 2).boundary S.carrier) m) :
    ∃ (D : SimpleCurveSystem (𝓡∂ 2) S.carrier S.marked) (e : ι ≃ Fin D.nA ⊕ Fin D.nL),
      ∀ i, (e i).isLeft = a i ∧ ∀ t, D.path (e i) t = γ i t := by
  classical
  let eA := Finite.equivFin {i // a i = true}
  let eL := Finite.equivFin {i // ¬ a i = true}
  let e : ι ≃ Fin _ ⊕ Fin _ :=
    (Equiv.sumCompl fun i => a i = true).symm.trans (Equiv.sumCongr eA eL)
  have he : ∀ c, a (e.symm c) = c.isLeft := by
    rintro (c | c)
    · exact (eA.symm c).2
    · exact Bool.not_eq_true _ ▸ (eL.symm c).2
  have hi : ∀ i, ∀ t ∈ innerDomain (a i), (γ i t : S.carrier) ∉ (𝓡∂ 2).boundary S.carrier :=
    fun i t ht hb => (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
      (h.isInteriorPoint i t ht) (isBoundaryPoint_punctured_iff.2 hb)
  refine ⟨⟨_, _, fun c t => γ (e.symm c) t, fun c => ?_, fun j t => ?_, ?_, fun c s hs => ?_,
    fun i x hx => ?_⟩, e, fun i => ⟨?_, fun t => ?_⟩⟩
  · rw [dom_eq, ← he]
    exact (continuous_subtype_val.comp_continuousOn (h.contMDiffOn _).continuousOn)
  · exact congrArg Subtype.val (h.periodic _ (he (.inr j)) t)
  · rintro ⟨c, s⟩ ⟨d, t⟩ hs ht hst
    have hc : ∀ (c : Fin _ ⊕ Fin _) (s : ℝ),
        s ∈ Sum.elim (fun _ => Icc (0 : ℝ) 1) (fun _ => Ico (0 : ℝ) 1) c →
          s ∈ paramDomain (a (e.symm c)) := by
      rintro (c | c) s hs
      · rw [he]; exact hs
      · rw [he]; exact mem_univ s
    obtain ⟨h1, ⟨k, hk⟩, h2⟩ := h.meet _ _ s (hc c s hs) t (hc d t ht) (Subtype.ext hst)
    obtain rfl := e.symm.injective h1
    refine Prod.ext rfl ?_
    rcases c with c | c
    · exact (h2 (he (.inl c))).symm
    · have h3 : -(1 : ℝ) < k ∧ (k : ℝ) < 1 := by
        have hs' : s ∈ Ico (0 : ℝ) 1 := hs
        have ht' : t ∈ Ico (0 : ℝ) 1 := ht
        constructor <;> linarith [hs'.1, hs'.2, ht'.1, ht'.2]
      have h4 : k = 0 := by
        have h5 : -1 < k := by exact_mod_cast h3.1
        have h6 : k < 1 := by exact_mod_cast h3.2
        omega
      simp [hk, h4]
  · refine hi _ s ?_
    rcases c with c | c
    · rw [he]; exact hs
    · rw [he]; exact mem_univ s
  · have h1 := he (.inl i)
    obtain ⟨b, rfl⟩ : ∃ b, endParam b = x := by
      rcases hx with rfl | hx
      · exact ⟨false, rfl⟩
      · exact ⟨true, (mem_singleton_iff.1 hx).symm⟩
    exact ⟨⟨isBoundaryPoint_punctured_iff.1 (h.isBoundaryPoint _ h1 b), (γ _ _).2⟩,
      hends _ h1 b⟩
  · rw [← he, e.symm_apply_apply]
  · exact congrArg (fun j => (γ j t : S.carrier)) (e.symm_apply_apply i)

/-- A finite family of curves in a marked surface without its marked points, whose arcs end on
boundary components with a marked point, is proper exactly when the curves are smooth and immersed,
the arcs are transverse to the boundary at their ends, and the curves are the components of a simple
curve system of the marked surface. -/
theorem isProperCurveFamily_iff [Finite ι]
    (hends : ∀ i, a i = true → ∀ b, ∃ m ∈ S.marked,
      (γ i (endParam b) : S.carrier) ∈ connectedComponentIn ((𝓡∂ 2).boundary S.carrier) m) :
    IsProperCurveFamily a γ ↔
      ((∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ i) (paramDomain (a i))) ∧
        (∀ i, ∀ t ∈ paramDomain (a i),
          curveVelocityWithin S (a i) (fun u => (γ i u : S.carrier)) t ≠ 0) ∧
        ∀ i, a i = true → ∀ b,
          curveVelocityWithin S true (fun u => (γ i u : S.carrier)) (endParam b) 0 ≠ 0) ∧
      ∃ (D : SimpleCurveSystem (𝓡∂ 2) S.carrier S.marked) (e : ι ≃ Fin D.nA ⊕ Fin D.nL),
        ∀ i, (e i).isLeft = a i ∧ ∀ t, D.path (e i) t = γ i t := by
  refine ⟨fun h => ⟨⟨h.contMDiffOn, h.velocity_ne_zero, h.transverse⟩,
    exists_simpleCurveSystem h hends⟩, ?_⟩
  rintro ⟨⟨hs, hv, ht⟩, D, e, he⟩
  have hper : ∀ i, a i = false → Periodic (γ i) 1 := by
    intro i hi t
    refine Subtype.ext ?_
    rw [← (he i).2, ← (he i).2]
    rcases hc : e i with c | c
    · exact absurd (he i).1 (by simp [hc, hi])
    · exact D.periodic c t
  refine ⟨hs, hper, fun i t hti => ?_, fun i hi b => ?_, hv, ht, fun i j u hu t ht' hut => ?_⟩
  · rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_punctured_iff]
    rcases hc : e i with c | c
    · have hi : a i = true := (he i).1.symm.trans (by simp [hc])
      rw [← (he i).2, hc]
      exact D.notMem_boundary (.inl c) t (by rw [hi] at hti; exact hti)
    · have hi : a i = false := (he i).1.symm.trans (by simp [hc])
      have hf : γ i t = γ i (Int.fract t) := by
        rw [Int.fract, ← mul_one ((⌊t⌋ : ℤ) : ℝ)]
        exact ((hper i hi).sub_int_mul_eq _).symm
      rw [hf, ← (he i).2, hc]
      exact D.notMem_boundary (.inr c) _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  · rw [isBoundaryPoint_punctured_iff, ← (he i).2]
    rcases hc : e i with c | c
    · exact (D.end_mem c (endParam b) (by cases b <;> simp [endParam])).1.1
    · exact absurd (he i).1 (by simp [hc, hi])
  · -- the parameters of loops are taken modulo one
    have key : ∀ i, ∀ u ∈ paramDomain (a i), ∃ u' : ℝ, (∃ k : ℤ, u' = u + k) ∧
        (a i = true → u' = u) ∧ γ i u' = γ i u ∧
        u' ∈ Sum.elim (fun _ => Icc (0 : ℝ) 1) (fun _ => Ico (0 : ℝ) 1) (e i) := by
      intro i u hu
      rcases hc : e i with c | c
      · have hi : a i = true := (he i).1.symm.trans (by simp [hc])
        exact ⟨u, ⟨0, by simp⟩, fun _ => rfl, rfl, by rw [hi] at hu; exact hu⟩
      · have hi : a i = false := (he i).1.symm.trans (by simp [hc])
        refine ⟨Int.fract u, ⟨-⌊u⌋, by rw [Int.fract]; push_cast; ring⟩, by simp [hi], ?_,
          Int.fract_nonneg u, Int.fract_lt_one u⟩
        rw [Int.fract, ← mul_one ((⌊u⌋ : ℤ) : ℝ)]
        exact (hper i hi).sub_int_mul_eq _
    obtain ⟨u', ⟨k, hk⟩, hu1, hu2, hu3⟩ := key i u hu
    obtain ⟨t', ⟨l, hl⟩, ht1, ht2, ht3⟩ := key j t ht'
    have h1 := D.injective (e i, u') (e j, t') hu3 ht3 (by
      change D.path (e i) u' = D.path (e j) t'
      rw [(he i).2, (he j).2, hu2, ht2, hut])
    obtain rfl := e.injective (congrArg Prod.fst h1)
    have h2 : u' = t' := congrArg Prod.snd h1
    refine ⟨rfl, ⟨k - l, ?_⟩, fun hi => ?_⟩
    · push_cast
      linarith
    · rw [← ht1 hi, ← hu1 hi, h2]

end Published2.Links.ProperCurveFamily
