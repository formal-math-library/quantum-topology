/-
Triple events of plane curves and of the shadows of space curves.
-/
import Canon.Lemmas.GaussDiagram.Long.Isotopy
import Canon.Lemmas.GaussDiagram.Long.Triple
import Canon.Lemmas.Links.Proofs.PlaneCurve.Window
import Canon.Published.PlaneCurve.Events

/-!
# Triple events

`Published.PlaneCurve.IsTripleEvent` is about a family of plane curves on the real line, and
`LongLine.IsTripleEvent` about the part over an interval `[a, b]` of a family of space curves, seen
from above, with the three branches listed from the top to the bottom.  They are the same event.

* `Published.Links.TripleEvent.isTripleEvent_iff`: the event over `[a, b]` with its three branches.
* `Published.Links.TripleEvent.isTripleEvent_comp_iff`: the same for some three branches.
* `Published.Links.TripleEvent.exists_forall_isTripleEvent_iff`: the events of long knots.
-/

open Set LongLine
open Published.Links.PlaneCurve (IsWindow isWindow_id linearIndependent_iff_planeDet_ne_zero
  linearIndependent_smul_smul_iff)
open scoped ContDiff

namespace Published.Links.TripleEvent

/-- Three branches of a family of plane curves, two of them transversal, form a nondegenerate triple
point exactly if no moving point remains on all of them to first order. -/
theorem injective_fderiv_iff {c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2) {e t₁ t₂ t₃ : ℝ}
    (h₁₂ : LinearIndependent ℝ ![deriv (c e) t₁, deriv (c e) t₂]) (h₃ : deriv (c e) t₃ ≠ 0) :
    Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
        (c x.1 x.2.1 - c x.1 x.2.2.1, c x.1 x.2.2.1 - c x.1 x.2.2.2)) (e, t₁, t₂, t₃)) ↔
      ¬ ∃ w, ∀ t ∈ ({t₁, t₂, t₃} : Set ℝ),
        w - deriv (fun u => c u t) e ∈ Submodule.span ℝ {deriv (c e) t} := by
  have hD (t τ σ : ℝ) : fderiv ℝ (Function.uncurry c) (e, t) (τ, σ) =
      τ • deriv (fun u => c u t) e + σ • deriv (c e) t := by
    have h := (hc.differentiable (by simp) (e, t)).hasFDerivAt
    have h1 : HasDerivAt (fun u : ℝ => (u, t)) ((1 : ℝ), (0 : ℝ)) e :=
      (hasDerivAt_id e).prodMk (hasDerivAt_const e t)
    have h2 : deriv (fun u => c u t) e = fderiv ℝ (Function.uncurry c) (e, t) (1, 0) := by
      exact (h.comp_hasDerivAt e h1).deriv
    rw [Reidemeister.Smooth.deriv_eq_fderiv_uncurry hc, h2, ← map_smul, ← map_smul, ← map_add]
    simp
  rw [injective_iff_map_eq_zero]
  simp only [Reidemeister.Smooth.fderiv_tripleSystem_apply hc hc hc, hD, Prod.forall,
    Prod.mk_eq_zero, sub_eq_zero, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Submodule.mem_span_singleton]
  constructor
  · rintro h ⟨w, ⟨σ₁, h1⟩, ⟨σ₂, h2⟩, σ₃, h3⟩
    have := h 1 σ₁ σ₂ σ₃ (by rw [h1, h2, h3]; simp)
    simp at this
  · rintro h τ σ₁ σ₂ σ₃ ⟨e₁, e₂⟩
    by_cases hτ : τ = 0
    · subst hτ
      simp only [zero_smul, zero_add] at e₁ e₂
      obtain ⟨rfl, h2⟩ := LinearIndependent.pair_iff.1 h₁₂ σ₁ (-σ₂)
        (by rw [e₁, neg_smul, add_neg_cancel])
      obtain rfl := neg_eq_zero.1 h2
      rw [zero_smul, eq_comm, smul_eq_zero, or_iff_left h₃] at e₂
      exact ⟨rfl, rfl, rfl, e₂⟩
    · refine absurd ⟨τ⁻¹ • (τ • deriv (fun u => c u t₁) e + σ₁ • deriv (c e) t₁), ⟨τ⁻¹ * σ₁, ?_⟩,
        ⟨τ⁻¹ * σ₂, ?_⟩, τ⁻¹ * σ₃, ?_⟩ h
      · rw [smul_add, inv_smul_smul₀ hτ, mul_smul, add_sub_cancel_left]
      · rw [e₁, smul_add, inv_smul_smul₀ hτ, mul_smul, add_sub_cancel_left]
      · rw [e₁, e₂, smul_add, inv_smul_smul₀ hτ, mul_smul, add_sub_cancel_left]

variable {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {a b e : ℝ} {φ : ℝ → ℝ}

/-- Let the space curve of the time `e` have no self-intersections on `[a, b]`, and let `φ`
parametrise an open interval around `[a, b]` on which its shadow has no further double points and
singular points.  The family has a `LongLine.IsTripleEvent` on `[a, b]` with the branches `t₁`,
`t₂`, `t₃` exactly if these lie over one point, from the top to the bottom, and the shadow on the
open interval has a `Published.PlaneCurve.IsTripleEvent`. -/
theorem isTripleEvent_iff (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (hinj : InjOn (F e) (Icc a b)) (hφ : IsWindow F a b e φ) {t₁ t₂ t₃ : ℝ} :
    IsTripleEvent F a b e t₁ t₂ t₃ ↔ crossAt F a b e t₁ t₂ ∧ crossAt F a b e t₂ t₃ ∧
      PlaneCurve.IsTripleEvent (fun u x => shadow F u (φ x)) e := by
  have hsh := contDiff_shadow hF
  have hd (x : ℝ) := hφ.deriv_comp hF e x
  have htr (x y : ℝ) : LinearIndependent ℝ ![deriv (fun x => shadow F e (φ x)) x,
      deriv (fun x => shadow F e (φ x)) y] ↔
        LinearIndependent ℝ ![deriv (shadow F e) (φ x), deriv (shadow F e) (φ y)] := by
    rw [hd, hd, linearIndependent_smul_smul_iff (hφ.deriv_pos x).ne' (hφ.deriv_pos y).ne']
  have hsp (x : ℝ) : Submodule.span ℝ {deriv (fun x => shadow F e (φ x)) x} =
      Submodule.span ℝ {deriv (shadow F e) (φ x)} := by
    rw [hd, Submodule.span_singleton_smul_eq (hφ.deriv_pos x).ne'.isUnit]
  have hcr (x y : ℝ) (hne : x ≠ y) (h : shadow F e (φ x) = shadow F e (φ y)) :
      φ x ∈ Icc a b ∧ φ y ∈ Icc a b :=
    (hφ.mem_Ioo hne h).imp (Ioo_subset_Icc_self ·) (Ioo_subset_Icc_self ·)
  constructor
  · intro h
    have h₁₂ := h.isCrossing₁₂
    have h₂₃ := h.isCrossing₂₃
    have hli (s t : ℝ) (hc : crossAt F a b e s t) :
        LinearIndependent ℝ ![deriv (shadow F e) s, deriv (shadow F e) t] :=
      linearIndependent_iff_planeDet_ne_zero.2 (h.transversal s t hc)
    obtain ⟨x₁, rfl⟩ := hφ.exists_eq h₁₂.1
    obtain ⟨x₂, rfl⟩ := hφ.exists_eq h₁₂.2.1
    obtain ⟨x₃, rfl⟩ := hφ.exists_eq h₂₃.2.1
    refine ⟨h₁₂, h₂₃, hφ.contDiff_comp hF, fun x h0 => ?_, fun x y hne heq => ?_,
      shadow F e (φ x₁), ?_, fun x y z h1 h2 => ?_, ?_⟩
    · rw [hd, smul_eq_zero, or_iff_right (hφ.deriv_pos x).ne'] at h0
      exact h.deriv_ne_zero _ (Ioo_subset_Icc_self (hφ.mem_Ioo_of_deriv_eq_zero h0)) h0
    · rw [htr]
      obtain ⟨hx, hy⟩ := hcr x y hne heq
      rcases h.crossAt_or hx hy (hφ.injective.ne hne) heq with hc | hc
      · exact hli _ _ hc
      · exact LinearIndependent.pair_symm_iff.1 (hli _ _ hc)
    · have h₁₃ : F e (φ x₃) 2 < F e (φ x₁) 2 := h₂₃.2.2.2.trans h₁₂.2.2.2
      refine Set.ncard_eq_three.2 ⟨x₁, x₂, x₃, fun h' => h₁₂.ne (congrArg φ h'),
        fun h' => h₁₃.ne (by rw [h']), fun h' => h₂₃.ne (congrArg φ h'), ?_⟩
      ext x
      refine ⟨fun hx => ?_, ?_⟩
      · by_cases hx₁ : x = x₁
        · exact Or.inl hx₁
        · exact (h.eq_of_image _ (hcr x x₁ hx₁ hx).1 hx).imp (hφ.injective ·)
            (Or.imp (hφ.injective ·) (hφ.injective ·))
      · rintro (rfl | rfl | rfl)
        exacts [rfl, h₁₂.2.2.1.symm, (h₁₂.2.2.1.trans h₂₃.2.2.1).symm]
    · by_contra! hne
      obtain ⟨hx, hy⟩ := hcr x y hne.1 h1
      exact hne.2.2.2 (h.image_of_triple _ hx _ hy _ (hcr y z hne.2.1 h2).2 h1 h2
        (hφ.injective.ne hne.1) (hφ.injective.ne hne.2.1) (hφ.injective.ne hne.2.2.1))
    · rintro ⟨w, hw⟩
      refine (injective_fderiv_iff hsh (hli _ _ h₁₂) (h.deriv_ne_zero _ h₂₃.2.1)).1
        h.injective_fderiv ⟨w, ?_⟩
      rintro t (rfl | rfl | rfl) <;> rw [← hsp]
      exacts [hw _ rfl, hw _ h₁₂.2.2.1.symm, hw _ (h₁₂.2.2.1.trans h₂₃.2.2.1).symm]
  · rintro ⟨h₁₂, h₂₃, -, himm, htrans, p, hcard, htriple, hw⟩
    obtain ⟨x₁, rfl⟩ := hφ.exists_eq h₁₂.1
    obtain ⟨x₂, rfl⟩ := hφ.exists_eq h₁₂.2.1
    obtain ⟨x₃, rfl⟩ := hφ.exists_eq h₂₃.2.1
    have h₁₃ : F e (φ x₃) 2 < F e (φ x₁) 2 := h₂₃.2.2.2.trans h₁₂.2.2.2
    have n₁₂ : x₁ ≠ x₂ := fun h' => h₁₂.ne (congrArg φ h')
    have n₂₃ : x₂ ≠ x₃ := fun h' => h₂₃.ne (congrArg φ h')
    have n₁₃ : x₁ ≠ x₃ := fun h' => h₁₃.ne (by rw [h'])
    obtain rfl : shadow F e (φ x₁) = p := by
      rcases htriple x₁ x₂ x₃ h₁₂.2.2.1 h₂₃.2.2.1 with h | h | h | h
      exacts [absurd h n₁₂, absurd h n₂₃, absurd h n₁₃, h]
    have hpre : {x₁, x₂, x₃} = (fun x => shadow F e (φ x)) ⁻¹' {shadow F e (φ x₁)} := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_of_ncard_ne_zero (by simp [hcard]))
      · rintro x (rfl | rfl | rfl)
        exacts [rfl, h₁₂.2.2.1.symm, (h₁₂.2.2.1.trans h₂₃.2.2.1).symm]
      · rw [hcard, Set.ncard_eq_three.2 ⟨x₁, x₂, x₃, n₁₂, n₁₃, n₂₃, rfl⟩]
    have hli (s t : ℝ) (hc : crossAt F a b e s t) :
        LinearIndependent ℝ ![deriv (shadow F e) s, deriv (shadow F e) t] := by
      obtain ⟨x, rfl⟩ := hφ.exists_eq hc.1
      obtain ⟨y, rfl⟩ := hφ.exists_eq hc.2.1
      exact (htr x y).1 (htrans x y (fun h => hc.ne (congrArg φ h)) hc.2.2.1)
    have himm' (t : ℝ) (ht : t ∈ Icc a b) (h0 : deriv (shadow F e) t = 0) : False := by
      obtain ⟨x, rfl⟩ := hφ.exists_eq ht
      exact himm x (by rw [hd, h0, smul_zero])
    refine ⟨⟨hinj, fun s hs t ht h0 => ?_⟩, h₁₂, h₂₃,
      (injective_fderiv_iff hsh (hli _ _ h₁₂) (himm' _ h₂₃.2.1)).2 ?_, himm',
      fun s t hc => linearIndependent_iff_planeDet_ne_zero.1 (hli s t hc), fun s hs heq => ?_,
      fun s hs t ht r hr h1 h2 hst htr hsr => ?_⟩
    · obtain ⟨x, rfl⟩ := hφ.exists_eq hs
      obtain ⟨y, rfl⟩ := hφ.exists_eq ht
      exact hφ.interior x y h0
    · rintro ⟨w, hw'⟩
      refine hw ⟨w, fun x hx => ?_⟩
      rw [hsp]
      have hx' : x ∈ ({x₁, x₂, x₃} : Set ℝ) := hpre ▸ hx
      rcases hx' with rfl | rfl | rfl
      exacts [hw' _ (by simp), hw' _ (by simp), hw' _ (by simp)]
    · obtain ⟨x, rfl⟩ := hφ.exists_eq hs
      have hx' : x ∈ ({x₁, x₂, x₃} : Set ℝ) := hpre ▸ heq
      rcases hx' with rfl | rfl | rfl <;> simp
    · obtain ⟨x, rfl⟩ := hφ.exists_eq hs
      obtain ⟨y, rfl⟩ := hφ.exists_eq ht
      obtain ⟨z, rfl⟩ := hφ.exists_eq hr
      rcases htriple x y z h1 h2 with h | h | h | h
      exacts [absurd (congrArg φ h) hst, absurd (congrArg φ h) htr, absurd (congrArg φ h) hsr, h]

/-- Let the space curve of the time `e` have no self-intersections on `[a, b]`, and let `φ`
parametrise an open interval around `[a, b]` on which its shadow has no further double points and
singular points.  The shadow on this interval has a `Published.PlaneCurve.IsTripleEvent` exactly if
the family has a `LongLine.IsTripleEvent` on `[a, b]`. -/
theorem isTripleEvent_comp_iff (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (hinj : InjOn (F e) (Icc a b)) (hφ : IsWindow F a b e φ) :
    PlaneCurve.IsTripleEvent (fun u x => shadow F u (φ x)) e ↔
      ∃ t₁ t₂ t₃, IsTripleEvent F a b e t₁ t₂ t₃ := by
  refine ⟨fun h => ?_, fun ⟨t₁, t₂, t₃, h⟩ => ((isTripleEvent_iff hF hinj hφ).1 h).2.2⟩
  obtain ⟨-, -, -, p, hcard, -, -⟩ := id h
  obtain ⟨x, y, z, hxy, hxz, hyz, hpre⟩ := Set.ncard_eq_three.1 hcard
  have hx : shadow F e (φ x) = p := hpre.symm.subset (by simp)
  have hy : shadow F e (φ y) = p := hpre.symm.subset (by simp)
  have hz : shadow F e (φ z) = p := hpre.symm.subset (by simp)
  have hcr (x y : ℝ) (hne : x ≠ y) (h : shadow F e (φ x) = shadow F e (φ y)) :
      crossAt F a b e (φ x) (φ y) ∨ crossAt F a b e (φ y) (φ x) := by
    obtain ⟨h1, h2⟩ := hφ.mem_Ioo hne h
    have h1' := Ioo_subset_Icc_self h1
    have h2' := Ioo_subset_Icc_self h2
    rcases lt_trichotomy (F e (φ y) 2) (F e (φ x) 2) with h3 | h3 | h3
    · exact Or.inl ⟨h1', h2', h, h3⟩
    · exact absurd (hφ.injective (hinj h1' h2'
        (Diagram.eq_of_vertProj_eq_of_apply_two_eq h h3.symm))) hne
    · exact Or.inr ⟨h2', h1', h.symm, h3⟩
  obtain ⟨t₁, t₂, t₃, h₁₂, h₂₃⟩ :
      ∃ t₁ t₂ t₃, crossAt F a b e t₁ t₂ ∧ crossAt F a b e t₂ t₃ := by
    rcases hcr x y hxy (hx.trans hy.symm) with h1 | h1 <;>
      rcases hcr y z hyz (hy.trans hz.symm) with h2 | h2 <;>
      rcases hcr x z hxz (hx.trans hz.symm) with h3 | h3
    exacts [⟨_, _, _, h1, h2⟩, ⟨_, _, _, h1, h2⟩, ⟨_, _, _, h3, h2⟩, ⟨_, _, _, h3, h1⟩,
      ⟨_, _, _, h1, h3⟩, ⟨_, _, _, h2, h3⟩, ⟨_, _, _, h2, h1⟩, ⟨_, _, _, h2, h1⟩]
  exact ⟨t₁, t₂, t₃, (isTripleEvent_iff hF hinj hφ).2 ⟨h₁₂, h₂₃, h⟩⟩

/-- **Triple events of long knots.** For an isotopy of long knots there is an interval of parameters
such that, at every time of the isotopy, the projections have a
`Published.PlaneCurve.IsTripleEvent` exactly if the knots have a `LongLine.IsTripleEvent` on this
interval. -/
theorem exists_forall_isTripleEvent_iff {F : ℝ → Knot.LongKnot}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) {R : ℝ}
    (hR : ∀ u t, R ≤ |t| → F u t = Knot.LongKnot.line t) :
    ∃ M : ℝ, ∀ e ∈ Icc (0 : ℝ) 1, PlaneCurve.IsTripleEvent (fun u => (F u).proj) e ↔
      ∃ t₁ t₂ t₃, LongLine.IsTripleEvent (fun u => F u) (-M) M e t₁ t₂ t₃ := by
  obtain ⟨M, -, hM⟩ := Knot.LongKnot.exists_bound hF hR
  refine ⟨M, fun e he => isTripleEvent_comp_iff hF (F e).injective'.injOn
    (isWindow_id fun s t h0 => ?_)⟩
  rcases eq_or_ne s t with rfl | hst
  · have h := abs_lt.1 ((hM e he).2 s ((dslope_same _ _).symm.trans h0))
    exact ⟨h, h⟩
  · have h := (dslope_eq_zero_iff_of_ne hst).1 h0
    exact ⟨abs_lt.1 ((hM e he).1 s t hst h), abs_lt.1 ((hM e he).1 t s hst.symm h.symm)⟩

end Published.Links.TripleEvent
