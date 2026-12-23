/-
Homomorphisms of the fundamental group of a surface before and after surgery.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bounds
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DiffeoLoops

/-!
# Homomorphisms before and after surgery

A homomorphism of the fundamental group of the capped surface is determined by its values on loops
off the circle of the cut. So it is natural for diffeomorphisms, and two disjoint circles may be cut
in any order.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_homotopy_off`: loops of the capped surface move off
  the new points;
* `FurtherProofs.FloerNaturality.Cut.Lifts.unique`, `Cut.Induces.lifts`, `Cut.IsSquare.lifts`.
-/

noncomputable section

open Set Function Canon Canon.SimpleClosedCurve FundamentalGroup
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {G : Type*} [Group G]

namespace Cut

/-- **Loops of the capped surface come from loops off the circle**, up to a homotopy off any closed
set that they miss. -/
theorem exists_homotopy_off (K : Cut F) {A : Set K.base} (hA : IsClosed A)
    (q : Path K.base.point K.base.point) (hq : ∀ t, q t ∉ A) :
    ∃ (p : Path F.point F.point) (q' : Path K.base.point K.base.point) (h : q.Homotopy q'),
      (∀ t, p t ∉ K.curve.range) ∧ (∀ t, q' t = K.cap.toFun (p t)) ∧ ∀ z, h z ∉ A := by
  have hw : K.base.point ∉ K.cap.centres := K.cap.mapsTo_toFun K.notMem
  have hwA : K.base.point ∉ A := by simpa using hq 0
  have hU : (A ∪ K.cap.centres)ᶜ ⊆ Aᶜ := compl_subset_compl.2 subset_union_left
  let w : ↥(A ∪ K.cap.centres)ᶜ := ⟨K.base.point, fun h => h.elim hwA hw⟩
  let q₀ : Path (⟨K.base.point, hwA⟩ : ↥Aᶜ) ⟨K.base.point, hwA⟩ :=
    ⟨⟨fun t => ⟨q t, hq t⟩, by fun_prop⟩, Subtype.ext q.source, Subtype.ext q.target⟩
  obtain ⟨x, hx⟩ := surjective_map_inclusion_compl_finite hU hA.isOpen_compl
    ((CutAndCap.finite_centres (c := K.cap)).subset fun y hy => by
      by_contra h
      exact hy.2 fun h' => h'.elim hy.1 h) w (fromPath (.mk q₀))
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  obtain ⟨h⟩ := Path.Homotopic.Quotient.exact hx.symm
  have hr : ∀ t, (r t : K.base) ∉ K.cap.centres := fun t h => (r t).2 (.inr h)
  let q' : Path K.base.point K.base.point := r.map continuous_subtype_val
  obtain ⟨p, hp⟩ := K.exists_preimage q' hr
  have hwp : F.point = K.cap.invFun K.base.point := (K.cap.leftInvOn K.notMem).symm
  refine ⟨p.cast hwp hwp, q', h.map ⟨Subtype.val, continuous_subtype_val⟩, fun t => ?_, fun t => ?_,
    fun z => (h z).2⟩
  · rw [Path.cast_coe, hp]
    exact K.cap.mapsTo_invFun (hr t)
  · rw [Path.cast_coe, hp]
    exact (K.cap.rightInvOn (hr t)).symm

variable {K : Cut F} {K' : Cut F'}

/-- A homotopy off the circle, after surgery. -/
theorem loop_homotopic {p p' : Path F.point F.point} (h : p.Homotopy p')
    (hh : ∀ z, h z ∉ K.curve.range) (hp : ∀ t, p t ∉ K.curve.range)
    (hp' : ∀ t, p' t ∉ K.curve.range) : (K.loop p hp).Homotopic (K.loop p' hp') :=
  ⟨⟨⟨⟨fun z => K.cap.toFun (h z), K.cap.contMDiffOn_toFun.continuousOn.comp_continuous
    h.continuous hh⟩, fun t => congrArg K.cap.toFun (h.apply_zero t),
      fun t => congrArg K.cap.toFun (h.apply_one t)⟩,
        fun t _ hx => congrArg K.cap.toFun (h.eq_fst t hx)⟩⟩

/-- The homomorphism after surgery is unique. -/
theorem Lifts.unique {ρ₁ ρ₂ : FundamentalGroup K.base K.base.point →* G}
    {ρ : FundamentalGroup F F.point →* G} (h₁ : K.Lifts ρ₁ ρ) (h₂ : K.Lifts ρ₂ ρ) : ρ₁ = ρ₂ := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  obtain ⟨p, q', h, hp, hq, -⟩ := K.exists_homotopy_off isClosed_empty q fun t => notMem_empty _
  rw [show Path.Homotopic.Quotient.mk q = .mk q' from Path.Homotopic.Quotient.eq.2 ⟨h⟩]
  exact (h₁.apply_eq p q' hp hq).symm.trans (h₂.apply_eq p q' hp hq)

/-- **Homomorphisms before and after surgery are carried by diffeomorphisms.** -/
theorem Induces.lifts {g : Diffeo F F'} {h : Diffeo K.base K'.base} (hK : K.Induces K' g h)
    {ρ' : FundamentalGroup K'.base K'.base.point →* G} {ρ : FundamentalGroup F' F'.point →* G}
    (hρ : K.Lifts (ρ'.comp h.loops) (ρ.comp g.loops)) : K'.Lifts ρ' ρ where
  apply_eq p q hp hq := by
    let p₀ : Path F.point F.point := (p.map g.symm.toDiffeomorph.continuous).cast
      g.symm.map_point.symm g.symm.map_point.symm
    have hg : ∀ t, g (p₀ t) = p t := fun t => g.toDiffeomorph.apply_symm_apply (p t)
    have hp₀ : ∀ t, p₀ t ∉ K.curve.range := fun t h => hp t (by
      rw [← hK.image_curve, ← hg t]
      exact mem_image_of_mem g h)
    have h1 := hρ.apply_eq p₀ (K.loop p₀ hp₀) hp₀ fun t => rfl
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, g.loops_eq fun t => (hg t).symm,
      h.loops_eq (p' := q) fun t => (hq t).trans ((congrArg K'.cap.toFun (hg t).symm).trans
        (hK.apply_toFun _ (hp₀ t)).symm)] at h1
    exact h1
  bounds := (Body.bounds_comap_iff inferInstance g hK.image_curve).1 hρ.bounds

/-- **Homomorphisms before and after surgery on two circles.** -/
theorem IsSquare.lifts {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
    {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) {ρ : FundamentalGroup F F.point →* G}
    {ρ₁ : FundamentalGroup K.base K.base.point →* G}
    {ρ₂ : FundamentalGroup K'.base K'.base.point →* G}
    {τ : FundamentalGroup L.base L.base.point →* G} (h₁ : K.Lifts ρ₁ ρ) (h₂ : K'.Lifts ρ₂ ρ)
    (hτ : L'.Lifts (τ.comp h.loops) ρ₁) : L.Lifts τ ρ₂ where
  apply_eq p q hp hq := by
    obtain ⟨p₀, p', H, hp₀, hp', hH⟩ := K'.exists_homotopy_off L.curve.isCompact_range.isClosed p hp
    have hL : ∀ t, p' t ∉ L.curve.range := fun t => by simpa using hH (1, t)
    have hK₀ : ∀ t, p₀ t ∉ K.curve.range := fun t h => hL t (by
      rw [hp', ← hK.image_curve]
      exact mem_image_of_mem _ h)
    have hL' : ∀ t, K.loop p₀ hK₀ t ∉ L'.curve.range := fun t h => by
      rw [← hK.image_curve'] at h
      obtain ⟨x, hx, hxp⟩ := h
      have hx' : x ∉ K.curve.range := fun h => disjoint_left.1 hK.disjoint h hx
      exact hp₀ t (K.cap.leftInvOn.injOn hx' (hK₀ t) hxp ▸ hx)
    have h3 := h.loops_eq (p := L'.loop (K.loop p₀ hK₀) hL') (p' := L.loop p' hL) fun t =>
      (congrArg L.cap.toFun (hp' t)).trans
        (hK.apply_toFun _ fun h => h.elim (hK₀ t) (hp₀ t)).symm
    have h4 : fromPath (.mk q) = (fromPath (.mk (L.loop p' hL)) : FundamentalGroup L.base _) := by
      rw [show q = L.loop p hp from Path.ext (funext hq)]
      exact Path.Homotopic.Quotient.eq.2 (loop_homotopic H hH hp hL)
    rw [h4, ← h3, show fromPath (.mk p) = (fromPath (.mk p') : FundamentalGroup K'.base _) from
      Path.Homotopic.Quotient.eq.2 ⟨H⟩, ← h₂.apply_eq p₀ p' hp₀ hp',
      h₁.apply_eq p₀ (K.loop p₀ hK₀) hK₀ fun t => rfl]
    exact hτ.apply_eq _ _ hL' fun t => rfl
  bounds := (h₂.bounds_iff hK.disjoint hK.image_curve).2 h₁.bounds

end Cut

end FurtherProofs.FloerNaturality

end
