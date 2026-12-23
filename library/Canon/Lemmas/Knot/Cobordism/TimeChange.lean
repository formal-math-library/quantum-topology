/-
Reparametrizations of the time of link cobordisms: an equivalence relation compatible with
stacking, for which stacking is associative and unital.
-/
import Canon.Knot.CobordismTimeChange
import Canon.Knot.CobordismStack
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# Changes of time of link cobordisms

`Knot.LinkCobordism.IsTimeChange` is an equivalence relation on the link cobordisms between two
links.  It is compatible with stacking; up to a change of time, stacking is associative and the
product cobordisms are units.  Generic link cobordisms are stable under stacking and under
changes of time, and a change of time is an isotopy relative to the boundary.

## Main results

* `Knot.isPositiveChart_timeMap`: a change of time that is positive on one parametrization
  through each point maps all positive parametrizations to positive parametrizations;
* `Knot.LinkCobordism.isTimeChange_equivalence`;
* `Knot.LinkCobordism.IsTimeChange.stack_left`, `Knot.LinkCobordism.IsTimeChange.stack_right`;
* `Knot.LinkCobordism.isTimeChange_stack_cylinder`,
  `Knot.LinkCobordism.isTimeChange_cylinder_stack`, `Knot.LinkCobordism.isTimeChange_stack_assoc`;
* `Knot.LinkCobordism.IsGeneric.stack`, `Knot.LinkCobordism.isGeneric_cylinder`,
  `Knot.LinkCobordism.IsTimeChange.isGeneric`;
* `Knot.LinkCobordism.IsTimeChange.isotopicB`.
-/

open scoped Manifold ContDiff Topology

namespace Knot

section General

variable {C C' : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {c c' : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}

/-- A differentiable function that is the identity below `t` has derivative `1` at `t`. -/
theorem deriv_eq_one_of_forall_le {θ : ℝ → ℝ} {t : ℝ} (hθ : DifferentiableAt ℝ θ t)
    (h : ∀ s ≤ t, θ s = s) : deriv θ t = 1 := by
  have h1 : HasDerivWithinAt θ (deriv θ t) (Set.Iic t) t := hθ.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt θ 1 (Set.Iic t) t :=
    (hasDerivWithinAt_id t (Set.Iic t)).congr (fun s hs => h s hs) (h t le_rfl)
  exact (uniqueDiffWithinAt_Iic t).eq_deriv _ h1 h2

/-- A differentiable function that is the identity above `t` has derivative `1` at `t`. -/
theorem deriv_eq_one_of_forall_ge {θ : ℝ → ℝ} {t : ℝ} (hθ : DifferentiableAt ℝ θ t)
    (h : ∀ s, t ≤ s → θ s = s) : deriv θ t = 1 := by
  have h1 : HasDerivWithinAt θ (deriv θ t) (Set.Ici t) t := hθ.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt θ 1 (Set.Ici t) t :=
    (hasDerivWithinAt_id t (Set.Ici t)).congr (fun s hs => h s hs) (h t le_rfl)
  exact (uniqueDiffWithinAt_Ici t).eq_deriv _ h1 h2

/-- A smooth function with positive derivative that is the identity outside the unit interval has
derivative `1` outside the open unit interval. -/
theorem deriv_eq_one_of_eq_id_outside {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hid : ∀ t, t ≤ 0 ∨ 1 ≤ t → θ t = t) {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) : deriv θ t = 1 := by
  have hd : DifferentiableAt ℝ θ t := (hθ.differentiable (by simp)).differentiableAt
  rcases ht with ht | ht
  · exact deriv_eq_one_of_forall_le hd fun s hs => hid s (Or.inl (hs.trans ht))
  · exact deriv_eq_one_of_forall_ge hd fun s hs => hid s (Or.inr (ht.trans hs))

/-- A strictly increasing function that is the identity outside the unit interval maps the open
unit interval into itself. -/
theorem mem_Ioo_of_eq_id_outside {θ : ℝ → ℝ} (hmono : StrictMono θ)
    (hid : ∀ t, t ≤ 0 ∨ 1 ≤ t → θ t = t) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    θ t ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 := hmono ht.1
  have h1 := hmono ht.2
  rw [hid 0 (Or.inl le_rfl)] at h0
  rw [hid 1 (Or.inr le_rfl)] at h1
  exact ⟨h0, h1⟩

/-- If `(x, t) ↦ (x, θ t)` maps `C` onto `C'` and `θ` is injective, the slice of `C'` at the
height `θ s` is the slice of `C` at the height `s`. -/
theorem mem_iff_of_image_timeMap_eq {θ : ℝ → ℝ} (hinj : Function.Injective θ)
    (himg : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2)) '' C = C') (s : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (x, θ s) ∈ C' ↔ (x, s) ∈ C := by
  rw [← himg]
  constructor
  · rintro ⟨p, hp, hpe⟩
    have h1 : p.1 = x := congrArg Prod.fst hpe
    have h2 : p.2 = s := hinj (congrArg Prod.snd hpe)
    rw [← h1, ← h2]
    exact hp
  · intro hs
    exact ⟨(x, s), hs, rfl⟩

/-- Let `θ` be a smooth bijection of the line with positive derivative such that
`(x, t) ↦ (x, θ t)` maps `C` onto `C'`.  If through every point of `C` there is a positive
parametrization of a piece of `C` on whose partial derivatives, pushed forward, the pair of
forms `c'` is positive, then `(x, t) ↦ (x, θ t)` maps every positive parametrization of a piece
of `C` to a positive parametrization of a piece of `C'`. -/
theorem isPositiveChart_timeMap {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, 0 < deriv θ t)
    (hsurj : Function.Surjective θ)
    (himg : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2)) '' C = C')
    (hpos : ∀ p ∈ C, ∃ W ξ r, IsPositiveChart C c W ξ ∧ r ∈ W ∧ ξ r = p ∧
      0 < wedge (c' (p.1, θ p.2)) (timeScale (deriv θ p.2) (fderiv ℝ ξ r (1, 0)))
        (timeScale (deriv θ p.2) (fderiv ℝ ξ r (0, 1))))
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hφ : IsPositiveChart C c V φ) :
    IsPositiveChart C' c' V (fun q => ((φ q).1, θ (φ q).2)) := by
  obtain ⟨e, he, hesymm⟩ := exists_equiv_of_deriv_pos hθ hθ' hsurj
  have hec : ContDiff ℝ ∞ e := by
    have : ⇑e = θ := funext he
    rw [this]
    exact hθ
  have hΨ : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, e p.2)) =
      fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2) := by
    funext p
    rw [he]
  have hθd : ∀ t, HasDerivAt θ (deriv θ t) t := fun t =>
    (hθ.differentiable (by simp)).differentiableAt.hasDerivAt
  have key := hφ.comp_homeomorph (timeDiffeo e hec hesymm).toHomeomorph (c' := c')
    (by
      show ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, e p.2))
      exact contDiff_fst.prodMk (hec.comp contDiff_snd))
    (by
      intro q hq
      show 0 < wedge (c' ((φ q).1, e (φ q).2))
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, e p.2)) (φ q)
          (fderiv ℝ φ q (1, 0)))
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, e p.2)) (φ q)
          (fderiv ℝ φ q (0, 1)))
      rw [hΨ, he, (hasFDerivAt_prodMk_fst_comp_snd (hθd (φ q).2)).fderiv]
      obtain ⟨W, ξ, r, hξ, hr, hξr, hw⟩ := hpos (φ q) (hφ.mapsTo hq)
      obtain ⟨a, b, c₁, d, hdet, h1, h2⟩ := hφ.exists_fderiv_eq hξ hq hr hξr.symm
      rw [h1, h2]
      simp only [wedge, map_add, map_smul, smul_eq_mul] at hw ⊢
      nlinarith [mul_pos hdet hw])
  have himage : (timeDiffeo e hec hesymm).toHomeomorph '' C = C' := by
    rw [← himg]
    exact congrArg (fun f => f '' C) hΨ
  rw [himage] at key
  have hfun : (⇑(timeDiffeo e hec hesymm).toHomeomorph ∘ φ) =
      fun q => ((φ q).1, θ (φ q).2) := by
    funext q
    show ((φ q).1, e (φ q).2) = _
    rw [he]
  rw [hfun] at key
  exact key

/-- A positive parametrization of a piece of the link cobordism `S`, with its heights rescaled
into a set `C` that is a piece of `S` over an open set of heights, is a positive parametrization
of a piece of `C`. -/
theorem IsPieceOn.isPositiveChart {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {S : LinkCobordism L₀ L₁} {m k : ℝ} {I : Set ℝ} (h : IsPieceOn C c I S m k) (hI : IsOpen I)
    (hm : 0 < m) {V : Set (ℝ × ℝ)} {φ₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hφ₀ : IsPositiveChart S.carrier S.coframe V φ₀) (hV : ∀ q ∈ V, ((φ₀ q).2 - k) / m ∈ I) :
    IsPositiveChart C c V ((timeAffine m k hm.ne').symm ∘ φ₀) := by
  have hm0 : m ≠ 0 := hm.ne'
  set Ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    (timeAffine m k hm0).symm with hΨ
  have hU₀ : IsOpen {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.2 ∈ I} := hI.preimage continuous_snd
  have hmem : ∀ q ∈ V, Ψ (φ₀ q) ∈ C ∧ (Ψ (φ₀ q)).2 ∈ I ∧
      c (Ψ (φ₀ q)) = rescaleCoframe m (S.coframe (φ₀ q)) := by
    intro q hq
    have hqI : (Ψ (φ₀ q)).2 ∈ I := hV q hq
    have hS : φ₀ q ∈ S.carrier := hφ₀.mapsTo hq
    have heq : (φ₀ q).1 = (Ψ (φ₀ q)).1 ∧ m * (Ψ (φ₀ q)).2 + k = (φ₀ q).2 :=
      ⟨rfl, affine_cancel_right hm0 k _⟩
    have hS' : ((Ψ (φ₀ q)).1, m * (Ψ (φ₀ q)).2 + k) ∈ S.carrier := by
      rw [heq.2, ← heq.1]
      exact hS
    have hC : Ψ (φ₀ q) ∈ C := ((h _ hqI (Ψ (φ₀ q)).1).1).2 hS'
    refine ⟨hC, hqI, ?_⟩
    have := (h _ hqI (Ψ (φ₀ q)).1).2 hC
    rw [heq.2, ← heq.1] at this
    exact this
  have hch₂ : IsPositiveChart (Ψ '' S.carrier) c V (Ψ ∘ φ₀) := by
    refine hφ₀.comp_homeomorph Ψ (contDiff_timeAffine_symm m k hm0) fun q hq => ?_
    rw [(hmem q hq).2.2, hΨ, fderiv_timeAffine_symm, wedge_rescaleCoframe,
      timeScale_timeScale, timeScale_timeScale, mul_inv_cancel₀ hm0, timeScale_one, timeScale_one]
    exact mul_pos (inv_pos.2 hm) (hφ₀.wedge_pos hq)
  refine hch₂.of_inter_eq hU₀ ?_ (fun q hq => (hmem q hq).2.1) (fun _ _ => rfl)
  ext q
  constructor
  · rintro ⟨⟨q', hq', rfl⟩, hq2⟩
    refine ⟨((h _ hq2 _).1).2 ?_, hq2⟩
    have : m * (Ψ q').2 + k = q'.2 := affine_cancel_right hm0 k _
    rw [this]
    exact hq'
  · rintro ⟨hq1, hq2⟩
    refine ⟨⟨(q.1, m * q.2 + k), ((h _ hq2 _).1).1 hq1, ?_⟩, hq2⟩
    exact Prod.ext rfl (affine_cancel_left hm0 k q.2)

end General

namespace LinkCobordism

variable {n₀ n₁ n₂ n₃ r₀ r₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
  {L₃ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₃}
  {K₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) r₀}
  {K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) r₁}

/-- A link cobordism is a change of time of itself. -/
theorem IsTimeChange.refl (S : LinkCobordism L₀ L₁) : S.IsTimeChange S := by
  refine ⟨id, contDiff_id, fun t => ?_, fun t _ => rfl, ?_, fun V φ hφ => hφ⟩
  · rw [deriv_id]
    exact one_pos
  · exact Set.image_id _

/-- Changes of time compose. -/
theorem IsTimeChange.trans {S S' S'' : LinkCobordism L₀ L₁} (h : S.IsTimeChange S')
    (h' : S'.IsTimeChange S'') : S.IsTimeChange S'' := by
  obtain ⟨θ, hθ, hpos, hid, himg, hch⟩ := h
  obtain ⟨θ', hθ', hpos', hid', himg', hch'⟩ := h'
  refine ⟨θ' ∘ θ, hθ'.comp hθ, fun t => ?_, fun t ht => ?_, ?_,
    fun V φ hφ => hch' V _ (hch V φ hφ)⟩
  · have h1 : HasDerivAt θ (deriv θ t) t :=
      (hθ.differentiable (by simp)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt θ' (deriv θ' (θ t)) (θ t) :=
      (hθ'.differentiable (by simp)).differentiableAt.hasDerivAt
    rw [(h2.comp t h1).deriv]
    exact mul_pos (hpos' _) (hpos t)
  · show θ' (θ t) = t
    rw [hid t ht, hid' t ht]
  · rw [← himg', ← himg, Set.image_image]
    rfl

/-- The inverse of a change of time is a change of time. -/
theorem IsTimeChange.symm {S S' : LinkCobordism L₀ L₁} (h : S.IsTimeChange S') :
    S'.IsTimeChange S := by
  obtain ⟨θ, hθ, hpos, hid, himg, hch⟩ := h
  have hsurj : Function.Surjective θ :=
    surjective_of_eq_id_outside hθ.continuous (fun t ht => hid t (Or.inl ht))
      fun t ht => hid t (Or.inr ht)
  obtain ⟨e, he, hesymm⟩ := exists_equiv_of_deriv_pos hθ hpos hsurj
  have hec : ContDiff ℝ ∞ e := by
    have : ⇑e = θ := funext he
    rw [this]
    exact hθ
  have hθd : ∀ t, HasDerivAt θ (deriv θ t) t := fun t =>
    (hθ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hsd : ∀ t, HasDerivAt e.symm (deriv e.symm t) t := fun t =>
    (hesymm.differentiable (by simp)).differentiableAt.hasDerivAt
  have hΨ : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, e p.2)) =
      fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2) := by
    funext p
    rw [he]
  have himage : timeDiffeo e hec hesymm '' S.carrier = S'.carrier := by
    rw [← himg]
    exact congrArg (fun f => f '' S.carrier) hΨ
  refine ⟨e.symm, hesymm, fun t => ?_, fun t ht => ?_, ?_, fun V φ hφ => ?_⟩
  · have hcomp : HasDerivAt (e.symm ∘ θ) (deriv e.symm (θ (e.symm t)) * deriv θ (e.symm t))
        (e.symm t) := (hsd _).comp _ (hθd _)
    have hidf : (e.symm ∘ θ) = id := by
      funext s
      show e.symm (θ s) = s
      rw [← he, Equiv.symm_apply_apply]
    rw [hidf] at hcomp
    have h1 := hcomp.unique (hasDerivAt_id _)
    rw [← he, Equiv.apply_symm_apply] at h1
    have h2 := hpos (e.symm t)
    by_contra hcon
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) h2.le]
  · rw [Equiv.symm_apply_eq, he, hid t ht]
  · rw [← himg]
    ext p
    constructor
    · rintro ⟨_, ⟨p', hp', rfl⟩, rfl⟩
      have : (p'.1, e.symm (θ p'.2)) = p' := by
        rw [← he, Equiv.symm_apply_apply]
      show (p'.1, e.symm (θ p'.2)) ∈ S.carrier
      rw [this]
      exact hp'
    · intro hp
      refine ⟨(p.1, θ p.2), ⟨p, hp, rfl⟩, ?_⟩
      show (p.1, e.symm (θ p.2)) = p
      rw [← he, Equiv.symm_apply_apply]
  · have hch' : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
        IsPositiveChart S'.carrier S'.coframe V (timeDiffeo e hec hesymm ∘ φ) := by
      intro V φ hφ
      have hfun : (⇑(timeDiffeo e hec hesymm) ∘ φ) = fun q => ((φ q).1, θ (φ q).2) := by
        funext q
        show ((φ q).1, e (φ q).2) = _
        rw [he]
      rw [hfun]
      exact hch V φ hφ
    exact isPositiveChart_symm_comp (timeDiffeo e hec hesymm) himage hch' hφ

/-- Change of time is an equivalence relation on the link cobordisms between two links. -/
theorem isTimeChange_equivalence :
    Equivalence (IsTimeChange : LinkCobordism L₀ L₁ → LinkCobordism L₀ L₁ → Prop) :=
  ⟨IsTimeChange.refl, IsTimeChange.symm, IsTimeChange.trans⟩

/-- Let `θ` be a smooth map of the line with positive derivative that is the identity outside
the unit interval.  If `(x, t) ↦ (x, θ t)` maps the link cobordism `X` onto the link cobordism
`Y` and the pair of forms of `X` is the rescaled pull-back of that of `Y` on `X`, then `Y` is a
change of time of `X`. -/
theorem isTimeChange_of_rescale {X Y : LinkCobordism L₀ L₁} (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hpos : ∀ t, 0 < deriv θ t) (h0 : ∀ t ≤ 0, θ t = t) (h1 : ∀ t, 1 ≤ t → θ t = t)
    (hcar : ∀ t x, (x, θ t) ∈ Y.carrier ↔ (x, t) ∈ X.carrier)
    (hcof : ∀ t x, (x, t) ∈ X.carrier →
      X.coframe (x, t) = rescaleCoframe (deriv θ t) (Y.coframe (x, θ t))) :
    X.IsTimeChange Y := by
  have hsurj : Function.Surjective θ := surjective_of_eq_id_outside hθ.continuous h0 h1
  have himg : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2)) '' X.carrier =
      Y.carrier := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hcar _ _).2 hp
    · intro hq
      obtain ⟨t, ht⟩ := hsurj q.2
      refine ⟨(q.1, t), (hcar t q.1).1 ?_, Prod.ext rfl ht⟩
      rw [ht]
      exact hq
  refine ⟨θ, hθ, hpos, ?_, himg, fun V φ hφ => isPositiveChart_timeMap hθ hpos hsurj himg ?_ hφ⟩
  · rintro t (ht | ht)
    · exact h0 t ht
    · exact h1 t ht
  · intro p hp
    obtain ⟨W, ξ, hξ, r, hr, hξr⟩ := X.exists_chart' p hp
    refine ⟨W, ξ, r, hξ, hr, hξr, ?_⟩
    have hw := hξ.wedge_pos hr
    rw [hξr, show p = (p.1, p.2) from rfl, hcof p.2 p.1 hp, wedge_rescaleCoframe] at hw
    exact (mul_pos_iff_of_pos_left (inv_pos.2 (hpos _))).1 hw

/-- Let `X` and `Y` be link cobordisms that are, over the slab of the heights `t` with
`0 < m * t + k < 1`, the rescaled copies of the link cobordisms `S` and `S'`, and that agree
outside this slab, which lies between the heights `0` and `1`.  If `S'` is a change of time of
`S`, then `Y` is a change of time of `X`. -/
theorem isTimeChange_of_isPieceOn {X Y : LinkCobordism K₀ K₁} {S S' : LinkCobordism L₀ L₁}
    (h : S.IsTimeChange S') {m k : ℝ} (hm : 0 < m) (hk : k ≤ 0) (hmk : 1 ≤ m + k)
    (hX : IsPieceOn X.carrier X.coframe {t | 0 < m * t + k ∧ m * t + k < 1} S m k)
    (hY : IsPieceOn Y.carrier Y.coframe {t | 0 < m * t + k ∧ m * t + k < 1} S' m k)
    (hout : ∀ t, (m * t + k ≤ 0 ∨ 1 ≤ m * t + k) → ∀ x,
      ((x, t) ∈ X.carrier ↔ (x, t) ∈ Y.carrier) ∧
        ((x, t) ∈ X.carrier → Y.coframe (x, t) = X.coframe (x, t))) :
    X.IsTimeChange Y := by
  obtain ⟨θ, hθ, hpos, hid, himg, hch⟩ := h
  have hm0 : m ≠ 0 := hm.ne'
  have hmono : StrictMono θ := strictMono_of_deriv_pos hpos
  have hSS' : ∀ s x, (x, θ s) ∈ S'.carrier ↔ (x, s) ∈ S.carrier :=
    mem_iff_of_image_timeMap_eq hmono.injective himg
  set χ : ℝ → ℝ := fun t => (θ (m * t + k) - k) / m with hχ
  have hχc : ContDiff ℝ ∞ χ := ((hθ.comp (by fun_prop)).sub contDiff_const).div_const m
  have hχd : ∀ t, HasDerivAt χ (deriv χ t) t := fun t =>
    (hχc.differentiable (by simp)).differentiableAt.hasDerivAt
  have hχ' : ∀ t, deriv χ t = deriv θ (m * t + k) := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => m * t + k) m t := by
      simpa using ((hasDerivAt_id t).const_mul m).add_const k
    have h2 : HasDerivAt (fun t : ℝ => θ (m * t + k)) (deriv θ (m * t + k) * m) t :=
      ((hθ.differentiable (by simp)).differentiableAt.hasDerivAt (x := m * t + k)).comp t h1
    have h3 : HasDerivAt χ ((deriv θ (m * t + k) * m) / m) t := (h2.sub_const k).div_const m
    rw [h3.deriv, mul_div_cancel_right₀ _ hm0]
  have hχpos : ∀ t, 0 < deriv χ t := fun t => by
    rw [hχ']
    exact hpos _
  have hχout : ∀ t, (m * t + k ≤ 0 ∨ 1 ≤ m * t + k) → χ t = t := by
    intro t ht
    show (θ (m * t + k) - k) / m = t
    rw [hid _ ht]
    exact affine_cancel_left hm0 k t
  have hχ0 : ∀ t ≤ 0, χ t = t := fun t ht => hχout t (Or.inl (by nlinarith))
  have hχ1 : ∀ t, 1 ≤ t → χ t = t := fun t ht => hχout t (Or.inr (by nlinarith))
  have hχsurj : Function.Surjective χ := surjective_of_eq_id_outside hχc.continuous hχ0 hχ1
  have hmχ : ∀ t, m * χ t + k = θ (m * t + k) := fun t => affine_cancel_right hm0 k _
  have hnot : ∀ t, ¬ (0 < m * t + k ∧ m * t + k < 1) → m * t + k ≤ 0 ∨ 1 ≤ m * t + k := by
    intro t ht
    by_contra hcon
    exact ht ⟨not_le.1 fun h => hcon (Or.inl h), not_le.1 fun h => hcon (Or.inr h)⟩
  have hcar : ∀ t x, (x, χ t) ∈ Y.carrier ↔ (x, t) ∈ X.carrier := by
    intro t x
    by_cases ht : 0 < m * t + k ∧ m * t + k < 1
    · have ht2 : 0 < m * χ t + k ∧ m * χ t + k < 1 := by
        rw [hmχ]
        exact mem_Ioo_of_eq_id_outside hmono hid ht
      rw [(hY _ ht2 x).1, hmχ, hSS', (hX t ht x).1]
    · rw [hχout t (hnot t ht)]
      exact ((hout t (hnot t ht) x).1).symm
  have himgχ : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, χ p.2)) '' X.carrier =
      Y.carrier := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hcar _ _).2 hp
    · intro hq
      obtain ⟨t, ht⟩ := hχsurj q.2
      refine ⟨(q.1, t), (hcar t q.1).1 ?_, Prod.ext rfl ht⟩
      rw [ht]
      exact hq
  have hmk' : Continuous fun t : ℝ => m * t + k := by fun_prop
  have hslabo : IsOpen {t : ℝ | 0 < m * t + k ∧ m * t + k < 1} :=
    (isOpen_lt continuous_const hmk').inter (isOpen_lt hmk' continuous_const)
  have hIo : IsOpen {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ p.2 < 1} :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  refine ⟨χ, hχc, hχpos, ?_, himgχ,
    fun V φ hφ => isPositiveChart_timeMap hχc hχpos hχsurj himgχ ?_ hφ⟩
  · rintro t (ht | ht)
    · exact hχ0 t ht
    · exact hχ1 t ht
  · rintro ⟨x, t⟩ hp
    by_cases ht : 0 < m * t + k ∧ m * t + k < 1
    · have hp' : (x, m * t + k) ∈ S.carrier := ((hX t ht x).1).1 hp
      obtain ⟨V₀, φ₀, hch₀, q₀, hq₀, hφq₀⟩ := S.exists_chart' _ hp'
      set W : Set (ℝ × ℝ) := V₀ ∩ φ₀ ⁻¹' {p | 0 < p.2 ∧ p.2 < 1} with hW
      have hWo : IsOpen W :=
        hch₀.contDiffOn.continuousOn.isOpen_inter_preimage hch₀.isOpen hIo
      have hch₁ : IsPositiveChart S.carrier S.coframe W φ₀ :=
        hch₀.mono Set.inter_subset_left hWo
      have hq₀W : q₀ ∈ W := by
        refine ⟨hq₀, ?_⟩
        show 0 < (φ₀ q₀).2 ∧ (φ₀ q₀).2 < 1
        rw [hφq₀]
        exact ht
      have hξ : IsPositiveChart X.carrier X.coframe W ((timeAffine m k hm0).symm ∘ φ₀) :=
        hX.isPositiveChart hslabo hm hch₁ fun q hq => by
          show 0 < m * (((φ₀ q).2 - k) / m) + k ∧ m * (((φ₀ q).2 - k) / m) + k < 1
          rw [affine_cancel_right hm0]
          exact hq.2
      have hξ' : IsPositiveChart Y.carrier Y.coframe W
          ((timeAffine m k hm0).symm ∘ fun q => ((φ₀ q).1, θ (φ₀ q).2)) :=
        hY.isPositiveChart hslabo hm (hch W φ₀ hch₁) fun q hq => by
          show 0 < m * ((θ (φ₀ q).2 - k) / m) + k ∧ m * ((θ (φ₀ q).2 - k) / m) + k < 1
          rw [affine_cancel_right hm0]
          exact mem_Ioo_of_eq_id_outside hmono hid hq.2
      have hξq : ((timeAffine m k hm0).symm ∘ φ₀) q₀ = (x, t) := by
        show ((φ₀ q₀).1, ((φ₀ q₀).2 - k) / m) = (x, t)
        rw [hφq₀]
        exact Prod.ext rfl (affine_cancel_left hm0 k t)
      refine ⟨W, _, q₀, hξ, hq₀W, hξq, ?_⟩
      have hfun : ((timeAffine m k hm0).symm ∘ fun q => ((φ₀ q).1, θ (φ₀ q).2)) =
          (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, χ p.2)) ∘
            ((timeAffine m k hm0).symm ∘ φ₀) := by
        funext q
        show ((φ₀ q).1, (θ (φ₀ q).2 - k) / m) =
          ((φ₀ q).1, (θ (m * (((φ₀ q).2 - k) / m) + k) - k) / m)
        rw [affine_cancel_right hm0]
      have hd : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, χ p.2))
          (timeScale (deriv χ t) :
            (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ))
          (((timeAffine m k hm0).symm ∘ φ₀) q₀) := by
        rw [hξq]
        exact hasFDerivAt_prodMk_fst_comp_snd (hχd t)
      have hw := hξ'.wedge_pos hq₀W
      rw [hfun, fderiv_comp q₀ hd.differentiableAt (hξ.differentiableAt hq₀W), hd.fderiv] at hw
      have e : ((fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, χ p.2)) ∘
          ((timeAffine m k hm0).symm ∘ φ₀)) q₀ = (x, χ t) := by
        show ((((timeAffine m k hm0).symm ∘ φ₀) q₀).1,
          χ (((timeAffine m k hm0).symm ∘ φ₀) q₀).2) = _
        rw [hξq]
      rw [e] at hw
      exact hw
    · have ht' := hnot t ht
      obtain ⟨W, ξ, hξ, r, hr, hξr⟩ := X.exists_chart' _ hp
      refine ⟨W, ξ, r, hξ, hr, hξr, ?_⟩
      have hw := hξ.wedge_pos hr
      rw [hξr] at hw
      show 0 < wedge (Y.coframe (x, χ t)) (timeScale (deriv χ t) (fderiv ℝ ξ r (1, 0)))
        (timeScale (deriv χ t) (fderiv ℝ ξ r (0, 1)))
      rw [hχout t ht', (hout t ht' x).2 hp, hχ', deriv_eq_one_of_eq_id_outside hθ hid ht',
        timeScale_one, timeScale_one]
      exact hw

/-- The stack of a change of time of `S` with `T` is a change of time of the stack of `S` with
`T`. -/
theorem IsTimeChange.stack_left {S S' : LinkCobordism L₀ L₁} (h : S.IsTimeChange S')
    (T : LinkCobordism L₁ L₂) : (S.stack T).IsTimeChange (S'.stack T) := by
  obtain ⟨ε, hε, hbot⟩ := S.exists_isCollarOn_bottom
  obtain ⟨ε', hε', hbot'⟩ := S'.exists_isCollarOn_bottom
  refine isTimeChange_of_isPieceOn h two_pos le_rfl (by norm_num)
    ((stack_isPieceOn_left S T).mono ?_) ((stack_isPieceOn_left S' T).mono ?_) ?_
  · rintro t ⟨-, ht⟩
    show t ≤ 1 / 2
    linarith
  · rintro t ⟨-, ht⟩
    show t ≤ 1 / 2
    linarith
  · rintro t (ht | ht) x
    · have h1 := (stack_isPieceOn_left S T).isCollarOn two_ne_zero hbot
      have h2 := (stack_isPieceOn_left S' T).isCollarOn two_ne_zero hbot'
      have ht1 : t ∈ Set.Iic (1 / 2 : ℝ) ∩ {t | 2 * t + 0 ∈ Set.Iio ε} := by
        refine ⟨?_, ?_⟩
        · show t ≤ 1 / 2
          linarith
        · show 2 * t + 0 < ε
          linarith
      have ht2 : t ∈ Set.Iic (1 / 2 : ℝ) ∩ {t | 2 * t + 0 ∈ Set.Iio ε'} := by
        refine ⟨?_, ?_⟩
        · show t ≤ 1 / 2
          linarith
        · show 2 * t + 0 < ε'
          linarith
      exact (h1.mono (Set.singleton_subset_iff.2 ht1)).agree
        (h2.mono (Set.singleton_subset_iff.2 ht2)) rfl x
    · have ht' : t ∈ Set.Ici (1 / 2 : ℝ) := by
        show 1 / 2 ≤ t
        linarith
      exact (stack_isPieceOn_right S T).agree (stack_isPieceOn_right S' T) ht' x

/-- The stack of `S` with a change of time of `T` is a change of time of the stack of `S` with
`T`. -/
theorem IsTimeChange.stack_right (S : LinkCobordism L₀ L₁) {T T' : LinkCobordism L₁ L₂}
    (h : T.IsTimeChange T') : (S.stack T).IsTimeChange (S.stack T') := by
  obtain ⟨ε, hε, htop⟩ := T.exists_isCollarOn_top
  obtain ⟨ε', hε', htop'⟩ := T'.exists_isCollarOn_top
  refine isTimeChange_of_isPieceOn h two_pos (by norm_num) (by norm_num)
    ((stack_isPieceOn_right S T).mono ?_) ((stack_isPieceOn_right S T').mono ?_) ?_
  · rintro t ⟨ht, -⟩
    show 1 / 2 ≤ t
    linarith
  · rintro t ⟨ht, -⟩
    show 1 / 2 ≤ t
    linarith
  · rintro t (ht | ht) x
    · have ht' : t ∈ Set.Iic (1 / 2 : ℝ) := by
        show t ≤ 1 / 2
        linarith
      exact (stack_isPieceOn_left S T).agree (stack_isPieceOn_left S T') ht' x
    · have h1 := (stack_isPieceOn_right S T).isCollarOn two_ne_zero htop
      have h2 := (stack_isPieceOn_right S T').isCollarOn two_ne_zero htop'
      have ht1 : t ∈ Set.Ici (1 / 2 : ℝ) ∩ {t | 2 * t + -1 ∈ Set.Ioi (1 - ε)} := by
        refine ⟨?_, ?_⟩
        · show 1 / 2 ≤ t
          linarith
        · show 1 - ε < 2 * t + -1
          linarith
      have ht2 : t ∈ Set.Ici (1 / 2 : ℝ) ∩ {t | 2 * t + -1 ∈ Set.Ioi (1 - ε')} := by
        refine ⟨?_, ?_⟩
        · show 1 / 2 ≤ t
          linarith
        · show 1 - ε' < 2 * t + -1
          linarith
      exact (h1.mono (Set.singleton_subset_iff.2 ht1)).agree
        (h2.mono (Set.singleton_subset_iff.2 ht2)) rfl x

/-- The stack of a link cobordism with the product cobordism of its target is a change of time
of the link cobordism. -/
theorem isTimeChange_stack_cylinder (S : LinkCobordism L₀ L₁) :
    S.IsTimeChange (S.stack (cylinder L₁)) := by
  obtain ⟨ε₀, hε₀, hbot⟩ := S.exists_isCollarOn_bottom
  obtain ⟨ε₁, hε₁, htop⟩ := S.exists_isCollarOn_top
  set δ := min (1 / 4) (min ε₀ ε₁ / 2) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδm : δ ≤ min ε₀ ε₁ / 2 := min_le_right _ _
  have hmpos : 0 < min ε₀ ε₁ := by positivity
  have hδ0 : δ < ε₀ := by linarith [min_le_left ε₀ ε₁]
  have hδ1 : δ < ε₁ := by linarith [min_le_right ε₀ ε₁]
  obtain ⟨θ₁, hθ₁c, hθ₁', hθ₁a, hθ₁b⟩ := exists_glue_affine (f := id) contDiff_id
    (fun t => by simp) (m := 1 / 2) (by norm_num) 0 (a := 0) (b := δ) hδpos
    (by simp only [id]; linarith)
  obtain ⟨θ, hθc, hθ', hθa, hθb⟩ := exists_glue_affine hθ₁c hθ₁' (m := 1) one_pos 0
    (a := 1 - δ) (b := 1) (by linarith) (by rw [hθ₁b (1 - δ) (by linarith)]; linarith)
  have hθ0 : ∀ t ≤ 0, θ t = t := fun t ht => by
    rw [hθa t (by linarith), hθ₁a t ht]
    rfl
  have hθ1 : ∀ t, 1 ≤ t → θ t = t := fun t ht => by
    rw [hθb t ht]
    ring
  have hθmid : ∀ s ∈ Set.Icc δ (1 - δ), θ s = 1 / 2 * s + 0 := fun s hs => by
    rw [hθa s hs.2, hθ₁b s hs.1]
  have hmono : Monotone θ := (strictMono_of_deriv_pos hθ').monotone
  have hYl := stack_isPieceOn_left S (cylinder L₁)
  have hYr := stack_isPieceOn_right S (cylinder L₁)
  have hYbot := hYl.isCollarOn two_ne_zero hbot
  have hYtop1 := hYl.isCollarOn two_ne_zero htop
  have hYtop2 := hYr.isCollarOn two_ne_zero (cylinder_isCollarOn L₁)
  have key : ∀ t x, ((x, θ t) ∈ (S.stack (cylinder L₁)).carrier ↔ (x, t) ∈ S.carrier) ∧
      ((x, t) ∈ S.carrier → S.coframe (x, t) =
        rescaleCoframe (deriv θ t) ((S.stack (cylinder L₁)).coframe (x, θ t))) := by
    intro t x
    rcases le_or_gt t δ with h1 | h1
    · have e1 : θ δ = 1 / 2 * δ + 0 := hθmid δ ⟨le_rfl, by linarith⟩
      have hle : θ t ≤ θ δ := hmono h1
      refine hbot.timeChange hYbot (lt_of_le_of_lt h1 hδ0) ⟨?_, ?_⟩ (hθ' t).ne' x
      · show θ t ≤ 1 / 2
        linarith
      · show 2 * θ t + 0 < ε₀
        linarith
    rcases lt_or_ge t (1 - δ) with h2 | h2
    · refine S.isPieceOn_self.timeChange hYl hθmid ⟨h1, h2⟩ (Set.mem_univ t) ?_ (by norm_num)
        (by norm_num) x
      show 1 / 2 * t + 0 ≤ 1 / 2
      linarith
    · have e1 : θ (1 - δ) = 1 / 2 * (1 - δ) + 0 := hθmid (1 - δ) ⟨by linarith, le_rfl⟩
      have hle : θ (1 - δ) ≤ θ t := hmono h2
      refine htop.timeChange (hYtop1.union hYtop2) ?_ ?_ (hθ' t).ne' x
      · show 1 - ε₁ < t
        linarith
      · rcases le_total (θ t) (1 / 2) with h3 | h3
        · refine Or.inl ⟨h3, ?_⟩
          show 1 - ε₁ < 2 * θ t + 0
          linarith
        · exact Or.inr ⟨h3, Set.mem_univ _⟩
  exact isTimeChange_of_rescale θ hθc hθ' hθ0 hθ1 (fun t x => (key t x).1)
    (fun t x => (key t x).2)

/-- The stack of the product cobordism of the source of a link cobordism with the link cobordism
is a change of time of the link cobordism. -/
theorem isTimeChange_cylinder_stack (S : LinkCobordism L₀ L₁) :
    S.IsTimeChange ((cylinder L₀).stack S) := by
  obtain ⟨ε₀, hε₀, hbot⟩ := S.exists_isCollarOn_bottom
  obtain ⟨ε₁, hε₁, htop⟩ := S.exists_isCollarOn_top
  set δ := min (1 / 4) (min ε₀ ε₁ / 2) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδm : δ ≤ min ε₀ ε₁ / 2 := min_le_right _ _
  have hmpos : 0 < min ε₀ ε₁ := by positivity
  have hδ0 : δ < ε₀ := by linarith [min_le_left ε₀ ε₁]
  have hδ1 : δ < ε₁ := by linarith [min_le_right ε₀ ε₁]
  obtain ⟨θ₁, hθ₁c, hθ₁', hθ₁a, hθ₁b⟩ := exists_glue_affine (f := id) contDiff_id
    (fun t => by simp) (m := 1 / 2) (by norm_num) (1 / 2) (a := 0) (b := δ) hδpos
    (by simp only [id]; linarith)
  obtain ⟨θ, hθc, hθ', hθa, hθb⟩ := exists_glue_affine hθ₁c hθ₁' (m := 1) one_pos 0
    (a := 1 - δ) (b := 1) (by linarith) (by rw [hθ₁b (1 - δ) (by linarith)]; linarith)
  have hθ0 : ∀ t ≤ 0, θ t = t := fun t ht => by
    rw [hθa t (by linarith), hθ₁a t ht]
    rfl
  have hθ1 : ∀ t, 1 ≤ t → θ t = t := fun t ht => by
    rw [hθb t ht]
    ring
  have hθmid : ∀ s ∈ Set.Icc δ (1 - δ), θ s = 1 / 2 * s + 1 / 2 := fun s hs => by
    rw [hθa s hs.2, hθ₁b s hs.1]
  have hmono : Monotone θ := (strictMono_of_deriv_pos hθ').monotone
  have hYl := stack_isPieceOn_left (cylinder L₀) S
  have hYr := stack_isPieceOn_right (cylinder L₀) S
  have hYbot1 := hYl.isCollarOn two_ne_zero (cylinder_isCollarOn L₀)
  have hYbot2 := hYr.isCollarOn two_ne_zero hbot
  have hYtop := hYr.isCollarOn two_ne_zero htop
  have key : ∀ t x, ((x, θ t) ∈ ((cylinder L₀).stack S).carrier ↔ (x, t) ∈ S.carrier) ∧
      ((x, t) ∈ S.carrier → S.coframe (x, t) =
        rescaleCoframe (deriv θ t) (((cylinder L₀).stack S).coframe (x, θ t))) := by
    intro t x
    rcases le_or_gt t δ with h1 | h1
    · have e1 : θ δ = 1 / 2 * δ + 1 / 2 := hθmid δ ⟨le_rfl, by linarith⟩
      have hle : θ t ≤ θ δ := hmono h1
      refine hbot.timeChange (hYbot1.union hYbot2) (lt_of_le_of_lt h1 hδ0) ?_ (hθ' t).ne' x
      rcases le_total (θ t) (1 / 2) with h3 | h3
      · exact Or.inl ⟨h3, Set.mem_univ _⟩
      · refine Or.inr ⟨h3, ?_⟩
        show 2 * θ t + -1 < ε₀
        linarith
    rcases lt_or_ge t (1 - δ) with h2 | h2
    · refine S.isPieceOn_self.timeChange hYr hθmid ⟨h1, h2⟩ (Set.mem_univ t) ?_ (by norm_num)
        (by norm_num) x
      show 1 / 2 ≤ 1 / 2 * t + 1 / 2
      linarith
    · have e1 : θ (1 - δ) = 1 / 2 * (1 - δ) + 1 / 2 := hθmid (1 - δ) ⟨by linarith, le_rfl⟩
      have hle : θ (1 - δ) ≤ θ t := hmono h2
      refine htop.timeChange hYtop ?_ ⟨?_, ?_⟩ (hθ' t).ne' x
      · show 1 - ε₁ < t
        linarith
      · show 1 / 2 ≤ θ t
        linarith
      · show 1 - ε₁ < 2 * θ t + -1
        linarith
  exact isTimeChange_of_rescale θ hθc hθ' hθ0 hθ1 (fun t x => (key t x).1)
    (fun t x => (key t x).2)

/-- Stacking link cobordisms is associative up to a change of time. -/
theorem isTimeChange_stack_assoc (S₁ : LinkCobordism L₀ L₁) (S₂ : LinkCobordism L₁ L₂)
    (S₃ : LinkCobordism L₂ L₃) :
    ((S₁.stack S₂).stack S₃).IsTimeChange (S₁.stack (S₂.stack S₃)) := by
  obtain ⟨ε₀, hε₀, hbot₁⟩ := S₁.exists_isCollarOn_bottom
  obtain ⟨ε₁, hε₁, htop₁⟩ := S₁.exists_isCollarOn_top
  obtain ⟨ε₂, hε₂, htop₂⟩ := S₂.exists_isCollarOn_top
  obtain ⟨ε₃, hε₃, htop₃⟩ := S₃.exists_isCollarOn_top
  set δ := min (1 / 16) (min (min ε₀ ε₁) (min ε₂ ε₃) / 8) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ16 : δ ≤ 1 / 16 := min_le_left _ _
  have hδm : δ ≤ min (min ε₀ ε₁) (min ε₂ ε₃) / 8 := min_le_right _ _
  have hδ0 : 8 * δ ≤ ε₀ := by
    have := (min_le_left (min ε₀ ε₁) (min ε₂ ε₃)).trans (min_le_left ε₀ ε₁)
    linarith
  have hδ1 : 8 * δ ≤ ε₁ := by
    have := (min_le_left (min ε₀ ε₁) (min ε₂ ε₃)).trans (min_le_right ε₀ ε₁)
    linarith
  have hδ2 : 8 * δ ≤ ε₂ := by
    have := (min_le_right (min ε₀ ε₁) (min ε₂ ε₃)).trans (min_le_left ε₂ ε₃)
    linarith
  have hδ3 : 8 * δ ≤ ε₃ := by
    have := (min_le_right (min ε₀ ε₁) (min ε₂ ε₃)).trans (min_le_right ε₂ ε₃)
    linarith
  obtain ⟨θ₁, hθ₁c, hθ₁', hθ₁a, hθ₁b⟩ := exists_glue_affine (f := id) contDiff_id
    (fun t => by simp) (m := 2) two_pos 0 (a := 0) (b := δ) hδpos
    (by simp only [id]; linarith)
  obtain ⟨θ₂, hθ₂c, hθ₂', hθ₂a, hθ₂b⟩ := exists_glue_affine hθ₁c hθ₁' (m := 1) one_pos (1 / 4)
    (a := 1 / 4 - δ) (b := 1 / 4) (by linarith)
    (by rw [hθ₁b (1 / 4 - δ) (by linarith)]; linarith)
  obtain ⟨θ₃, hθ₃c, hθ₃', hθ₃a, hθ₃b⟩ := exists_glue_affine hθ₂c hθ₂' (m := 1 / 2)
    (by norm_num) (1 / 2) (a := 1 / 2 - δ) (b := 1 / 2) (by linarith)
    (by rw [hθ₂b (1 / 2 - δ) (by linarith)]; linarith)
  obtain ⟨θ, hθc, hθ', hθa, hθb⟩ := exists_glue_affine hθ₃c hθ₃' (m := 1) one_pos 0
    (a := 1 - δ) (b := 1) (by linarith) (by rw [hθ₃b (1 - δ) (by linarith)]; linarith)
  have hθ0 : ∀ t ≤ 0, θ t = t := fun t ht => by
    rw [hθa t (by linarith), hθ₃a t (by linarith), hθ₂a t (by linarith), hθ₁a t ht]
    rfl
  have hθ1 : ∀ t, 1 ≤ t → θ t = t := fun t ht => by
    rw [hθb t ht]
    ring
  have hθA : ∀ s ∈ Set.Icc δ (1 / 4 - δ), θ s = 2 * s + 0 := fun s hs => by
    rw [hθa s (by linarith [hs.2]), hθ₃a s (by linarith [hs.2]), hθ₂a s hs.2, hθ₁b s hs.1]
  have hθB : ∀ s ∈ Set.Icc (1 / 4) (1 / 2 - δ), θ s = 1 * s + 1 / 4 := fun s hs => by
    rw [hθa s (by linarith [hs.2]), hθ₃a s hs.2, hθ₂b s hs.1]
  have hθC : ∀ s ∈ Set.Icc (1 / 2) (1 - δ), θ s = 1 / 2 * s + 1 / 2 := fun s hs => by
    rw [hθa s hs.2, hθ₃b s hs.1]
  have hmono : Monotone θ := (strictMono_of_deriv_pos hθ').monotone
  have hX1 := (stack_isPieceOn_left (S₁.stack S₂) S₃).trans (stack_isPieceOn_left S₁ S₂)
  have hX2 := (stack_isPieceOn_left (S₁.stack S₂) S₃).trans (stack_isPieceOn_right S₁ S₂)
  have hX3 := stack_isPieceOn_right (S₁.stack S₂) S₃
  have hY1 := stack_isPieceOn_left S₁ (S₂.stack S₃)
  have hY2 := (stack_isPieceOn_right S₁ (S₂.stack S₃)).trans (stack_isPieceOn_left S₂ S₃)
  have hY3 := (stack_isPieceOn_right S₁ (S₂.stack S₃)).trans (stack_isPieceOn_right S₂ S₃)
  have h4 : (2 : ℝ) * 2 ≠ 0 := by norm_num
  have cX0 := hX1.isCollarOn h4 hbot₁
  have cX1 := hX1.isCollarOn h4 htop₁
  have cX2 := hX2.isCollarOn h4 htop₂
  have cX3 := hX3.isCollarOn two_ne_zero htop₃
  have cY0 := hY1.isCollarOn two_ne_zero hbot₁
  have cY1 := hY1.isCollarOn two_ne_zero htop₁
  have cY2 := hY2.isCollarOn h4 htop₂
  have cY3 := hY3.isCollarOn h4 htop₃
  have key : ∀ t x, ((x, θ t) ∈ (S₁.stack (S₂.stack S₃)).carrier ↔
        (x, t) ∈ ((S₁.stack S₂).stack S₃).carrier) ∧
      ((x, t) ∈ ((S₁.stack S₂).stack S₃).carrier → ((S₁.stack S₂).stack S₃).coframe (x, t) =
        rescaleCoframe (deriv θ t) ((S₁.stack (S₂.stack S₃)).coframe (x, θ t))) := by
    intro t x
    rcases le_or_gt t δ with h1 | h1
    · -- the collar over `L₀`
      have e1 : θ δ = 2 * δ + 0 := hθA δ ⟨le_rfl, by linarith⟩
      have hle : θ t ≤ θ δ := hmono h1
      refine cX0.timeChange cY0 ⟨⟨?_, ?_⟩, ?_⟩ ⟨?_, ?_⟩ (hθ' t).ne' x
      · show t ≤ 1 / 2
        linarith
      · show 2 * t + 0 ≤ 1 / 2
        linarith
      · show 2 * 2 * t + (2 * 0 + 0) < ε₀
        linarith
      · show θ t ≤ 1 / 2
        linarith
      · show 2 * θ t + 0 < ε₀
        linarith
    rcases lt_or_ge t (1 / 4 - δ) with h2 | h2
    · -- the piece of `S₁`
      refine hX1.timeChange hY1 hθA ⟨h1, h2⟩ ⟨?_, ?_⟩ ?_ rfl rfl x
      · show t ≤ 1 / 2
        linarith
      · show 2 * t + 0 ≤ 1 / 2
        linarith
      · show 2 * t + 0 ≤ 1 / 2
        linarith
    rcases le_or_gt t (1 / 4) with h3 | h3
    · -- the collar over `L₁`
      have e1 : θ (1 / 4 - δ) = 2 * (1 / 4 - δ) + 0 := hθA _ ⟨by linarith, le_rfl⟩
      have e2 : θ (1 / 4) = 1 * (1 / 4) + 1 / 4 := hθB _ ⟨le_rfl, by linarith⟩
      have hle1 : θ (1 / 4 - δ) ≤ θ t := hmono h2
      have hle2 : θ t ≤ θ (1 / 4) := hmono h3
      refine cX1.timeChange cY1 ⟨⟨?_, ?_⟩, ?_⟩ ⟨?_, ?_⟩ (hθ' t).ne' x
      · show t ≤ 1 / 2
        linarith
      · show 2 * t + 0 ≤ 1 / 2
        linarith
      · show 1 - ε₁ < 2 * 2 * t + (2 * 0 + 0)
        linarith
      · show θ t ≤ 1 / 2
        linarith
      · show 1 - ε₁ < 2 * θ t + 0
        linarith
    rcases lt_or_ge t (1 / 2 - δ) with h4' | h4'
    · -- the piece of `S₂`
      refine hX2.timeChange hY2 hθB ⟨h3, h4'⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ (by norm_num) (by norm_num) x
      · show t ≤ 1 / 2
        linarith
      · show 1 / 2 ≤ 2 * t + 0
        linarith
      · show 1 / 2 ≤ 1 * t + 1 / 4
        linarith
      · show 2 * (1 * t + 1 / 4) + -1 ≤ 1 / 2
        linarith
    rcases le_or_gt t (1 / 2) with h5 | h5
    · -- the collar over `L₂`
      have e1 : θ (1 / 2 - δ) = 1 * (1 / 2 - δ) + 1 / 4 := hθB _ ⟨by linarith, le_rfl⟩
      have e2 : θ (1 / 2) = 1 / 2 * (1 / 2) + 1 / 2 := hθC _ ⟨le_rfl, by linarith⟩
      have hle1 : θ (1 / 2 - δ) ≤ θ t := hmono h4'
      have hle2 : θ t ≤ θ (1 / 2) := hmono h5
      refine cX2.timeChange cY2 ⟨⟨?_, ?_⟩, ?_⟩ ⟨⟨?_, ?_⟩, ?_⟩ (hθ' t).ne' x
      · show t ≤ 1 / 2
        linarith
      · show 1 / 2 ≤ 2 * t + 0
        linarith
      · show 1 - ε₂ < 2 * 2 * t + (2 * 0 + -1)
        linarith
      · show 1 / 2 ≤ θ t
        linarith
      · show 2 * θ t + -1 ≤ 1 / 2
        linarith
      · show 1 - ε₂ < 2 * 2 * θ t + (2 * -1 + 0)
        linarith
    rcases lt_or_ge t (1 - δ) with h6 | h6
    · -- the piece of `S₃`
      refine hX3.timeChange hY3 hθC ⟨h5, h6⟩ ?_ ⟨?_, ?_⟩ (by norm_num) (by norm_num) x
      · show 1 / 2 ≤ t
        linarith
      · show 1 / 2 ≤ 1 / 2 * t + 1 / 2
        linarith
      · show 1 / 2 ≤ 2 * (1 / 2 * t + 1 / 2) + -1
        linarith
    · -- the collar over `L₃`
      have e1 : θ (1 - δ) = 1 / 2 * (1 - δ) + 1 / 2 := hθC _ ⟨by linarith, le_rfl⟩
      have hle : θ (1 - δ) ≤ θ t := hmono h6
      refine cX3.timeChange cY3 ⟨?_, ?_⟩ ⟨⟨?_, ?_⟩, ?_⟩ (hθ' t).ne' x
      · show 1 / 2 ≤ t
        linarith
      · show 1 - ε₃ < 2 * t + -1
        linarith
      · show 1 / 2 ≤ θ t
        linarith
      · show 1 / 2 ≤ 2 * θ t + -1
        linarith
      · show 1 - ε₃ < 2 * 2 * θ t + (2 * -1 + -1)
        linarith
  exact isTimeChange_of_rescale θ hθc hθ' hθ0 hθ1 (fun t x => (key t x).1)
    (fun t x => (key t x).2)

/-- Up to the height `1 / 2`, the slices of a stack are the slices of its first cobordism. -/
theorem stack_slice_of_le (S : LinkCobordism L₀ L₁) (T : LinkCobordism L₁ L₂) {t : ℝ}
    (ht : t ≤ 1 / 2) :
    {x | (x, t) ∈ (S.stack T).carrier} = {x | (x, 2 * t) ∈ S.carrier} := by
  ext x
  have h := (stack_isPieceOn_left S T t ht x).1
  rw [add_zero] at h
  exact h

/-- From the height `1 / 2` on, the slices of a stack are the slices of its second cobordism. -/
theorem stack_slice_of_ge (S : LinkCobordism L₀ L₁) (T : LinkCobordism L₁ L₂) {t : ℝ}
    (ht : 1 / 2 ≤ t) :
    {x | (x, t) ∈ (S.stack T).carrier} = {x | (x, 2 * t - 1) ∈ T.carrier} := by
  ext x
  have h := (stack_isPieceOn_right S T t ht x).1
  rw [← sub_eq_add_neg] at h
  exact h

/-- The stack of two generic link cobordisms is generic. -/
theorem IsGeneric.stack {S : LinkCobordism L₀ L₁} {T : LinkCobordism L₁ L₂} (hS : S.IsGeneric)
    (hT : T.IsGeneric) : (S.stack T).IsGeneric := by
  refine ((hS.image fun s => s / 2).union (hT.image fun s => (s + 1) / 2)).subset ?_
  rintro t ⟨ht, hbad⟩
  rcases le_total t (1 / 2) with h | h
  · refine Or.inl ⟨2 * t, ⟨⟨by linarith [ht.1], by linarith⟩, fun hex => hbad ?_⟩, by ring⟩
    obtain ⟨n, L, D, hD, hL⟩ := hex
    exact ⟨n, L, D, hD, hL.trans (stack_slice_of_le S T h).symm⟩
  · refine Or.inr ⟨2 * t - 1, ⟨⟨by linarith, by linarith [ht.2]⟩, fun hex => hbad ?_⟩, by ring⟩
    obtain ⟨n, L, D, hD, hL⟩ := hex
    exact ⟨n, L, D, hD, hL.trans (stack_slice_of_ge S T h).symm⟩

/-- The product cobordism of a link whose vertical projection is a link diagram is generic: all
its slices are the link. -/
theorem isGeneric_cylinder {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf L) : (cylinder L).IsGeneric := by
  refine Set.finite_empty.subset ?_
  rintro t ⟨-, hbad⟩
  exact hbad ⟨n, L, D, hD, rfl⟩

/-- A change of time of a generic link cobordism is generic. -/
theorem IsTimeChange.isGeneric {S S' : LinkCobordism L₀ L₁} (h : S.IsTimeChange S')
    (hS : S.IsGeneric) : S'.IsGeneric := by
  obtain ⟨θ, hθ, hpos, hid, himg, -⟩ := h
  have hmono : StrictMono θ := strictMono_of_deriv_pos hpos
  have hsurj : Function.Surjective θ :=
    surjective_of_eq_id_outside hθ.continuous (fun t ht => hid t (Or.inl ht))
      fun t ht => hid t (Or.inr ht)
  refine (hS.image θ).subset ?_
  rintro t' ⟨ht', hbad⟩
  obtain ⟨t, rfl⟩ := hsurj t'
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · by_contra hlt
      have h1 := hid t (Or.inl (not_le.1 hlt).le)
      rw [h1] at ht'
      exact hlt ht'.1
    · by_contra hlt
      have h1 := hid t (Or.inr (not_le.1 hlt).le)
      rw [h1] at ht'
      exact hlt ht'.2
  refine ⟨t, ⟨ht, fun hex => hbad ?_⟩, rfl⟩
  obtain ⟨n, L, D, hD, hL⟩ := hex
  refine ⟨n, L, D, hD, hL.trans ?_⟩
  ext x
  exact (mem_iff_of_image_timeMap_eq hmono.injective himg t x).symm

/-- A change of time is an isotopy relative to the boundary: the reparametrization of the time is
joined to the identity through reparametrizations. -/
theorem IsTimeChange.isotopicB {S S' : LinkCobordism L₀ L₁} (h : S.IsTimeChange S') :
    S.IsotopicB S' := by
  obtain ⟨θ, hθ, hpos, hid, himg, hch⟩ := h
  let g : ℝ → ℝ → ℝ := fun u t => t + Real.smoothTransition u * (θ t - t)
  have hgc : ∀ u, ContDiff ℝ ∞ (g u) := fun u =>
    contDiff_id.add (contDiff_const.mul (hθ.sub contDiff_id))
  have hθd : ∀ t, HasDerivAt θ (deriv θ t) t := fun t =>
    (hθ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hgd : ∀ u t, HasDerivAt (g u) (1 + Real.smoothTransition u * (deriv θ t - 1)) t :=
    fun u t => (hasDerivAt_id t).add (((hθd t).sub (hasDerivAt_id t)).const_mul _)
  have hg' : ∀ u t, 0 < deriv (g u) t := by
    intro u t
    rw [(hgd u t).deriv]
    have h3 := Real.smoothTransition.nonneg u
    have h4 := Real.smoothTransition.le_one u
    have h5 := hpos t
    rcases le_or_gt (Real.smoothTransition u) (1 / 2) with h8 | h8
    · nlinarith [mul_nonneg h3 h5.le]
    · nlinarith [mul_nonneg (sub_nonneg.2 h8.le) h5.le]
  have hg0 : ∀ u t, t ≤ 0 → g u t = t := fun u t ht => by simp [g, hid t (Or.inl ht)]
  have hg1 : ∀ u t, 1 ≤ t → g u t = t := fun u t ht => by simp [g, hid t (Or.inr ht)]
  have hsurj : ∀ u, Function.Surjective (g u) := fun u =>
    surjective_of_eq_id_outside (hgc u).continuous (hg0 u) (hg1 u)
  choose e he hesymm using fun u => exists_equiv_of_deriv_pos (hgc u) (hg' u) (hsurj u)
  have hec : ∀ u, ContDiff ℝ ∞ (e u) := fun u => by
    have : ⇑(e u) = g u := funext (he u)
    rw [this]
    exact hgc u
  have he1 : ∀ t, e 1 t = θ t := fun t => by
    rw [he]
    simp [g, Real.smoothTransition.one]
  have hΨ : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, e 1 p.2)) =
      fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2) := by
    funext p
    rw [he1]
  refine ⟨fun u => timeDiffeo (e u) (hec u) (hesymm u), ?_, ?_, ?_, ?_, ?_⟩
  · have : (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
        timeDiffeo (e p.1) (hec p.1) (hesymm p.1) p.2) =
        fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
          (p.2.1, p.2.2 + Real.smoothTransition p.1 * (θ p.2.2 - p.2.2)) := by
      funext p
      rw [timeDiffeo_apply, he]
    rw [this]
    have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    exact (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add
      ((hs.comp contDiff_fst).mul ((hθ.comp (contDiff_snd.comp contDiff_snd)).sub
        (contDiff_snd.comp contDiff_snd))))
  · intro p
    rw [timeDiffeo_apply, he]
    simp [g, Real.smoothTransition.zero]
  · rintro u p (hp | hp)
    · rw [timeDiffeo_apply, he, hg0 u _ hp]
    · rw [timeDiffeo_apply, he, hg1 u _ hp]
  · rw [← himg]
    exact congrArg (fun f => f '' S.carrier) hΨ
  · intro V φ hφ
    have hfun : (⇑(timeDiffeo (e 1) (hec 1) (hesymm 1)) ∘ φ) = fun q => ((φ q).1, θ (φ q).2) := by
      funext q
      show ((φ q).1, e 1 (φ q).2) = _
      rw [he1]
    rw [hfun]
    exact hch V φ hφ

end LinkCobordism

end Knot
