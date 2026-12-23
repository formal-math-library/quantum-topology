/-
Isotopies at rest near an anchor are consistent.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Consistent

/-!
# Isotopies at rest near an anchor

During a short time an isotopy at rest near an anchor moves the boundary of a side off the spines of
its function, so near this boundary it agrees with an isotopy at rest near the spines. Therefore the
steps along such isotopies are consistent.

## Main results

* `FurtherTheory.FloerNaturality.SideFunctor.IsConsistent.of_isIsotopyOn`.
-/

noncomputable section

open CategoryTheory Set Filter Function FloerAnalysis
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Composites of diffeomorphisms isotopic to the identity are isotopic to it. -/
theorem isIsotopicToId_comp {X : BasedThreeManifold} {d e : BasedDiffeomorphism X X}
    (hd : d.IsIsotopicToId) (he : e.IsIsotopicToId) : (e.comp d).IsIsotopicToId := by
  obtain ⟨i, hi, Ψ, hΨ, h0, h1⟩ := hd
  obtain ⟨j, hj, Φ, hΦ, k0, k1⟩ := he
  exact ⟨(Φ 0).comp (Ψ 0), fun x => by
    rw [BasedDiffeomorphism.comp_apply, h0, hi, k0, hj], fun t => (Φ t).comp (Ψ t),
    hΦ.comp (contMDiff_fst.prodMk hΨ), fun _ => rfl, fun x => by
      rw [BasedDiffeomorphism.comp_apply, BasedDiffeomorphism.comp_apply, h1, k1]⟩

/-- The inverse of a diffeomorphism isotopic to the identity is isotopic to it. -/
theorem isIsotopicToId_inv {X : BasedThreeManifold} {d : BasedDiffeomorphism X X}
    (hd : d.IsIsotopicToId) : d.inv.IsIsotopicToId := by
  obtain ⟨i, hi, Ψ, hΨ, h0, h1⟩ := hd
  obtain rfl : i = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hi
  have h := BasedDiffeomorphism.isIsotopicToId_comp_inv (d := d)
    (d' := BasedDiffeomorphism.id X) ⟨fun t => Ψ (1 - t), hΨ.comp ((ContDiff.contMDiff
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 1 - t)).comp contMDiff_fst |>.prodMk contMDiff_snd),
      fun x => by simpa using h1 x, fun x => by simpa using h0 x⟩
  rwa [BasedDiffeomorphism.id_comp] at h

/-- A homeomorphism of a connected space which is the identity near the zeros of a function, of
which there are some, keeps the set where the function is negative. -/
theorem image_neg_eq_of_eventually_eq {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    {f : M → ℝ} (hf : Continuous f) {w : M} (hw : f w = 0) (r : M ≃ₜ M)
    (hr : ∀ x, f x = 0 → ∀ᶠ y in 𝓝 x, r y = y) : r '' {x | f x < 0} = {x | f x < 0} := by
  have key : ∀ r : M ≃ₜ M, (∀ x, f x = 0 → ∀ᶠ y in 𝓝 x, r y = y) → ∀ x, f x < 0 → f (r x) < 0 := by
    intro r hr
    have hfix : ∀ x, f (r x) = 0 → f x = 0 := fun x hx => by
      have h1 : r (r x) = r x := (hr _ hx).self_of_nhds
      rwa [r.injective h1] at hx
    have hcl : IsClopen {x | f x < 0 ∧ 0 < f (r x)} := by
      refine ⟨isClosed_of_closure_subset fun x hx => ?_,
        (isOpen_lt hf continuous_const).inter (isOpen_lt continuous_const (hf.comp r.continuous))⟩
      have h0 : closure {y | f y < 0 ∧ 0 < f (r y)} ⊆ {y | f y ≤ 0} ∩ {y | 0 ≤ f (r y)} :=
        closure_minimal (fun y hy => ⟨hy.1.le, hy.2.le⟩) ((isClosed_le hf continuous_const).inter
          (isClosed_le continuous_const (hf.comp r.continuous)))
      have h1 := h0 hx
      have h2 : f x ≠ 0 := fun h0 => by
        obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hx _ (hr x h0)
        rw [mem_ofPred_eq] at hy
        rw [mem_ofPred_eq, hy] at hy'
        exact hy'.1.asymm hy'.2
      exact ⟨lt_of_le_of_ne h1.1 h2, lt_of_le_of_ne h1.2 fun h => h2 (hfix x h.symm)⟩
    intro x hx
    rcases isClopen_iff.1 hcl with h | h
    · by_contra! h'
      have h2 : 0 < f (r x) := lt_of_le_of_ne h' fun h0 => hx.ne (hfix x h0.symm)
      exact (h ▸ (⟨hx, h2⟩ : x ∈ {x | f x < 0 ∧ 0 < f (r x)}) : x ∈ (∅ : Set M))
    · have : w ∈ {x | f x < 0 ∧ 0 < f (r x)} := h ▸ mem_univ w
      exact absurd hw this.1.ne
  refine Subset.antisymm ?_ fun x hx =>
    ⟨r.symm x, key r.symm (fun y hy => ?_) x hx, r.apply_symm_apply x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact key r hr x hx
  · exact (hr y hy).mono fun z hz => r.injective (by rw [r.apply_symm_apply, hz])

/-- The spines are closed. -/
theorem isClosed_spines {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    {f : M → ℝ} {Z : M → E3} {φ : ℝ → M → M} (hf : IsFlowCut Z f) (hφ : IsFlowOf φ Z) :
    IsClosed (spines φ f) :=
  (isOpen_iff_mem_nhds.2 fun _ hx => (hf.contMDiffAt_crossTime hφ hx).1).isClosed_compl

namespace SideFunctor

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {g : X.carrier → ℝ} {Z : X.carrier → E3} {E : Set X.carrier} {m m' : X.carrier}
  {p p' : (X.carrier → ℝ) × (X.carrier → E3)} {U U' : BasedSide X}

/-- The image of an anchored function. -/
def pushPair (e : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier) (p : (X.carrier → ℝ) × (X.carrier → E3)) :
    (X.carrier → ℝ) × (X.carrier → E3) := (p.1 ∘ e.symm, pushField e p.2)

/-- A diffeomorphism at rest near the anchor carries the side of an anchored function to that of its
image. -/
theorem IsSideOf.pushPair (hp : IsSideOf g Z E p U) (d : BasedDiffeomorphism X X)
    (hd : ∀ x ∈ E, ∀ᶠ y in 𝓝 x, d y = y) :
    IsSideOf g Z E (pushPair d.toDiffeomorph p) (U.image d) := by
  refine ⟨hp.1.pushField d.toDiffeomorph hd, ?_⟩
  show d.toDiffeomorph '' U.carrier = {x | p.1 (d.toDiffeomorph.symm x) < 0}
  rw [hp.2]
  exact d.toDiffeomorph.toHomeomorph.image_eq_preimage_symm {x | p.1 x < 0}

/-- A diffeomorphism which is the identity on a neighbourhood of the spines and the anchor is
consistent. -/
theorem IsConsistent.of_carry (hS : S.IsSimpleOffParallels) (hE : IsAnchor g Z E X.basepoint m m')
    (hp : IsSideOf g Z E p U) (hp' : IsSideOf g Z E p' U') {ψ : ℝ → X.carrier → X.carrier}
    (hψ : IsFlowOf ψ p.2) {N : Set X.carrier} (hN : IsOpen N) (hsN : spines ψ p.1 ⊆ N) (hEN : E ⊆ N)
    (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' U.carrier = U'.carrier) (hdN : ∀ x ∈ N, d x = x) :
    S.IsConsistent g Z E p p' (S.carry d hd h) := by
  have hev : ∀ x ∈ N, ∀ᶠ y in 𝓝 x, d y = y := fun x hx => by
    filter_upwards [hN.mem_nhds hx] with y hy using hdN y hy
  refine .of_isOpen hS hE hp hp' hψ hN hsN hEN (fun B hB hU hU' => .carry d hd hU hU' h fun x hx =>
    hev x (hB hx)) (hp.1.ordered.pushField d.toDiffeomorph) ?_ fun x hx =>
      (eventuallyEq_of_eventually_eq (hev x hx) p.1 p.2).1.eq_of_nhds
  rw [← h, hp.2]
  exact d.toDiffeomorph.toHomeomorph.image_eq_preimage_symm {x | p.1 x < 0}

/-- The identity acts as the identity. -/
theorem IsLocal.carry_eq_refl (hl : S.IsLocal) (d : BasedDiffeomorphism X X)
    (hd : d.IsIsotopicToId) (h : d.toDiffeomorph '' U.carrier = U.carrier) (hid : ∀ x, d x = x) :
    S.carry d hd h = Iso.refl _ :=
  hl.carry_of_germ d hd U h fun _ _ => Eventually.of_forall hid

/-- The anchor holds the basepoint. -/
theorem mem_anchor (hE : IsAnchor g Z E X.basepoint m m') (hp : IsAnchored g Z E p.1 p.2) :
    X.basepoint ∈ E := by
  have hX := hp.ordered.splitting.pseudoGradient.contMDiff_field
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX
  rw [(hE.eq_insert hφ hX fun x hx => (hp.eq x hx).2).1]
  exact .inr (.inr ⟨0, hφ.map_zero _⟩)

/-- Isotopies at rest near the anchor are consistent for a short time. -/
theorem IsConsistent.eventually_of_isIsotopyOn (hS : S.IsSimpleOffParallels) (hl : S.IsLocal)
    (hE : IsAnchor g Z E X.basepoint m m') (hp : IsSideOf g Z E p U) {P : Set X.carrier}
    {Ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} (hΨ : IsIsotopyOn univ P Ψ)
    (hP : ∀ x ∈ E, P ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (p' : (X.carrier → ℝ) × (X.carrier → E3)) (U' : BasedSide X),
      IsSideOf g Z E p' U' → ∀ (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
      (h : d.toDiffeomorph '' U.carrier = U'.carrier), (∀ x, d x = Ψ t x) →
        S.IsConsistent g Z E p p' (S.carry d hd h) := by
  have hw := mem_anchor hE hp.1
  have hs := hp.1.ordered.splitting
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hs.pseudoGradient.contMDiff_field
  have hpw : p.1 X.basepoint = 0 := (hp.1.eq _ hw).1.eq_of_nhds.trans hE.apply_eq
  have hfc : Continuous p.1 := hs.cut.contMDiff.continuous
  have hK : IsCompact {x | p.1 x = 0} := (isClosed_eq hfc continuous_const).isCompact
  have hO : IsOpen ((spines ψ p.1 ∪ E) \ interior P)ᶜ :=
    (((isClosed_spines hs.cut hψ).union hE.isClosed).sdiff isOpen_interior).isOpen_compl
  set O : Set X.carrier := ((spines ψ p.1 ∪ E) \ interior P)ᶜ
  have hKO : ∀ x, p.1 x = 0 → x ∈ O := fun x hx ⟨h1, h2⟩ => h1.elim
    (fun h1 => h1 ⟨0, by rwa [hψ.map_zero]⟩) fun h1 => h2 (mem_interior_iff_mem_nhds.2 (hP x h1))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ {x | p.1 x = 0}, Ψ t x ∈ O :=
    hK.eventually_forall_of_forall_eventually fun x hx =>
      hΨ.contMDiff.continuous.continuousAt.eventually (hO.mem_nhds (by
        show Ψ 0 x ∈ O
        rw [hΨ.apply_zero]
        exact hKO x hx))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht p' U' hp' d hd h hdΨ
  -- the isotopy up to this time, made to rest near the spines
  have hΨ' : IsIsotopyOn univ P fun u => Ψ (u * t) := ⟨hΨ.contMDiff.comp
    ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd), fun x => by
      simpa using hΨ.apply_zero x, fun _ => hΨ.eq_of_notMem _, fun _ => hΨ.eq_of_mem _⟩
  obtain ⟨L, hLO, hL, N', hN', hKN, Φ, hΦ, hΦΨ⟩ := hΨ'.exists_localised hK hO fun u hu x hx =>
    hball (u * t) (by
      rw [mem_ball_zero_iff, norm_mul] at *
      exact (mul_le_of_le_one_left (norm_nonneg t) (by
        rw [Real.norm_of_nonneg hu.1]; exact hu.2)).trans_lt ht) x hx
  have hΦw : IsIsotopyOn L {X.basepoint} Φ := ⟨hΦ.contMDiff, hΦ.apply_zero, hΦ.eq_of_notMem,
    fun t x hx => hΦ.eq_of_mem t x (hx ▸ mem_of_mem_nhds (hP _ hw))⟩
  set e := hΦw.based 1
  have he := hΦw.isIsotopicToId 1
  have hde : ∀ x ∈ N', e.inv (d x) = x := fun x hx => by
    have h1 : Φ 1 x = Ψ t x := by simpa using hΦΨ 1 x hx
    rw [hdΨ, ← h1]
    exact e.inv_apply_apply x
  set r := e.inv.comp d
  have hr : r.IsIsotopicToId := isIsotopicToId_comp hd (isIsotopicToId_inv he)
  have hrU : r.toDiffeomorph '' U.carrier = U.carrier := by
    rw [hp.2]
    exact image_neg_eq_of_eventually_eq hfc hpw r.toDiffeomorph.toHomeomorph fun x hx => by
      filter_upwards [hN'.mem_nhds (hKN hx)] with y hy using hde y hy
  have heU : e.toDiffeomorph '' U.carrier = U'.carrier := by
    rw [← h]
    conv_lhs => rw [← hrU, image_image]
    exact image_congr fun x _ => e.apply_inv_apply (d x)
  rw [← S.carry_trans r e d hr he hd hrU heU (fun x => (e.apply_inv_apply (d x)).symm) h,
    hl.carry_of_germ r hr U hrU fun x hx => ?_, Iso.refl_trans]
  · have hN : spines ψ p.1 ∪ E ⊆ interior P ∪ Lᶜ := fun x hx => or_iff_not_imp_right.2 fun hxL =>
      by_contra fun hxP => hLO (not_not.1 hxL) ⟨hx, hxP⟩
    exact .of_carry hS hE hp hp' hψ (isOpen_interior.union hL.isClosed.isOpen_compl)
      (subset_union_left.trans hN) (subset_union_right.trans hN) e he heU fun x hx => hx.elim
        (fun hx => hΦ.eq_of_mem 1 x (interior_subset hx)) fun hx => hΦ.eq_of_notMem 1 x hx
  · have hxK : p.1 x = 0 := by
      have h1 := frontier_lt_subset_eq hfc continuous_const (hp.2 ▸ hx)
      exact h1
    filter_upwards [hN'.mem_nhds (hKN hxK)] with y hy using hde y hy

/-- **Isotopies at rest near the anchor are consistent.** -/
theorem IsConsistent.of_isIsotopyOn (hS : S.IsSimpleOffParallels) (hl : S.IsLocal)
    (hE : IsAnchor g Z E X.basepoint m m') (hp : IsSideOf g Z E p U) (hp' : IsSideOf g Z E p' U')
    {P : Set X.carrier} {Ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} (hΨ : IsIsotopyOn univ P Ψ)
    (hP : ∀ x ∈ E, P ∈ 𝓝 x) (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
    (hdΨ : ∀ x, d x = Ψ 1 x) (h : d.toDiffeomorph '' U.carrier = U'.carrier) :
    S.IsConsistent g Z E p p' (S.carry d hd h) := by
  have hw := mem_anchor hE hp.1
  have hΨw : IsIsotopyOn univ {X.basepoint} Ψ := ⟨hΨ.contMDiff, hΨ.apply_zero, hΨ.eq_of_notMem,
    fun t x hx => hΨ.eq_of_mem t x (hx ▸ mem_of_mem_nhds (hP _ hw))⟩
  have hΨE : ∀ t, ∀ x ∈ E, ∀ᶠ y in 𝓝 x, hΨw.based t y = y := fun t x hx => by
    filter_upwards [hP x hx] with y hy using hΨ.eq_of_mem t y hy
  -- the sides at the different times
  set q : ℝ → (X.carrier → ℝ) × (X.carrier → E3) := fun t => pushPair (Ψ t) p
  have hq : ∀ t, IsSideOf g Z E (q t) (U.image (hΨw.based t)) := fun t =>
    hp.pushPair (hΨw.based t) (hΨE t)
  set c : ∀ t, S.obj U ≅ S.obj (U.image (hΨw.based t)) := fun t =>
    S.carry (hΨw.based t) (hΨw.isIsotopicToId t) rfl
  have hc : ∀ s t, ((hΨw.based t).comp (hΨw.based s).inv).IsIsotopicToId := fun s t =>
    isIsotopicToId_comp (isIsotopicToId_inv (hΨw.isIsotopicToId s)) (hΨw.isIsotopicToId t)
  have himg : ∀ s t, ((hΨw.based t).comp (hΨw.based s).inv).toDiffeomorph ''
      (U.image (hΨw.based s)).carrier = (U.image (hΨw.based t)).carrier := fun s t => by
    refine (image_image _ _ _).trans (image_congr fun x _ => ?_)
    exact congrArg (hΨw.based t) ((hΨw.based s).inv_apply_apply x)
  have hcar : ∀ s t, (c s).symm ≪≫ c t = S.carry _ (hc s t) (himg s t) := fun s t => by
    rw [show c t = c s ≪≫ S.carry _ (hc s t) (himg s t) from (S.carry_trans (hΨw.based s)
      ((hΨw.based t).comp (hΨw.based s).inv) (hΨw.based t) _ _ _ _ _
      (fun x => congrArg (hΨw.based t) ((hΨw.based s).inv_apply_apply x).symm) _).symm,
      ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
  have hloc : ∀ s, ∀ᶠ t in 𝓝 s, S.IsConsistent g Z E (q s) (q t) ((c s).symm ≪≫ c t) := fun s => by
    have hΨs : IsIsotopyOn univ P fun u => (Ψ s).symm.trans (Ψ (s + u)) :=
      ⟨hΨ.contMDiff.comp ((contMDiff_const.add contMDiff_fst).prodMk
        ((Ψ s).symm.contMDiff.comp contMDiff_snd)), fun x => by simp, fun _ x hx =>
        absurd (mem_univ x) hx, fun u x hx => by
          have h1 : (Ψ s).symm x = x := (Ψ s).symm_apply_eq.2 (hΨ.eq_of_mem s x hx).symm
          simp [h1, hΨ.eq_of_mem _ x hx]⟩
    have h2 : Tendsto (fun t : ℝ => t - s) (𝓝 s) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
    filter_upwards [h2.eventually
      (IsConsistent.eventually_of_isIsotopyOn hS hl hE (hq s) hΨs hP)] with t ht
    rw [hcar]
    refine ht _ _ (hq t) _ _ _ fun x => ?_
    show Ψ t ((Ψ s).symm x) = Ψ (s + (t - s)) ((Ψ s).symm x)
    rw [add_sub_cancel]
  have : IsTrans ℝ fun s t => S.IsConsistent g Z E (q s) (q t) ((c s).symm ≪≫ c t) :=
    ⟨fun s t u hst htu => by simpa using hst.trans hE (hq t) htu⟩
  have : Std.Symm fun s t => S.IsConsistent g Z E (q s) (q t) ((c s).symm ≪≫ c t) :=
    ⟨fun s t hst => by simpa using hst.symm⟩
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hp.1.ordered.splitting.pseudoGradient.contMDiff_field
  have h0 : S.IsConsistent g Z E p (q 0) (c 0) := .of_carry hS hE hp (hq 0) hψ isOpen_univ
    (subset_univ _) (subset_univ _) _ _ _ fun x _ => hΨ.apply_zero x
  have h1 := (h0.trans hE (hq 0) (PreconnectedSpace.induction₂ _ hloc inferInstance 0 1)).trans hE
    (hq 1) (.refl hS (hq 1) (p' := p') (by
      obtain rfl : d = hΨw.based 1 := BasedDiffeomorphism.ext hdΨ
      exact ⟨hp'.1, h.trans hp'.2⟩))
  obtain rfl : d = hΨw.based 1 := BasedDiffeomorphism.ext hdΨ
  obtain rfl : U.image (hΨw.based 1) = U' := BasedSide.ext h
  simpa using h1

end SideFunctor

end FurtherTheory.FloerNaturality

end
