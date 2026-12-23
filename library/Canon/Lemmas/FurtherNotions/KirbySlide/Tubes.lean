/-
A foot of a 1-handle moves with its legs from one tube to another one.
-/
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.FurtherNotions.KirbySlide.ImplantedIsotopy
import Canon.Lemmas.FurtherNotions.KirbySteps.Push
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.TransportIsotopy

/-!
# A foot of a 1-handle changes tubes

Two tubes in the front boundary of a handlebody end in the same way.  In the one tube there are a
foot of a further 1-handle and a part of a framed link; the foot moves up to the common end and then
down in the other tube, and the link goes along.  This is a 2-deformation, also when the tubes run
over the other 1-handles.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.twoEquivalent_of_tubes`: the foot changes tubes.
* `FurtherNotions.RelativeHandlebody.Handlebody.twoEquivalent_of_tubes_add`: the same for tubes of
  different lengths with vertical legs.
-/

open Set Function Manifold Metric Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- **A foot changes tubes.**  The tubes `e` and `e'` in the front boundary of `V` are equal above
the height `t₁`.  The handlebodies `W` and `W'` have one 1-handle more than `V`.  The foot `true` of
this handle and the part `P` of the link lie in the tube `e` for `W`, and in the same places of the
tube `e'` for `W'`.  The other foot and the part `E` of the link lie off both tubes. -/
theorem Handlebody.twoEquivalent_of_tubes {s t : ℕ} {V : OneHandlebody s t} {W W' : Handlebody s t}
    {φ φ' : AttachingMap} (hφ : φ ∈ W.handles) (hφ' : φ' ∈ W'.handles)
    (hV : W.toOneHandlebody.erase {φ} = V) (hV' : W'.toOneHandlebody.erase {φ'} = V)
    {O K : Set (ℝ × ℝ)} {l a t₁ r : ℝ} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hla : l < a) (har : a < r) (ht : t₁ < r) {e e' : (ℝ × ℝ) × ℝ → V.region.Front}
    (he : ∀ q ∈ O ×ˢ Ioo l r, IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ e q)
    (he' : ∀ q ∈ O ×ˢ Ioo l r, IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ e' q)
    (hinj : InjOn e (O ×ˢ Ioo l r)) (hinj' : InjOn e' (O ×ˢ Ioo l r))
    (heq : EqOn e e' (O ×ˢ Ioo t₁ r)) {x₀ : V.region.Front} {κ : Space → (ℝ × ℝ) × ℝ}
    (hκ : ∀ v ∈ closedBall (0 : Space) 2, κ v ∈ K ×ˢ Ico a r ∧
      V.region.point x₀ (φ true v) = e (κ v) ∧ V.region.point x₀ (φ' true v) = e' (κ v))
    (hfalse : ∀ v ∈ closedBall (0 : Space) 2, φ' false v = φ false v ∧
      V.region.point x₀ (φ false v) ∉ e '' (O ×ˢ Ioo l r) ∪ e' '' (O ×ˢ Ioo l r))
    {P : Set ((ℝ × ℝ) × ℝ)} (hP : P ⊆ K ×ˢ Ico a r) {E : Set V.region.Front}
    (hE : Disjoint E (e '' (O ×ˢ Ioo l r) ∪ e' '' (O ×ˢ Ioo l r)))
    (hL : ∀ p ∈ W.region.outside, p ∈ W.trace ↔ V.region.point x₀ p ∈ E ∪ e '' P)
    (hL' : ∀ p ∈ W'.region.outside, p ∈ W'.trace ↔ V.region.point x₀ p ∈ E ∪ e' '' P) :
    W.TwoEquivalent W' := by
  subst hV
  -- the isotopy runs upwards in the first tube and then downwards in the second one
  obtain ⟨c, hc, hcr⟩ := exists_between (max_lt har ht)
  obtain ⟨Φ, hΦ, hmono, hΦ1⟩ := exists_isSupportedFamily_translate (l := l) (r := r) (a := a)
    (b := a) (c := c - a) hla (by linarith [le_max_left a t₁]) har (by linarith)
  obtain ⟨β, hβ, -, hβ1, C, hCc, hCO, hβ0⟩ := exists_contDiff_eq_one_near hK hO hKO
  have hΘ := hΦ.fibre_snd hβ hCc hCO hβ0
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨ψ, hψ, hoff, hon⟩ :=
    exists_isCompactlySupportedIsotopy hΘ (hO.prod isOpen_Ioo) he hinj
  obtain ⟨ψ', hψ', hoff', hon'⟩ :=
    exists_isCompactlySupportedIsotopy hΘ' (hO.prod isOpen_Ioo) he' hinj'
  have hKU : K ×ˢ Ico a r ⊆ O ×ˢ Ioo l r := prod_mono hKO fun z hz => ⟨hla.trans_le hz.1, hz.2⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (ψ 1).trans (ψ' 1) := ⟨_, rfl⟩
  have hgP : ∀ q ∈ K ×ˢ Ico a r, g (e q) = e' q := fun q hq => by
    have h1 : (q.1, Φ (1 * β q.1) q.2) ∈ O ×ˢ Ioo t₁ r := by
      refine ⟨hKO hq.1, ?_, ((hΦ.mem_iff _ _).2 (hKU hq).2).2⟩
      rw [one_mul, (eventually_nhdsSet_iff_forall.1 hβ1 _ hq.1).self_of_nhds]
      have h2 := hmono.monotone hq.2.1
      rw [hΦ1 a ⟨le_rfl, le_rfl⟩, add_sub_cancel] at h2
      exact (le_max_right a t₁).trans_lt (hc.trans_le h2)
    rw [hg, Diffeomorph.coe_trans, comp_apply, hon 1 q (hKU hq), heq h1,
      hon' 1 _ (hΘ.mapsTo 1 (hKU hq)), (hinv 1 q).1]
  have hgE : ∀ x ∉ e '' (O ×ˢ Ioo l r) ∪ e' '' (O ×ˢ Ioo l r), g x = x := fun x hx => by
    rw [hg, Diffeomorph.coe_trans, comp_apply, hoff 1 x fun h => hx (Or.inl h),
      hoff' 1 x fun h => hx (Or.inr h)]
  -- it carries the 1-handle to the 1-handle
  have hh : W'.height = W.height := (congrArg OneHandlebody.height hV' :)
  have hs : W'.handles \ {φ'} = W.handles \ {φ} := (congrArg OneHandlebody.handles hV' :)
  have h1 : ∀ χ, χ ∈ W.handles \ (W.handles \ {φ}) ↔ χ = φ := fun χ => by
    rw [sdiff_sdiff_cancel_left (singleton_subset_iff.2 hφ), mem_singleton_iff]
  have h1' : ∀ χ, χ ∈ W'.handles \ (W.handles \ {φ}) ↔ χ = φ' := fun χ => by
    rw [← hs, sdiff_sdiff_cancel_left (singleton_subset_iff.2 hφ'), mem_singleton_iff]
  have hfeet : Region.SendsFeet g φ φ' := by
    refine ⟨false, LinearIsometryEquiv.refl ℝ Space, fun b v hv => ?_⟩
    have hp := OneHandlebody.apply_mem_outside_of_subset (V := W.toOneHandlebody.erase {φ})
      (V₁ := W.toOneHandlebody) rfl sdiff_subset ((h1 φ).2 rfl) b hv
    have hq := OneHandlebody.apply_mem_outside_of_subset (V := W.toOneHandlebody.erase {φ})
      (V₁ := W'.toOneHandlebody) hh (hs.ge.trans sdiff_subset) ((h1' φ').2 rfl) b hv
    refine ⟨hp, by simpa using hq, ?_⟩
    rw [← Region.point_of_mem (x₀ := x₀), ← Region.point_of_mem (x₀ := x₀)]
    cases b
    · rw [hgE _ (hfalse v hv).2]
      simp [(hfalse v hv).1]
    · obtain ⟨h2, h3, h4⟩ := hκ v hv
      rw [h3, hgP _ h2, ← h4]
      simp
  have ht : OneHandlebody.IsTransport g W.toOneHandlebody W'.toOneHandlebody :=
    ⟨rfl, hh, sdiff_subset, hs.ge.trans sdiff_subset,
      fun χ hχ => ⟨φ', (h1' φ').2 rfl, (h1 χ).1 hχ ▸ hfeet⟩,
      fun χ hχ => ⟨φ, (h1 φ).2 rfl, (h1' χ).1 hχ ▸ hfeet⟩⟩
  -- and the link to the link
  have himg : ∀ x, g x ∈ E ∪ e' '' P ↔ x ∈ E ∪ e '' P := fun x => by
    constructor
    · rintro (h | ⟨q, hq, h⟩)
      · exact Or.inl (g.injective (hgE _ (disjoint_left.1 hE h)) ▸ h)
      · exact Or.inr ⟨q, hq, g.injective ((hgP q (hP hq)).trans h)⟩
    · rintro (h | ⟨q, hq, rfl⟩)
      · exact Or.inl ((hgE x (disjoint_left.1 hE h)).symm ▸ h)
      · exact Or.inr ⟨q, hq, (hgP q (hP hq)).symm⟩
  have hL'' : Handlebody.IsTransport g W W' := by
    refine ⟨ht, fun p q hpq => ?_⟩
    have hm := ht.isMatching.mem_outside_iff p q hpq
    by_cases hpo : p ∈ W.region.outside
    · obtain ⟨hp, hq, h⟩ := hpq
      rw [hL p hpo, hL' q (hm.1 hpo), Region.point_of_mem hp, Region.point_of_mem hq, ← h, himg]
    · exact iff_of_false (fun h => hpo h.1) fun h => hpo (hm.2 h.1)
  subst hg
  exact hL''.twoEquivalent (isCompactlySupportedIsotopy_trans hψ hψ')

/-- A foot changes tubes, for tubes of different lengths: above the height `t₁` the point `(x, t)`
of the tube `e` is the point `(x, t + d)` of the tube `e'`.  The legs are vertical above the height
`b`. -/
theorem Handlebody.twoEquivalent_of_tubes_add {s t : ℕ} {V : OneHandlebody s t}
    {W W' : Handlebody s t} {φ φ' : AttachingMap} (hφ : φ ∈ W.handles) (hφ' : φ' ∈ W'.handles)
    (hV : W.toOneHandlebody.erase {φ} = V) (hV' : W'.toOneHandlebody.erase {φ'} = V)
    {O K : Set (ℝ × ℝ)} {l a b t₁ r d : ℝ} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hla : l < a) (hab : a < b) (hbt : b < t₁) (hbd : b < t₁ + d) (ht : t₁ < r)
    {e e' : (ℝ × ℝ) × ℝ → V.region.Front}
    (he : ∀ q ∈ O ×ˢ Ioo l r, IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ e q)
    (he' : ∀ q ∈ O ×ˢ Ioo l (r + d), IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ e' q)
    (hinj : InjOn e (O ×ˢ Ioo l r)) (hinj' : InjOn e' (O ×ˢ Ioo l (r + d)))
    (heq : ∀ q ∈ O ×ˢ Ioo t₁ r, e q = e' (q.1, q.2 + d)) {x₀ : V.region.Front}
    {κ : Space → (ℝ × ℝ) × ℝ} (hκ : ∀ v ∈ closedBall (0 : Space) 2, κ v ∈ K ×ˢ Ico a b ∧
      V.region.point x₀ (φ true v) = e (κ v) ∧ V.region.point x₀ (φ' true v) = e' (κ v))
    (hfalse : ∀ v ∈ closedBall (0 : Space) 2, φ' false v = φ false v ∧
      V.region.point x₀ (φ false v) ∉ e '' (O ×ˢ Ioo l r) ∪ e' '' (O ×ˢ Ioo l (r + d)))
    {F : Set ((ℝ × ℝ) × ℝ)} (hF : F ⊆ K ×ˢ Ico a b) {S : Set (ℝ × ℝ)} (hS : S ⊆ K)
    {E : Set V.region.Front} (hE : Disjoint E (e '' (O ×ˢ Ioo l r) ∪ e' '' (O ×ˢ Ioo l (r + d))))
    (hL : ∀ p ∈ W.region.outside, p ∈ W.trace ↔ V.region.point x₀ p ∈ E ∪ e '' (F ∪ S ×ˢ Ico b r))
    (hL' : ∀ p ∈ W'.region.outside,
      p ∈ W'.trace ↔ V.region.point x₀ p ∈ E ∪ e' '' (F ∪ S ×ˢ Ico b (r + d))) :
    W.TwoEquivalent W' := by
  -- an increasing map of the line, fixed below `b`, takes the one length to the other one
  obtain ⟨Φ, hΦ, hmono, hΦ1⟩ := exists_isSupportedFamily_translate (l := b) (r := r + |d| + 1)
    (a := t₁) (b := r) (c := d) hbt hbd (by linarith [abs_nonneg d]) (by linarith [le_abs_self d])
  obtain ⟨Φ', hΦ', hinv⟩ := hΦ.exists_inverse
  have h0 : ∀ z ≤ b, Φ 1 z = z := fun z hz => hΦ.eq_of_notMem 1 fun h => hz.not_gt h.1
  have hr : Φ 1 r = r + d := hΦ1 r ⟨ht.le, le_rfl⟩
  have hlt : ∀ z, Φ 1 z < r + d ↔ z < r := fun z => by rw [← hr, hmono.lt_iff_lt]
  have hb : ∀ z, b ≤ Φ 1 z ↔ b ≤ z := fun z => by
    conv_lhs => rw [← h0 b le_rfl, hmono.le_iff_le]
  have hl : ∀ z, l < Φ 1 z ↔ l < z := fun z => by
    conv_lhs => rw [← h0 l (hla.trans hab).le, hmono.lt_iff_lt]
  let D : ((ℝ × ℝ) × ℝ) ≃ₘ⟮𝓘(ℝ, (ℝ × ℝ) × ℝ), 𝓘(ℝ, (ℝ × ℝ) × ℝ)⟯ ((ℝ × ℝ) × ℝ) :=
    { toFun := fun q => (q.1, Φ 1 q.2)
      invFun := fun q => (q.1, Φ' 1 q.2)
      left_inv := fun q => Prod.ext rfl (hinv 1 q.2).1
      right_inv := fun q => Prod.ext rfl (hinv 1 q.2).2
      contMDiff_toFun := (contDiff_fst.prodMk ((hΦ.contDiff 1).comp contDiff_snd)).contMDiff
      contMDiff_invFun := (contDiff_fst.prodMk ((hΦ'.contDiff 1).comp contDiff_snd)).contMDiff }
  have hbr : b < r := hbt.trans ht
  have hD : ∀ q, q.2 < b → D q = q := fun q hq => Prod.ext rfl (h0 _ hq.le)
  have hDO : ∀ q, D q ∈ O ×ˢ Ioo l (r + d) ↔ q ∈ O ×ˢ Ioo l r := fun q =>
    and_congr_right' (and_congr (hl q.2) (hlt q.2))
  have hDP : ∀ q, D q ∈ F ∪ S ×ˢ Ico b (r + d) ↔ q ∈ F ∪ S ×ˢ Ico b r := fun q => by
    refine or_congr ⟨fun h => ?_, fun h => ?_⟩ (and_congr_right' (and_congr (hb q.2) (hlt q.2)))
    · rwa [← hD q (lt_of_not_ge fun h' => ((hb q.2).2 h').not_gt (hF h).2.2)]
    · rwa [hD q (hF h).2.2]
  have himg : ∀ {A B : Set ((ℝ × ℝ) × ℝ)}, (∀ q, D q ∈ B ↔ q ∈ A) → (e' ∘ D) '' A = e' '' B :=
    fun {A B} h => by
      rw [image_comp, ← show D ⁻¹' B = A from Set.ext h, (EquivLike.surjective D).image_preimage]
  refine Handlebody.twoEquivalent_of_tubes hφ hφ' hV hV' (e := e) (e' := e' ∘ D)
    (P := F ∪ S ×ˢ Ico b r) hO hK hKO hla (hab.trans hbr) ht he (fun q hq =>
      IsLocalDiffeomorphAt.comp (𝓡 3) _ (D.isLocalDiffeomorph q) (he' _ ((hDO q).2 hq))) hinj
    (hinj'.comp D.injective.injOn fun q => (hDO q).2) (fun q hq => ?_) (x₀ := x₀) (κ := κ)
    (fun v hv => ?_) (by rwa [himg hDO]) ?_ (by rwa [himg hDO]) hL (by rwa [himg hDP])
  · rw [heq q hq, comp_apply, ← hΦ1 q.2 ⟨hq.2.1.le, hq.2.2.le⟩]
    rfl
  · obtain ⟨h1, h2, h3⟩ := hκ v hv
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.trans hbr⟩, h2, by rwa [comp_apply, hD _ h1.2.2]⟩
  · exact union_subset (hF.trans (prod_mono_right (Ico_subset_Ico_right hbr.le)))
      (prod_mono hS (Ico_subset_Ico_left hab.le))

end FurtherNotions.RelativeHandlebody

end
