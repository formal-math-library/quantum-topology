/-
Disjoint bends commute when composites of bends off a core do not depend on the bends.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.Loops
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.ThinCores

/-!
# Disjoint bends commute

Two bends of one side in disjoint charts are slid along its boundary until their balls miss a core
of the side. There they are bends off the core, and two composites of such bends with the same ends
agree.

## Main definitions

* `FurtherProofs.FloerNaturality.BendsAgreeOff`: composites of bends off a set agree.

## Main results

* `FurtherProofs.FloerNaturality.bendsCommute_of_bendsAgreeOff`
-/

noncomputable section

open CategoryTheory Set Metric Filter Function FloerAnalysis
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open Canon Canon.BirthModel Bridge.Stable FurtherTheory.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] (S : SideFunctor X C)
  {K K' : Set X.carrier} {U V W V' W' : BasedSide X} {d : BasedDiffeomorphism X X}
  {ψ ψ' : OpenPartialHomeomorph X.carrier E3}

/-- Composites of bends off the set do not depend on the bends. -/
def BendsAgreeOff (K : Set X.carrier) (U : BasedSide X) : Prop :=
  ∀ ⦃V V' : BasedSide X⦄ ⦃φ : S.obj U ≅ S.obj V⦄ ⦃φ' : S.obj U ≅ S.obj V'⦄,
    IsBendComposite S K U φ → IsBendComposite S K U φ' → ∀ (d : BasedDiffeomorphism X X)
      (hd : d.IsIsotopicToId) (h : d.toDiffeomorph '' V.carrier = V'.carrier),
        (∀ x ∈ K, ∀ᶠ y in 𝓝 x, d y = y) → φ ≪≫ S.carry d hd h = φ'

variable {S}

/-- Slides off a set are slides off every smaller one. -/
theorem IsSlide.mono {A : Set X.carrier} (h : IsSlide K A d) (hK : K' ⊆ K) : IsSlide K' A d :=
  let ⟨Ψ, hΨ, h0, h1, hU⟩ := h
  ⟨Ψ, hΨ, h0, h1, fun t => ⟨(hU t).1, fun x hx => (hU t).2 x (hK hx)⟩⟩

/-- A side has a core that touches its boundary in the basepoint only. -/
theorem exists_isSplitting_core (U : BasedSide X) : ∃ (f a h : X.carrier → ℝ) (Z : X.carrier → E3),
    IsMorseFunction (𝓡 3) f ∧ IsSplitting f Z a ∧ IsSplitting f Z h ∧ a X.basepoint = 0 ∧
      h X.basepoint = 0 ∧ (∀ x, x ≠ X.basepoint → a x ≤ 0 → h x < 0) ∧
        U.carrier = {x | h x < 0} := by
  obtain ⟨f, hf, Z, h, hh, hU⟩ := U.exists_isSplittingSet
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hh.pseudoGradient.contMDiff_field
  have hw : h X.basepoint = 0 :=
    frontier_lt_subset_eq hh.cut.contMDiff.continuous continuous_const (hU ▸ U.mem_frontier)
  obtain ⟨a, ha, -, haw, hlow, haf⟩ := exists_thin_low hh.cut hφ hw isOpen_univ (subset_univ _)
    fun _ _ => mem_univ _
  have hcrit : ∀ p, IsCriticalPoint (𝓡 3) f p → p ∉ IsFlowCut.crossed φ h := fun p hp ⟨t, ht⟩ => by
    rw [hφ.eq_self_of_field_eq_zero hh.pseudoGradient.contMDiff_field
      (hh.pseudoGradient.eq_zero p hp)] at ht
    exact hh.cut.ne_zero_of_field_eq_zero (hh.pseudoGradient.eq_zero p hp) ht
  exact ⟨f, a, h, Z, hf, ⟨hh.pseudoGradient, ha, fun p hp => by
    rw [haf p (hcrit p hp), hh.neg_iff p hp]⟩, hh, haw, hw, fun x hx hax => hlow x hax hx, hU.symm⟩

/-- The balls of two disjoint charts about boundary points of a side are slid off a core. -/
theorem exists_isSlide_core (hK : IsClosed K) (hKU : frontier U.carrier ∩ K ⊆ {X.basepoint})
    (hw : X.basepoint ∉ ψ.source) (hw' : X.basepoint ∉ ψ'.source)
    (hd : Disjoint ψ.source ψ'.source) (hψ : IsBendIn ψ U.carrier V.carrier)
    (hψ' : IsBendIn ψ' U.carrier V'.carrier) :
    ∃ d, IsSlide {X.basepoint} U.carrier d ∧
      (movedChart d ψ).symm '' closedBall 0 128 ⊆ Kᶜ ∧
        (movedChart d ψ').symm '' closedBall 0 128 ⊆ Kᶜ := by
  have key : ∀ {ψ ψ' : OpenPartialHomeomorph X.carrier E3} {V : BasedSide X},
      X.basepoint ∉ ψ.source → Disjoint ψ.source ψ'.source → IsBendIn ψ U.carrier V.carrier →
      ∃ d, IsSlide (insert X.basepoint ψ'.source) U.carrier d ∧
        d.toDiffeomorph '' (ψ.symm '' closedBall 0 128) ⊆ Kᶜ ∩ ψ.source := by
    intro ψ ψ' V hw hd hψ
    have h0 : (0 : E3) ∈ ψ.target := hψ.closedBall_subset (mem_closedBall_self (by norm_num))
    have hs := ψ.map_target h0
    have hf : ψ.symm 0 ∈ frontier U.carrier := (mem_frontier_iff_flat hψ.mem_maximalAtlas
      (fun x hx => (hψ.mem_iff x hx).1) hs).2 (by rw [ψ.right_inv h0]; simp [flat])
    refine exists_isSlide_shrink (mem_insert _ _) hψ.mem_maximalAtlas ?_ (by norm_num)
      hψ.closedBall_subset (fun x hx => (hψ.mem_iff x hx).1)
      ((hK.isOpen_compl.inter ψ.open_source).mem_nhds ⟨fun hK' => ?_, hs⟩)
    · exact disjoint_insert_right.2 ⟨hw, hd⟩
    · exact hw (mem_singleton_iff.1 (hKU ⟨hf, hK'⟩) ▸ hs)
  obtain ⟨d, hd1, hd2⟩ := key hw hd hψ
  obtain ⟨d', hd1', hd2'⟩ := key hw' hd.symm hψ'
  refine ⟨d'.comp d, (hd1.mono (singleton_subset_iff.2 (mem_insert _ _))).comp
    (hd1'.mono (singleton_subset_iff.2 (mem_insert _ _))), ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have h1 := hd2 ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have h2 := (hd1'.eventually_eq _ (mem_insert_of_mem _ h1.2)).self_of_nhds
    exact mem_of_eq_of_mem h2 h1.1
  · rintro _ ⟨y, hy, rfl⟩
    have h2 := (hd1.eventually_eq _ (mem_insert_of_mem _
      (ψ'.map_target (hψ'.closedBall_subset hy)))).self_of_nhds
    show d' (d (ψ'.symm y)) ∈ Kᶜ
    rw [h2]
    exact (hd2' ⟨_, ⟨y, hy, rfl⟩, rfl⟩).1

/-- **Disjoint bends commute** when composites of bends off a core of a side agree. -/
theorem bendsCommute_of_bendsAgreeOff (hn : S.IsNatural)
    (hS : ∀ {f a h : X.carrier → ℝ} {Z : X.carrier → E3} {U : BasedSide X},
      IsMorseFunction (𝓡 3) f → IsSplitting f Z a → IsSplitting f Z h → a X.basepoint = 0 →
        h X.basepoint = 0 → (∀ x, x ≠ X.basepoint → a x ≤ 0 → h x < 0) →
          U.carrier = {x | h x < 0} → BendsAgreeOff S {x | a x ≤ 0} U) : BendsCommute S := by
  intro U V V' W ψ ψ' hw hw' hdis hV hV' hW hW' β β' γ γ' hβ hβ' hγ hγ'
  obtain ⟨f, a, h, Z, hf, ha, hh, haw, hhw, hlow, hU⟩ := exists_isSplitting_core U
  have hagree := hS hf ha hh haw hhw hlow hU
  set K : Set X.carrier := {x | a x ≤ 0}
  have hK : IsClosed K := isClosed_le ha.cut.contMDiff.continuous continuous_const
  have hKU : frontier U.carrier ∩ K ⊆ {X.basepoint} := fun x ⟨hx, hxK⟩ => by
    by_contra hne
    have h1 : h x = 0 :=
      frontier_lt_subset_eq hh.cut.contMDiff.continuous continuous_const (hU ▸ hx)
    exact (hlow x hne hxK).ne h1
  obtain ⟨d, hd, hB, hB'⟩ := exists_isSlide_core hK hKU hw hw' hdis hV hV'
  have hdi := hd.isIsotopicToId
  have hwK : X.basepoint ∈ K := haw.le
  -- the bends off the core
  have key : ∀ {A B A' B' : BasedSide X} {χ : OpenPartialHomeomorph X.carrier E3}
      {β : S.obj A ≅ S.obj B}, IsBendIn χ A.carrier B.carrier → X.basepoint ∉ χ.source →
      S.IsBend χ β → (movedChart d χ).symm '' closedBall 0 128 ⊆ Kᶜ →
      ∀ (hA : d.toDiffeomorph '' A.carrier = A'.carrier)
        (hB : d.toDiffeomorph '' B.carrier = B'.carrier), ∃ β₁ : S.obj A' ≅ S.obj B',
        IsBendIso K β₁ ∧ β ≪≫ S.carry d hdi hB = S.carry d hdi hA ≪≫ β₁ := by
    intro A B A' B' χ β hχ hwχ hβ hball hA hB
    obtain ⟨β₁, h1, h2, h3⟩ := exists_isBend_movedChart hn hχ hwχ hβ hdi hA hB
    have hw1 : X.basepoint ∉ (movedChart d χ).source := fun h => hwχ (by
      rwa [mem_movedChart_source, (eventually_inv_apply_eq
        (hd.eventually_eq _ (mem_singleton _))).self_of_nhds] at h)
    have h4 := isBendIn_restr h1 hK.isOpen_compl hball
    exact ⟨β₁, ⟨_, h4, disjoint_left.2 fun x hx => interior_subset hx.2,
      hn.isBend_restr h1 hw1 h2 hK.isOpen_compl h4⟩, h3⟩
  obtain ⟨β₁, hβ₁, e₁⟩ := key hV hw hβ hB hd.image_eq (B' := V.image d) rfl
  obtain ⟨γ₁, hγ₁, e₂⟩ := key hW hw' hγ hB' (A' := V.image d) rfl (B' := W.image d) rfl
  obtain ⟨β₁', hβ₁', e₁'⟩ := key hV' hw' hβ' hB' hd.image_eq (B' := V'.image d) rfl
  obtain ⟨γ₁', hγ₁', e₂'⟩ := key hW' hw hγ' hB (A' := V'.image d) rfl (B' := W.image d) rfl
  rw [hd.carry_eq hn, Iso.refl_trans] at e₁ e₁'
  have hid : (BasedDiffeomorphism.id X).toDiffeomorph '' (W.image d).carrier =
    (W.image d).carrier := image_id _
  have h1 := hagree ((IsBendComposite.refl.tail hwK hβ₁).tail hwK hγ₁)
    ((IsBendComposite.refl.tail hwK hβ₁').tail hwK hγ₁') (.id X)
    (BasedDiffeomorphism.isIsotopicToId_id X) hid fun _ _ => .of_forall fun _ => rfl
  rw [carry_eq_refl hn _ hid fun _ => rfl, Iso.trans_refl, Iso.refl_trans, Iso.refl_trans,
    ← e₁, ← e₁', Iso.trans_assoc, Iso.trans_assoc, ← e₂, ← e₂', ← Iso.trans_assoc,
    ← Iso.trans_assoc] at h1
  have h2 := congrArg (· ≪≫ (S.carry d hdi (U := W) (V := W.image d) rfl).symm) h1
  simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using h2

end FurtherProofs.FloerNaturality

end
