/-
Two level families on the two sides of a plane, as one family over pairs of parameters.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Homotopy
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Reparam

/-!
# Families beside each other

A family in `x₀ < c` and one in `c < x₀` are one family over pairs of parameters.  A union of path
cobordisms of the two is a path cobordism of the pair of paths, so moving the two paths by
homotopies, or running them in other times, changes the union only by an isotopy.

## Main definitions and results

* `LevelFamily.beside`: the family.
* `LevelFamily.isPathCobordism_beside`: unions are its path cobordisms.
* `LevelFamily.isotopicB_union_of_time`: changes of time of the two parts.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.GlTwo.LevelFamily

variable {Q Q' : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup Q']
  [NormedSpace ℝ Q']

variable (Q Q') in
/-- The parameter of the first side and the point. -/
def besideFst : (Q × Q') × R3 →L[ℝ] Q × R3 :=
  ((ContinuousLinearMap.fst ℝ Q Q').comp (ContinuousLinearMap.fst ℝ (Q × Q') R3)).prod
    (ContinuousLinearMap.snd ℝ (Q × Q') R3)

variable (Q Q') in
/-- The parameter of the second side and the point. -/
def besideSnd : (Q × Q') × R3 →L[ℝ] Q' × R3 :=
  ((ContinuousLinearMap.snd ℝ Q Q').comp (ContinuousLinearMap.fst ℝ (Q × Q') R3)).prod
    (ContinuousLinearMap.snd ℝ (Q × Q') R3)

/-- An equation pulled back along a continuous linear surjection. -/
theorem eqn_comp_linear {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (W : LevelFamily Q)
    (π : P →L[ℝ] Q × R3) {U : Set (Q × R3)} {g : Q × R3 → ℝ × ℝ} (hg : W.IsEquation U g) {p : P}
    (hp : π p ∈ U) : fderiv ℝ (g ∘ π) p = (fderiv ℝ g (π p)).comp π := by
  obtain ⟨hU, hgs, -⟩ := W.isEquation' U g hg
  rw [fderiv_comp p ((hgs.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
    π.differentiableAt, π.fderiv]

/-- An equation pulled back to an open set in which only this side has points. -/
theorem isEquation_comp_linear {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (W : LevelFamily Q) (π : P →L[ℝ] Q × R3) (hπ : Function.Surjective π) {O C : Set P}
    (hO : IsOpen O) (hC : ∀ p ∈ O, p ∈ C ↔ π p ∈ W.carrier) {U : Set (Q × R3)}
    {g : Q × R3 → ℝ × ℝ} (hg : W.IsEquation U g) :
    IsOpen (π ⁻¹' U ∩ O) ∧ ContDiffOn ℝ ∞ (g ∘ π) (π ⁻¹' U ∩ O) ∧
      (∀ p ∈ π ⁻¹' U ∩ O, p ∈ C ↔ (g ∘ π) p = 0) ∧
      ∀ p ∈ π ⁻¹' U ∩ O ∩ C, Function.Surjective (fderiv ℝ (g ∘ π) p) := by
  obtain ⟨hU, hgs, hz, hs⟩ := W.isEquation' U g hg
  refine ⟨(hU.preimage π.continuous).inter hO,
    (hgs.comp π.contDiff.contDiffOn fun p hp => hp).mono inter_subset_left,
    fun p hp => (hC p hp.2).trans (hz _ hp.1), fun p hp => ?_⟩
  rw [eqn_comp_linear W π hg hp.1.1]
  exact (hs _ ⟨hp.1.1, (hC p hp.1.2).1 hp.2⟩).comp hπ

variable (W₁ : LevelFamily Q) (W₂ : LevelFamily Q') (c : ℝ)

/-- A family in `x₀ < c` and one in `c < x₀` as one family over pairs of parameters. -/
def beside (h₁ : ∀ p ∈ W₁.carrier, p.2 0 < c) (h₂ : ∀ p ∈ W₂.carrier, c < p.2 0) :
    LevelFamily (Q × Q') where
  dom := W₁.dom ×ˢ W₂.dom
  isOpen_dom' := W₁.isOpen_dom'.prod W₂.isOpen_dom'
  carrier := (besideFst Q Q') ⁻¹' W₁.carrier ∪ (besideSnd Q Q') ⁻¹' W₂.carrier
  proper' K hK hKc := by
    have k₁ := W₁.proper' (Prod.fst '' K) (image_subset_iff.2 fun p hp => (hK hp).1)
      (hKc.image continuous_fst)
    have k₂ := W₂.proper' (Prod.snd '' K) (image_subset_iff.2 fun p hp => (hK hp).2)
      (hKc.image continuous_snd)
    have he : ((besideFst Q Q') ⁻¹' W₁.carrier ∪ (besideSnd Q Q') ⁻¹' W₂.carrier) ∩ K ×ˢ univ =
        ((besideFst Q Q') ⁻¹' (W₁.carrier ∩ (Prod.fst '' K) ×ˢ univ) ∪
          (besideSnd Q Q') ⁻¹' (W₂.carrier ∩ (Prod.snd '' K) ×ˢ univ)) ∩ K ×ˢ univ := by
      ext p
      constructor
      · rintro ⟨hp | hp, hpK⟩
        · exact ⟨Or.inl ⟨hp, ⟨p.1, hpK.1, rfl⟩, trivial⟩, hpK⟩
        · exact ⟨Or.inr ⟨hp, ⟨p.1, hpK.1, rfl⟩, trivial⟩, hpK⟩
      · rintro ⟨hp | hp, hpK⟩
        exacts [⟨Or.inl hp.1, hpK⟩, ⟨Or.inr hp.1, hpK⟩]
    rw [he]
    refine (hKc.prod ((k₁.image continuous_snd).union (k₂.image continuous_snd))).of_isClosed_subset
      (((k₁.isClosed.preimage (besideFst Q Q').continuous).union
        (k₂.isClosed.preimage (besideSnd Q Q').continuous)).inter
          (hKc.isClosed.prod isClosed_univ)) ?_
    rintro p ⟨hp | hp, hpK⟩
    exacts [⟨hpK.1, Or.inl ⟨_, hp, rfl⟩⟩, ⟨hpK.1, Or.inr ⟨_, hp, rfl⟩⟩]
  IsEquation U g :=
    (∃ U₀ g₀, W₁.IsEquation U₀ g₀ ∧
      U = (besideFst Q Q') ⁻¹' U₀ ∩ {p | p.2 0 < c} ∧ g = g₀ ∘ (besideFst Q Q')) ∨
    ∃ U₀ g₀, W₂.IsEquation U₀ g₀ ∧
      U = (besideSnd Q Q') ⁻¹' U₀ ∩ {p | c < p.2 0} ∧ g = g₀ ∘ (besideSnd Q Q')
  isEquation' := by
    rintro _ _ (⟨U₀, g₀, hg, rfl, rfl⟩ | ⟨U₀, g₀, hg, rfl, rfl⟩)
    · exact isEquation_comp_linear W₁ (besideFst Q Q') (fun y => ⟨((y.1, 0), y.2), rfl⟩)
        (O := {p : (Q × Q') × R3 | p.2 0 < c}) (isOpen_lt (by fun_prop) continuous_const)
        (fun p hp => or_iff_left fun h' => lt_asymm hp (h₂ _ h')) hg
    · exact isEquation_comp_linear W₂ (besideSnd Q Q') (fun y => ⟨((0, y.1), y.2), rfl⟩)
        (O := {p : (Q × Q') × R3 | c < p.2 0}) (isOpen_lt continuous_const (by fun_prop))
        (fun p hp => or_iff_right fun h' => lt_asymm hp (h₁ _ h')) hg
  exists_equation' := by
    rintro p (hp | hp) hd
    · obtain ⟨U, g, hg, hU⟩ := W₁.exists_equation' _ hp hd.1
      exact ⟨_, _, Or.inl ⟨U, g, hg, rfl, rfl⟩, hU, h₁ _ hp⟩
    · obtain ⟨U, g, hg, hU⟩ := W₂.exists_equation' _ hp hd.2
      exact ⟨_, _, Or.inr ⟨U, g, hg, rfl, rfl⟩, hU, h₂ _ hp⟩
  compatible' := by
    rintro _ _ _ _ (⟨U, g, hg, rfl, rfl⟩ | ⟨U, g, hg, rfl, rfl⟩)
        (⟨U', g', hg', rfl, rfl⟩ | ⟨U', g', hg', rfl, rfl⟩) p hp hpU hpU' a b ha hb
    · rw [eqn_comp_linear W₁ (besideFst Q Q') hg hpU.1] at ha hb
      rw [eqn_comp_linear W₁ (besideFst Q Q') hg' hpU'.1]
      exact W₁.compatible' U g U' g' hg hg' _
        (hp.resolve_right fun h' => lt_asymm hpU.2 (h₂ _ h')) hpU.1 hpU'.1 _ _ ha hb
    · exact (lt_asymm (a := p.2 0) hpU.2 hpU'.2).elim
    · exact (lt_asymm (a := p.2 0) hpU'.2 hpU.2).elim
    · rw [eqn_comp_linear W₂ (besideSnd Q Q') hg hpU.1] at ha hb
      rw [eqn_comp_linear W₂ (besideSnd Q Q') hg' hpU'.1]
      exact W₂.compatible' U g U' g' hg hg' _
        (hp.resolve_left fun h' => lt_asymm hpU.2 (h₁ _ h')) hpU.1 hpU'.1 _ _ ha hb

variable {W₁ W₂ c} {h₁ : ∀ p ∈ W₁.carrier, p.2 0 < c} {h₂ : ∀ p ∈ W₂.carrier, c < p.2 0}

/-- A pair of transversal paths is transversal. -/
theorem isTransversal_beside {γ : ℝ → Q} {γ' : ℝ → Q'} (hγ : W₁.IsTransversal γ)
    (hγ' : W₂.IsTransversal γ') :
    (beside W₁ W₂ c h₁ h₂).IsTransversal fun t => (γ t, γ' t) := by
  obtain ⟨ε, hε, hb, ht⟩ := hγ.2.1
  obtain ⟨ε', hε', hb', ht'⟩ := hγ'.2.1
  refine ⟨hγ.1.prodMk hγ'.1, ⟨min ε ε', lt_min hε hε', fun t h => ?_, fun t h => ?_⟩,
    fun t => ⟨hγ.2.2.1 t, hγ'.2.2.1 t⟩, ?_⟩
  · simp only [hb t (h.trans_le (min_le_left _ _)), hb' t (h.trans_le (min_le_right _ _))]
  · simp only [ht t ((sub_le_sub (by norm_num) (min_le_left ε ε')).trans_lt h), ht' t
      ((sub_le_sub (by norm_num) (min_le_right ε ε')).trans_lt h)]
  rintro _ _ (⟨U, g, hg, rfl, rfl⟩ | ⟨U, g, hg, rfl, rfl⟩) z ⟨⟨hU, hc⟩, hz⟩
  · exact hγ.2.2.2 U g hg z ⟨hU, hz.resolve_right fun h' => lt_asymm hc (h₂ _ h')⟩
  · exact hγ'.2.2.2 U g hg z ⟨hU, hz.resolve_left fun h' => lt_asymm hc (h₁ _ h')⟩

/-- A union of path cobordisms of the two sides is a path cobordism of the pair. -/
theorem isPathCobordism_beside {γ : ℝ → Q} {γ' : ℝ → Q'} {L L' K K' U U' : SpaceLink}
    {S : Knot.LinkCobordism L.2 L'.2} {S' : Knot.LinkCobordism K.2 K'.2}
    {T : Knot.LinkCobordism U.2 U'.2} (hS : W₁.IsPathCobordism γ S)
    (hS' : W₂.IsPathCobordism γ' S') (hT : IsUnionOf T S S') :
    (beside W₁ W₂ c h₁ h₂).IsPathCobordism (fun t => (γ t, γ' t)) T := by
  refine ⟨?_, fun D φ hφ r hr => ?_⟩
  · rw [hT.1, hS.1, hS'.1]
    rfl
  have hm : φ r ∈ S.carrier ∪ S'.carrier := hT.1 ▸ hφ.mapsTo hr
  rintro _ _ (⟨U₀, g, hg, rfl, rfl⟩ | ⟨U₀, g, hg, rfl, rfl⟩) ⟨hU, hc⟩ a b ha hb
  · have hp : φ r ∈ S.carrier := hm.resolve_right fun h' =>
      lt_asymm hc (h₂ _ ((Set.ext_iff.1 hS'.1 _).1 h'))
    obtain ⟨O, ξ, hξ, q, hq, hqr⟩ := S.exists_chart' _ hp
    obtain ⟨x, y, z, w, hdet, e1, e2⟩ := hφ.exists_fderiv_eq (hT.2.1 O ξ hξ) hr hq hqr.symm
    rw [e1, e2, frameDet_change_left]
    exact mul_pos (by linarith) (hS.2 O ξ hξ q hq U₀ g hg (hqr.symm ▸ hU) a b
      (by rw [hqr]; exact ha) (by rw [hqr]; exact hb))
  · have hp : φ r ∈ S'.carrier := hm.resolve_left fun h' =>
      lt_asymm hc (h₁ _ ((Set.ext_iff.1 hS.1 _).1 h'))
    obtain ⟨O, ξ, hξ, q, hq, hqr⟩ := S'.exists_chart' _ hp
    obtain ⟨x, y, z, w, hdet, e1, e2⟩ := hφ.exists_fderiv_eq (hT.2.2 O ξ hξ) hr hq hqr.symm
    rw [e1, e2, frameDet_change_left]
    exact mul_pos (by linarith) (hS'.2 O ξ hξ q hq U₀ g hg (hqr.symm ▸ hU) a b
      (by rw [hqr]; exact ha) (by rw [hqr]; exact hb))

/-- **Homotopies of the two sides give an isotopy of the unions.** -/
theorem isotopicB_union_of_homotopy {H : ℝ → ℝ → Q} {H' : ℝ → ℝ → Q'}
    (hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 p.2)
    (hH' : ContDiff ℝ ∞ fun p : ℝ × ℝ => H' p.1 p.2)
    (hW : ∀ u ∈ Icc (0 : ℝ) 1, W₁.IsTransversal (H u))
    (hW' : ∀ u ∈ Icc (0 : ℝ) 1, W₂.IsTransversal (H' u))
    (he : ∃ ε > 0, ∀ u t, (t < ε → H u t = H 0 0) ∧ (1 - ε < t → H u t = H 0 1))
    (he' : ∃ ε > 0, ∀ u t, (t < ε → H' u t = H' 0 0) ∧ (1 - ε < t → H' u t = H' 0 1))
    {L L' K K' A A' B B' U U' : SpaceLink} {S₀ : Knot.LinkCobordism L.2 L'.2}
    {S₀' : Knot.LinkCobordism K.2 K'.2} {S₁ : Knot.LinkCobordism A.2 A'.2}
    {S₁' : Knot.LinkCobordism B.2 B'.2} {T₀ T₁ : Knot.LinkCobordism U.2 U'.2}
    (h₁ : ∀ p ∈ W₁.carrier, p.2 0 < c) (h₂ : ∀ p ∈ W₂.carrier, c < p.2 0)
    (hS₀ : W₁.IsPathCobordism (H 0) S₀) (hS₀' : W₂.IsPathCobordism (H' 0) S₀')
    (hT₀ : IsUnionOf T₀ S₀ S₀') (hS₁ : W₁.IsPathCobordism (H 1) S₁)
    (hS₁' : W₂.IsPathCobordism (H' 1) S₁') (hT₁ : IsUnionOf T₁ S₁ S₁') :
    T₀.IsotopicB T₁ := by
  obtain ⟨ε, hε, hr⟩ := he
  obtain ⟨ε', hε', hr'⟩ := he'
  refine isotopicB_of_homotopy (W := beside W₁ W₂ c h₁ h₂) (H := fun u t => (H u t, H' u t))
    (hH.prodMk hH') (fun u hu => isTransversal_beside (hW u hu) (hW' u hu))
    ⟨min ε ε', lt_min hε hε', fun u t => ⟨fun h => ?_, fun h => ?_⟩⟩ T₀ T₁
    (isPathCobordism_beside hS₀ hS₀' hT₀) (isPathCobordism_beside hS₁ hS₁' hT₁)
  · show (H u t, H' u t) = (H 0 0, H' 0 0)
    rw [(hr u t).1 (h.trans_le (min_le_left _ _)), (hr' u t).1 (h.trans_le (min_le_right _ _))]
  · show (H u t, H' u t) = (H 0 1, H' 0 1)
    rw [(hr u t).2 ((sub_le_sub (by norm_num) (min_le_left ε ε')).trans_lt h), (hr' u t).2
        ((sub_le_sub (by norm_num) (min_le_right ε ε')).trans_lt h)]

/-- **Changes of time of the two sides give an isotopy of the unions.** -/
theorem isotopicB_union_of_time {γ : ℝ → Q} {γ' : ℝ → Q'} {τ τ' : ℝ → ℝ}
    (hγ : W₁.IsTransversal γ) (hγ' : W₂.IsTransversal γ') (hτ : ContDiff ℝ ∞ τ)
    (hτ' : ContDiff ℝ ∞ τ') (hd : ∀ t, 0 ≤ deriv τ t) (hd' : ∀ t, 0 ≤ deriv τ' t)
    (hγτ : W₁.IsTransversal (γ ∘ τ)) (hγτ' : W₂.IsTransversal (γ' ∘ τ'))
    (hrest : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      (t < δ → γ ((1 - u) * t + u * τ t) = γ 0) ∧
        (1 - δ < t → γ ((1 - u) * t + u * τ t) = γ 1))
    (hrest' : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      (t < δ → γ' ((1 - u) * t + u * τ' t) = γ' 0) ∧
        (1 - δ < t → γ' ((1 - u) * t + u * τ' t) = γ' 1))
    {L L' K K' A A' B B' U U' : SpaceLink} {S₀ : Knot.LinkCobordism L.2 L'.2}
    {S₀' : Knot.LinkCobordism K.2 K'.2} {S₁ : Knot.LinkCobordism A.2 A'.2}
    {S₁' : Knot.LinkCobordism B.2 B'.2} {T₀ T₁ : Knot.LinkCobordism U.2 U'.2}
    (h₁ : ∀ p ∈ W₁.carrier, p.2 0 < c) (h₂ : ∀ p ∈ W₂.carrier, c < p.2 0)
    (hS₀ : W₁.IsPathCobordism γ S₀) (hS₀' : W₂.IsPathCobordism γ' S₀')
    (hT₀ : IsUnionOf T₀ S₀ S₀') (hS₁ : W₁.IsPathCobordism (γ ∘ τ) S₁)
    (hS₁' : W₂.IsPathCobordism (γ' ∘ τ') S₁') (hT₁ : IsUnionOf T₁ S₁ S₁') :
    T₀.IsotopicB T₁ := by
  obtain ⟨H, hH, hW, he, hH0, hH1⟩ := exists_timeHomotopy hγ hτ hd hγτ hrest
  obtain ⟨H', hH', hW', he', hH0', hH1'⟩ := exists_timeHomotopy hγ' hτ' hd' hγτ' hrest'
  exact isotopicB_union_of_homotopy hH hH' hW hW' he he' h₁ h₂ (hH0.symm ▸ hS₀)
    (hH0'.symm ▸ hS₀') hT₀ (hH1.symm ▸ hS₁) (hH1'.symm ▸ hS₁') hT₁

end Lasagna.GlTwo.LevelFamily

end
