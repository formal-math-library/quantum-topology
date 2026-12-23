/-
The standard ends of the interior of a bordism under equivalences of bordisms.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Interior
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Transport
import Canon.Lemmas.Manifold.ImmersionRetraction

/-!
# The interior under equivalences of bordisms

A diffeomorphism of bordisms which respects the collars near the boundary induces a
diffeomorphism of any two models of their interiors.  It carries adapted collared heights to such
and the coordinate fields of the collars to those of the collars, so it carries the standard ends
to ends which agree with the standard ones.  For the identity this is the independence of the
model of the interior and of its standard ends.

## Main results

* `BordismB.exists_interior_diffeomorph`: the diffeomorphism of the interiors;
* `BordismB.IsCollaredHeight.comp_symm`: collared heights are carried to collared heights;
* `BordismB.agree_map_of_collars`: the image of the standard ends agrees with standard ends;
* `BordismB.areNodesJoined_of_collars`: joined nodes are carried to joined nodes.
-/

noncomputable section

open Set Filter Function Topology Canon HandleCalculus
open scoped Manifold ContDiff

namespace BordismB

section General

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W W' : BordismB M N}
  {φ : W.carrier ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier} {ε : ℝ}

/-- A collared height carried along a diffeomorphism which respects the collars. -/
theorem IsCollaredHeight.comp_symm {f : W.carrier → ℝ} {δ : ℝ} (h : IsCollaredHeight W f δ)
    (hε : 0 < ε) (hin : ∀ p, p.1.1 0 < ε → φ (W.inCollar p) = W'.inCollar p)
    (hout : ∀ p, p.1.1 0 < ε → φ (W.outCollar p) = W'.outCollar p) :
    IsCollaredHeight W' (f ∘ φ.symm) (min δ ε) where
  pos := lt_min h.pos hε
  le_eighth := (min_le_left _ _).trans h.le_eighth
  inCollar p hp := by
    rw [comp_apply, ← hin p (hp.trans_le (min_le_right _ _)), φ.symm_apply_apply]
    exact h.inCollar p (hp.trans_le (min_le_left _ _))
  outCollar p hp := by
    rw [comp_apply, ← hout p (hp.trans_le (min_le_right _ _)), φ.symm_apply_apply]
    exact h.outCollar p (hp.trans_le (min_le_left _ _))
  mem_Icc y hy := by
    by_contra hc
    rw [Set.mem_Icc, not_and_or, not_le, not_le, comp_apply] at hc
    rcases hc with hc | hc
    · obtain ⟨p, hp, hpx⟩ := h.exists_inCollar (hc.trans_le (min_le_left _ _))
      refine hy (.inl ⟨p, (hp.trans_lt hc :), ?_⟩)
      rw [← hin p ((hp.trans_lt hc).trans_le (min_le_right _ _)), hpx, φ.apply_symm_apply]
    · obtain ⟨p, hp, hpx⟩ := h.exists_outCollar (x := φ.symm y)
        (by linarith [min_le_left δ ε])
      have hlt : p.1.1 0 < min δ ε := by rw [hp]; linarith
      refine hy (.inr ⟨p, hlt, ?_⟩)
      rw [← hout p (hlt.trans_le (min_le_right _ _)), hpx, φ.apply_symm_apply]

variable {U U' : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U]
  [TopologicalSpace U'] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U']
  {ι : U → W.carrier} {ι' : U' → W'.carrier}

/-- **The interiors.**  A diffeomorphism of bordisms induces one of models of their interiors. -/
theorem exists_interior_diffeomorph (φ : W.carrier ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hι : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι) (he : IsOpenEmbedding ι)
    (hr : range ι = (𝓡∂ (m + 1)).interior W.carrier)
    (hι' : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι') (he' : IsOpenEmbedding ι')
    (hr' : range ι' = (𝓡∂ (m + 1)).interior W'.carrier) :
    ∃ Φ : U ≃ₘ⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ U', ∀ u, ι' (Φ u) = φ (ι u) := by
  have hφι : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ (φ ∘ ι) := fun u =>
    (hι u).comp _ _ (φ.isLocalDiffeomorph (ι u))
  refine Manifold.exists_diffeomorph_of_range_eq hφι.contMDiff hι'.contMDiff
    (φ.toHomeomorph.isEmbedding.comp he.toIsEmbedding) he'.toIsEmbedding
    (fun u => ((hφι u).mfderivToContinuousLinearEquiv (by simp)).injective)
    (fun u => ((hι' u).mfderivToContinuousLinearEquiv (by simp)).injective) ?_
  rw [show range (fun u => φ (ι u)) = φ '' range ι from range_comp φ ι, hr, hr']
  ext y
  refine ⟨?_, fun hy => ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact ((φ.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).1 hx
  · exact ((φ.symm.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).1 hy

variable [IsManifold (𝓡 (m + 1)) ∞ U] [IsManifold (𝓡 (m + 1)) ∞ U']
  {Φ : U ≃ₘ⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ U'}

omit [IsManifold (𝓡 (m + 1)) ∞ U] [IsManifold (𝓡 (m + 1)) ∞ U'] in
/-- Two maps to the same coordinates which differ by a diffeomorphism carry vectors with the same
image to each other. -/
theorem differential_eq_of_comp_eq {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] {ρ : U → ℝ × L} {ρ' : U' → ℝ × L} {u : U}
    {a b : EuclideanSpace ℝ (Fin (m + 1))} {c : ℝ × EuclideanSpace ℝ (Fin m)}
    (hρ' : IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ∞ ρ' (Φ u))
    (heq : ρ' ∘ Φ =ᶠ[𝓝 u] ρ)
    (ha : mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u a = c)
    (hb : mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ' (Φ u) b = c) :
    differential (𝓡 (m + 1)) (𝓡 (m + 1)) Φ u a = b := by
  refine (hρ'.mfderivToContinuousLinearEquiv (by simp)).injective ?_
  rw [← heq.mfderiv_eq, mfderiv_comp u (hρ'.mdifferentiableAt (by simp))
    (Φ.mdifferentiable (by simp) u)] at ha
  exact ha.trans hb.symm

variable [Nonempty M.carrier] [Nonempty N.carrier]
  (hι : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι) (he : IsOpenEmbedding ι)
  (hr : range ι = (𝓡∂ (m + 1)).interior W.carrier)
  (hι' : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι') (hΦ : ∀ u, ι' (Φ u) = φ (ι u))
  (hε : 0 < ε) (hin : ∀ p, p.1.1 0 < ε → φ (W.inCollar p) = W'.inCollar p)
  (hout : ∀ p, p.1.1 0 < ε → φ (W.outCollar p) = W'.outCollar p)
include hι he hr hι' hΦ hε hin hout

omit [IsManifold (𝓡 (m + 1)) ∞ U] [IsManifold (𝓡 (m + 1)) ∞ U'] in
/-- The coordinate fields of the collars are carried to those of the collars. -/
theorem eventually_fieldImage_eq_of_collars {X : U → EuclideanSpace ℝ (Fin (m + 1))}
    {X' : U' → EuclideanSpace ℝ (Fin (m + 1))} (hX : IsCollarField W ι X)
    (hX' : IsCollarField W' ι' X') : ∀ᶠ y in cocompact U', fieldImage Φ X y = X' y := by
  obtain ⟨f₀, δ₀, hf₀, hh₀, -⟩ := exists_isCollaredHeight (W := W)
  obtain ⟨η, hη, hηδ, hηε⟩ : ∃ η > 0, η ≤ δ₀ ∧ η ≤ ε :=
    ⟨min δ₀ ε, lt_min hh₀.pos hε, min_le_left _ _, min_le_right _ _⟩
  have hδ := hh₀.le_eighth
  have hc₀ : Continuous fun u => f₀ (ι u) :=
    hf₀.isMorse.1.continuous.comp hι.contMDiff.continuous
  have hcN : IsCompact {u | f₀ (ι u) ∈ Icc η (1 - η)} := by
    refine he.toIsEmbedding.isInducing.isCompact_preimage'
      (K := f₀ ⁻¹' Icc η (1 - η)) (isClosed_Icc.preimage hf₀.isMorse.1.continuous).isCompact ?_
    intro x hx
    rw [hr]
    exact hh₀.isInteriorPoint ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmem : ∀ u, f₀ (ι u) ∈ Ioo (0 : ℝ) 1 := fun u => mem_Ioo_of_isInteriorPoint hf₀
    (((hι u).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
  filter_upwards [(Ends.tendsto_symm_cocompact Φ).eventually hcN.compl_mem_cocompact,
    (Ends.tendsto_symm_cocompact Φ).eventually hX, hX'] with y hu h₁ h₂
  obtain ⟨u, rfl⟩ : ∃ u, Φ u = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
  rw [Φ.symm_apply_apply] at hu h₁
  show differential (𝓡 (m + 1)) (𝓡 (m + 1)) Φ (Φ.symm (Φ u)) (X (Φ.symm (Φ u))) = X' (Φ u)
  rw [Φ.symm_apply_apply]
  change ¬f₀ (ι u) ∈ Icc η (1 - η) at hu
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with h | h
  · obtain ⟨p, hp, hpu⟩ := hh₀.exists_inCollar (h.trans_le hηδ)
    have hlt : p.1.1 0 < η := hp ▸ h
    have hpu' : W'.inCollar p = ι' (Φ u) := by
      rw [hΦ, ← hpu, hin p (hlt.trans_le hηε)]
    refine differential_eq_of_comp_eq ?_ ?_
      (h₁.1 p hpu (show p.1.1 0 < 1 / 2 by linarith))
      (h₂.1 p hpu' (show p.1.1 0 < 1 / 2 by linarith))
    · exact (hι' _).comp _ _ (hpu' ▸ isLocalDiffeomorphAt_endCollarCoord
        W'.isLocalDiffeomorph_inCollar W'.injective_inCollar (Or.inl rfl) (p := p)
        (show p.1.1 0 ∈ Ioo (0 : ℝ) 1 from hp ▸ hmem u))
    · filter_upwards [(isOpen_lt hc₀ continuous_const).mem_nhds h] with v hv
      obtain ⟨q, hq, hqv⟩ := hh₀.exists_inCollar ((show f₀ (ι v) < η from hv).trans_le hηδ)
      simp only [comp_apply]
      rw [hΦ, ← hqv, hin q (hq.trans_lt ((show f₀ (ι v) < η from hv).trans_le hηε)),
        Manifold.collarCoord_apply W'.injective_inCollar,
        Manifold.collarCoord_apply W.injective_inCollar]
  · obtain ⟨p, hp, hpu⟩ := hh₀.exists_outCollar (x := ι u) (by linarith)
    have hlt : p.1.1 0 < η := by rw [hp]; linarith
    have hpu' : W'.outCollar p = ι' (Φ u) := by
      rw [hΦ, ← hpu, hout p (hlt.trans_le hηε)]
    refine differential_eq_of_comp_eq ?_ ?_
      (h₁.2 p hpu (show p.1.1 0 < 1 / 2 by linarith))
      (h₂.2 p hpu' (show p.1.1 0 < 1 / 2 by linarith))
    · exact (hι' _).comp _ _ (hpu' ▸ isLocalDiffeomorphAt_endCollarCoord
        W'.isLocalDiffeomorph_outCollar W'.injective_outCollar (Or.inr rfl) (p := p)
        (show p.1.1 0 ∈ Ioo (0 : ℝ) 1 from
          hp ▸ ⟨by linarith [(hmem u).2], by linarith [(hmem u).1]⟩))
    · filter_upwards [(isOpen_lt continuous_const hc₀).mem_nhds h] with v hv
      have hv' : 1 - η < f₀ (ι v) := hv
      obtain ⟨q, hq, hqv⟩ := hh₀.exists_outCollar (x := ι v) (by linarith)
      simp only [comp_apply]
      rw [hΦ, ← hqv, hout q (by rw [hq]; linarith),
        Manifold.collarCoord_apply W'.injective_outCollar,
        Manifold.collarCoord_apply W.injective_outCollar]

variable {E : Ends (m + 1) U} {E' : Ends (m + 1) U'} (hE : IsCollarField W ι E.field)
  (hT : ∀ (f : W.carrier → ℝ) (δ : ℝ) (A B : Set W.carrier),
    IsAdaptedMorseFunction (𝓡∂ (m + 1)) f A B → IsCollaredHeight W f δ →
      E.IsMorse fun u => endCoord (f (ι u)))
  (hE' : IsCollarField W' ι' E'.field)
  (hT' : ∀ (f : W'.carrier → ℝ) (δ : ℝ) (A B : Set W'.carrier),
    IsAdaptedMorseFunction (𝓡∂ (m + 1)) f A B → IsCollaredHeight W' f δ →
      E'.IsMorse fun u => endCoord (f (ι' u)))
include hE hT hE' hT'

/-- **Independence of the standard ends.**  The image of standard ends of the interior of a
bordism agrees with standard ends of the interior of an equivalent one. -/
theorem agree_map_of_collars : Ends.Agree (E.map Φ) E' := by
  obtain ⟨f₀, δ₀, hf₀, hh₀, -⟩ := exists_isCollaredHeight (W := W)
  have h₁ := (hT f₀ δ₀ _ _ hf₀ hh₀).map (ψ := Φ)
  have h₂ := hT' _ _ _ _ (hf₀.comp_diffeomorph φ.symm) (hh₀.comp_symm hε hin hout)
  have heq : (fun u => endCoord (f₀ (ι u))) ∘ Φ.symm =
      fun y => endCoord ((f₀ ∘ φ.symm) (ι' y)) := funext fun y => by
    simp only [comp_apply]
    conv_rhs => rw [← Φ.apply_symm_apply y, hΦ, φ.symm_apply_apply]
  rw [heq] at h₁
  exact .of_isTame h₁.isTame h₂.isTame
    ((eventually_fieldImage_eq_of_collars hι he hr hι' hΦ hε hin hout hE hE').mono
      fun _ h => h.symm)

end General

section Four

variable {M N : ClosedOrientedManifold 3} [Nonempty M.carrier] [Nonempty N.carrier]
  {W W' : BordismB M N} {φ : W.carrier ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.carrier} {ε : ℝ}
  {U U' : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U] [TopologicalSpace U'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U']
  [IsManifold (𝓡 4) ∞ U'] {ι : U → W.carrier} {ι' : U' → W'.carrier}
  {E : Ends 4 U} {E' : Ends 4 U'}

/-- **Transport.**  If the nodes of two collared heights are joined, so are those of their images
under an equivalence, in any model of the interior. -/
theorem areNodesJoined_of_collars (hι : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ ι)
    (he : IsOpenEmbedding ι) (hr : range ι = (𝓡∂ 4).interior W.carrier)
    (hι' : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ ι') (he' : IsOpenEmbedding ι')
    (hr' : range ι' = (𝓡∂ 4).interior W'.carrier) (hε : 0 < ε)
    (hin : ∀ p, p.1.1 0 < ε → φ (W.inCollar p) = W'.inCollar p)
    (hout : ∀ p, p.1.1 0 < ε → φ (W.outCollar p) = W'.outCollar p)
    (hE : IsCollarField W ι E.field)
    (hT : ∀ (f : W.carrier → ℝ) (δ : ℝ) (A B : Set W.carrier),
      IsAdaptedMorseFunction (𝓡∂ 4) f A B → IsCollaredHeight W f δ →
        E.IsMorse fun u => endCoord (f (ι u)))
    (hE' : IsCollarField W' ι' E'.field)
    (hT' : ∀ (f : W'.carrier → ℝ) (δ : ℝ) (A B : Set W'.carrier),
      IsAdaptedMorseFunction (𝓡∂ 4) f A B → IsCollaredHeight W' f δ →
        E'.IsMorse fun u => endCoord (f (ι' u)))
    {f g : W.carrier → ℝ} {A B C D : Set W.carrier}
    (hf : IsAdaptedMorseFunction (𝓡∂ 4) f A B) (hg : IsAdaptedMorseFunction (𝓡∂ 4) g C D)
    (h : E.AreNodesJoined (fun u => endCoord (f (ι u))) fun u => endCoord (g (ι u))) :
    E'.AreNodesJoined (fun y => endCoord (f (φ.symm (ι' y))))
      fun y => endCoord (g (φ.symm (ι' y))) := by
  obtain ⟨Φ, hΦ⟩ := exists_interior_diffeomorph φ hι he hr hι' he' hr'
  have hA := agree_map_of_collars hι he hr hι' hΦ hε hin hout hE hT hE' hT'
  have key : ∀ f : W.carrier → ℝ, (fun u => endCoord (f (ι u))) ∘ Φ.symm =
      fun y => endCoord (f (φ.symm (ι' y))) := fun f => funext fun y => by
    simp only [comp_apply]
    conv_rhs => rw [← Φ.apply_symm_apply y, hΦ, φ.symm_apply_apply]
  rw [← key f, ← key g]
  exact hA.areNodesJoined_iff.1 (h.map (isMorseFunction_endCoord_comp hι hf).1
    (isMorseFunction_endCoord_comp hι hg).1)

end Four

end BordismB

end
