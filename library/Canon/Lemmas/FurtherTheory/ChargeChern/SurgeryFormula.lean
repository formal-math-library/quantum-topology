/-
Turaev's formula for the Chern class of the Euler structure of a charge.
-/
import Canon.Lemmas.EulerStructure.SegmentHomologous
import Canon.Lemmas.FurtherTheory.ChargeChern.ClosedAction
import Canon.Lemmas.FurtherTheory.ChargeChern.MeridianSum
import Canon.Lemmas.FurtherTheory.ChargeChern.SurgeryExterior
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.TubeComplement

/-!
# The Chern class of the Euler structure of a charge

The Euler structure of a charge is glued from structures of the exterior of the link and of the new
solid tori, and its Chern class is the sum of theirs: the combination of the meridians with the
charges, less the cores.  As the cores are the meridians, it is `∑ (k j - 1) μ j`.

## Main results

* `FurtherTheory.ChargeChern.homologous_glue_of_isGluedField`: the two ways to glue agree.
* `FurtherTheory.ChargeChern.homologyAction_of_hasChernClassOn`: the Chern class of a gluing.
* `FurtherTheory.ChargeChern.homologyAction_of_isGluedField`: the formula (1.5.c).
* `FurtherTheory.ChargeChern.isChargeChernClass_sum`: the formula for charges.
-/

open scoped Manifold ContDiff Topology
open Set Metric AlgebraicTopology SmoothEulerStructure Manifold3.IsChargeStructure Knot.Tube

noncomputable section

namespace FurtherTheory.ChargeChern

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A field that turns from one side of a wall to the other is never opposite to a field that is
directed to the sides and tangent at the wall. -/
theorem turn_combination_ne_zero {τ g b s c ε : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hg : g ∈ Icc (0 : ℝ) 1)
    (hgb : g = 1 → b = 1) (hs : 0 ≤ s) (hsc : s ^ 2 + c ^ 2 = 1)
    (hε : ε = 1 ∨ ε = -1) (hc : 0 ≤ ε * c) :
    (1 - τ) • ((s, 0, c) : ℝ × ℝ × ℝ) + τ • ((1 - g) • (0, 0, ε) + g • (b, b, 0)) ≠ 0 := by
  intro h
  have h1 : (1 - τ) * s + τ * (g * b) = 0 := by simpa using congrArg (fun v : ℝ × ℝ × ℝ => v.1) h
  have h2 : τ * (g * b) = 0 := by simpa using congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h
  have h3 : (1 - τ) * c + τ * ((1 - g) * ε) = 0 := by
    simpa using congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h
  have hτ' : 0 ≤ 1 - τ := sub_nonneg.2 hτ.2
  have h4 : (1 - τ) * (ε * c) + τ * (1 - g) = 0 := by
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    linear_combination ε * h3 - τ * (1 - g) * hε2
  have h5 := mul_nonneg hτ' hc
  have h6 := mul_nonneg hτ.1 (sub_nonneg.2 hg.2)
  have h7 : (1 - τ) * (ε * c) = 0 := by linarith
  have h8 : τ * (1 - g) = 0 := by linarith
  have h9 : (1 - τ) * s = 0 := by linarith
  have h10 : τ = 1 := by
    by_contra hne
    have hne' : 1 - τ ≠ 0 := fun e => hne (by linarith)
    have hs0 := (mul_eq_zero.1 h9).resolve_left hne'
    have hc0 := (mul_eq_zero.1 h7).resolve_left hne'
    rcases hε with rfl | rfl <;> nlinarith
  rw [h10, one_mul] at h2 h8
  have h11 : g = 1 := by linarith
  rw [h11, hgb h11] at h2
  norm_num at h2

variable {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
  {u₀ u₁ G W : ∀ x : M, TangentSpace (𝓡 3) x} {a : Option (Fin n) → ∀ x : M, TangentSpace (𝓡 3) x}
  {g : M → ℝ}

/-- **The two ways to glue agree.**  The field that turns across the boundary tori is homologous to
the field glued with a tangent field near them. -/
theorem homologous_glue_of_isGluedField [T2Space M] (hgl : IsGluedField T u₀ u₁ G)
    (hG : IsRelativeVectorField (𝓡 3) G) (h0 : ∀ x ∈ T.exterior, a none x = u₀ x)
    (h1 : ∀ j, a (some j) = u₁) (hW : W = tangentField T 1 1)
    (hg : IsCut (tubePiece T) (tubeWall T) a W g)
    (hH : IsRelativeVectorField (𝓡 3) (glue (tubePiece T) g a W)) :
    Homologous (𝓡 3) G (glue (tubePiece T) g a W) := by
  subst hW
  refine homologous_of_segment_ne_zero hG hH fun τ hτ x => ?_
  have hS : ∀ x ∈ tubeWall T, g x = 1 := fun x hx => (hg.eq_one_iff x).2 hx
  by_cases hx : ∃ (i : Fin n) (p : ℝ × ℝ × ℝ), p.2.2 ∈ Icc (0 : ℝ) 1 ∧ x = seam T i p
  · obtain ⟨i, p, hp, rfl⟩ := hx
    obtain ⟨hp0, hp1⟩ := hp
    have hr : 0 < 3 / 2 + -1 * p.2.2 := by linarith
    obtain ⟨D, hD⟩ : ∃ D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3), ∀ v : ℝ × ℝ × ℝ,
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam T i) p v : EuclideanSpace ℝ (Fin 3)) = D v :=
      ⟨mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam T i) p, fun _ => rfl⟩
    have hD0 : ∀ q, D q = 0 → q = 0 := fun q hq => by
      have h2 := T.mfderiv_comp_polarMap_injective i (a := 3 / 2) (b := -1) (by norm_num) hr.ne'
      rw [← Knot.SphereTube.seam_eq_polar] at h2
      exact h2 (((hD q).trans hq).trans
        (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam T i) p)).symm)
    set b : ℝ := bump (3 / 2 + -1 * p.2.2) with hb
    have hseam := congrFun (Knot.SphereTube.seam_eq_polar T i) p
    have hn : ‖(polarMap (3 / 2) (-1) p).2‖ = 3 / 2 + -1 * p.2.2 := by
      show ‖((3 / 2 + -1 * p.2.2 : ℝ) : ℂ) * Complex.exp (p.2.1 * Complex.I)‖ = _
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
    have hW : (tangentField T 1 1 (seam T i p) : EuclideanSpace ℝ (Fin 3)) = D (b, b, 0) := by
      have h2 := tangentField_polarMap T 1 1 i (α := 3 / 2) (β := -1) (p := p) hr (by linarith)
      rw [← Knot.SphereTube.seam_eq_polar, one_mul] at h2
      rw [hseam]
      exact h2.trans (hD _)
    have hwall : g (seam T i p) = 1 → b = 1 := fun h2 => by
      have h3 := (hg.eq_one_iff _).1 h2
      rw [hseam] at h3
      rw [hb, ← hn, (apply_mem_tubeWall_iff T).1 h3, bump_one]
    have hg01 := hg.mem_Icc (seam T i p)
    have hsin : 0 ≤ Real.sin (Real.pi * p.2.2) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hp0) (mul_le_of_le_one_right Real.pi_pos.le hp1)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.2.2)
    rcases le_total p.2.2 (1 / 2) with hle | hle
    · obtain ⟨e1, e2⟩ := hgl.1 i p ⟨hp0, hle⟩
      have hE : seam T i p ∈ tubePiece T none := by
        rw [hseam]
        exact T.apply_mem_exterior_iff.2 (le_trans (by linarith) hn.ge)
      have hz := h0 _ hE
      intro h2
      rw [glue_apply (isPieces_tube T) hS a _ hE, hz, e2, e1] at h2
      refine turn_combination_ne_zero (ε := 1) hτ hg01 hwall hsin hsc (Or.inl rfl) ?_ (hD0 _ ?_)
      · rw [one_mul]
        exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
      · refine Eq.trans ?_ h2
        have h3 : ∀ s c : ℝ, D (s, 0, c) = c • D (0, 0, 1) + s • D (1, 0, 0) := fun s c => by
          rw [← map_smul, ← map_smul, ← map_add]
          simp
        rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h3, ← hW, ← hD, ← hD]
        rfl
    · obtain ⟨e1, e2⟩ := hgl.2.1 i p ⟨hle, hp1⟩
      have hE : seam T i p ∈ tubePiece T (some i) := by
        rw [hseam]
        exact ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 (hn.le.trans (by linarith))⟩, rfl⟩
      have hz := congrFun (h1 i) (seam T i p)
      intro h2
      rw [glue_apply (isPieces_tube T) hS a _ hE, hz, e2, e1] at h2
      refine turn_combination_ne_zero (ε := -1) hτ hg01 hwall hsin hsc (Or.inr rfl) ?_
        (hD0 _ ?_)
      · have h3 := Real.cos_nonpos_of_pi_div_two_le_of_le (x := Real.pi * p.2.2)
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        linarith
      · refine Eq.trans ?_ h2
        have h3 : ∀ s c : ℝ, D (s, 0, c) = -c • D (0, 0, -1) + s • D (1, 0, 0) := fun s c => by
          rw [← map_smul, ← map_smul, ← map_add]
          simp
        rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h3, ← hW, ← hD, ← hD]
        rfl
  · push Not at hx
    have hW : tangentField T 1 1 x = 0 := tangentField_eq_zero T fun i q e => by
      subst e
      by_contra! hq
      refine hx i (q.1, Complex.arg q.2, 3 / 2 - ‖q.2‖) ⟨by linarith, by linarith⟩ ?_
      rw [Knot.SphereTube.seam_eq_polar]
      refine congrArg (T i) (Prod.ext rfl ?_)
      show q.2 = ((3 / 2 + -1 * (3 / 2 - ‖q.2‖) : ℝ) : ℂ) *
        Complex.exp (Complex.arg q.2 * Complex.I)
      rw [show 3 / 2 + -1 * (3 / 2 - ‖q.2‖) = ‖q.2‖ by ring, Complex.norm_mul_exp_arg_mul_I]
    have hg0 : ∀ i, x ∈ tubePiece T i → g x = 0 := fun i hi => by
      by_contra h2
      have h3 := hg.segment_ne_zero hi h2 (β := 1) ⟨zero_le_one, le_rfl⟩
      simp [hW] at h3
    obtain ⟨i, hi⟩ := (isPieces_tube T).exists_mem x
    have hGx : G x = a i x := by
      cases i with
      | none => exact ((hgl.2.2 x hx).1 hi).trans (h0 x hi).symm
      | some j => exact ((hgl.2.2 x hx).2 (mem_iUnion.2 ⟨j, hi⟩)).trans (congrFun (h1 j) x).symm
    rw [glue_apply (isPieces_tube T) hS a _ hi, hg0 i hi, hGx]
    have h2 := hG.2.1 x
    rw [hGx] at h2
    simpa [← add_smul] using h2

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}

/-- **The Chern class of a gluing along a tube.**  Let a field of the exterior have the class of a
knot `l` as its Chern class.  Glued with the distinguished structures of the solid tori, it has as
its Chern class that of `l` less the classes of the cores. -/
theorem homologyAction_of_hasChernClassOn [T2Space M] [CompactSpace M]
    [TopologicalSpace.MetrizableSpace M] [PathConnectedSpace M] {K : Knot.Link (𝓡 3) M n}
    {T : Knot.Tube K} {s : Fin n → ℤ} {l : Knot.Link (𝓡 3) M 1} {V : Knot.Tube l}
    {u u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x}
    (hV : HasChernClassOn (range (turnedCollar T s)) T.exterior V u)
    (hu₀ : ∀ x ∈ T.exterior, u x = u₀ x) (hu₁ : ∀ j, IsDistinguishedField T j u₁)
    (hgl : IsGluedField T u₀ u₁ G) (hG : IsRelativeVectorField (𝓡 3) G)
    {γ : C(stdSimplex ℝ (Fin 2), M)} {κ : Fin n → C(stdSimplex ℝ (Fin 2), M)}
    (hγ : ∀ x, γ x = l 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1))
    (hκ : ∀ j x, κ j x = K j (2 * Real.pi * (x : Fin 2 → ℝ) 1)) :
    IsEulerChernClass.HomologyAction
      (cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) -
        ∑ j, cycleClass ℤ (singularChainComplexB ℤ M) 1
          (singularChainComplexB.ofSimplex ℤ 1 (κ j)))
      (SmoothEulerStructure.mk (fun x => -G x) hG.neg) (SmoothEulerStructure.mk G hG) := by
  let a : Option (Fin n) → ∀ x : M, TangentSpace (𝓡 3) x := fun i => i.elim u fun _ => u₁
  let m : Fin n → (singularChainComplexB ℤ M).homology 1 := fun j =>
    cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 (κ j))
  -- the classes of the pieces
  have key : ∀ i : Option (Fin n), ∃ (l : Knot.Link (𝓡 3) M 1) (V : Knot.Tube l)
      (δ : C(stdSimplex ℝ (Fin 2), M)),
        HasChernClassOn (tubeCollar T s i) (tubePiece T i) V (a i) ∧
        (∀ x, δ x = l 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)) ∧
        cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 δ) =
          i.elim (cycleClass ℤ (singularChainComplexB ℤ M) 1
            (singularChainComplexB.ofSimplex ℤ 1 γ)) fun j => -m j := by
    intro i
    cases i with
    | none => exact ⟨l, V, γ, hV, hγ, rfl⟩
    | some j =>
      obtain ⟨c, l₁, V₁, hV₁, hcl⟩ := hu₁ j
      let δ : C(stdSimplex ℝ (Fin 2), M) := ⟨fun x => l₁ 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1),
        (l₁.contMDiff 0).continuous.comp
          (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩
      refine ⟨l₁, V₁, δ, hcl, fun _ => rfl, cycleClass_turn_neg (K.contMDiff j).continuous
        (K.periodic j) (hκ j) fun x => ?_⟩
      show l₁ 0 _ = _
      rw [← V₁.core, hV₁, map_zero, mul_zero, T.core]
  choose l V δ hV hδ hclass using key
  have hw := isWall_tube T T.isPreconnected_exterior s
  have hrel : ∀ i, IsRelativeOn (tubeCollar T s i) (tubePiece T i) (a i) := fun i => by
    obtain ⟨ū, ⟨u', hu', -⟩, -⟩ := hV i
    exact hu'.1
  obtain ⟨g, hg, -⟩ := hw.exists_isCut hrel isOpen_univ (subset_univ _)
  have hg' := isRelativeVectorField_glue hw.toIsPieces hg (isPieceField_of_isRelativeOn hrel)
    (hw.continuous_turn.comp (Continuous.prodMk_right 0))
  have hhom := homologous_glue_of_isGluedField hgl hG (a := a) hu₀ (fun _ => rfl) (by simp) hg hg'
  have hact := hw.homologyAction_glue hV hδ hclass hg hg'
  rw [show SmoothEulerStructure.mk G hG = SmoothEulerStructure.mk _ hg' from
    Quotient.sound hhom, show SmoothEulerStructure.mk _ hG.neg = SmoothEulerStructure.mk _ hg'.neg
    from Quotient.sound hhom.neg]
  have hsum : ∑ i : Option (Fin n), (i.elim (cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 γ)) fun j => -m j) =
      cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) -
        ∑ j, m j := by
    rw [Fintype.sum_option, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    rfl
  exact Eq.subst (motive := fun h => IsEulerChernClass.HomologyAction h _ _) hsum hact

/-- **The formula (1.5.c), for links in any 3-manifold.**  A structure of the exterior whose Chern
class is the class of a knot `l`, glued with the distinguished structures of the new solid tori, has
as its Chern class that of `l` less the classes of the cores. -/
theorem homologyAction_of_isGluedField {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [PathConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {φ : Y → M}
    (hφ : Manifold3.IsSurgeryMap oY T 0 1 o φ) {K : Knot.Link (𝓡 3) M n} {T' : Knot.Tube K}
    {s : Fin n → ℤ}
    (hs : ∀ (j : Fin n) (t a θ : ℝ), T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))))
    {l : Knot.Link (𝓡 3) Y 1} {V : Knot.Tube l} {u : ∀ y : Y, TangentSpace (𝓡 3) y}
    (hu : HasChernClassOn (range fun i => collar T i 1) T.exterior V u)
    {u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu₀ : ∀ y ∈ T.exterior, u₀ (φ y) = mfderiv (𝓡 3) (𝓡 3) φ y (u y))
    (hu₁ : ∀ j, IsDistinguishedField T' j u₁) (hgl : IsGluedField T' u₀ u₁ G)
    (hG : IsRelativeVectorField (𝓡 3) G) {γ : C(stdSimplex ℝ (Fin 2), M)}
    {κ : Fin n → C(stdSimplex ℝ (Fin 2), M)}
    (hγ : ∀ x, γ x = φ (l 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)))
    (hκ : ∀ j x, κ j x = K j (2 * Real.pi * (x : Fin 2 → ℝ) 1)) :
    IsEulerChernClass.HomologyAction
      (cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) -
        ∑ j, cycleClass ℤ (singularChainComplexB ℤ M) 1
          (singularChainComplexB.ofSimplex ℤ 1 (κ j)))
      (SmoothEulerStructure.mk (fun x => -G x) hG.neg) (SmoothEulerStructure.mk G hG) := by
  have := hφ.1
  obtain ⟨hc, hm⟩ := hφ.compactSpace_and_metrizableSpace
  have hpc : PathConnectedSpace M := hφ.isOrientedDehnSurgery.pathConnectedSpace
  have hemb := isOpenEmbeddingOn_of_isSurgeryMap hφ
  obtain ⟨l', V', hl', hV'⟩ := hemb.hasChernClassOn_carried (isCollarImage_of_directed hs)
    T.exterior_subset_coe_complement T.isPreconnected_exterior hu
  rw [image_exterior hφ hs] at hV'
  refine homologyAction_of_hasChernClassOn hV' (fun x hx => ?_) hu₁ hgl hG
    (fun x => (hγ x).trans (hl' _).symm) hκ
  rw [← image_exterior hφ hs] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (hemb.carried_apply u (T.exterior_subset_coe_complement hy)).trans (hu₀ y hy).symm

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {k : Fin n → ℤ}
  {σ : SmoothEulerStructure (𝓡 3) M}

/-- **The formula (1.5.c) for charges.**  On the manifold obtained by surgery on any framed link of
the 3-sphere the Euler structure of the charge `k` has the Chern class `∑ (k j - 1) μ j`, for the
meridians `μ j`. -/
theorem isChargeChernClass_sum (h : Manifold3.IsChargeStructure o Tb φ k σ)
    {μ : Fin n → C(stdSimplex ℝ (Fin 2), M)}
    (hμ : ∀ j x, μ j x = φ (Tb j (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1)))) :
    Manifold3.IsChargeChernClass o Tb φ k σ
      (∑ j, (k j - 1) • cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 (μ j))) := by
  obtain ⟨hc, hm⟩ := h.1.compactSpace_and_metrizableSpace
  rw [isChargeChernClass_iff_homologyAction]
  refine ⟨h, ?_⟩
  obtain ⟨hφ, -, u, K, T', u₀, u₁, G, hG, ⟨l, V, hV, hk⟩, hT', hu₀, hu₁, hgl, rfl⟩ := h
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨s, hs⟩ := id hT'
  have hl : ∀ t, l 0 t ∈ interior Tb.exterior := fun t => by
    obtain ⟨ū, -, u', v', -, htw, -⟩ := hV
    rw [← V.core]
    exact htw.1 (V.apply_mem_closedTube_iff.2 (by simp))
  let γ : C(stdSimplex ℝ (Fin 2), M) := ⟨fun x => φ (l 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)),
    hφ.continuousOn.comp_continuous ((l.contMDiff 0).continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)))
        fun x => Tb.exterior_subset_coe_complement (interior_subset (hl _))⟩
  let κ : Fin n → C(stdSimplex ℝ (Fin 2), M) := fun j =>
    ⟨fun x => K j (2 * Real.pi * (x : Fin 2 → ℝ) 1), (K.contMDiff j).continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩
  have hact := homologyAction_of_isGluedField hφ hs hV hu₀ hu₁ hgl hG (γ := γ) (κ := κ)
    (fun _ => rfl) fun _ _ => rfl
  rw [conj_mk_eq_mk_neg]
  refine Eq.subst (motive := fun h => IsEulerChernClass.HomologyAction h _ _) ?_ hact
  rw [cycleClass_eq_sum_meridians hφ.2.1 hφ.continuousOn hl hk (fun _ => rfl) hμ,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← cycleClass_core_eq_meridian hT' (hμ j) (κ := κ j) fun _ => rfl, sub_zsmul, one_zsmul]
  exact sub_eq_add_neg _ _

end FurtherTheory.ChargeChern
