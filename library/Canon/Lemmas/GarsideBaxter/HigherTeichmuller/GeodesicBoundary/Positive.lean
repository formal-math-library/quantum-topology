/-
Positive representations through hyperbolic structures with geodesic boundary.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.Limit
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.GeodesicBoundary.Boundary
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.GeodesicBoundary.Order
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Independence

/-!
# Positive representations through structures with geodesic boundary

For a hyperbolic structure with geodesic boundary the set `G_∞(S)` consists of the removed half
discs and of the endpoints of the lifts of the other closed geodesics.  The positive representations
are those of a complete structure.

## Main definition and statement

* `GarsideBaxter.HigherTeichmuller.IsPositiveGeodesicMap`: positive maps on the set `G_∞(S)` of a
  structure with geodesic boundary.
* `GarsideBaxter.HigherTeichmuller.isPositiveRep_iff_of_isGeodesicHolonomy`
-/

open Filter Function Set Topology Matrix Teichmuller FockGoncharov Projectivization FurtherNotions
open scoped MatrixGroups UpperHalfPlane LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

open Anosov

/-- The two ends of the geodesic that bounds a half disc. -/
def halfDiscEnds (P : SL(2, ℝ)) : Set (ℙ ℝ (Fin 2 → ℝ)) :=
  {frameInfty P, frameZero P}

/-- The ends of a half disc are the points that belong neither to it nor to the other side. -/
theorem mem_halfDiscEnds_iff {P : SL(2, ℝ)} {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ halfDiscEnds P ↔ discValue P v = 0 := by
  rw [halfDiscEnds, frameInfty, frameZero, mem_insert_iff, mem_singleton_iff, ← inv_smul_eq_iff,
    ← inv_smul_eq_iff, smul_mk_eq, slopeInfty, slopePoint, mk_eq_mk_iff', mk_eq_mk_iff', discValue,
    mul_eq_zero, or_comm]
  generalize ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = w
  refine or_congr ⟨?_, fun h => ⟨w 1, ?_⟩⟩ ⟨?_, fun h => ⟨w 0, ?_⟩⟩
  · rintro ⟨a, rfl⟩
    simp
  · ext i
    fin_cases i <;> simp [h]
  · rintro ⟨a, rfl⟩
    simp
  · ext i
    fin_cases i <;> simp [h]

variable {Γ : Type*} [Group Γ] {ρ₀ ρ₁ : Γ →* PSL(2, ℝ)} {Δ₀ Δ₁ : Subgroup SL(2, ℝ)} {γ δ : Γ}
  {X : Type*} [TopologicalSpace X] {p : ℍ → X} {ι S : Type*} [TopologicalSpace S]
  {P : ι → SL(2, ℝ)} {q : withoutHalfDiscs P → S} {f : ℍ → ℍ} {m : ℕ}
  {x x' y y' : ℙ ℝ (Fin 2 → ℝ)}

/-- The map `Ψ` to the flags is a **positive map** for the homomorphism `ρ` and a hyperbolic
structure with geodesic boundary, of holonomy `ρ₁`, whose universal covering is the hyperbolic plane
without the half discs of `P`.  The points of `G_∞(S)` are the removed half discs, each given by the
two ends of its geodesic, and the endpoints of the lifts of the other closed geodesics. -/
structure IsPositiveGeodesicMap (P : ι → SL(2, ℝ)) (ρ₁ : Γ →* PSL(2, ℝ)) (ρ : Γ →* RealPGL m)
    (Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m) : Prop where
  /-- The map is equivariant. -/
  smul : ∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₁ γ →
    (A : RealPGL m) = ρ γ → ∀ y ∈ geodesicEndpoints ρ₁, Ψ (M • y) = A • Ψ y
  /-- Every removed half disc has one value. -/
  eq : ∀ i, ∀ y ∈ halfDiscEnds (P i), ∀ y' ∈ halfDiscEnds (P i), Ψ y = Ψ y'
  /-- Points in cyclic order, no two of them of one half disc, go to a positive tuple. -/
  isPositiveTuple : ∀ (n : ℕ) (y : Fin n → ℙ ℝ (Fin 2 → ℝ)), (∀ j, y j ∈ geodesicEndpoints ρ₁) →
    IsInPositiveOrder y → (∀ i, (range y ∩ halfDiscEnds (P i)).Subsingleton) →
      IsPositiveTuple (Ψ ∘ y)

namespace IsGeodesicUniformization

/-- The endpoints of the lifts of the closed geodesics are the attracting points. -/
theorem mem_geodesicEndpoints_iff [CompactSpace S] (hq : IsGeodesicUniformization P Δ₁ q)
    (h₁ : IsFreeRep ρ₁ Δ₁) (z : withoutHalfDiscs P) :
    y ∈ geodesicEndpoints ρ₁ ↔ ∃ γ, IsEnd ρ₁ γ y.rep := by
  constructor
  · rintro ⟨γ, hγ, M, lam, v, hv, hM, hlam, hMv, rfl⟩
    exact ⟨γ, (isEnd_rep_iff hv).2 ⟨hv, fun h1 => hγ (h₁.injective (h1.trans (map_one ρ₁).symm)),
      M, lam, hM, hlam.le, hMv⟩⟩
  · rintro ⟨γ, hγ⟩
    obtain ⟨M, hMΔ, hM⟩ := h₁.exists_mem γ
    obtain ⟨lam, hlam, hMv⟩ := hq.exists_one_lt_abs h₁ hγ z hMΔ hM
    exact ⟨γ, fun h1 => hγ.2.1 (by rw [h1, map_one]), M, lam, _, hγ.1, hM, hlam, hMv, mk_rep y⟩

/-- **The boundary geodesics are closed**, so their ends are endpoints of lifts of closed
geodesics. -/
theorem halfDiscEnds_subset [CompactSpace S] (hq : IsGeodesicUniformization P Δ₁ q)
    (h₁ : IsFreeRep ρ₁ Δ₁) (i : ι) : halfDiscEnds (P i) ⊆ geodesicEndpoints ρ₁ := by
  obtain ⟨g, hg, h01, h10, h00⟩ := hq.exists_mem_diagonal i
  obtain ⟨γ, hγ⟩ : (g : PSL(2, ℝ)) ∈ ρ₁.range := h₁.range_eq ▸ ⟨g, hg, rfl⟩
  have hγ1 : γ ≠ 1 := by
    rintro rfl
    rw [map_one] at hγ
    rcases sl2_mk_eq_mk_iff.1 (hγ.symm.trans rfl : (g : PSL(2, ℝ)) = ((1 : SL(2, ℝ)) : PSL(2, ℝ)))
      with rfl | rfl <;> simp at h00
  obtain ⟨T, hT⟩ : ∃ T, (P i)⁻¹ * g * P i = T := ⟨_, rfl⟩
  rw [hT] at h01 h10 h00
  have hlam : 1 < |T 0 0| := (one_lt_sq_iff_one_lt_abs _).1 h00
  have key : ∀ (A : SL(2, ℝ)) (w : Fin 2 → ℝ),
      ((((P i)⁻¹ * A * P i : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = T 0 0 • w) →
        (A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ((P i).1 *ᵥ w) = T 0 0 • ((P i).1 *ᵥ w) := fun A w h => by
    rw [← mulVec_smul, ← h, mulVec_mulVec, mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_assoc, mul_inv_cancel_left]
  rintro _ (rfl | rfl)
  · refine ⟨γ, hγ1, g, _, _, mulVec_ne_zero _ fun h => one_ne_zero (α := ℝ) (congrFun h 0),
      hγ.symm, hlam, key g ![1, 0] ?_, rfl⟩
    rw [hT]
    ext i
    fin_cases i <;> simp [h10]
  · refine ⟨γ⁻¹, inv_ne_one.2 hγ1, g⁻¹, _, _, mulVec_ne_zero _ fun h => one_ne_zero (α := ℝ)
      (congrFun h 1), ?_, hlam, key g⁻¹ ![0, 1] ?_, rfl⟩
    · rw [map_inv, hγ]
      rfl
    · rw [show (P i)⁻¹ * g⁻¹ * P i = ((P i)⁻¹ * g * P i)⁻¹ by group, hT]
      ext i
      fin_cases i <;> simp [h01, Matrix.adjugate_fin_two]

end IsGeodesicUniformization

namespace IsGeodesicComparison

/-- **The points at infinity of the two structures.**  Attracting points agree for the complete
structure exactly when they agree, or belong to one half disc, for that with geodesic boundary. -/
theorem eq_iff [CompactSpace S] (h : IsGeodesicComparison ρ₀ ρ₁ Δ₀ Δ₁ p q f)
    (hx : IsEnd ρ₀ γ x.rep) (hx' : IsEnd ρ₀ δ x'.rep) (hy : IsEnd ρ₁ γ y.rep)
    (hy' : IsEnd ρ₁ δ y'.rep) :
    x = x' ↔ y = y' ∨ ∃ i, y ∈ halfDiscEnds (P i) ∧ y' ∈ halfDiscEnds (P i) := by
  have hz : ∀ x : ℙ ℝ (Fin 2 → ℝ), ∀ i, x ∈ halfDiscEnds (P i) ↔ discValue (P i) x.rep = 0 :=
    fun x i => by rw [← mem_halfDiscEnds_iff x.rep_nonzero, mk_rep]
  rw [← crossValue_rep_eq_zero_iff, ← crossValue_rep_eq_zero_iff]
  simp only [hz]
  exact h.crossValue_eq_zero_iff hx hx' hy hy'

variable {n : ℕ} {γ : Fin n → Γ} {x y : Fin n → ℙ ℝ (Fin 2 → ℝ)}

/-- A tuple in cyclic order for the structure with geodesic boundary, no two of its points belonging
to one half disc, is in cyclic order for the complete structure. -/
theorem isCyclicallyOrdered_of_subsingleton [CompactSpace S]
    (h : IsGeodesicComparison ρ₀ ρ₁ Δ₀ Δ₁ p q f) (hx : ∀ j, IsEnd ρ₀ (γ j) (x j).rep)
    (hy : ∀ j, IsEnd ρ₁ (γ j) (y j).rep) (hord : IsInPositiveOrder y)
    (hdisj : ∀ i, (range y ∩ halfDiscEnds (P i)).Subsingleton) : IsCyclicallyOrdered x := by
  obtain ⟨w, hw, hdet⟩ := (isInPositiveOrder_iff y).1 hord
  have hw' : ∀ j, IsEnd ρ₁ (γ j) (w j) := fun j => by
    obtain ⟨hwj, e⟩ := hw j
    exact (isEnd_rep_iff hwj).1 (e ▸ hy j)
  refine isInPositiveOrder_or_rev_of_unlinked (fun j => ⟨_, (mk_rep (x j)).symm⟩) hdet
    (fun i j hij h0 => ?_) fun a b c d hpos => ?_
  · rcases (h.eq_iff (hx i) (hx j) (hy i) (hy j)).1 (crossValue_rep_eq_zero_iff.1 h0) with
      h2 | ⟨k, h2, h3⟩
    · exact ne_of_isInPositiveOrder hord hij h2
    · exact ne_of_isInPositiveOrder hord hij (hdisj k ⟨⟨i, rfl⟩, h2⟩ ⟨⟨j, rfl⟩, h3⟩)
  · rcases eq_or_ne a c with rfl | hac
    · exact mul_self_nonneg _
    rcases eq_or_ne b d with rfl | hbd
    · exact mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hne : ∀ i j, i ≠ j → crossValue (w i) (w j) ≠ 0 := fun i j hij => by
      rcases hij.lt_or_gt with hij | hij
      · exact (hdet i j hij).ne
      · rw [crossValue_swap]
        exact neg_ne_zero.2 (hdet j i hij).ne
    exact unlinked_of_unlinked (h.mul_crossValue_nonneg hx hw' a c b d)
      (h.mul_crossValue_nonneg hx hw' a b d c) hpos (hne a c hac) (hne b d hbd)

/-- A tuple in cyclic order for the complete structure is in cyclic order for the structure with
geodesic boundary, and no two of its points belong to one half disc. -/
theorem isCyclicallyOrdered [CompactSpace S] (h : IsGeodesicComparison ρ₀ ρ₁ Δ₀ Δ₁ p q f)
    (hx : ∀ j, IsEnd ρ₀ (γ j) (x j).rep) (hy : ∀ j, IsEnd ρ₁ (γ j) (y j).rep)
    (hord : IsInPositiveOrder x) :
    IsCyclicallyOrdered y ∧ ∀ i, (range y ∩ halfDiscEnds (P i)).Subsingleton := by
  obtain ⟨w, hw, hdet⟩ := (isInPositiveOrder_iff x).1 hord
  have hw' : ∀ j, IsEnd ρ₀ (γ j) (w j) := fun j => by
    obtain ⟨hwj, e⟩ := hw j
    exact (isEnd_rep_iff hwj).1 (e ▸ hx j)
  refine ⟨isInPositiveOrder_or_rev_of_unlinked (fun j => ⟨_, (mk_rep (y j)).symm⟩) hdet
    (fun i j hij h0 => ne_of_isInPositiveOrder hord hij ((h.eq_iff (hx i) (hx j) (hy i) (hy j)).2
      (.inl (crossValue_rep_eq_zero_iff.1 h0)))) fun a b c d =>
        h.mul_crossValue_nonneg hw' hy a b c d, ?_⟩
  rintro i _ ⟨⟨j, rfl⟩, hj⟩ _ ⟨⟨k, rfl⟩, hk⟩
  by_contra hne
  exact ne_of_isInPositiveOrder hord (fun hjk => hne (by rw [hjk]))
    ((h.eq_iff (hx j) (hx k) (hy j) (hy k)).2 (.inr ⟨i, hj, hk⟩))

/-- **Positive maps of the two structures.**  Maps that take the same values at the attracting
points of every element are positive together. -/
theorem isPositiveEquivariantMap_iff [CompactSpace S] (h : IsGeodesicComparison ρ₀ ρ₁ Δ₀ Δ₁ p q f)
    {ρ : Γ →* RealPGL m} {Ψ₀ Ψ₁ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}
    (H : ∀ γ x y, IsEnd ρ₀ γ x.rep → IsEnd ρ₁ γ y.rep → Ψ₁ y = Ψ₀ x) :
    IsPositiveEquivariantMap ρ₀ ρ Ψ₀ ↔ IsPositiveGeodesicMap P ρ₁ ρ Ψ₁ := by
  have hq := h.isGeodesicUniformization
  have h₀ := h.isDeckRep
  have h₁ := h.isFreeRep
  have hend : ∀ {ρ ρ' : Γ →* PSL(2, ℝ)} {Δ : Subgroup SL(2, ℝ)} {γ : Γ} {v : Fin 2 → ℝ},
      IsFreeRep ρ Δ → IsEnd ρ' γ v → ∃ x : ℙ ℝ (Fin 2 → ℝ), IsEnd ρ γ x.rep := fun h hγ => by
    obtain ⟨v, hv⟩ := h.exists_isEnd (mt (fun h1 => (congrArg _ h1).trans (map_one _)) hγ.2.1)
    exact ⟨_, (isEnd_rep_iff hv.1).2 hv⟩
  have hm : ∀ {y}, y ∈ geodesicEndpoints ρ₁ ↔ ∃ γ, IsEnd ρ₁ γ y.rep :=
    hq.mem_geodesicEndpoints_iff h₁ ⟨_, h.mem .I⟩
  have hrev : ∀ {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)} {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m},
      IsPositiveTuple (Ψ ∘ x ∘ Fin.rev) → IsPositiveTuple (Ψ ∘ x) := fun h => by
    simpa [Function.comp_def] using IsPositiveTuple.reverse h
  constructor
  · rintro ⟨hsm, hpos⟩
    refine ⟨fun γ M A hM hA y hy => ?_, fun i y hy y' hy' => ?_, fun n y hy hord hdisj => ?_⟩
    · obtain ⟨δ, hδ⟩ := hm.1 hy
      obtain ⟨x, hx⟩ := hend h₀.toIsFreeRep hδ
      obtain ⟨N, -, hN⟩ := h₀.exists_mem γ
      rw [H _ _ _ (hx.smul_rep hN) (hδ.smul_rep hM), H _ _ _ hx hδ]
      exact hsm γ N A hN hA x (h₀.mem_iff.2 ⟨δ, hx⟩)
    · obtain ⟨δ, hδ⟩ := hm.1 (hq.halfDiscEnds_subset h₁ i hy)
      obtain ⟨δ', hδ'⟩ := hm.1 (hq.halfDiscEnds_subset h₁ i hy')
      obtain ⟨x, hx⟩ := hend h₀.toIsFreeRep hδ
      obtain ⟨x', hx'⟩ := hend h₀.toIsFreeRep hδ'
      rw [H _ _ _ hx hδ, H _ _ _ hx' hδ', (h.eq_iff hx hx' hδ hδ').2 (.inr ⟨i, hy, hy'⟩)]
    · choose γ hγ using fun j => hm.1 (hy j)
      choose x hx using fun j => hend h₀.toIsFreeRep (hγ j)
      rw [show Ψ₁ ∘ y = Ψ₀ ∘ x from funext fun j => H _ _ _ (hx j) (hγ j)]
      rcases h.isCyclicallyOrdered_of_subsingleton hx hγ hord hdisj with hord | hord
      · exact hpos n x (fun j => h₀.mem_iff.2 ⟨_, hx j⟩) hord
      · exact hrev (hpos n _ (fun j => h₀.mem_iff.2 ⟨_, hx j.rev⟩) hord)
  · rintro ⟨hsm, -, hpos⟩
    refine ⟨fun γ M A hM hA x hx => ?_, fun n x hx hord => ?_⟩
    · obtain ⟨δ, hδ⟩ := h₀.mem_iff.1 hx
      obtain ⟨y, hy⟩ := hend h₁ hδ
      obtain ⟨N, -, hN⟩ := h₁.exists_mem γ
      rw [← H _ _ _ (hδ.smul_rep hM) (hy.smul_rep hN), ← H _ _ _ hδ hy]
      exact hsm γ N A hN hA y (hm.2 ⟨δ, hy⟩)
    · choose γ hγ using fun j => h₀.mem_iff.1 (hx j)
      choose y hy using fun j => hend h₁ (hγ j)
      rw [← show Ψ₁ ∘ y = Ψ₀ ∘ x from funext fun j => H _ _ _ (hγ j) (hy j)]
      obtain ⟨hord | hord, hdisj⟩ := h.isCyclicallyOrdered hγ hy hord
      · exact hpos n y (fun j => hm.2 ⟨_, hy j⟩) hord hdisj
      · exact hrev (hpos n _ (fun j => hm.2 ⟨_, hy j.rev⟩) hord fun i =>
          (hdisj i).anti (inter_subset_inter_left _ (range_comp_subset_range _ _)))

end IsGeodesicComparison

/-- **Positive representations through structures with geodesic boundary.**  A representation of the
group of a compact surface is positive exactly when it has a positive map on the set `G_∞(S)` of a
given hyperbolic structure with geodesic boundary. -/
theorem isPositiveRep_iff_of_isGeodesicHolonomy {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (hS : TopManifold.IsTopologicalManifold 2 S) {x₀ : S}
    {ρ₀ ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsHyperbolicHolonomy ρ₀)
    (h₁ : IsGeodesicHolonomy P ρ₁) {ρ : FundamentalGroup S x₀ →* RealPGL m} :
    FockGoncharov.IsPositiveRep ρ ↔ ∃ Ψ, IsPositiveGeodesicMap P ρ₁ ρ Ψ := by
  obtain ⟨hi₀, p, Δ₀, -, -, hp, hΔ₀, hr₀, -⟩ := h₀.exists_deck hS
  obtain ⟨Δ₁, q, hq, hi₁, hr₁⟩ := h₁.exists_deck
  obtain ⟨f, hfc, hfR, hfib, hf⟩ := h₁.exists_equivariant hS h₀
  have d₀ : IsDeckRep ρ₀ Δ₀ p := .of_isUniformization hi₀ hr₀ hΔ₀ hp
  have d₁ : IsFreeRep ρ₁ Δ₁ := hq.isFreeRep hi₁ hr₁ fun γ => d₀.eq_one_of_isOfFinOrder
  have h : IsGeodesicComparison ρ₀ ρ₁ Δ₀ Δ₁ p q f := ⟨d₀, d₁, hq, hfc, fun z w hzw => by
    obtain ⟨γ, M, hM, rfl⟩ := hfib z w hzw
    obtain ⟨N, -, hN⟩ := d₁.exists_mem γ
    obtain rfl : γ = 1 := by_contra fun hγ => d₁.smul_ne hγ hN (f z)
      ((hf γ M N hM hN z).symm.trans hzw.symm)
    rcases sl2_mk_eq_mk_iff.1 (hM.trans (map_one ρ₀) : (M : PSL(2, ℝ)) = (1 : SL(2, ℝ))) with
      rfl | rfl
    · rw [one_smul]
    · rw [neg_smul_eq, one_smul], hfR, hf⟩
  refine (isPositiveRep_iff_of_isHyperbolicHolonomy hS h₀).trans ⟨fun ⟨Ψ, hΨ⟩ => ?_,
    fun ⟨Ψ, hΨ⟩ => ?_⟩
  · have hk : ∀ y : ℙ ℝ (Fin 2 → ℝ), ∃ x₀ : ℙ ℝ (Fin 2 → ℝ), ∀ γ x, IsEnd ρ₀ γ x.rep →
        IsEnd ρ₁ γ y.rep → x₀ = x := fun y => by
      by_cases hy : ∃ γ, ∃ x : ℙ ℝ (Fin 2 → ℝ), IsEnd ρ₀ γ x.rep ∧ IsEnd ρ₁ γ y.rep
      · obtain ⟨γ, x, hx, hy⟩ := hy
        exact ⟨x, fun δ x' hx' hy' => (h.eq_iff hx hx' hy hy').2 (.inl rfl)⟩
      · exact ⟨y, fun γ x hx hy' => (hy ⟨γ, x, hx, hy'⟩).elim⟩
    choose k hk using hk
    exact ⟨Ψ ∘ k, (h.isPositiveEquivariantMap_iff fun γ x y hx hy => congrArg Ψ (hk y γ x hx hy)).1
      hΨ⟩
  · have hk : ∀ x : ℙ ℝ (Fin 2 → ℝ), ∃ y₀ : ℙ ℝ (Fin 2 → ℝ), ∀ γ y, IsEnd ρ₀ γ x.rep →
        IsEnd ρ₁ γ y.rep → Ψ y = Ψ y₀ := fun x => by
      by_cases hx : ∃ γ, ∃ y : ℙ ℝ (Fin 2 → ℝ), IsEnd ρ₀ γ x.rep ∧ IsEnd ρ₁ γ y.rep
      · obtain ⟨γ, y, hx, hy⟩ := hx
        refine ⟨y, fun δ y' hx' hy' => ?_⟩
        rcases (h.eq_iff hx' hx hy' hy).1 rfl with rfl | ⟨i, h1, h2⟩
        · rfl
        · exact hΨ.eq i _ h1 _ h2
      · exact ⟨x, fun γ y hx' hy => (hx ⟨γ, y, hx', hy⟩).elim⟩
    choose k hk using hk
    exact ⟨Ψ ∘ k, (h.isPositiveEquivariantMap_iff fun γ x y hx hy => hk x γ y hx hy).2 hΨ⟩

end GarsideBaxter.HigherTeichmuller
