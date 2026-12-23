/-
An isomorphism which is applied twice keeps the signs of operators with limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.NormalSigns

/-!
# Isomorphisms which are applied twice

Let a commutative group act on the limits of operators over a line, and let the signs of these
operators be in a normal form which the group keeps.  An isomorphism which carries operators with
limits to such operators, and which is one of the group far out at one end, changes all signs by a
sign which depends on the other limit alone.  If the isomorphism commutes with the group, then its
square keeps the signs.

## Main results

* `FurtherProofs.InstantonKnot.IsNormalLine.eq_carried_carried`: **the square** of an isomorphism.
* `FurtherProofs.InstantonKnot.MetricFrame.End.eventually_isCarried_laterPieces`: **automorphisms
  of the fibres** which do not depend on the time far out respect the cuts there.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι 𝓛 : Type*} {l : Filter ι} [l.NeBot] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
  {Y : ι → ι → Pieces E F (E × E) (F × F)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {Γ : Type*} [CommGroup Γ]
  [MulAction Γ 𝓛] {a : Γ →* E ≃L[ℝ] E} {b : Γ →* F ≃L[ℝ] F} {C : Set 𝓛}
  {σ τ : 𝓛 → 𝓛 → BorderFunction E F}

namespace IsNormalLine

variable (hσ : IsNormalLine l Y 𝒟 a b C τ σ) (hΓ : IsLineAction l Y 𝒟 a b)
    (h : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 r t) (𝒟 r s) (𝒟 s t)) {a₁ : E ≃L[ℝ] E}
    {b₁ : F ≃L[ℝ] F} {u v : Γ} (hm : ∀ s t, ∀ T ∈ 𝒟 s t,
      b₁.toContinuousLinearMap ∘L T ∘L a₁.symm.toContinuousLinearMap ∈ 𝒟 (u • s) (v • t))
    (hc : ∀ᶠ i in l, ∀ᶠ j in l, (Y i j).IsCarried (Y i j) a₁ b₁ (a₁.prodCongr (a v))
      (b₁.prodCongr (b v)))

include hσ hΓ h hm hc

/-- An isomorphism which is one of the group far out changes signs by one sign for each limit at the
other end. -/
private theorem exists_isMultiple_carried : ∃ e : 𝓛 → ℤ, (∀ s, e s * e s = 1) ∧
    ∀ s t, IsMultiple (e s) (𝒟 s t) (σ s t)
      ((σ (u • s) (v • t)).carried a₁.symm b₁.symm) := by
  have h0 (s t : 𝓛) : Orients (𝒟 s t) ((σ (u • s) (v • t)).carried a₁.symm b₁.symm) := by
    have h1 := (hσ.orients (u • s) (v • t)).carried (a := a₁.symm) (b := b₁.symm)
      (h (u • s) (u • s) (v • t)).exists.choose_spec.second
    exact ⟨fun hS hS' => h1.mul_eq_sign (hm _ _ _ hS) (hm _ _ _ hS')⟩
  choose e he he' using fun s t =>
    (hσ.orients s t).exists_isMultiple (h0 s t) (h s s t).exists.choose_spec.second
  have h1 (r s t : 𝓛) : e r t = e r s := by
    obtain ⟨i, h1, h2, h3, h4⟩ := ((h r s t).and ((hσ.multiplies r s t).and
      ((hσ.multiplies (u • r) (v • s) (v • t)).and hc))).exists
    have h5 := h3.carried (P := Y i) (Q := Y i) (a := a₁.symm) (b := b₁.symm)
      (a₁ := a₁.symm) (b₁ := b₁.symm) (a₂ := (a v).symm) (b₂ := (b v).symm)
      (h4.mono fun j hj => hj.symm)
    have h6 : Multiplies l (Y i) 1 (𝒟 r t) ((σ (u • r) (v • t)).carried a₁.symm b₁.symm) (𝒟 r s)
        ((σ (u • r) (v • s)).carried a₁.symm b₁.symm) (𝒟 s t)
          ((σ (v • s) (v • t)).carried (a v).symm (b v).symm) := by
      intro p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
      obtain ⟨ε, hε, h6⟩ := h5 S₁ S₂ (hm _ _ _ hS₁) (hΓ.mem v hS₂) i₁ i₂
      exact ⟨ε, hε, h6.mono fun j hj T hT hTs => hj T (hm _ _ _ hT) hTs⟩
    have h7 := h1.multiplies_of_isMultiple h2 (he' r t) (he' r s) (hσ.isKept v s t) (he r s)
      (one_mul 1)
    have h8 : Orients (𝒟 s t) ((σ (v • s) (v • t)).carried (a v).symm (b v).symm) :=
      (hσ.orients s t).of_isMultiple (hσ.isKept v s t) (one_mul 1)
    have h9 := h1.multiplies_unique (h0 r s) h8 h7 h6
    linear_combination e r s * h9 - e r t * he r s
  rcases isEmpty_or_nonempty 𝓛 with _ | ⟨⟨c⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  · refine ⟨fun s => e s c, fun s => he s c, fun s t => ?_⟩
    beta_reduce
    rw [h1 s t c]
    exact he' s t

/-- **The square of an isomorphism** which is one of the group far out keeps the signs, if it
commutes with the group. -/
theorem eq_carried_carried (ha : Commute (a u) a₁) (hb : Commute (b u) b₁) {s t : 𝓛} {p q : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S ∈ 𝒟 s t) (hi : S.IsInvertible) :
    σ (u • u • s) (v • v • t) (carried a₁ b₁ (carried a₁ b₁ S)) = σ s t S := by
  obtain ⟨e, he, h1⟩ := hσ.exists_isMultiple_carried hΓ h hm hc
  have key {s t : 𝓛} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S ∈ 𝒟 s t)
      (hi : S.IsInvertible) : σ (u • s) (v • t) (carried a₁ b₁ S) = e s * σ s t S := h1 s t S hS hi
  have hm' {s t : 𝓛} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
      (hS : corner S ∈ 𝒟 s t) : corner (carried a₁ b₁ S) ∈ 𝒟 (u • s) (v • t) := by
    rw [corner_carried]
    exact hm _ _ _ hS
  have hk {s t : 𝓛} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S ∈ 𝒟 s t)
      (hi : S.IsInvertible) : σ (u • s) (u • t) (carried (a u) (b u) S) = σ s t S :=
    (hσ.isKept u s t S hS hi).trans (one_mul _)
  have hu {s t : 𝓛} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
      (hS : corner S ∈ 𝒟 s t) : corner (carried (a u) (b u) S) ∈ 𝒟 (u • s) (u • t) := by
    rw [corner_carried]
    exact hΓ.mem u hS
  have h2 : e (u • s) = e s := by
    have h3 : carried a₁ b₁ (carried (a u) (b u) S) = carried (a u) (b u) (carried a₁ b₁ S) := by
      have h3 : carried (a₁ * a u) (b₁ * b u) S = carried (a u * a₁) (b u * b₁) S := by
        rw [ha.eq, hb.eq]
      exact h3
    have h4 := key (hu hS) (isInvertible_carried hi)
    rw [h3, smul_comm v u t, hk (hm' hS) (isInvertible_carried hi), key hS hi, hk hS hi] at h4
    linear_combination -σ s t S * h4 + (e s - e (u • s)) * (hσ.orients s t).mul_self hS hi
  rw [key (hm' hS) (isInvertible_carried hi), key hS hi, h2]
  linear_combination σ s t S * he s

end IsNormalLine

section Cuts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Automorphisms of the fibres** respect the late cuts of a cylinder if they do not depend on the
time far out. -/
theorem MetricFrame.End.eventually_isCarried_laterPieces {Ψ : T.End J}
    {F₀ : MetricBundle Ψ.frame.cylinder V}
    (hF₀ : ∀ c, F₀.IsIdentification F₀ (translate Ψ.Slice c)) {a a₀ : F₀.jets ≃L[ℝ] F₀.jets}
    {b b₀ : Lp W 2 Ψ.frame.cylinder.volume ≃L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    {A : ℝ × Ψ.Slice → V →L[ℝ] V} {B : ℝ × Ψ.Slice → W →L[ℝ] W}
    {A₀ : Ψ.Slice → V →L[ℝ] V} {B₀ : Ψ.Slice → W →L[ℝ] W}
    (ha : ∀ u, F₀.jetValue (a u) =ᵐ[Ψ.frame.cylinder.volume] fun p => A p (F₀.jetValue u p))
    (hb : ∀ f, b f =ᵐ[Ψ.frame.cylinder.volume] fun p => B p (f p))
    (ha₀ : ∀ u, F₀.jetValue (a₀ u) =ᵐ[Ψ.frame.cylinder.volume] fun p => A₀ p.2 (F₀.jetValue u p))
    (hb₀ : ∀ f, b₀ f =ᵐ[Ψ.frame.cylinder.volume] fun p => B₀ p.2 (f p)) {R : ℝ}
    (hR : ∀ p, R < Ψ.sign * p.1 → A p = A₀ p.2 ∧ B p = B₀ p.2) (c : ℝ) :
    ∀ᶠ r : Ioi (0 : ℝ) in atTop, (laterPieces W hF₀ c r).IsCarried (laterPieces W hF₀ c r) a b
      (a.prodCongr a₀) (b.prodCongr b₀) := by
  filter_upwards [eventually_ge_atTop (⟨max 1 (2 * R + 4 * c), mem_Ioi.2 (by positivity)⟩ :
    Ioi (0 : ℝ))] with r hr
  have h1 : 2 * R + 4 * c ≤ r := (le_max_right _ _).trans hr
  refine LongNeck.isCarried_pieces ⟨tendsto_id, ha, hb⟩ ⟨tendsto_id, ha, hb⟩
    ⟨tendsto_id, ha₀, hb₀⟩ (fun _ => rfl) (fun _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩) fun p hp =>
      ⟨rfl, hR _ ?_⟩
  show R < Ψ.sign * (p.1 + Ψ.sign * (2 * r - 2 * c))
  linear_combination hp + h1 / 2 - (2 * r - 2 * c) * Ψ.sign_mul_self

end Cuts

end FurtherProofs.InstantonKnot
