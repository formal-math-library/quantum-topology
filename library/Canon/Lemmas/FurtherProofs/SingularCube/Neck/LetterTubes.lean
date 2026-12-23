/-
Two tubes from the strands of a crossing to the core of a solid torus.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.LetterChart
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Columns
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SlabTubes
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.TubeGroups
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.TwoCircles

/-!
# Two tubes from a crossing to the core

The two strands of a picture of a crossing belong to two circles over a plane.  Tubes lead from the
circles to the core of a solid torus, inside the inner part of the place of the changes.  They take
one element of the group of the link to a basis.

## Main results

* `FurtherProofs.SingularCube.IsLetterChart.isLink`: the circles form a link with the core.
* `FurtherProofs.SingularCube.IsLetterChart.exists_tubes`: the tubes.
-/

open scoped ContDiff Topology
open Filter Function Manifold Set

noncomputable section

namespace FurtherProofs.SingularCube

variable {j : ZMod 3} {ε m M δ : ℝ} {κ : ℂ × ℝ → Circle × ℂ} {f : ℂ → ℝ} {C : Bool → Set ℂ}
  {a : Bool → ℂ} {O : Set ℂ} {w : ℂ} {g η : ℂ → ℝ}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {U L₀ K : Set Y}
  {τ : Circle × ℂ → Y}

/-- The core lies over the plane. -/
theorem IsLetterChart.snd_ne_zero (h : IsLetterChart j ε m M δ κ f C a O w g η) {z : ℂ} {u : ℝ}
    (hu : u ≤ δ) : (κ (z, u)).2 ≠ 0 := fun h0 =>
  h.disjoint_closure.le_bot ⟨subset_closure ⟨(z, u), hu, rfl⟩, 0, le_rfl, by simpa using h0⟩

/-- The product of the plane and the line is squeezed into a slab by a local diffeomorphism. -/
private theorem isLocalDiffeomorph_squeeze_slab {r : ℝ} (hr : r ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞
      fun p : ℂ × ℝ => (p.1, r * Real.arctan p.2) := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => (p.1, r * Real.arctan p.2) :=
    contDiff_fst.prodMk (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))
  have h2 : ContDiffOn ℝ ∞ (fun p : ℂ × ℝ => (p.1, Real.tan (p.2 / r)))
      {p : ℂ × ℝ | p.2 / r ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)} := by
    intro p hp
    have h3 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => q.2 / r) p :=
      (contDiff_snd.div_const r).contDiffAt
    have h4 : ContDiffAt ℝ ∞ Real.tan (p.2 / r) :=
      Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo hp).ne'
    have h5 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => Real.tan (q.2 / r)) p :=
      ContDiffAt.comp (g := Real.tan) (f := fun q : ℂ × ℝ => q.2 / r) p h4 h3
    exact (contDiffAt_fst.prodMk h5).contDiffWithinAt
  exact fun p => ⟨
    { toFun := fun p : ℂ × ℝ => (p.1, r * Real.arctan p.2)
      invFun := fun p : ℂ × ℝ => (p.1, Real.tan (p.2 / r))
      source := univ
      target := {p : ℂ × ℝ | p.2 / r ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
      map_source' := fun q _ => by
        show r * Real.arctan q.2 / r ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
        rw [mul_div_cancel_left₀ _ hr]
        exact Real.arctan_mem_Ioo _
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => Prod.ext rfl (by
        show Real.tan (r * Real.arctan q.2 / r) = q.2
        rw [mul_div_cancel_left₀ _ hr, Real.tan_arctan])
      right_inv' := fun q hq => Prod.ext rfl (by
        show r * Real.arctan (Real.tan (q.2 / r)) = q.2
        rw [Real.arctan_tan hq.1 hq.2]
        field_simp)
      open_source := isOpen_univ
      open_target := isOpen_Ioo.preimage (continuous_snd.div_const r)
      contMDiffOn_toFun := h1.contMDiff.contMDiffOn
      contMDiffOn_invFun := h2.contMDiffOn }, mem_univ _, fun _ _ => rfl⟩

/-- A thin slab around the plane contains no points of the core. -/
private theorem IsLetterChart.exists_slab (h : IsLetterChart j ε m M δ κ f C a O w g η)
    (hτ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hτi : Injective τ)
    (hKτ : ∀ x, τ x ∈ K ↔ x.2 = 0) (hU : ∀ z, ∀ u ≤ δ, τ (κ (z, u)) ∉ U) :
    ∃ κ', IsChartOff U κ' ∧ Disjoint K (range κ') ∧
      (∀ p, κ' p = τ (κ (p.1, 2 * δ / Real.pi * Real.arctan p.2))) ∧
      ∀ Z, planeLink (τ ∘ κ) K Z = planeLink κ' K Z := by
  have hδ := h.pos
  have hπ := Real.pi_pos
  have hr0 : 0 < 2 * δ / Real.pi := by positivity
  have hrδ (u : ℝ) : 2 * δ / Real.pi * Real.arctan u ≤ δ :=
    (mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two u) hr0).le.trans_eq (by field_simp)
  refine ⟨fun p => τ (κ (p.1, 2 * δ / Real.pi * Real.arctan p.2)),
    ⟨fun p => (isLocalDiffeomorph_squeeze_slab hr0.ne' p).comp _ _
      ((h.isLocalDiffeomorph _).comp _ _ (hτ _)), fun p q hpq => ?_, disjoint_left.2 ?_⟩,
    disjoint_right.2 ?_, fun _ => rfl, fun Z => congrArg (K ∪ ·) (image_congr fun z _ => ?_)⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.injective (hτi hpq))
    exact Prod.ext h1 (Real.arctan_injective (mul_left_cancel₀ hr0.ne' h2))
  · rintro _ ⟨p, rfl⟩
    exact hU p.1 _ (hrδ _)
  · rintro _ ⟨p, rfl⟩ h1
    exact h.snd_ne_zero (hrδ p.2) ((hKτ _).1 h1)
  · show τ (κ (z, 0)) = τ (κ (z, 2 * δ / Real.pi * Real.arctan 0))
    rw [Real.arctan_zero, mul_zero]

variable [T2Space Y]

/-- **The link over the plane.** -/
theorem IsLetterChart.isLink (h : IsLetterChart j ε m M δ κ f C a O w g η)
    (hτ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hτi : Injective τ)
    (hK : IsLink U L₀ K) (hKτ : ∀ x, τ x ∈ K ↔ x.2 = 0) (hU : ∀ z, ∀ u ≤ δ, τ (κ (z, u)) ∉ U) :
    IsLink U L₀ (planeLink (τ ∘ κ) K (f ⁻¹' {0})) := by
  obtain ⟨κ', hκ', hKκ', -, h1⟩ := h.exists_slab hτ hτi hKτ hU
  rw [h1]
  exact hκ'.isLink_planeLink hK hKκ' h.eventually_ne_zero h.isPicture

variable [IsManifold (𝓡 3) ∞ Y] [SigmaCompactSpace Y] {T : LinkGroups U L₀}
  {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)}

/-- **Two tubes from the circles over a plane to the core** of a solid torus take one element to a
basis. -/
theorem IsLetterChart.exists_tubes (h : IsLetterChart j ε m M δ κ f C a O w g η) (hε : 0 < ε)
    (hτ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hτi : Injective τ)
    (hK : IsLink U L₀ K) (hKτ : ∀ x, τ x ∈ K ↔ x.2 = 0) (hKU : K ⊆ range τ ∪ U)
    (hU : ∀ z, ∀ u ≤ δ, τ (κ (z, u)) ∉ U) (hU' : ∀ᶠ z in 𝓝 w, ∀ u, τ (κ (z, u)) ∉ U)
    (hp : T.IsGrading part) (hT : T.HasTubes part (τ '' {x | x.2 = 0}))
    (hN : ∀ {κ' : ℂ × ℝ → Y} {o f : ℂ → ℝ}, IsChartOff U κ' → Disjoint K (range κ') →
      (∀ᶠ z in cocompact ℂ, o z ≠ 0) → IsPicture o f →
        Nonempty (T.Group (planeLink κ' K (f ⁻¹' {0})) ≃+
          (({C // IsCircleOf (f ⁻¹' {0}) C} → Bool) → ℤ))) {L : Set Y}
    (hL : L = planeLink (τ ∘ κ) K (f ⁻¹' {0})) :
    ∃ (β : Bool → ℂ × ℝ → Y) (θ : Bool → T.Group L →+ T.Group L) (x : T.Group L),
      (∀ i, range (β i) ⊆ τ '' innerPlace ε ∧
        ∃ m, T.IsMap (tubeSurface (β i) L) (-3) 3 L L m ∧ ∃ s : ℤˣ, ∀ y, θ i y = s • m y) ∧
      (∀ y, ∃ s₀ s₁ s₂ s₃ : ℤ, y = s₀ • x + s₁ • θ false x + s₂ • θ true x +
        s₃ • θ false (θ true x)) ∧
      (∀ s₀ s₁ s₂ s₃ : ℤ, s₀ • x + s₁ • θ false x + s₂ • θ true x + s₃ • θ false (θ true x) = 0 →
        s₀ = 0 ∧ s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0) ∧
      (∀ i, θ i (θ i x) = 0) ∧ ∃ s : ℤˣ, θ true (θ false x) = s • θ false (θ true x) := by
  have hδ := h.pos
  set κ₁ : ℂ × ℝ → Y := τ ∘ κ
  set c : Set Y := τ '' {x | x.2 = 0}
  have hκ₁ : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ₁ := fun p =>
    (h.isLocalDiffeomorph p).comp _ _ (hτ _)
  have hκi : Injective κ₁ := hτi.comp h.injective
  have hcK : c ⊆ K := image_subset_iff.2 fun x hx => (hKτ x).2 hx
  have hKc : K ⊆ c ∪ U := fun y hy => (hKU hy).imp_left fun ⟨x, hx⟩ =>
    ⟨x, (hKτ x).1 (hx ▸ hy), hx⟩
  obtain ⟨V, l, B, hV, hB, hUB, hl, hd, hlκ⟩ := exists_isColumn hκ₁ hκi (half_pos hδ) (c := c)
    (A := U) (fun z u hu h' => by
      have hu' : u ≤ δ := hu.trans (half_le_self hδ.le)
      rcases h' with ⟨x, hx, hx'⟩ | h'
      · exact h.snd_ne_zero hu' (hτi hx' ▸ hx)
      · exact hU z u hu' h')
    h.isOpen h.isPreconnected h.mem_core h.contDiffAt h.apply_eq_zero h.fderiv_ne_zero
    ((hU'.and h.eq_zero_iff).mono fun z hz u => ⟨hz.1 u, hτi.mem_set_image.trans (hz.2 u)⟩)
    (fun i => h.mem i) h.isPicture.contDiff
    (fun i => (((h.isCircleOf_iff).2 (mem_range_self i)).subset (h.mem_circle i) :))
    (fun z => h.isPicture.fderiv_ne_zero) (M := fun i => (f ⁻¹' {0} \ C i)ᶜ) fun i =>
      ((h.isCircleOf_iff.2 (mem_range_self i)).isClosed.isOpen_compl.mem_nhds fun h' =>
        h'.2 (h.mem_circle i))
  have hr0 : 0 < 2 * δ / Real.pi := by positivity
  obtain ⟨κ', hκ', hKκ', hκκ', hκL⟩ := h.exists_slab hτ hτi hKτ hU
  have ho := h.eventually_ne_zero
  obtain rfl := hL.trans (hκL (f ⁻¹' {0}))
  have hcκ : Disjoint c (closure (κ₁ '' {p | p.2 ≤ 0})) := by
    have h1 : IsCompact (closure (κ '' {p | p.2 ≤ δ})) := (isCompact_place hε M).closure_of_subset
      (image_subset_iff.2 fun p _ => h.mem_place p)
    have h2 : closure (κ₁ '' {p | p.2 ≤ 0}) ⊆ τ '' closure (κ '' {p | p.2 ≤ δ}) :=
      closure_minimal (by
        rintro _ ⟨p, hp, rfl⟩
        exact mem_image_of_mem τ (subset_closure ⟨p, hp.trans hδ.le, rfl⟩))
        (h1.image hτ.contMDiff.continuous).isClosed
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hx'
    exact h.disjoint_closure.le_bot ⟨hτi.mem_set_image.1 (h2 hx'), 0, le_rfl, by simpa using hx⟩
  have hrr : 2 * δ / Real.pi * (Real.pi / 4) = δ / 2 := by
    field_simp
    norm_num
  obtain ⟨𝒯, h𝒯⟩ := hT.exists_planeTubes_of_slab hκ₁ hκi hcκ hr0 hκ' hκκ' hK hKκ' hcK
    (hKc.trans (union_subset_union_right _ hUB)) hUB hl hd (fun i p => by
      obtain ⟨v, -, u, h1, h2, h3⟩ := hlκ i p
      exact ⟨v, u, h1, h2, by rwa [hrr]⟩) ho (fun i => ⟨f, h.isPicture, rfl⟩) (hN hκ' hKκ')
  have hZ (i : Bool) : IsCircleOf (f ⁻¹' {0}) (C i) := h.isCircleOf_iff.2 (mem_range_self i)
  have hVC (i : Bool) : f ⁻¹' {0} ∩ V i ⊆ C i := fun z hz =>
    by_contra fun h' => (hV i).2.1 hz.2 ⟨hz.1, h'⟩
  have hP : AreMarked V (fun i => f ⁻¹' {0} ∩ V i) (f ⁻¹' {0}) :=
    { isOpen := fun i => (hV i).1
      nonempty := fun i => (hV i).2.2
      inter_eq := fun _ => rfl
      exists_circle := fun i => ⟨C i, hZ i, hVC i⟩
      exists_point := fun {D} hD => by
        obtain ⟨i, rfl⟩ := h.isCircleOf_iff.1 hD
        exact ⟨i, hVC i⟩ }
  obtain ⟨x, h1, h2, h3, s, h4⟩ := (𝒯.planeGroups ho hp).exists_basis h.isPicture hP
    fun D hD h1 h2 => by
      have h3 {i : Bool} (hi : f ⁻¹' {0} ∩ V i ⊆ D) : D = C i := by
        obtain ⟨z, hz⟩ := (hV i).2.2
        exact (hD.eq_or_disjoint (hZ i)).resolve_right fun h' => h'.le_bot ⟨hi hz, hVC i hz⟩
      exact Bool.false_ne_true (h.injective_circle ((h3 h1).symm.trans (h3 h2)))
  refine ⟨fun i => columnBand (l i), ((𝒯.planeGroups ho hp).point · (f ⁻¹' {0})), x,
    fun i => ⟨?_, ?_⟩, h1, h2, h3, s, h4⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨v, hv, u, h5, h6, h7⟩ := hlκ i (p.1, p.1.re + p.2)
    refine ⟨κ (v, u), h.mem_innerPlace hv ?_, h5.symm⟩
    rcases lt_or_ge 0 (p.1.re + p.2) with h8 | h8
    · exact (neg_neg_of_pos hδ).trans (h6.2 h8)
    · linarith [(h7 h8).1]
  · obtain ⟨m, hm, s, hs⟩ := (𝒯.isTubeAction i).exists_isMap (𝒯.isLink_planeLink ho h.isPicture)
      fun _ => 𝒯.mem_planeLink_iff_of_mem_place rfl
    rw [h𝒯] at hm
    refine ⟨m, hm, s, fun y => ?_⟩
    rw [← hs]
    exact DFunLike.congr_fun (if_pos ⟨⟨f, h.isPicture, rfl⟩, rfl⟩) y

end FurtherProofs.SingularCube
