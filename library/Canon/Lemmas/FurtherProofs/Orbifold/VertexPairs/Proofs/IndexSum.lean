/-
The sum of the numbers of a standard cobordism and of the cobordism back.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Caps
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.MiddleCut
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.TubeIndices
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.JoinHalves

/-!
# Numbers of standard cobordisms

A closed three-orbifold `Y'` arises from `Y` when `Y` is cut along two copies of `S` and glued again
crosswise.  The standard cobordism from `Y'` to `Y`, followed by the one from `Y` to `Y'`, is a join
of the cylinder over `Y'`.  If the two copies of `S` lie in different slices of `Y'`, then this join
is also cut along the product of `S` and the circle, into cylinders without tubes.  So the numbers
of the two cobordisms and those of two products of `S` and the disc have the sum zero.

## Main result

* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_caps_add_eq_zero`
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {Y : Type} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
  {T : MetricFrame (𝓡 3) Y 3} {F F₁ : QuaternionBundle T} {ι : Type} {N : ι → 𝒮}
  {y : ∀ i, (datum (N i)).Slice → Y} {μ : ∀ i, (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {r : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The bundle may be replaced by an isomorphic one. -/
theorem IsDivision.symm_trans (h : IsDivision N F y μ)
    (hF : F₁.IsCovered F.toMetricBundle (.refl Y) r) (hr : ∀ y p q, r y (p * q) = r y p * r y q) :
    IsDivision N F₁ y fun i x => (μ i x).trans (r (y i x)).symm where
  isCoveredAt i x := by
    have h1 : F.IsCoveredAt F₁.toMetricBundle id (fun y => (r y).symm) (y i x) :=
      hF.symm.isCoveredAt (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive trivial
    exact h1.trans (h.isCoveredAt i x) rfl
  map_mul i x p q := (r (y i x)).injective <| by simp [hr, h.map_mul]
  bijective := h.bijective

/-- Isomorphisms over the cylinder over `Y` on the cylinders over the slices. -/
theorem IsDivision.eqOnRegular (h : IsDivision N F y μ) {f g : ℝ × Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {s : Set ℝ}
    (hf : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) f g {p | p.1 ∈ s}) (i : ι) :
    EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℝ × _ => (μ i p.2).trans (f (p.1, y i p.2)))
      (fun p => (μ i p.2).trans (g (p.1, y i p.2))) {p | p.1 ∈ s} := fun z hz hzs => by
  obtain ⟨j, hj, hjy, hjT, -⟩ := (h.isCoveredAt i (proj z).2).prodMap (proj z).1
  have h1 : (lift ((proj z).1, y i (proj z).2) : Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)) ∈ regular := by
    have h2 := (hjT.lift_mem_regular_iff hj).2 (lift_mem_regular_iff.2 hz)
    rwa [hjy.eq_of_nhds] at h2
  exact congrArg (μ i (proj z).2).trans (hf.apply (x := ((proj z).1, y i (proj z).2)) hzs h1)

namespace Join

open InstantonKnot.Join (far)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S Y' : Type} [TopologicalSpace S] [T2Space S]
  [CompactSpace S] [Nonempty S] [OrbifoldSpace J S] [TopologicalSpace Y'] [T2Space Y']
  [CompactSpace Y'] [OrbifoldSpace (𝓡 3) Y'] {TS : MetricFrame J S 2} {T' : MetricFrame (𝓡 3) Y' 3}
  {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄] {H₄ : Type*}
  [TopologicalSpace H₄] {I₄ : ModelWithCorners ℝ E₄ H₄} [I₄.Boundaryless] {E₅ : Type*}
  [NormedAddCommGroup E₅] [NormedSpace ℝ E₅] [FiniteDimensional ℝ E₅] {H₅ : Type*}
  [TopologicalSpace H₅] {I₅ : ModelWithCorners ℝ E₅ H₅} [I₅.Boundaryless] {M M' : Type}
  [TopologicalSpace M] [OrbifoldSpace I₄ M] [TopologicalSpace M'] [OrbifoldSpace I₅ M']
  {T₄ : MetricFrame I₄ M 4} {T₅ : MetricFrame I₅ M' 4} {G : QuaternionBundle TS}
  {F' : QuaternionBundle T'} {F₄ : QuaternionBundle T₄} {F₅ : QuaternionBundle T₅}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'} {m m' : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {j : OpenPartialHomeomorph (ℝ × Y) M}
  {k : OpenPartialHomeomorph (ℝ × ℝ × S) M} {a : OpenPartialHomeomorph (ℝ × Y) M}
  {d : OpenPartialHomeomorph (ℝ × Y') M} {j' : OpenPartialHomeomorph (ℝ × Y') M'}
  {k' : OpenPartialHomeomorph (ℝ × ℝ × S) M'} {a' : OpenPartialHomeomorph (ℝ × Y') M'}
  {d' : OpenPartialHomeomorph (ℝ × Y) M'} {ι₁ ι₂ η : Type} [Finite ι] [Finite ι₁] [Finite ι₂]
  [Finite η] {N' : ι₁ ⊕ ι₂ → 𝒮} {K : η → 𝒮} [∀ i, Nonempty (datum (N i)).Slice]
  [∀ i, Nonempty (datum (N' i)).Slice] [∀ o, Nonempty (datum (K o)).Slice]
  {y' : ∀ i, (datum (N' i)).Slice → Y'} {μ' : ∀ i, (datum (N' i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {q : ∀ o, (datum (K o)).Slice → S × Circle} {n : ∀ o, (datum (K o)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The numbers of a standard cobordism** `W`, of the cobordism `W'` back and of two products `C`
and `C'` of `S` and a disc have the sum zero, for all limits. -/
theorem IsStandardCobordism.exists_caps_add_eq_zero
    (h : IsStandardCobordism G F F' F₄ u v Ψ m j k a d)
    (h' : IsStandardCobordism G F' F F₅ v u Ψ.symm m' j' k' a' d')
    (hm : ∀ b, EqOnRegular (𝓘(ℝ, ℝ).prod J) (m' b) (fun p => m (if p.1 < 0 then b else !b) p)
      {p | p.1 ≠ 0}) (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y') (hy : IsDivision N F y μ)
    (hy' : IsDivision N' F' y' μ') (h₁ : ∀ p, ∃ i x, y' (.inl i) x = v false p)
    (h₂ : ∀ p, ∃ i x, y' (.inr i) x = v true p) (hq : IsRing K G q n)
    (hN : ∀ i, (datum (N i)).term.IsRegular) (hN' : ∀ i, (datum (N' i)).term.IsRegular)
    (hK : ∀ o, (datum (K o)).term.IsRegular) {W : Bordism N N'} {e R} {s : ℝ} (hs : 0 ≤ s)
    (hW : W.IsPart F₄ univ (fun i p => a (p.1 - s, y i p.2)) (fun i p => d (p.1 + s, y' i p.2))
      (fun i p => μ i p.2) (fun i p => μ' i p.2) e R)
    {W' : Bordism N' N} {e' R'} {s' : ℝ} (hs' : 0 ≤ s')
    (hW' : W'.IsPart F₅ univ (fun i p => a' (p.1 - s', y' i p.2))
      (fun i p => d' (p.1 + s', y i p.2)) (fun i p => μ' i p.2) (fun i p => μ i p.2) e' R')
    {c c'} (hc : W.HasIndices c) (hc' : W'.HasIndices c') :
    ∃ (C : Bordism (Sum.elim noSlice K) (Sum.elim noSlice noSlice))
      (C' : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice K)) (b₁ : _) (V₁ : _) (b₂ : _)
      (V₂ : _), C.IsPart G.cylinder.cylinder {p | ‖toPlane p‖ < 1}
        (Sum.rec (fun i => i.elim) fun o p => polar false (q o) ((1 - p.1)⁻¹, p.2))
        (Sum.rec (fun i => i.elim) fun i => i.elim) (Sum.rec (fun i => i.elim) fun o p => n o p.2)
        (Sum.rec (fun i => i.elim) fun i => i.elim) b₁ V₁ ∧
      C'.IsPart G.cylinder.cylinder {p | ‖toPlane p‖ < 1}
        (Sum.rec (fun i => i.elim) fun i => i.elim)
        (Sum.rec (fun i => i.elim) fun o p => polar true (q o) (-(1 + p.1)⁻¹, p.2))
        (Sum.rec (fun i => i.elim) fun i => i.elim)
        (Sum.rec (fun i => i.elim) fun o p => n o p.2) b₂ V₂ ∧
      ∀ d d', C.HasIndices d → C'.HasIndices d' → ∀ x z ξ,
        c x z + c' z x + d (Sum.rec isEmptyElim ξ) isEmptyElim +
          d' isEmptyElim (Sum.rec isEmptyElim ξ) = 0 := by
  have hfar : 1 < far := Real.one_lt_exp_iff.2 (by positivity)
  obtain ⟨N₁, N₂, rfl⟩ : ∃ N₁ N₂, N' = Sum.elim N₁ N₂ := ⟨_, _, (Sum.elim_comp_inl_inr N').symm⟩
  have hN₁ (i) : (datum (N₁ i)).term.IsRegular := hN' (.inl i)
  have hN₂ (i) : (datum (N₂ i)).term.IsRegular := hN' (.inr i)
  have hS : ∀ i, Nonempty (datum (Sum.elim N₁ N₂ i)).Slice := inferInstance
  have : ∀ i, Nonempty (datum (N₁ i)).Slice := fun i => hS (.inl i)
  have : ∀ i, Nonempty (datum (N₂ i)).Slice := fun i => hS (.inr i)
  obtain ⟨r', r, hr, hrm⟩ := h'.exists_isCoveredCrossing
  obtain ⟨F₁', F₁, hF', hF, hΨ⟩ := hr.exists_isCrossing
  obtain ⟨Z, _, _, _, T₀, F₀, i, ρ, t, hJ, hi, hρ⟩ :=
    hΨ.isPair.exists_isJoin (G := G) hΨ.agreesAlong
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let u₀ : Y' := v true (0, s₀)
  have : Nonempty Y' := ⟨u₀⟩
  have : Nonempty Y := ⟨u true (0, s₀)⟩
  obtain ⟨w, hws, hwt, hwa, hwp, hwi⟩ := hJ.exists_neck hΨ hi hρ
  -- the divisions with the bundles of the crossing
  have hd := hy.symm_trans hF hr.map_mul'
  have hd' := hy'.symm_trans hF' hr.map_mul
  -- the two halves
  obtain ⟨b, hb, hsb, hsb'⟩ : ∃ b, far ≤ b ∧ s + 2 ≤ b ∧ s' + 2 ≤ b :=
    ⟨max far (max (s + 2) (s' + 2)), by simp⟩
  obtain ⟨X, L, P, f, f', g, g₁, g₂, U, h1, h2, h3, h4⟩ :=
    hJ.exists_middleCut hΨ.isPair hΨ.agreesAlong hi hρ hY hd' hd hws hwt hwa hwp (hfar.le.trans hb)
  obtain ⟨f₁, V₁, hf₁, hft₁, hfp₁, hVm₁, hV₁, hfa₁, hfd₁, hVa₁, hVd₁⟩ :=
    h'.exists_earlyHalf hr.map_mul hF' (fun b => (hrm b).mono (subset_univ _)) hF hr.apply_eq hJ hi
      hρ hws hwa hwi hs' hsb'
  obtain ⟨f₂, V₂, hf₂, hft₂, hfp₂, hVm₂, hV₂, hfa₂, hfd₂, hVa₂, hVd₂⟩ :=
    IsStandardCobordism.exists_lateHalf (Ψ := Ψ.symm) h hF' hr.map_mul' hF
      (fun b z hz hz0 => by
        have h0 : (proj z).1 ≠ 0 := hz0
        refine (hr.apply_collar b h0 _).trans ((hrm _ z hz trivial).trans ((hm _ z hz h0).trans ?_))
        by_cases h1 : (proj z).1 < 0 <;> simp [h1]) hr.apply_eq hΨ hJ hi hρ hws hwa hwi hs hsb
  have hW₁ := (hW'.trans hfp₁ hVm₁ hV₁ hf₁.ge).congr_regular
    ((hf₁ ▸ f₁.image_source_eq_target).trans hft₁) (fun i p hp => hfa₁ _ hp _)
    (fun i p hp => hfd₁ _ hp _) (hy'.eqOnRegular (s := Iio (-1)) hVa₁ :)
    (hy.eqOnRegular (s := Ioi 1) hVd₁ :)
  have hW₂ := (hW.trans hfp₂ hVm₂ hV₂ hf₂.ge).congr_regular
    ((hf₂ ▸ f₂.image_source_eq_target).trans hft₂) (fun i p hp => hfa₂ _ hp _)
    (fun i p hp => hfd₂ _ hp _) (hy.eqOnRegular (s := Iio (-1)) hVa₂ :)
    (hy'.eqOnRegular (s := Ioi 1) hVd₂ :)
  obtain ⟨U₁, h5⟩ :=
    hW₁.isIsomorphism (h3.reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm)
  obtain ⟨U₂, h6⟩ :=
    hW₂.isIsomorphism (h4.reindex (Equiv.emptySum _ _).symm (Equiv.sumEmpty _ _).symm)
  -- the join is cut along the ring
  obtain ⟨X₀, L₀, P₀, o, o', g₀, g₃, g₄, U₀, h7, h8, h9, h10⟩ :=
    hJ.exists_ringCut hΨ.isPair hΨ.agreesAlong hi hρ hY hd' hq h₁ h₂ hb
  obtain ⟨U₃, h11⟩ :=
    (h2.reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm).isIsomorphism h8
  obtain ⟨l, hl, hlF⟩ := hJ.exists_isUnfolding hΨ.isPair hΨ.agreesAlong hi
  have : Nonempty Z := ⟨i (0, u₀)⟩
  have : Nonempty L.Space := ⟨g₁.symm (Classical.arbitrary Z)⟩
  have : Nonempty P.Space := ⟨g₂.symm (Classical.arbitrary Z)⟩
  have : Nonempty L₀.Space := ⟨g₃.symm (Classical.arbitrary Z)⟩
  have : Nonempty P₀.Space := ⟨g₄.symm (Classical.arbitrary Z)⟩
  obtain ⟨c₀, hc₀⟩ := Bordism.exists_hasIndices hN' hN'
    (X.reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm)
  obtain ⟨c₃, hc₃⟩ := Bordism.exists_hasIndices (Sum.rec hN₁ fun i => i.elim) (Sum.rec hN₁ hK) L₀
  obtain ⟨c₄, hc₄⟩ := Bordism.exists_hasIndices (Sum.rec hN₂ hK) (Sum.rec hN₂ fun i => i.elim) P₀
  obtain ⟨C, b₁, V₃, hC, h12⟩ := exists_lateCap (f := Sum.inl) hY hd' Sum.inl_injective
    (hΨ.isPair.source_eq false) (hΨ.agreesAlong false) h₁ hq hN₁ hK hb
    (hl.isPart_left hlF hJ hb hd' h₁ h₂ h9) hc₃
  obtain ⟨C', b₂, V₄, hC', h13⟩ := exists_earlyCap (f := Sum.inr) hY hd' Sum.inr_injective
    (hΨ.isPair.source_eq true) (hΨ.agreesAlong true) h₂ hq hN₂ hK hb
    (hl.isPart_right hlF hJ hb hd' h₁ h₂ h10) hc₄
  refine ⟨C, C', b₁, V₃, b₂, V₄, hC, hC', fun d d' hd hd' x z ξ => ?_⟩
  have key {r₀ r₁ r₂ r₃ r₄ r₅ r₆ : ℝ} (h : r₀ = r₂ + r₁) (h' : r₀ = r₃ + r₄) (h₃ : r₃ + r₅ = 0)
      (h₄ : r₆ + r₄ = 0) : r₁ + r₂ + r₅ + r₆ = 0 := by linarith
  have h14 := (h5.hasIndices hN' hN hc').of_reindex
  have h15 := (h6.hasIndices hN hN' hc).of_reindex
  have h16 : c₀ z z = c' z x + c x z := h1.eq_add_of_hasIndices hN' (fun i => i.elim)
    (fun i => i.elim) hN' hN hc₀.of_reindex h14 h15 x z isEmptyElim isEmptyElim z
  have h17 := h7.eq_add_of_hasIndices hN₁ hN₂ hN₁ hN₂ hK (h11.hasIndices hN' hN' hc₀) hc₃ hc₄ ξ
    (fun i => z (.inl i)) (fun i => z (.inr i)) (fun i => z (.inl i)) fun i => z (.inr i)
  have hz : z = Sum.rec (fun i => z (.inl i)) fun i => z (.inr i) :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  exact key h16 ((congrArg₂ c₀ hz hz).trans h17) (h12 d hd _ ξ) (h13 d' hd' _ ξ)

end Join

end FurtherProofs.Orbifold
