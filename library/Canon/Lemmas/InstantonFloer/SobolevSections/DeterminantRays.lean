/-
The two orientations of an operator on weighted spaces over the cylinder on the 3-sphere are those
of its determinant line.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Orientations
import Canon.Lemmas.Supplements.DeterminantLine.SplitFramings

/-!
# Orientations of an operator and its determinant line

An operator over the cylinder is oriented by framings that serve for all small weights.  For each
small weight `ε` the operator is a linear map `L` between weighted spaces, and its orientations are
those of the determinant line `det (ker L) ⊗ (det (coker L))^*`.

## Main definition

* `SingularInstanton.SobolevData.HasUniformSigns`: the relative signs of framings do not depend on
  the small weight.

## Main result

* `SingularInstanton.SobolevData.HasUniformSigns.existsUnique_orientation_equiv`,
  `SingularInstanton.SobolevData.HasUniformSigns.existsUnique_classes_equiv_ray`:
  **orientations of an operator** are orientations of its determinant line.
* `SingularInstanton.SobolevData.HasUniformSigns.existsUnique_framing_ray`: **the relative sign** of
  two framings is one if they orient the determinant line alike.
-/

open scoped Topology TensorProduct
open Filter Module Set

noncomputable section

set_option maxSynthPendingDepth 3

namespace SingularInstanton.SobolevData

variable {S : SobolevData} {D : PairPath → PairPath} {ε : ℝ}

/-- For all weights below a bound, which serves for all borders of smooth sections with compact
support, the relative sign of two of them is the same. -/
def HasUniformSigns (S : SobolevData) (D : PairPath → PairPath) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b b', S.IsTestBorder b → S.IsTestBorder b' → S.HasRelSign D b b'
    (relSign (S.extend D ε) (S.domain D ε) (S.values ε) S.forms (classBorder b) (classBorder b'))

/-- Relative signs do not depend on the weight if framings have signs which do not depend on it. -/
theorem hasUniformSigns_of_signs {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {R : ℝ → Border PairPath PairPath → ℤ → Prop}
    (hR : ∀ {b} {ε : ℝ}, S.IsTestBorder b → ε ∈ Ioc 0 ε₀ →
      (classBorder b).IsFraming (S.extend D ε) (S.domain D ε) (S.values ε) S.forms →
      ∃ s, ∀ ε' ∈ Ioc 0 ε₀, R ε' b s ∧
        (classBorder b).IsFraming (S.extend D ε') (S.domain D ε') (S.values ε') S.forms)
    (h : ∀ {b b' s s'} {ε : ℝ}, S.IsTestBorder b → S.IsTestBorder b' → ε ∈ Ioc 0 ε₀ → R ε b s →
      R ε b' s' → relSign (S.extend D ε) (S.domain D ε) (S.values ε) S.forms (classBorder b)
        (classBorder b') = s * s') : S.HasUniformSigns D := by
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε b b' hb hb'
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε' hε'
  by_cases h1 :
    (classBorder b).IsFraming (S.extend D ε) (S.domain D ε) (S.values ε) S.forms ∧
      (classBorder b').IsFraming (S.extend D ε) (S.domain D ε) (S.values ε) S.forms
  · obtain ⟨s, hs⟩ := hR hb hε h1.1
    obtain ⟨s', hs'⟩ := hR hb' hε h1.2
    rw [h hb hb' hε (hs ε hε).1 (hs' ε hε).1, h hb hb' hε' (hs ε' hε').1 (hs' ε' hε').1]
  · rw [relSign, if_neg, relSign, if_neg fun h => h1 ⟨h.1, h.2.1⟩]
    rintro ⟨h2, h3, -⟩
    obtain ⟨_, h4⟩ := hR hb hε' h2
    obtain ⟨_, h5⟩ := hR hb' hε' h3
    exact h1 ⟨(h4 ε hε).2, (h5 ε hε).2⟩

/-- The closure of an operator takes values in the weighted space. -/
theorem extend_mem_values (hV : (0 : SectionClass) ∈ S.values ε) (u : SectionClass) :
    S.extend D ε u ∈ S.values ε := by
  unfold extend
  split_ifs with h
  exacts [h.choose_spec.1.2.1, hV]

/-- **Orientations of an operator are orientations of its determinant line.**  Let the elements of
the set `Ω` be the two orientations of the operator `D`, and `B o` the framings of `o`.  For each
small weight `D` is a linear map `L` between weighted spaces.  There is one bijection from `Ω` to
the orientations of `det (ker L) ⊗ (det (coker L))^*` that takes `o` to
`k₁ ∧ ⋯ ∧ kₚ ⊗ (c₁ ∧ ⋯ ∧ c_q)^*` if there is a framing in `B o` whose equations are the coordinates
on the kernel for the basis `k` and whose vectors represent the basis `c` of the cokernel. -/
theorem HasUniformSigns.existsUnique_orientation_equiv (h : S.HasUniformSigns D) (hD : S.IsLinear D)
    (hb : ∃ b, S.IsFraming D b) {Ω : Type*} (hΩ : Nat.card Ω = 2)
    {B : Ω → Set (Border PairPath PairPath)} (hf : ∀ o, ∀ b ∈ B o, S.IsFraming D b)
    (hB : ∀ {o o' b b'}, b ∈ B o → b' ∈ B o' → (S.HasRelSign D b b' 1 ↔ o = o'))
    (hs : ∀ b, S.IsFraming D b → ∃ o, b ∈ B o) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (E F : Submodule ℝ SectionClass) (L : E →ₗ[ℝ] F),
      (E : Set SectionClass) = S.domain D ε ∧ (F : Set SectionClass) = S.values ε ∧
      (∀ u, (L u : SectionClass) = S.extend D ε u) ∧
      ∃! e : Ω ≃ Ray ℝ (detLine ℝ L.ker ⊗[ℝ] Dual ℝ (detLine ℝ (F ⧸ L.range))),
        ∀ o (k : Basis (Fin (finrank ℝ L.ker)) ℝ L.ker)
          (c : Basis (Fin (finrank ℝ (F ⧸ L.range))) ℝ (F ⧸ L.range)) ψ Q N,
          (⟨_, _, ψ, Q, N⟩ : Border PairPath PairPath) ∈ B o →
          (∀ i, Q (ofClass (k i : E)) = Pi.single i 1) →
          (∀ j, ∃ h, Submodule.Quotient.mk ⟨toClass (ψ j), h⟩ = c j) →
          ∀ (x : detLine ℝ L.ker) (φ : Dual ℝ (detLine ℝ (F ⧸ L.range))),
            x = exteriorPower.ιMulti ℝ _ k → φ (exteriorPower.ιMulti ℝ _ c) = 1 →
              ∃ h, e o = rayOfNeZero ℝ (x ⊗ₜ φ) h := by
  obtain ⟨b, hb⟩ := hb
  filter_upwards [h, hD, hb.2] with ε h ⟨⟨E, hE, hl⟩, F, hF⟩ hb'
  rw [← hE, ← hF] at h hb'
  let L : E →ₗ[ℝ] F := (hl.mk' _).codRestrict F fun u => by
    rw [← SetLike.mem_coe, hF]
    exact extend_mem_values (hF ▸ F.zero_mem) _
  refine ⟨E, F, L, hE, hF, fun _ => rfl, ?_⟩
  have h0 : S.extend D ε 0 = 0 := hl.map_zero
  have h1 {b b'} (hb : S.IsTestBorder b) (hb' : S.IsTestBorder b') {s : ℤ} :
      relSign (S.extend D ε) (E : Set SectionClass) F S.forms (classBorder b) (classBorder b') = s ↔
        S.HasRelSign D b b' s := by
    refine ⟨?_, (h b b' hb hb').unique⟩
    rintro rfl
    exact h b b' hb hb'
  have h2 {b} (hb : S.IsFraming D b) : (classBorder b).IsFraming (S.extend D ε) E F S.forms := by
    by_contra h3
    have h4 := (h1 hb.1 hb.1).2 (hasRelSign_self hD hb)
    rw [relSign, if_neg fun h => h3 h.1] at h4
    exact zero_ne_one h4
  have h3 {b} (hb : S.IsTestBorder b)
      (h3 : (classBorder b).IsFraming (S.extend D ε) E F S.forms) : S.IsFraming D b := by
    refine ⟨hb, ((h1 hb hb).1 (relSign_self h3 E.zero_mem F.zero_mem h0)).mono fun ε' h4 => ?_⟩
    by_contra h5
    rw [relSign, if_neg fun h => h5 h.1] at h4
    exact zero_ne_one h4
  have key := Supplements.DeterminantLine.existsUnique_equiv_ray (hD := hl) (Q0 := S.forms)
    (B := fun o => classBorder '' B o) hΩ (L := L) (fun _ => rfl)
    (fun o => Set.forall_mem_image.2 fun b hb => h2 (hf o b hb))
    (by
      rintro o o' _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
      exact (h1 (hf o b hb).1 (hf o' b' hb').1).trans (hB hb hb'))
    (by
      obtain ⟨p, q, k, c, s, t, hs'⟩ :=
        Supplements.DeterminantLine.exists_splits (hD := hl) (h2 hb)
      let b₁ : Border PairPath PairPath := ⟨q, p, b.ψ ∘ s, fun u => b.Q u ∘ t, 0⟩
      have h4 : S.IsTestBorder b₁ := ⟨fun j => hb.1.1 (s j), fun i => hb.1.2 (t i)⟩
      obtain ⟨o, ho⟩ := hs b₁ (h3 h4 (hs'.isFraming (fun i => hb'.2.1 (t i))
        (fun u hu v hv => funext fun i => congrFun (hb'.2.2.1 u hu v hv) (t i))
        fun r u hu => funext fun i => congrFun (hb'.2.2.2.1 r u hu) (t i)))
      exact ⟨o, p, q, k, c, _, _, _, hs', b₁, ho, rfl⟩)
  refine (existsUnique_congr fun e => forall_congr' fun o => forall_congr' fun k =>
    forall_congr' fun c => ⟨fun he ψ Q N hb => he (fun j => toClass (ψ j))
      (fun u => Q (ofClass u)) N ⟨⟨_, _, ψ, Q, N⟩, hb, rfl⟩, ?_⟩).1 key
  rintro he _ _ _ ⟨⟨m, n, ψ, Q, N⟩, hb, h⟩
  cases h
  exact he ψ Q N hb

/-- **The classes of framings of an operator are the orientations of its determinant line.**  For
each small weight the operator `D` is a linear map `L` between weighted spaces.  There is one
bijection from the set `O` of the classes to the orientations of `det (ker L) ⊗ (det (coker L))^*`
that takes the class of a framing to `k₁ ∧ ⋯ ∧ kₚ ⊗ (c₁ ∧ ⋯ ∧ c_q)^*` if its equations are on the
kernel the coordinates for the basis `k` and its vectors represent the basis `c` of the cokernel. -/
theorem HasUniformSigns.existsUnique_classes_equiv_ray (h : S.HasUniformSigns D)
    (hD : S.HasSigns D) (hb : ∃ b, S.IsFraming D b) {O : Set (Set (Border PairPath PairPath))}
    (hO : O = S.orientations D) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (E F : Submodule ℝ SectionClass) (L : E →ₗ[ℝ] F),
      (E : Set SectionClass) = S.domain D ε ∧ (F : Set SectionClass) = S.values ε ∧
      (∀ u, (L u : SectionClass) = S.extend D ε u) ∧
      ∃! e : O ≃ Ray ℝ (detLine ℝ L.ker ⊗[ℝ] Dual ℝ (detLine ℝ (F ⧸ L.range))),
        ∀ o (k : Basis (Fin (finrank ℝ L.ker)) ℝ L.ker)
          (c : Basis (Fin (finrank ℝ (F ⧸ L.range))) ℝ (F ⧸ L.range)) ψ Q N,
          (⟨_, _, ψ, Q, N⟩ : Border PairPath PairPath) ∈ o.1 →
          (∀ i, Q (ofClass (k i : E)) = Pi.single i 1) →
          (∀ j, ∃ h, Submodule.Quotient.mk ⟨toClass (ψ j), h⟩ = c j) →
          ∀ (x : detLine ℝ L.ker) (φ : Dual ℝ (detLine ℝ (F ⧸ L.range))),
            x = exteriorPower.ιMulti ℝ _ k → φ (exteriorPower.ιMulti ℝ _ c) = 1 →
              ∃ h, e o = rayOfNeZero ℝ (x ⊗ₜ φ) h := by
  subst hO
  have hb' := hb
  obtain ⟨b₀, hb₀⟩ := hb'
  refine h.existsUnique_orientation_equiv hD.isLinear hb
    ((Nat.card_coe_set_eq _).trans (hD.ncard_orientations hb₀))
    (fun o b hb => ((hD.mem_iff o.2 hb).1 hb).1) (fun {o o' b b'} hb hb' => ⟨fun h1 => ?_, ?_⟩)
    fun b hb => ⟨⟨_, b, hb, rfl⟩, hb, hasRelSign_self hD.isLinear hb⟩
  · by_contra hne
    have h2 := hD.hasRelSign_of_ne o.2 o'.2 (fun e => hne (Subtype.ext e)) hb hb'
    exact absurd (h1.unique h2) (by decide)
  · rintro rfl
    exact ((hD.mem_iff o.2 hb).1 hb').2

/-- A bijection from the values of a map `q`, as a map with the same equal values as `q`. -/
private theorem existsUnique_map {X Ω R : Type*} {q : X → Ω} (hq : Function.Surjective q)
    [Finite Ω] {P : (X → R) → Prop} (h : ∃! e : Ω ≃ R, P fun x => e (q x)) :
    ∃! r : X → R, (∀ x y, q x = q y ↔ r x = r y) ∧ P r := by
  obtain ⟨e, he, hu⟩ := h
  have := Finite.of_equiv _ e
  refine ⟨fun x => e (q x), ⟨fun x y => e.apply_eq_iff_eq.symm, he⟩, fun r hr => ?_⟩
  have h0 (x : X) : r (Function.surjInv hq (q x)) = r x :=
    (hr.1 _ _).1 (Function.surjInv_eq hq _)
  have h1 : Function.Injective fun o => r (Function.surjInv hq o) := fun a b h => by
    simpa [Function.surjInv_eq] using (hr.1 _ _).2 h
  have h2 := h1.bijective_of_nat_card_le (Nat.card_congr e).ge
  have h3 := hu (.ofBijective _ h2) (by simpa [h0] using hr.2)
  exact funext fun x => (h0 x).symm.trans (DFunLike.congr_fun h3 (q x))

/-- **Two framings have the relative sign one exactly if they orient the determinant line alike.**
For each small weight the operator `D` is a linear map `L` between weighted spaces.  The orientation
`r b` of `det (ker L) ⊗ (det (coker L))^*` that a framing `b` gives is `k₁ ∧ ⋯ ∧ kₚ ⊗ (c₁ ∧ ⋯ ∧
c_q)^*` if its equations are on the kernel the coordinates for the basis `k` and its vectors
represent the basis `c` of the cokernel.  With this rule there is only one such map `r`. -/
theorem HasUniformSigns.existsUnique_framing_ray (h : S.HasUniformSigns D) (hD : S.HasSigns D)
    (hb : ∃ b, S.IsFraming D b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (E F : Submodule ℝ SectionClass) (L : E →ₗ[ℝ] F),
      (E : Set SectionClass) = S.domain D ε ∧ (F : Set SectionClass) = S.values ε ∧
      (∀ u, (L u : SectionClass) = S.extend D ε u) ∧
      ∃! r : {b // S.IsFraming D b} →
          Ray ℝ (detLine ℝ L.ker ⊗[ℝ] Dual ℝ (detLine ℝ (F ⧸ L.range))),
        (∀ b b', S.HasRelSign D b.1 b'.1 1 ↔ r b = r b') ∧
        ∀ (k : Basis (Fin (finrank ℝ L.ker)) ℝ L.ker)
          (c : Basis (Fin (finrank ℝ (F ⧸ L.range))) ℝ (F ⧸ L.range)) ψ Q N
          (hb : S.IsFraming D ⟨_, _, ψ, Q, N⟩), (∀ i, Q (ofClass (k i : E)) = Pi.single i 1) →
          (∀ j, ∃ h, Submodule.Quotient.mk ⟨toClass (ψ j), h⟩ = c j) →
          ∀ (x : detLine ℝ L.ker) (φ : Dual ℝ (detLine ℝ (F ⧸ L.range))),
            x = exteriorPower.ιMulti ℝ _ k → φ (exteriorPower.ιMulti ℝ _ c) = 1 →
              ∃ h, r ⟨_, hb⟩ = rayOfNeZero ℝ (x ⊗ₜ φ) h := by
  let q (b : {b // S.IsFraming D b}) : S.orientations D := ⟨_, b.1, b.2, rfl⟩
  have h0 (b : {b // S.IsFraming D b}) : b.1 ∈ (q b).1 := ⟨b.2, hasRelSign_self hD.isLinear b.2⟩
  have h1 (o : S.orientations D) {b : Border PairPath PairPath} (hb : b ∈ o.1) :
      ∃ h, q ⟨b, h⟩ = o :=
    ⟨((hD.mem_iff o.2 hb).1 hb).1, Subtype.ext (Set.ext fun c => (hD.mem_iff o.2 hb).symm)⟩
  have hq : Function.Surjective q := fun ⟨_, b, hb, e⟩ => ⟨⟨b, hb⟩, Subtype.ext e.symm⟩
  have hs (b b' : {b // S.IsFraming D b}) : S.HasRelSign D b.1 b'.1 1 ↔ q b = q b' :=
    ⟨fun h => (h1 (q b) ((hD.mem_iff (q b).2 (h0 b)).2 ⟨b'.2, h⟩)).choose_spec.symm,
      fun h => ((hD.mem_iff (q b).2 (h0 b)).1 (h ▸ h0 b')).2⟩
  have hn := hD.ncard_orientations hb.choose_spec
  have : Finite (S.orientations D) :=
    (Set.finite_of_ncard_ne_zero (hn.trans_ne two_ne_zero)).to_subtype
  refine (h.existsUnique_classes_equiv_ray hD hb rfl).mono fun ε => ?_
  rintro ⟨E, F, L, hE, hF, hL, he⟩
  refine ⟨E, F, L, hE, hF, hL, ?_⟩
  simp only [hs]
  refine existsUnique_map hq ((existsUnique_congr fun e => ⟨fun he k c ψ Q N hb =>
    he (q ⟨_, hb⟩) k c ψ Q N (h0 ⟨_, hb⟩), fun he o k c ψ Q N hb => ?_⟩).1 he)
  have h2 := h1 o hb
  obtain ⟨hf, rfl⟩ := h2
  exact he k c ψ Q N hf

end SingularInstanton.SobolevData
