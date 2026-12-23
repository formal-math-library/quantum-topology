/-
The perturbation of the equation of anti-self-duality over a cobordism, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.WeightedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.WeightedEnds
import Canon.Lemmas.FurtherProofs.SingularCobordism.Slices
import Canon.Lemmas.FurtherProofs.SingularCobordism.Solutions

/-!
# The perturbation over a cobordism

Along the ends of a cobordism the perturbations of the two links are switched on, and secondary
perturbations live in the collars.  Over the orbifold of the cobordism these are terms of the slices
with weights.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.isPathTermOf`: terms of the slices with weights.
* `FurtherProofs.Orbifold.IsCobordism.exists_family`,
  `FurtherProofs.Orbifold.IsCobordism.exists_preservesDecay`: they exist.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton
open FurtherProofs.InstantonKnot (readForm readPath readValue)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]

/-- The gradient of two functions with weights. -/
private theorem readForm_starTwo [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X 3}
    {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ B : Form} {r : X → ℍ[ℝ]}
    {f f' : Form → ℝ} {S S' : SliceTerm F} (hf : IsTermOf V R r G A₀ f S)
    (hf' : IsTermOf V R r G A₀ f' S') (hB : B ∈ configurationSpace V G A₀) {x : X} (hx : r x ∈ V)
    (α β : ℝ) : readForm R r (starTwo G (α • variation V f B + β • variation V f' B)) x =
      α • S.toFun (toForm V R r F (B - A₀)) x + β • S'.toFun (toForm V R r F (B - A₀)) x := by
  rw [hf B hB x hx, hf' B hB x hx]
  refine PiLp.ext fun i => ?_
  simp only [readForm, starTwo, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, PiLp.add_apply,
    PiLp.smul_apply]
  module

variable {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} [I.Boundaryless]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The perturbation on an end. -/
private theorem readValue_eq {κ : Type*} {N : κ → SliceDatum (𝓡 3)} {ς : κ → ℝ} {W : F.Ends N ς}
    {k : κ} {V' : Set ℍ[ℝ]} {G' R' : Gram} {M : Form} {r' : (N k).Slice → ℍ[ℝ]} {c : ℝ}
    [CompactSpace (OrbifoldSpace.Cover (𝓡 3) (N k).Slice)] (hk : W.IsReadAt k V R r V' R' r' c)
    (h' : IsSphere V' G' M R' (N k).bundle r')
    (hm : ∀ t, 0 < ς k * t → ∀ x ∈ V', ∀ i, (A₀ (t + c)).2 i x = M i x) {f f' : Form → ℝ}
    {S S' : SliceTerm (N k).bundle} (hf : IsTermOf V' R' r' G' M f S)
    (hf' : IsTermOf V' R' r' G' M f' S') {A : PairPath} {a : X → FormSpace} (ha : F.IsConnection a)
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    {p : ℝ × (N k).Slice} (hp : 0 < ς k * p.1)
    (hx : (r ((W.endAt k).map p)).2 ∈ V (r ((W.endAt k).map p)).1) {P : ℝ → Form → Form} {α β : ℝ}
    (hP : ∀ B, P (p.1 + c) B = starTwo G' (α • variation V' f B + β • variation V' f' B)) :
    readValue R r (fun t => (0, P t (A t).2)) ((W.endAt k).map p) = liftForm
      (α • S.toFun ((W.toEnd k).slice a p.1) p.2 + β • S'.toFun ((W.toEnd k).slice a p.1) p.2) := by
  rw [hk.map_eq p hp, hk.slice_eq p.1 hp] at hx
  obtain ⟨h1, h2⟩ := hk.slice_eq_toForm h' hm ha hA hp
  rw [hk.readValue_map hp hx, hP, readForm_starTwo hf hf' h1 hx, h2]
  rfl

variable {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {V₁ V₀ : Set ℍ[ℝ]} {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]}
  {r₀ : N₀.Slice → ℍ[ℝ]} {f₁ f₁' f₀ f₀' : Form → ℝ} {S₁ : SliceTerm N₁.bundle}
  {S₀ : SliceTerm N₀.bundle} {Q : (X → FormSpace) → X → FormSpace}

/-- Terms of the slices with the weights of the perturbation. -/
private theorem exists_weighted [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [PreconnectedSpace N₁.Slice] [PreconnectedSpace N₀.Slice]
    (W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀) (S₁ : SliceTerm N₁.bundle)
    (S₀ : SliceTerm N₀.bundle) : ∃ Q : Family F Unit, Q.metric () = 1 ∧ Q.IsCylindrical W ∧
      Q.IsSlicedAfter W 0 (1 / 4) ∧ (∀ A x, W.time x ≤ 0 → Q.term () A x = 0) ∧
      (∀ A, F.IsConnection A → ∀ p : ℝ × N₁.Slice, p.1 < 0 →
        Q.term () A ((W.endAt (.inl 0)).map p) = liftForm
          (endCutoff (-p.1) • N₁.term.toFun ((W.toEnd (.inl 0)).slice A p.1) p.2 +
            endBump (-p.1) • S₁.toFun ((W.toEnd (.inl 0)).slice A p.1) p.2)) ∧
      (∀ A, F.IsConnection A → ∀ p : ℝ × N₀.Slice, 0 < p.1 →
        Q.term () A ((W.endAt (.inr 0)).map p) = liftForm
          (endCutoff p.1 • N₀.term.toFun ((W.toEnd (.inr 0)).slice A p.1) p.2 +
            endBump p.1 • S₀.toFun ((W.toEnd (.inr 0)).slice A p.1) p.2)) ∧
      (N₁.term.IsSmoothTerm → N₀.term.IsSmoothTerm → S₁.IsSmoothTerm → S₀.IsSmoothTerm →
        Q.fixedTerm.IsSmoothTerm ∧ IsEmpty Q.Index) ∧
      (∀ C, {x | 1 / 4 ≤ W.time x} ⊆ C → Q.IsWithin C) ∧
      ∃ S : Perturbation F, S.toFun = Q.term () ∧ QuaternionBundle.Ends.PreservesDecay W S := by
  have hW (k : Fin 1 ⊕ Fin 1) :
      PreconnectedSpace (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).Slice := by
    rcases k with k | k <;> assumption
  have hφ : ContDiff ℝ ∞ endCutoff :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hψ : ContDiff ℝ ∞ endBump :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have e0 {t : ℝ} (ht : t ≤ 1 / 4) : endCutoff t = 0 ∧ endBump t = 0 := by
    constructor
    · exact Real.smoothTransition.zero_of_nonpos (by linarith)
    · rw [endBump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  have e1 {t : ℝ} (ht : 1 ≤ t) : endCutoff t = 1 ∧ endBump t = 0 := by
    constructor
    · exact Real.smoothTransition.one_of_one_le (by linarith)
    · rw [endBump, Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * t) (by linarith), mul_zero]
  have e2 (t : ℝ) : |endCutoff t| ≤ 1 ∧ |endBump t| ≤ 1 := by
    have h1 (t : ℝ) : |Real.smoothTransition t| ≤ 1 :=
      (abs_of_nonneg (Real.smoothTransition.nonneg t)).trans_le (Real.smoothTransition.le_one t)
    exact ⟨h1 _, (abs_mul _ _).trans_le (mul_le_one₀ (h1 _) (abs_nonneg _) (h1 _))⟩
  obtain ⟨Q, hQ, hc, hs, h0, hQ', hQs, hQC⟩ := QuaternionBundle.Ends.exists_weightedFamily W
    (Sum.rec (fun _ => S₁) fun _ => S₀ : ∀ k : Fin 1 ⊕ Fin 1,
      SliceTerm (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).bundle)
    (fun _ => isClosed_univ) (fun _ => dependsOn_univ _) (fun _ => dependsOn_univ _)
    (φ := fun k t => endCutoff (Sum.elim (fun _ => -1) (fun _ => 1) k * t))
    (ψ := fun k t => endBump (Sum.elim (fun _ => -1) (fun _ => 1) k * t)) (R := 1 / 4) (R' := 1)
    (fun k => hφ.comp (contDiff_const.mul contDiff_id))
    (fun k => hψ.comp (contDiff_const.mul contDiff_id)) (by norm_num) (fun k t => e0)
    fun k t => e1
  obtain ⟨S, -, hS, -⟩ := Q.exists_perturbation ()
  refine ⟨Q, hQ, hc, hs, h0, fun A hA p hp => ?_, fun A hA p hp => ?_, fun h1 h2 h3 h4 =>
    hQs ?_ ?_, fun C hC => hQC C ((QuaternionBundle.Ends.region_subset W (by norm_num)).trans hC),
    S, hS, QuaternionBundle.Ends.preservesDecay_of_weighted
      (fun k => hφ.comp (contDiff_const.mul contDiff_id))
      (fun k => hψ.comp (contDiff_const.mul contDiff_id)) (fun A hA => hS ▸ hQ' A hA)
      (B := 1) (fun k t => e2 _) (R := 1 / 4) (by norm_num) (fun A hA x hx => ?_) (R' := 1)
      fun k t => e1⟩
  · refine (hQ' A hA (.inl 0) p (mul_pos_of_neg_of_neg neg_one_lt_zero hp)).trans ?_
    simp
  · refine (hQ' A hA (.inr 0) p (mul_pos one_pos hp)).trans ?_
    simp
  · rintro (_ | _) <;> assumption
  · rintro (_ | _) <;> assumption
  · rw [hS]
    rcases le_or_gt (W.time x) 0 with hx' | hx'
    · exact h0 A x hx'
    · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx'
      have h1 := (W.isEndSystem.apply_map k p hp).symm.trans_lt hx
      refine (hQ' A hA k p (((W.endAt k).mem_source_map p).1 hp)).trans ?_
      obtain ⟨h2, h3⟩ := e0 (t := Sum.elim (fun _ => -1) (fun _ => 1) k * p.1) h1.le
      simp only [h2, h3, zero_smul, add_zero]
      exact map_zero (InstantonKnot.headForm 3 ℍ[ℝ])

namespace IsCobordism

variable [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)]
  (h : IsCobordism V G A₀ R F r)
  (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁) (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
  (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ 0)
  (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ 1)
  (hm₁ : ∀ t < 0, ∀ x ∈ V₁, ∀ i, (A₀ t).2 i x = M₁ i x)
  (hm₀ : ∀ t > 1, ∀ x ∈ V₀, ∀ i, (A₀ t).2 i x = M₀ i x)
  (hf₁ : IsTermOf V₁ R₁ r₁ G₁ M₁ f₁ N₁.term) (hf₀ : IsTermOf V₀ R₀ r₀ G₀ M₀ f₀ N₀.term)
  (hS₁ : IsTermOf V₁ R₁ r₁ G₁ M₁ f₁' S₁) (hS₀ : IsTermOf V₀ R₀ r₀ G₀ M₀ f₀' S₀)
include h h₁ h₀ hk₁ hk₀ hm₁ hm₀ hf₁ hf₀ hS₁ hS₀

/-- **Terms of the slices with weights** are the perturbation over the cobordism. -/
theorem isPathTermOf (hQ : ∀ a, F.IsConnection a → ∀ x, W.time x ≤ 0 → Q a x = 0)
    (hQ₁ : ∀ a, F.IsConnection a → ∀ p : ℝ × N₁.Slice, p.1 < 0 →
      Q a ((W.endAt (.inl 0)).map p) = liftForm
        (endCutoff (-p.1) • N₁.term.toFun ((W.toEnd (.inl 0)).slice a p.1) p.2 +
          endBump (-p.1) • S₁.toFun ((W.toEnd (.inl 0)).slice a p.1) p.2))
    (hQ₀ : ∀ a, F.IsConnection a → ∀ p : ℝ × N₀.Slice, 0 < p.1 →
      Q a ((W.endAt (.inr 0)).map p) = liftForm
        (endCutoff p.1 • N₀.term.toFun ((W.toEnd (.inr 0)).slice a p.1) p.2 +
          endBump p.1 • S₀.toFun ((W.toEnd (.inr 0)).slice a p.1) p.2)) :
    IsPathTermOf F V R A₀ r (endPerturbation V₁ V₀ G₁ G₀ f₁ f₁' f₀ f₀') Q := by
  have hN (k : Fin 1 ⊕ Fin 1) : CompactSpace (OrbifoldSpace.Cover (𝓡 3)
      (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).Slice) := by
    rcases k with k | k <;> assumption
  intro A a ha hA x hx
  by_cases h1 : ∃ p : ℝ × N₁.Slice, p.1 < 0 ∧ (W.endAt (.inl 0)).map p = x
  · obtain ⟨p, hp, rfl⟩ := h1
    rw [hQ₁ a ha p hp]
    refine (readValue_eq hk₁ h₁ (fun t ht x hx => ?_) hf₁ hS₁ ha hA ?_ hx fun B => ?_).symm
    · have ht : 0 < -1 * t := ht
      simpa using hm₁ t (by linarith) x hx
    · exact mul_pos_of_neg_of_neg neg_one_lt_zero hp
    · rw [add_zero, endPerturbation, if_pos hp.le]
  by_cases h2 : ∃ p : ℝ × N₀.Slice, 0 < p.1 ∧ (W.endAt (.inr 0)).map p = x
  · obtain ⟨p, hp, rfl⟩ := h2
    rw [hQ₀ a ha p hp]
    refine (readValue_eq hk₀ h₀ (fun t ht x hx => ?_) hf₀ hS₀ ha hA ?_ hx fun B => ?_).symm
    · have ht : 0 < 1 * t := ht
      exact hm₀ (t + 1) (by linarith) x hx
    · exact mul_pos one_pos hp
    · rw [endPerturbation, if_neg (by linarith), if_pos (by linarith), add_sub_cancel_right]
  have h3 : W.time x ≤ 0 := by
    by_contra h3
    obtain ⟨k | k, p, hp, hpx⟩ := W.isEndSystem.exists_map_eq (not_le.1 h3) <;>
      obtain rfl := Subsingleton.elim k 0
    · have hp : 0 < -1 * p.1 := ((W.endAt (.inl 0)).mem_source_map p).1 hp
      exact h1 ⟨p, by linarith, hpx⟩
    · have hp : 0 < 1 * p.1 := ((W.endAt (.inr 0)).mem_source_map p).1 hp
      exact h2 ⟨p, by linarith, hpx⟩
  have h4 : 0 ≤ (r x).1 := by
    by_contra h4
    have h5 : 0 < -1 * (r x).1 := by linarith
    obtain ⟨y, -, hy⟩ := hk₁.exists_map_eq h.injective h₁.subset_range h5 hx (add_zero _).symm
    exact h1 ⟨_, not_le.1 h4, hy⟩
  have h5 : (r x).1 ≤ 1 := by
    by_contra h5
    have h6 : 0 < 1 * ((r x).1 - 1) := by linarith
    obtain ⟨y, -, hy⟩ := hk₀.exists_map_eq h.injective h₀.subset_range h6 hx
      (sub_add_cancel _ _).symm
    exact h2 ⟨_, sub_pos.2 (not_le.1 h5), hy⟩
  have h6 (B : Form) : endPerturbation V₁ V₀ G₁ G₀ f₁ f₁' f₀ f₀' (r x).1 B = 0 := by
    have h7 {t : ℝ} (ht : t ≤ 0) : endCutoff t = 0 ∧ endBump t = 0 := by
      constructor
      · exact Real.smoothTransition.zero_of_nonpos (by linarith)
      · rw [endBump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    have h8 (G : Gram) : starTwo G 0 = 0 := by
      funext i x
      simp [starTwo]
    rw [endPerturbation]
    split_ifs with h9 h9
    · obtain ⟨h10, h11⟩ := h7 (t := -(r x).1) (by linarith)
      rw [h10, h11, zero_smul, zero_smul, add_zero, h8]
    · obtain ⟨h10, h11⟩ := h7 (t := (r x).1 - 1) (by linarith)
      rw [h10, h11, zero_smul, zero_smul, add_zero, h8]
    · rfl
  rw [hQ a ha x h3]
  exact PiLp.ext (Fin.cases (by simp [readValue]) fun i => by simp [readValue, h6])

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace N₁.Slice]
  [PreconnectedSpace N₀.Slice]

/-- **The perturbation over a cobordism** is one of the orbifold. -/
theorem exists_family : ∃ Q : Family F Unit, Q.metric () = 1 ∧ Q.IsCylindrical W ∧
    IsPathTermOf F V R A₀ r (endPerturbation V₁ V₀ G₁ G₀ f₁ f₁' f₀ f₀') (Q.term ()) ∧
    (∀ ⦃A A' : X → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y, (r y).1 = (r x).1 → A y = A' y) → Q.term () A x = Q.term () A' x) ∧
    Q.IsSlicedAfter W 0 (1 / 4) ∧ (N₁.term.IsSmoothTerm → N₀.term.IsSmoothTerm →
      S₁.IsSmoothTerm → S₀.IsSmoothTerm → Q.fixedTerm.IsSmoothTerm ∧ IsEmpty Q.Index) ∧
    ∀ C, {x | 1 / 4 ≤ W.time x} ⊆ C → Q.IsWithin C := by
  obtain ⟨Q, hQ, hc, hs, h0, hQ₁, hQ₀, hQs, hQC, -⟩ := exists_weighted W S₁ S₀
  refine ⟨Q, hQ, hc, h.isPathTermOf h₁ h₀ hk₁ hk₀ hm₁ hm₀ hf₁ hf₀ hS₁ hS₀ (fun a _ => h0 a) hQ₁ hQ₀,
    fun A A' hA hA' x e => ?_, hs, hQs, hQC⟩
  rcases le_or_gt (W.time x) 0 with hx | hx
  · rw [h0 A x hx, h0 A' x hx]
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
    have hp := ((W.endAt k).mem_source_map p).1 hp
    rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0
    · have hp' : 0 < -1 * p.1 := hp
      have hp' : p.1 < 0 := by linarith
      refine (hQ₁ A hA p hp').trans (Eq.trans ?_ (hQ₁ A' hA' p hp').symm)
      rw [hk₁.slice_congr hp e]
    · have hp' : 0 < 1 * p.1 := hp
      have hp' : 0 < p.1 := by linarith
      refine (hQ₀ A hA p hp').trans (Eq.trans ?_ (hQ₀ A' hA' p hp').symm)
      rw [hk₀.slice_congr hp e]

/-- **The perturbation over a cobordism** preserves decay on the ends. -/
theorem exists_preservesDecay : ∃ S : Perturbation F,
    IsPathTermOf F V R A₀ r (endPerturbation V₁ V₀ G₁ G₀ f₁ f₁' f₀ f₀') S.toFun ∧
      QuaternionBundle.Ends.PreservesDecay W S := by
  obtain ⟨Q, -, -, -, h0, hQ₁, hQ₀, -, -, S, hS, hW⟩ := exists_weighted W S₁ S₀
  exact ⟨S, hS ▸ h.isPathTermOf h₁ h₀ hk₁ hk₀ hm₁ hm₀ hf₁ hf₀ hS₁ hS₀ (fun a _ => h0 a) hQ₁ hQ₀, hW⟩

end IsCobordism

end FurtherProofs.Orbifold
