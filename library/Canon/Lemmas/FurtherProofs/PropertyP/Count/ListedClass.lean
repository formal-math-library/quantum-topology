/-
Lists of solutions in adjustable classes of families of equations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.SameList
import Canon.Lemmas.FurtherProofs.PropertyP.Count.StrataRegular
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Constrained

/-!
# Lists of solutions in adjustable classes

Let there be complete lists of the solutions of an equation at which the condition of an insertion
holds.  The equation need not be in general position: there may be further solutions of negative
dimension, at which the condition does not hold.  If this dimension is at least `-4`, then the lists
persist for small changes in an adjustable class.  So there are an equation and an insertion in
general position with the same lists.

A limit in which the condition or a bubble is lost has more than six dimensions less.  This is the
compactness of the solutions at which the same condition holds three times.

## Main definitions

* `FurtherProofs.PropertyP.IsListed he P C dim A₀ ε`: the solutions are listed.
* `FurtherProofs.PropertyP.Adjustment.select`: adjustments of some of the insertions.

## Main result

* `FurtherProofs.PropertyP.IsAdjustable.exists_isInGeneralPosition_isListed`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Function Module

noncomputable section

namespace FurtherProofs.PropertyP

section Listed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {ι κ β : Type*} [Fintype ι] [Fintype κ]
  {α : β → Type*}

/-- **The solutions with an insertion are listed**: if the condition holds at a solution, then its
dimension is at least two.  The solutions of dimension two at which it holds are in the classes of
the connections `A₀ j`, and in these classes there are complete lists with the signs `ε j`.  The
other solutions have dimension at least `-4`. -/
structure IsListed (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (C : Insertions e G ι κ ℂ) (dim : (Fin 4 → M → ℍ[ℝ]) → ℤ) (A₀ : β → Fin 4 → M → ℍ[ℝ])
    (ε : ∀ j, α j → ℤ) : Prop where
  neg_four_le {A : Fin 4 → M → ℍ[ℝ]} : IsSolution he P A → (∃ b, ∀ i x, ‖A i x‖ ≤ b) → -4 ≤ dim A
  two_le {A : Fin 4 → M → ℍ[ℝ]} {x : ι → M} : IsSolution he P A → (∃ b, ∀ i x, ‖A i x‖ ≤ b) →
    C.Holds q A Finset.univ x → 2 ≤ dim A
  exists_inClass {A : Fin 4 → M → ℍ[ℝ]} {x : ι → M} : IsSolution he P A →
    (∃ b, ∀ i x, ‖A i x‖ ≤ b) → C.Holds q A Finset.univ x → dim A = 2 → ∃ j, InClass e q (A₀ j) A
  exists_isSignedList (j : β) : ∃ B y, IsSignedList he P C (A₀ j) B y (ε j)

end Listed

section Select

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {ι ι' κ ν Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {C : Insertions e G ι κ Φ}

/-- The same paths and cutoffs for the insertions `f j`. -/
def Adjustment.select (L : Adjustment C ν) (f : ι' → ι) : Adjustment (C.select f) ν where
  path j := L.path (f j)
  weight j := L.weight (f j)
  cutoff j := L.cutoff (f j)
  isTransportWeight j := L.isTransportWeight (f j)
  runsIn j := L.runsIn (f j)
  contMDiff_cutoff j := L.contMDiff_cutoff (f j)
  hasCompactSupport_cutoff j := L.hasCompactSupport_cutoff (f j)
  tsupport_cutoff_subset j := L.tsupport_cutoff_subset (f j)

end Select

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {ι κ ν T β : Type*} [Fintype κ] [Fintype ν]
  [Fintype ι] [Unique ι] {C : Insertions e G ι κ ℂ} {L : Adjustment C ν} {F : ι → κ → Set M}
  {W : T → ι → κ → M → ℝ} {φ : T → ι → M → ℂ} {ρ : T → ℝ} {p p₀ : (ι → ν → ℝ) × (ι → ℂ)}

/-- Three times the same coefficients. -/
private def copies (p : (ι → ν → ℝ) × (ι → ℂ)) : (Fin 3 → ν → ℝ) × (Fin 3 → ℂ) :=
  (fun _ => p.1 default, fun _ => p.2 default)

omit [Fintype ν] [Fintype ι] in
private theorem continuous_copies : Continuous (copies : (ι → ν → ℝ) × (ι → ℂ) → _) := by
  unfold copies
  fun_prop

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem holds_copies {t : T} {A : Fin 4 → M → ℍ[ℝ]} {J : Finset (Fin 3)} {x : Fin 3 → M} :
    ((L.select fun _ : Fin 3 => default).insertions (fun t _ => W t default)
      (fun t _ => φ t default) ρ (copies p, t)).Holds q A J x ↔
        ∀ j ∈ J, (L.insertions W φ ρ (p, t)).Holds q A Finset.univ fun _ => x j := by
  simp only [Insertions.Holds, Finset.mem_univ, forall_const, Unique.forall_iff]
  rfl

variable [I.Boundaryless] [NormedAddCommGroup T] [Subsingleton T] {dim : (Fin 4 → M → ℍ[ℝ]) → ℤ}
  {α : β → Type*} {A₀ : β → Fin 4 → M → ℍ[ℝ]} {ε : ∀ j, α j → ℤ}
  {P : T → Perturbation (I := I) e q}

/-- The dimensions of listed solutions, if the condition may hold three times. -/
private theorem IsListed.leDim (hl : IsListed he (P 0) (L.insertions W φ ρ (p₀, 0)) dim A₀ ε)
    (t : T) : ((L.select fun _ : Fin 3 => default).insertions (fun t _ => W t default)
      (fun t _ => φ t default) ρ (copies p₀, t)).LeDim he (P t) dim (-4) := fun A hA hb J x hx => by
  obtain rfl : t = 0 := Subsingleton.elim _ _
  rcases J.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simpa using hl.neg_four_le hA hb
  · have h1 := hl.two_le hA hb (holds_copies.1 hx j hj)
    have h2 := J.card_le_univ
    rw [Fintype.card_fin] at h2
    omega

variable [NormedSpace ℝ T] [Fintype G] [T2Space M] [SigmaCompactSpace M]
  {hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N} {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)]
  {hC₁ : IsEmbedded he q C₁} {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)}
  {K : Set T} {S : Set (FiniteTerm I e q)} {𝒜 : Set (T → Perturbation (I := I) e q)}

namespace IsAdjustable

variable (h : IsAdjustable hN hC₁ hd L F W φ ρ K S dim 𝒜) (hK : (0 : T) ∈ K) (hP : P ∈ 𝒜)

omit [Subsingleton T] in
include h hK hP in
/-- The solutions on a list have dimension two. -/
private theorem dim_eq_two {γ : Type*} {A₁ : Fin 4 → M → ℍ[ℝ]} (hA₁ : ∃ b, ∀ i x, ‖A₁ i x‖ ≤ b)
    {B : γ → Fin 4 → M → ℍ[ℝ]} {y : γ → ι → M} {ε : γ → ℤ} {C' : Insertions e G ι (κ ⊕ ν) ℂ}
    (hs : IsSignedList he (P 0) C' A₁ B y ε) (k : γ) : dim (B k) = 2 := by
  obtain ⟨⟨D, l⟩, hl, hinv⟩ := hs.isRegularInsertion k
  rw [← h.index_eq hP hK (hs.mem k).1.1 ((hs.mem k).1.2.exists_norm_le_of_bounded hA₁)
    hl.isLinearization, index_of_border hinv]
  simp [Module.finrank_pi_fintype, Quaternion.finrank_eq_four]

variable [Finite β] [∀ j, Finite (α j)] [∀ j, Nonempty (α j)]
  (h₃ : IsAdjustable hN hC₁ hd (L.select fun _ : Fin 3 => default) (fun _ => F default)
    (fun t _ => W t default) (fun t _ => φ t default) ρ K S dim 𝒜)
  (happ : ∀ P ∈ 𝒜, ∀ {A A'}, IsSolution he (P 0) A → IsSolution he (P 0) A' →
    (∃ b, ∀ i x, ‖A i x‖ ≤ b) → (∃ b, ∀ i x, ‖A' i x‖ ≤ b) → IsNear e A' A →
      ∀ {D D'}, IsLinearization he (P 0) A D → IsLinearization he (P 0) A' D' →
        D' - D ∈ approximable _ _)
  (hadm : ∀ P ∈ 𝒜, ∀ t ∈ K, (C.vary (W t) (φ t)).IsAdmissible (P t))
  (hA₀ : ∀ j, ∃ b, ∀ i x, ‖A₀ j i x‖ ≤ b) {ζ : ℕ → M → ℝ} (hζ : IsSlowCutoff e G ζ)
  {τ : M → ℝ} (hτ : IsExhaustion e τ)
include h h₃ happ hadm hK hA₀ hP hζ hτ

omit [Finite β] in
/-- **Each list persists** for small changes of the equation and of the condition. -/
private theorem eventually_exists_isSignedList
    (hl : IsListed he (P 0) (L.insertions W φ ρ (p₀, 0)) dim A₀ ε)
    {R : Finset (FiniteTerm I e q)} (hR : ↑R ⊆ S) (j : β) :
    ∀ᶠ r : (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)) in 𝓝 (0, p₀), ∃ B y,
      IsSignedList he (termFamily P (fun m : R => m.1.1) ρ (r.1, 0))
        (L.insertions W φ ρ (r.2, 0)) (A₀ j) B y (ε j) := by
  obtain ⟨B, y, hs⟩ := hl.exists_isSignedList j
  have k₀ : α j := Classical.arbitrary _
  have hB : ∀ k, ∃ b, ∀ i x, ‖B k i x‖ ≤ b := fun k =>
    (hs.mem k).1.2.exists_norm_le_of_bounded (hA₀ j)
  obtain ⟨μ, Q, c, hPQ, hc, hF⟩ := h.exists_isFredholmFamily hP
  have h1 := (hF (hB k₀) hK (hs.mem k₀).1.1 R hR).comp
    (f := fun r : (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)) => (r.1, (0 : T)))
      (contDiff_fst.prodMk contDiff_const)
  have h2 := (L.isFamily h.isFamily h.contDiff).comp
    (g := fun r : (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)) => (r.2, (0 : T)))
      (contDiff_snd.prodMk contDiff_const)
  have heq : ∀ {A : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A →
      (termFamily P (fun m : R => m.1.1) ρ (0, 0)).toFun A = (P 0).toFun A := fun _ => by
    simp [termFamily, Perturbation.addTerms_toFun]
  have h3 := hs.congr (hs.mem k₀).1.2.symm (hB k₀) ht.out hC₁ hd hN
    (L.isAdmissible (hadm P hP 0 hK) p₀) heq (fun i => rfl) (fun i => subset_rfl)
      (fun A x => rfl) fun A a x => rfl
  have h4 := IsSignedList.eventually_exists (t₀ := (0, p₀)) h2 h3 (fun t z htt hz => ?_) h1
    (Sum.rec (fun m => (hc m).comp contDiff_const) fun m => by
      exact (h.contDiff.comp contDiff_const).mul ((contDiff_apply ℝ ℝ m).comp contDiff_fst)) hζ hτ
    (fun i t => h.disjoint_support_termFamily hP hR i _ _)
    (fun i => ⟨(hadm P hP 0 hK).isOpen_domain i, h.domain_subset i⟩) ?_
  · filter_upwards [h4, (continuous_fst.tendsto _).eventually (h.termFamily_mem hP hR)]
      with r ⟨B', y', hr⟩ hr'
    exact ⟨B', y', hr.congr (hs.mem k₀).1.2 (hA₀ j) ht.out hC₁ hd hN
      (L.isAdmissible (hadm _ hr' 0 hK) r.2) (fun _ => rfl) (fun i => rfl) (fun i => subset_rfl)
        (fun A x => rfl) fun A a x => rfl⟩
  · -- compactness
    obtain ⟨n, hn⟩ := eventually_atTop.1 (((continuous_fst.tendsto _).comp htt).eventually
      (h.eventually_mem_boundedSolutions hP hR))
    have hz' : ∀ k, ∃ b, ∀ i x, ‖(z k).1 i x‖ ≤ b := fun k =>
      (hz k).1.2.exists_norm_le_of_bounded (hB k₀)
    have h4 := htt.comp (tendsto_add_atTop_nat n)
    have h5 : ∀ k, (z k).2 = fun _ => (z k).2 default := fun k =>
      funext fun i => congrArg _ (Unique.eq_default i)
    obtain ⟨ψ, t', x, A, hψ, -, -, hx, hA, -, h6, h7⟩ := h₃.exists_isClose hP
      (fun t _ => hl.leDim t) hR ((continuous_fst.tendsto _).comp h4)
      ((continuous_copies.tendsto _).comp ((continuous_snd.tendsto _).comp h4)) (t := fun _ => 0)
      (fun _ => hK) (A := fun k => (z (k + n)).1) (fun k => (hz (k + n)).1.1) (fun k => hz' _)
      (J := Finset.univ) (x := fun k _ => (z (k + n)).2 default) (fun k => by
        rw [h.dim_eq (hn _ (Nat.le_add_left n k) 0 hK _ (hz _).1.1 (hz' _))
          ⟨hB k₀, P, hP, 0, hK, (hs.mem k₀).1.1⟩ (.of_isNear (hz _).1.2),
          h.dim_eq_two hK hP (hA₀ j) hs]
        simp)
      fun k => holds_copies.2 fun _ _ i _ => by
        have h6 := (hz (k + n)).2
        rw [h5] at h6
        exact ⟨h6.1 i, congrFun h6.2 i⟩
    obtain rfl : t' = 0 := Subsingleton.elim _ _
    have h8 := holds_copies.1 h6 0 (Finset.mem_univ _)
    refine ⟨fun k => ψ k + n, A, fun _ => x 0, fun k l hkl => Nat.add_lt_add_right (hψ hkl) n,
      hA.congr (heq hA.isConnection), fun i => (h8 i (Finset.mem_univ _)).1,
      funext fun i => (h8 i (Finset.mem_univ _)).2, ?_, h7⟩
    refine tendsto_pi_nhds.2 fun i => ?_
    simpa only [Unique.eq_default i] using hx 0 (Finset.mem_univ _)
  · filter_upwards [(continuous_fst.tendsto _).eventually (h.termFamily_mem hP hR)] with r hr A hA
      A' hA' D D' hD hD'
    exact happ _ hr hA.1 hA'.1 (hA.2.exists_norm_le_of_bounded (hB k₀))
      (hA'.2.exists_norm_le_of_bounded (hB k₀)) (hA'.2.trans hA.2.symm) hD hD'

/-- **Listed solutions persist** for small changes of the equation and of the condition. -/
private theorem eventually_isListed
    (hl : IsListed he (P 0) (L.insertions W φ ρ (p₀, 0)) dim A₀ ε)
    {R : Finset (FiniteTerm I e q)} (hR : ↑R ⊆ S) :
    ∀ᶠ r : (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)) in 𝓝 (0, p₀),
      IsListed he (termFamily P (fun m : R => m.1.1) ρ (r.1, 0)) (L.insertions W φ ρ (r.2, 0)) dim
        A₀ ε := by
  have h1 := h₃.eventually_leDim hP (fun t _ => hl.leDim t) hR
    (Z := fun J A => J = Finset.univ → ∃ j, InClass e q (A₀ j) A)
    (fun J A _ B _ hBA hB hJ => (hB hJ).imp fun j hj => hBA.trans hj)
    fun t _ A hA hb J x hx hdim hJ => by
      obtain rfl : t = 0 := Subsingleton.elim _ _
      subst hJ
      exact hl.exists_inClass hA hb (holds_copies.1 hx 0 (Finset.mem_univ _)) (hdim.trans (by simp))
  have h2 : Tendsto (fun r : (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)) => (r.1, copies r.2)) (𝓝 (0, p₀))
      (𝓝 (0, copies p₀)) :=
    (continuous_fst.prodMk (continuous_copies.comp continuous_snd)).tendsto _
  filter_upwards [h2.eventually h1, eventually_all.2 fun j =>
    h.eventually_exists_isSignedList hK hP h₃ happ hadm hA₀ hζ hτ hl hR j] with r hr hr'
  have key : ∀ {A x}, IsSolution he (termFamily P (fun m : R => m.1.1) ρ (r.1, 0)) A →
      (∃ b, ∀ i x, ‖A i x‖ ≤ b) → (L.insertions W φ ρ (r.2, 0)).Holds q A Finset.univ x →
        2 ≤ dim A ∧ (dim A = 2 → ∃ j, InClass e q (A₀ j) A) := fun {A x} hA hb hx => by
    rw [show x = fun _ => x default from funext fun i => congrArg x (Unique.eq_default i)] at hx
    obtain ⟨h3, h4⟩ := hr 0 hK _ hA hb Finset.univ (fun _ => x default)
      (holds_copies.2 fun _ _ => hx)
    exact ⟨h3, fun hdim => h4 hdim rfl⟩
  exact ⟨fun hA hb => (hr 0 hK _ hA hb ∅ (fun _ => C.base default) (by simp [Insertions.Holds])).1,
    fun hA hb hx => (key hA hb hx).1, fun hA hb hx => (key hA hb hx).2, hr'⟩

/-- **General position with the same lists.**  Small changes bring an equation and an insertion into
general position, and the solutions are still listed, with the same signs. -/
theorem exists_isInGeneralPosition_isListed [FiniteDimensional ℝ T]
    (hl : IsListed he (P 0) (L.insertions W φ ρ (0, 0)) dim A₀ ε) :
    ∃ P' ∈ 𝒜, ∃ p, IsInGeneralPosition he (P' 0) (L.insertions W φ ρ (p, 0)) ∧
      IsListed he (P' 0) (L.insertions W φ ρ (p, 0)) dim A₀ ε := by
  have h1 : Tendsto (fun p : (ι → ν → ℝ) × (ι → ℂ) =>
      ((0 : (∅ : Finset (FiniteTerm I e q)) → ℝ), p)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  obtain ⟨U, hU, hUl, hUc⟩ := LocallyCompactSpace.local_compact_nhds _ _
    (h1.eventually (h.eventually_isListed hK hP h₃ happ hadm hA₀ hζ hτ hl (R := ∅) (by simp)))
  -- the changes with the same lists for all coefficients in a compact set
  obtain ⟨P', hP', p, hp, hgen⟩ := (h.subset (𝒜' := {P' | P' ∈ 𝒜 ∧
      ∀ p ∈ U, IsListed he (P' 0) (L.insertions W φ ρ (p, 0)) dim A₀ ε}) (fun P' hP' => hP'.1)
    fun hP' hR => (h.termFamily_mem hP'.1 hR).and
      (hUc.eventually_forall_of_forall_eventually fun p hp =>
        h.eventually_isListed hK hP'.1 h₃ happ hadm hA₀ hζ hτ (hP'.2 p hp)
          hR)).exists_isInGeneralPosition
    ⟨(h.termFamily_mem hP (R := ∅) (by simp)).self_of_nhds, hUl⟩ hζ hτ
      finrank_zero_of_subsingleton (fun P' hP' => hadm P' hP'.1) hU
  exact ⟨P', hP'.1, p, hgen 0 hK, hP'.2 p hp⟩

end IsAdjustable

end FurtherProofs.PropertyP
