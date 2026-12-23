/-
Families of perturbations which are regular on all bundles that are the same near a closed set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Coincidence
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Regular

/-!
# Regular families on related bundles

A limit of solutions with bubbles off a closed set `C` is a solution on another bundle, which is the
same as the given one near `C`.  So a family of perturbations within `C` has to be regular on all
these bundles.

## Main definition

* `FurtherProofs.Orbifold.Family.IsRegularBelow P W C K k`: such families.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.exists_cutoff`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.exists_eqOn`: connections on both bundles
  which agree on `C`.
* `FurtherProofs.Orbifold.Family.IsRegularBelow.isRegularTo_self`: the given bundle is one of
  them.
* `FurtherProofs.Orbifold.Family.isRegularBelow_of_forall_exists`: it is enough to look at **one
  bundle of each kind**.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]

/-- **Each bundle is equivalent to itself.** -/
theorem QuaternionBundle.isEquivalence_refl {n : ℕ} {T : MetricFrame I M n}
    (F : QuaternionBundle T) : F.IsEquivalence F (.refl M) (fun _ => .refl ℝ ℍ[ℝ]) ∅ where
  source_eq := rfl
  target_eq := rfl
  isPositive := F.toMetricBundle.isIdentification_refl.toIsIdentification.isPositive
  isCovered x _ := ⟨_, fun _ => .refl ℝ ℍ[ℝ], OrbifoldSpace.isLift_refl x,
    fun _ _ _ _ hk hl => F.cover.contMDiffAt_change hk hl, fun _ _ => rfl⟩
  map_mul _ _ _ := rfl
  isCompact := isCompact_empty
  isIdentification := F.toMetricBundle.isIdentification_refl.of_eqOnSource
    ⟨by simp, fun _ _ => rfl⟩
  lift_eq _ := rfl

/-- A function which is one on `C` makes connections on the given bundle from those on a bundle
which is the same near `C`. -/
theorem QuaternionBundle.IsRelative.exists_cutoff [I.Boundaryless] [T2Space M]
    {T T' : MetricFrame I M 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'} {C : Set M}
    (h : F'.IsRelative F C) (hC : IsClosed C) : ∃ χ : M → ℝ, (∀ x ∈ C, χ x = 1) ∧
      ∀ A : M → FormSpace, F'.IsConnection A → F.IsConnection fun x => χ x • A x := by
  obtain ⟨K, hK, hKc, hKC, hF⟩ := h.exists_isIdentification
  have hF' := hF.of_eqOnSource (i := (OpenPartialHomeomorph.refl M).restr Kᶜ)
    ⟨by simp [hK.isOpen_compl.interior_eq], fun _ _ => rfl⟩
  obtain ⟨δ, χ, χ', hχ, h1⟩ := hF'.toIsIdentification.exists_isSharedCutoff_of_isCompact rfl rfl
    hKc hC fun x hx => disjoint_left.1 hKC hx
  refine ⟨χ', fun y hy => (h1 y hy).eq_of_nhds, fun A hA =>
    ⟨hχ.symm.isSmooth_smul_comp hF'.symm.forms hA.1, fun y i => ?_⟩⟩
  show (χ' y • A y i).re = 0
  rw [Quaternion.re_smul, hA.2, smul_zero]

/-- A connection on a bundle which is the same near `C` agrees on `C` with one on the given
bundle. -/
theorem QuaternionBundle.IsRelative.exists_eqOn [I.Boundaryless] [T2Space M]
    {T T' : MetricFrame I M 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'} {C : Set M}
    (h : F'.IsRelative F C) (hC : IsClosed C) {A : M → FormSpace} (hA : F'.IsConnection A) :
    ∃ B, F.IsConnection B ∧ EqOn B A C := by
  obtain ⟨χ, hχ, h1⟩ := h.exists_cutoff hC
  exact ⟨_, h1 A hA, fun x hx => by simp [hχ x hx]⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

/-- The terms of the family `P` lie in the closed set `C`, which contains the ends.  On all bundles
which are the same near `C` the solutions with parameters in `K` are regular up to the dimension
`k`. -/
structure Family.IsRegularBelow (P : Family F Λ) (W : F.Ends N ε) (C : Set M) (K : Set Λ)
    (k : ℤ) : Prop where
  isClosed : IsClosed C
  mem (x : M) : 0 < W.time x → x ∈ C
  isWithin : P.IsWithin C
  isRegularTo {T' : MetricFrame I M 4} {F' : QuaternionBundle T'} (h : F'.IsRelative F C) (x) :
    ((h.carryFamily isClosed isWithin).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (h.ends W mem).withLimits x ∧ z.1 ∈ K} k

namespace Family.IsRegularBelow

variable {P : Family F Λ} {W : F.Ends N ε} {C : Set M} {K : Set Λ} {k : ℤ}

/-- Fewer parameters. -/
theorem mono (h : P.IsRegularBelow W C K k) {K' : Set Λ} (hK : K' ⊆ K) :
    P.IsRegularBelow W C K' k where
  isClosed := h.isClosed
  mem := h.mem
  isWithin := h.isWithin
  isRegularTo h' x := (h.isRegularTo h' x).mono fun _ hz => ⟨hz.1, hK hz.2⟩

/-- Only the terms at connections matter. -/
theorem congr (h : P.IsRegularBelow W C K k) {P' : Family F Λ} (hP' : P'.IsWithin C)
    (h' : ∀ l, P'.metric l = P.metric l ∧ ∀ A, F.IsConnection A → P'.term l A = P.term l A) :
    P'.IsRegularBelow W C K k where
  isClosed := h.isClosed
  mem := h.mem
  isWithin := hP'
  isRegularTo hF' x := by
    have h1 : ((hF'.carryFamily h.isClosed h.isWithin).problem fun _ _ => ()).Coincides
        ((hF'.carryFamily h.isClosed hP').problem fun _ _ => ()) := by
      refine ⟨funext fun l => congrArg hF'.isIdentification_frame.carryMetric (h' l).1, rfl,
        fun l hA hw => ?_⟩
      have h1 := hA.1.add (QuaternionBundle.isConnection_toForm hw)
      obtain ⟨B, hB, hBA⟩ := hF'.exists_eqOn h.isClosed h1
      exact (hF'.term_carryFamily h.isClosed hP' hB h1 hBA l).trans (((h' l).2 B hB).trans
        (hF'.term_carryFamily h.isClosed h.isWithin hB h1 hBA l).symm)
    exact h1.isRegularTo_iff.2 (h.isRegularTo hF' x)

end Family.IsRegularBelow

/-- Isomorphic bundles with the same data near `C`. -/
private theorem isRegularTo_iff {T₁ T₂ : MetricFrame I M 4} {F₁ : QuaternionBundle T₁}
    {F₂ : QuaternionBundle T₂} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K C : Set M}
    (h : F₁.IsEquivalence F₂ (.refl M) U K) (hK : Disjoint K C)
    (hT : T₁.IsIdentification T₂ (.refl M)) {P₁ : Family F₁ Λ} {P₂ : Family F₂ Λ}
    (hG : ∀ l x, (P₁.metric l).toFun x = (P₂.metric l).toFun x) (h₂ : P₂.IsWithin C)
    (hP : ∀ l A, F₂.IsConnection A → P₁.term l (h.carry A) = P₂.term l A) {W₁ : F₁.Ends N ε}
    {W₂ : F₂.Ends N ε} (hW : ∀ k, (W₁.endAt k).map = (W₂.endAt k).map)
    {x : ∀ k, (N k).CriticalClass} {L : Set Λ} {k : ℤ} :
    (P₁.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W₁.withLimits x ∧ z.1 ∈ L} k ↔
      (P₂.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W₂.withLimits x ∧ z.1 ∈ L} k := by
  have hI : h.IsImage (P₂.problem fun _ _ => ()) (P₁.problem fun _ _ => ()) :=
    { isIsometry := fun l => (hT.stretch fun x _ => (hG l x).symm).isIsometry
      term_eq := fun l A x hA => by
        refine (congrFun (hP l A hA) x).trans ?_
        by_cases hx : x ∈ C
        · exact (congrArg (fun L : _ →L[ℝ] _ => L (P₂.term l A x)) (h.formMap_turn_eq_id
            (disjoint_right.1 hK hx) (hG l x))).symm
        · have h0 : P₂.term l A x = 0 := h₂.term_eq_zero hx l A
          refine h0.trans (Eq.trans ?_ (congrArg _ h0).symm)
          exact (map_zero _).symm
      condition_eq := fun _ _ => rfl }
  exact hI.isRegularTo_inter_iff P₂.continuous_metric P₁.continuous_metric (R := 0)
    fun k t y _ => congrArg (fun e => e (t, y)) (hW k)

namespace Family

variable {P : Family F Λ} {W : F.Ends N ε} {C : Set M} {K : Set Λ} {k : ℤ}

/-- **The given bundle** is one of them. -/
theorem IsRegularBelow.isRegularTo_self (hP : P.IsRegularBelow W C K k) (x) :
    (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ K} k := by
  have h : F.IsRelative F C := .refl F C
  have h' := F.isEquivalence_refl
  refine (isRegularTo_iff (P₁ := P) (W₁ := W) (P₂ := h.carryFamily hP.isClosed hP.isWithin) h'
    (empty_disjoint C) h.isIdentification_frame (fun _ _ => rfl) (h.isWithin_carryFamily _ _)
      (fun l A hA => ?_) fun _ => rfl).2 (hP.isRegularTo h x)
  exact (h.term_carryFamily hP.isClosed hP.isWithin (h'.isConnection_carry.2 hA) hA
    (fun x _ => h'.carry_eq (notMem_empty x)) l).symm

/-- **Isomorphic bundles**: it is enough to look at one bundle of each kind. -/
theorem isRegularBelow_of_forall_exists (hC : IsClosed C) (hWC : ∀ x, 0 < W.time x → x ∈ C)
    (hP : P.IsWithin C) {ι : Type*} {T' : ι → MetricFrame I M 4} {F' : ∀ i, QuaternionBundle (T' i)}
    (hF' : ∀ i, (F' i).IsRelative F C)
    (hF'' : ∀ (T'' : MetricFrame I M 4) (F'' : QuaternionBundle T''), F''.IsRelative F C →
      ∃ i U K, Disjoint K C ∧ F''.IsEquivalence (F' i) (.refl M) U K)
    (hr : ∀ i x, (((hF' i).carryFamily hC hP).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ ((hF' i).ends W hWC).withLimits x ∧ z.1 ∈ K} k) : P.IsRegularBelow W C K k where
  isClosed := hC
  mem := hWC
  isWithin := hP
  isRegularTo {T'' F''} h x := by
    obtain ⟨i, U, L, hL, hU⟩ := hF'' T'' F'' h
    refine (isRegularTo_iff hU hL ?_ (fun _ _ => rfl) ((hF' i).isWithin_carryFamily hC hP)
      (fun l A hA => ?_) fun _ => rfl).2 (hr i x)
    · simpa using h.isIdentification_frame.trans (hF' i).isIdentification_frame.symm
    · obtain ⟨B, hB, hBA⟩ := (hF' i).exists_eqOn hC hA
      rw [h.term_carryFamily hC hP hB (hU.isConnection_carry.2 hA) fun y hy =>
        (hBA hy).trans (hU.carry_eq (disjoint_right.1 hL hy)).symm,
        (hF' i).term_carryFamily hC hP hB hA hBA]

end Family

end FurtherProofs.Orbifold
