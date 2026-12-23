/-
Signs of discs for the orientations of capping operators and for equations.
-/
import Canon.Lemmas.Supplements.KnotContact.CanonicalSigns
import Canon.Lemmas.Supplements.KnotContact.PositiveCapping
import Canon.Lemmas.KnotContact.ConormalDGA.Coordinates
import Canon.Lemmas.KnotContact.PositiveEquations
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialSigns

/-!
# Signs for oriented capping operators

The sign of a disc for capping operators with orientations is its sign for any equations that carry
the orientations.

## Main results

* `KnotContact.ConeDisc.hasSign_iff_framed`: the sign for positive equations.
* `KnotContact.ConeDisc.HasSign.congr_caps`: the sign for other capping operators.
* `KnotContact.exists_framedCapping`, `KnotContact.exists_cappingOperator`: operators with equations
  and operators with orientations for which discs have the same signs.
* `KnotContact.nonempty_cappingOperator`: capping operators exist.
* `KnotContact.ConeDisc.existsUnique_hasSign`: rigid regular discs have exactly one sign.
* `ComplementaryLemmas.hasDiscSums_iff_framed`: sums over discs, with equations.
-/

open Filter Supplements Set Topology

noncomputable section

namespace KnotContact

/-- A comparable problem may be given another term of order zero off the half plane, without a
change of its sign. -/
theorem EndProblem.IsComparable.congr_potential {P : EndProblem} {top : EndOperator} {r : Vec}
    {B : ℂ → Vec →L[ℝ] Vec} (h : P.IsComparable top r) (hB : ∀ z ∈ upperHalf, B z = P.potential z) :
    EndProblem.IsComparable { P with potential := B } top r ∧
      ∀ σ : ℤˣ, P.HasSign top r σ → EndProblem.HasSign { P with potential := B } top r σ := by
  obtain ⟨R, hF, hR⟩ := h.isOver.eq_top
  refine ⟨⟨⟨h.1.1, h.1.2, h.1.3.congr hB, R, hF, fun z hz hzR => (hB z hz).trans (hR z hz hzR)⟩,
    ?_, h.exists_gauge, h.image_far⟩, fun σ hσ => ⟨hσ.1, fun Φ hΦ => ?_⟩⟩
  · have h1 := h.isFramed
    unfold EndProblem.IsFramed at h1 ⊢
    rw [dbarOperator_eq_of_forall hB]
    exact h1
  · have e (t : ℝ) : dbarOperator (Fin.elim0 : Fin 0 → ℝ)
        (fun z => (1 - t) • gaugePotential Φ P.potential z + t • top.potential z) =
          dbarOperator Fin.elim0 fun z => (1 - t) • gaugePotential Φ B z + t • top.potential z :=
      dbarOperator_eq_of_forall fun z hz => by rw [gaugePotential_congr_term Φ (hB z hz)]
    simpa only [e] using hσ.2 Φ hΦ

/-- **Problems with inserted pieces**, at small scales, are comparable to the operator at infinity
and have the product of the signs.  Of the operator at infinity they see only the end. -/
theorem DiscProblem.HasSign.eventually_filled {P : DiscProblem} {k : ℤ} {top top' : EndOperator}
    {C : Fin P.arity → EndOperator} {r : Fin P.arity → Vec} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}
    (hP : P.HasIndex k) (htop : top.IsCap P.radial) (hC : ∀ i, (C i).IsCap (r i))
    (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q) {σ : ℤˣ} (h : P.HasSign top C Q σ)
    (htop' : top'.toProblem.IsOver top) {Z : Fin P.arity → EndProblem} {τ : Fin P.arity → ℤˣ}
    (hZ : ∀ i, (Z i).IsComparable (C i) (r i) ∧ Even (Z i).unknowns ∧
      (Z i).HasSign (C i) (r i) (τ i)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (P.filled top' Q Z ε).IsComparable top P.radial ∧
      (P.filled top' Q Z ε).HasSign top P.radial (σ * ∏ i, τ i) := by
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := htop.exists_realisation
  obtain ⟨s, hs, -⟩ := exists_isSignRule_hasSign R htop.isFramed
  obtain ⟨σ', h1⟩ := exists_filled_eq hs hP htop hC hends hQ (h.add_eq hP htop hC hends hQ)
    fun i => (hZ i).1
  obtain ⟨ε₀, hε₀, h2⟩ := h.filled hP htop hC hends hQ hZ
  obtain ⟨L, hF, hB⟩ := htop'.eq_top
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * L * ε - 1 < 0 :=
    nhdsWithin_le_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp) |>.eventually_lt_const
      (show (-1 : ℝ) < 0 by norm_num))
  filter_upwards [h1, h3, Ioo_mem_nhdsGT hε₀] with ε h1 h3 hε
  have h4 (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] {a : ℝ} {A B X : V →L[ℝ] Vec}
      (h : L ≤ a → A = B) : Real.smoothTransition (2 * a * ε - 1) • (A - X) =
        Real.smoothTransition (2 * a * ε - 1) • (B - X) := by
    by_cases ha : L ≤ a
    · rw [h ha]
    · have h0 (Y : V →L[ℝ] Vec) : (0 : ℝ) • Y = 0 := zero_smul ℝ Y
      rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [hε.1]), h0, h0]
  let D (i) : EndOperator := ((Z i).frame, (Z i).potential, ⟨0, Fin.elim0⟩)
  have h5 : P.cappedFrame top' D ε = P.cappedFrame top D ε :=
    funext fun s => congrArg _ (h4 _ fun hs => hF s hs)
  obtain ⟨h6, h7⟩ := h1.1.congr_potential (B := P.cappedPotential top' D ε) fun z hz =>
    congrArg _ (h4 _ fun hs => hB z hz hs)
  have h8 : P.filled top' Q Z ε =
      { P.filled top Q Z ε with potential := P.cappedPotential top' D ε } :=
    congrArg (fun F => (⟨F, _, _, _, _, _⟩ : EndProblem)) h5
  exact h8 ▸ ⟨h6, h7 _ (h2 ε hε)⟩

/-- **Other operators with the same ends** at the punctures and at infinity multiply the sign by
theirs. -/
theorem DiscProblem.HasSign.congr_caps {P : DiscProblem} {k : ℤ} {top top' : EndOperator}
    {C C' : Fin P.arity → EndOperator} {r : Fin P.arity → Vec} {n : ℕ}
    {Q : Fin n → (ℂ → Vec) → ℝ} (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q) {σ τ₀ : ℤˣ}
    {τ : Fin P.arity → ℤˣ} (h : P.HasSign top C Q σ)
    (htop' : top'.toProblem.IsComparable top P.radial)
    (h1 : top'.toProblem.HasSign top P.radial τ₀)
    (hC' : ∀ i, (C' i).toProblem.IsComparable (C i) (r i) ∧
      (C' i).toProblem.HasSign (C i) (r i) (τ i)) :
    P.HasSign top' C' Q (σ * τ₀ * ∏ i, τ i) := by
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := htop.exists_realisation
  refine (hasSign_iff_filled Q _).2 (mem_nhdsGT_iff_exists_Ioo_subset.1 ?_)
  filter_upwards [h.eventually_filled hP htop hC hends hQ htop'.isOver fun i =>
    ⟨(hC' i).1, Even.zero, (hC' i).2⟩] with ε ⟨h2, h3⟩
  rw [mul_right_comm]
  exact EndProblem.HasSign.trans R htop.isFramed ⟨htop'.isOver.1, htop'.isOver.2,
    htop'.isOver.3, htop'.isFramed⟩ htop'.isOver h2.isOver h2.isFramed h3 h1

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

namespace CappingOperator.IsPositive

variable {c : ReebChord K} {C C' : CappingOperator J c}
  {Q Q' : Fin (c.degree + 2) → (ℂ → Vec) → ℝ}

/-- A capping operator with positive equations is a cap. -/
theorem isCap (h : HasMorseChords K) (hQ : C.IsPositive Q) :
    (C.framed hQ).toEndOperator.IsCap (radialVector J c) := by
  obtain ⟨p, hp⟩ := h.exists_hasMorseLinkChords
  exact (isCapping_toEndOperator hp.notMem _).isCap hp

/-- **Two capping operators of a chord** are comparable: they have the same end, and, as their
indices are equal, a change of frame carries the boundary condition of one to that of the other. -/
theorem isComparable (h : HasMorseChords K) (hQ : C.IsPositive Q) (hQ' : C'.IsPositive Q') :
    (C'.framed hQ').toEndOperator.toProblem.IsComparable (C.framed hQ).toEndOperator
      (radialVector J c) := by
  obtain ⟨p, hp⟩ := h.exists_hasMorseLinkChords
  obtain ⟨-, ⟨-, R, hR⟩, -⟩ := isCapping_toEndOperator hp.notMem (C.framed hQ)
  obtain ⟨-, ⟨-, R', hR'⟩, h1⟩ := isCapping_toEndOperator hp.notMem (C'.framed hQ')
  have h2 : (C'.framed hQ').toEndOperator.toProblem.IsOver (C.framed hQ).toEndOperator :=
    ⟨h1.1, h1.2.1, h1.2.2.1, _, hR'.eq_of_le hR⟩
  exact ⟨h2, hQ'.isFraming, ((hQ.isCap h).exists_isGauge_iff h2 hQ'.isFraming).2
    (zero_add _).symm, 0, fun j => j.elim0⟩

/-- Two systems of positive equations have the sign one against each other. -/
theorem hasSign (h : HasMorseChords K) (hQ : C.IsPositive Q) (hQ' : C.IsPositive Q') :
    (C.framed hQ').toEndOperator.toProblem.HasSign (C.framed hQ).toEndOperator
      (radialVector J c) 1 := by
  have hcap := (hQ.isCap h).isFramed
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := (hQ.isCap h).exists_realisation
  refine one_mul (1 : ℤˣ) ▸ EndProblem.HasSign.of_eq_operator R hcap (hQ.isComparable h hQ).isOver
    (hQ.isComparable h hQ).isFramed (hQ.isComparable h hQ').isFramed rfl rfl
      (EndProblem.hasSign_self R hcap) ?_
  obtain ⟨b, hb⟩ := C.exists_basis
  have h2 := fun i => mem_halfPlaneSolutions.1 (b i).2
  have key := relSign_mul_sign_det (U0 := discSectionSpace (Fin.elim0 : Fin 0 → ℝ) C.frame
    (radialVector J c)) (T0 := discTargetSpace (Fin.elim0 : Fin 0 → ℝ))
    (D := dbarOperator (Fin.elim0 : Fin 0 → ℝ) C.potential)
    ⟨fun ξ η => dbarOperator_add ξ.2.2.1 η.2.2.1, fun a ξ => dbarOperator_smul ξ.2.2.1 a⟩
    hQ'.isFraming hQ.isFraming (P := 1) (h := Fin.elim0) (fun j => j.elim0)
    (k := fun i => ⟨b i, (h2 i).1⟩) (p := 0) fun j => by simpa using (h2 j).2
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Matrix.mul_zero, Matrix.det_one,
    sign_one, SignType.coe_one, one_mul] at key
  have h3 : 0 < (Matrix.of fun i j => Q i (b j)).det := hQ.2 b hb
  have h4 : 0 < (Matrix.of fun i j => Q' i (b j)).det := hQ'.2 b hb
  rw [sign_pos h3, sign_pos h4] at key
  exact (mul_one _).symm.trans key

end CappingOperator.IsPositive

namespace ConeDisc

/-- The index and the ends of the linearised equation of a disc on the torus. -/
theorem hasIndex_and_hasEnds (D : ConeDisc K J) (h : HasMorseChords K)
    (E : ∀ c : ReebChord K, FramedCapping J c) :
    let P := (knotTarget K J).problem D.puncture D.toFun (radialVector J D.positive)
    (∃ k, P.HasIndex k) ∧ (∀ c, (E c).toEndOperator.IsCap (radialVector J c)) ∧
      P.HasEnds (E D.positive).toEndOperator fun i => (E (D.negative i)).toEndOperator := by
  obtain ⟨p, hp⟩ := h.exists_hasMorseLinkChords
  have hE := fun c => isCapping_toEndOperator hp.notMem (E c)
  have hb : ∀ y ∈ conormalCone K, (knotTarget K J).boundary y = linkFrame K p y := fun y hy => by
    obtain ⟨-, r, hr, -⟩ := hy
    exact (if_neg fun h => hp.notMem r (hr.trans h)).symm
  exact ⟨⟨_, D.isDisc.hasIndex (T := knotTarget K J) (top := D.positive.toLinkChord p)
      (c := fun i => (D.negative i).toLinkChord p) (b := fun _ => false) rfl
      (E D.positive).cylindrical subset_union_left hb hp⟩, fun c => (hE c).isCap hp,
    D.isDisc.hasEnds (T := knotTarget K J) (a := D.positive.toLinkChord p)
      (b := fun i => (D.negative i).toLinkChord p) (s₀ := false) (s := fun _ => false) rfl
      subset_union_left hb hp (hE _) fun i => hE _⟩

/-- **Other capping operators** with equations multiply the sign of a disc by their signs against
the old ones, at all its chords. -/
private theorem HasFramedSign.congr_caps (h : HasMorseChords K)
    {C C' : ∀ c : ReebChord K, CappingOperator J c}
    {P P' : ∀ c : ReebChord K, Fin (c.degree + 2) → (ℂ → Vec) → ℝ}
    (hP : ∀ c, (C c).IsPositive (P c)) (hP' : ∀ c, (C' c).IsPositive (P' c)) {τ : ReebChord K → ℤˣ}
    (hτ : ∀ c, ((C' c).framed (hP' c)).toEndOperator.toProblem.HasSign
      ((C c).framed (hP c)).toEndOperator (radialVector J c) (τ c)) {D : ConeDisc K J} {σ : ℤˣ}
    (hσ : D.HasFramedSign (fun c => (C c).framed (hP c)) σ) :
    D.HasFramedSign (fun c => (C' c).framed (hP' c))
      (σ * τ D.positive * ∏ j, τ (D.negative j)) := by
  refine ⟨hσ.1, fun Q hQ => ?_⟩
  obtain ⟨⟨k, h1⟩, h2, h3⟩ := D.hasIndex_and_hasEnds h fun c => (C c).framed (hP c)
  exact (hσ.2 Q hQ).congr_caps
    (P := (knotTarget K J).problem D.puncture D.toFun (radialVector J D.positive))
    (r := fun i => radialVector J (D.negative i)) h1 (h2 D.positive) (fun i => h2 (D.negative i)) h3
    hQ.2.1 ((hP _).isComparable h (hP' _)) (hτ D.positive)
    fun i => ⟨(hP _).isComparable h (hP' _), hτ (D.negative i)⟩

/-- Closed up by a positive capping operator, a disc with capping operators has its sign times that
of the capping operator of its positive chord. -/
private theorem exists_hasCanonicalSign (D : ConeDisc K J) (h : HasMorseChords K)
    (E : ∀ c : ReebChord K, FramedCapping J c) {C : EndOperator}
    (hC : IsPositiveCapping J D.positive C) :
    let P := (knotTarget K J).problem D.puncture D.toFun (radialVector J D.positive)
    let C₀ := (E D.positive).toEndOperator
    let C₁ i := (E (D.negative i)).toEndOperator
    ∃ τ : ℤˣ, HasCanonicalSign J D.positive C C₀ Fin.elim0 τ ∧
      ∀ (Q : Fin 3 → (ℂ → Vec) → ℝ) (σ : ℤˣ), P.IsFramedBy Q → P.HasSign C₀ C₁ Q σ →
        ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, HasCanonicalSign J D.positive C (endOperator
          (P.cappedFrame C₀ C₁ ε) (P.cappedPotential C₀ C₁ ε) (P.cappedForms C₁ Q ε).get)
            P.image (τ * σ) := by
  intro P C₀ C₁
  obtain ⟨p, hp⟩ := h.exists_hasMorseLinkChords
  obtain ⟨⟨k, h1⟩, h2, h3⟩ := D.hasIndex_and_hasEnds h E
  obtain ⟨κ, hκ⟩ := Supplements.exists_hasCanonicalSign hp
    (isCapping_toEndOperator hp.notMem (E D.positive)) hC
  obtain ⟨W, E', _, _, _, _, _, _, ⟨R⟩⟩ := (h2 D.positive).exists_realisation
  refine ⟨κ, ?_, fun Q σ hQ hσ => ?_⟩
  · have h4 := hκ C₀ Fin.elim0 1 Even.zero (h2 D.positive).isFramed.isComparable
      (EndProblem.hasSign_self R (h2 D.positive).isFramed)
    rwa [mul_one] at h4
  · obtain ⟨ε₀, hε₀, h4⟩ := exists_isComparable_capped h1 (h2 D.positive)
      (fun i => h2 (D.negative i)) h3 hQ hσ
    exact ⟨ε₀, hε₀, fun ε hε => hκ _ _ σ ⟨D.arity, mul_two _⟩ (h4 ε hε).1 (h4 ε hε).2⟩

/-- **The sign for the orientations** of the capping operators is that for positive equations. -/
theorem hasSign_iff_framed (h : HasMorseChords K) {C : ∀ c : ReebChord K, CappingOperator J c}
    {P : ∀ c : ReebChord K, Fin (c.degree + 2) → (ℂ → Vec) → ℝ} (hP : ∀ c, (C c).IsPositive (P c))
    {D : ConeDisc K J} {σ : ℤˣ} :
    D.HasSign C σ ↔ D.HasFramedSign (fun c => (C c).framed (hP c)) σ := by
  refine ⟨fun hσ => ⟨hσ.1, fun Q hQ => ?_⟩, fun hσ => ⟨hσ.1,
    exists_isPositiveCapping (C D.positive).cylindrical h _, fun Q hQ P' hP' C₀ hC₀ => ?_⟩⟩
  · obtain ⟨C₀, hC₀⟩ := hσ.2.1
    obtain ⟨⟨k, h1⟩, h2, h3⟩ := D.hasIndex_and_hasEnds h fun c => (C c).framed (hP c)
    have hn : 3 + ∑ i, ((D.negative i).degree + 2) = D.arity * 2 + (D.positive.degree + 2) := by
      rw [Finset.sum_add_distrib, isRigid_of_hasSign hσ]
      simp
      ring
    obtain ⟨σ', hσ', -⟩ := DiscProblem.existsUnique_hasSign h1 (h2 D.positive)
      (fun i => h2 (D.negative i)) h3 hQ.2.1 hn
    obtain ⟨τ, h4, ε₁, hε₁, h5⟩ := hσ.2.2 Q hQ P hP C₀ hC₀
    obtain ⟨τ', h6, h7⟩ := D.exists_hasCanonicalSign h (fun c => (C c).framed (hP c)) hC₀
    obtain ⟨ε₂, hε₂, h7⟩ := h7 Q σ' hQ.2.1 hσ'
    obtain ⟨ε, hε⟩ := nonempty_Ioo.2 (lt_min hε₁ hε₂)
    have h8 := (h5 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩).unique
      (h7 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩)
    rw [h4.unique h6] at h8
    rwa [mul_left_cancel h8]
  · obtain ⟨τ, h1, h2⟩ := D.exists_hasCanonicalSign h (fun c => (C c).framed (hP' c)) hC₀
    have h3 := (hσ.congr_caps h hP hP' fun c => (hP c).hasSign h (hP' c)).2 Q hQ
    exact ⟨τ, h1, h2 Q σ hQ.2.1 (by simpa using h3)⟩

/-- **Other capping operators** multiply the sign of a disc by their signs against the old ones, at
all its chords. -/
theorem HasSign.congr_caps (h : HasMorseChords K) {C C' : ∀ c : ReebChord K, CappingOperator J c}
    {P P' : ∀ c : ReebChord K, Fin (c.degree + 2) → (ℂ → Vec) → ℝ}
    (hP : ∀ c, (C c).IsPositive (P c)) (hP' : ∀ c, (C' c).IsPositive (P' c)) {τ : ReebChord K → ℤˣ}
    (hτ : ∀ c, ((C' c).framed (hP' c)).toEndOperator.toProblem.HasSign
      ((C c).framed (hP c)).toEndOperator (radialVector J c) (τ c)) {D : ConeDisc K J} {σ : ℤˣ}
    (hσ : D.HasSign C σ) : D.HasSign C' (σ * τ D.positive * ∏ j, τ (D.negative j)) :=
  (hasSign_iff_framed h hP').2 (((hasSign_iff_framed h hP).1 hσ).congr_caps h hP hP' hτ)

end ConeDisc

/-- Oriented capping operators have equations for which discs keep their signs. -/
theorem exists_framedCapping (h : HasMorseChords K) (C : ∀ c : ReebChord K, CappingOperator J c) :
    ∃ E : ∀ c : ReebChord K, FramedCapping J c,
      ∀ (D : ConeDisc K J) σ, D.HasSign C σ ↔ D.HasFramedSign E σ := by
  choose P hP using fun c => (C c).exists_isPositive
  exact ⟨_, fun D σ => ConeDisc.hasSign_iff_framed h hP⟩

/-- Capping operators with equations have orientations for which discs keep their signs. -/
theorem exists_cappingOperator (h : HasMorseChords K) (E : ∀ c : ReebChord K, FramedCapping J c) :
    ∃ C : ∀ c : ReebChord K, CappingOperator J c,
      ∀ (D : ConeDisc K J) σ, D.HasSign C σ ↔ D.HasFramedSign E σ := by
  choose C hC e using fun c => (E c).exists_framed_eq
  exact ⟨C, fun D σ => (ConeDisc.hasSign_iff_framed h hC).trans (by rw [funext e])⟩

/-- Every chord has a capping operator. -/
theorem nonempty_cappingOperator {p : Space} (hJ : IsCylindrical J) (h : HasMorseLinkChords K p)
    (c : ReebChord K) : Nonempty (CappingOperator J c) :=
  have ⟨E⟩ := nonempty_framedCapping hJ h c
  ⟨E.exists_framed_eq.choose⟩

/-- **Discs of a regular structure have exactly one sign.** -/
theorem ConeDisc.existsUnique_hasSign (D : ConeDisc K J) (h : HasMorseChords K)
    (hreg : D.IsRegular) (hrig : D.IsRigid) (cap : ∀ c : ReebChord K, CappingOperator J c) :
    ∃! σ : ℤˣ, D.HasSign cap σ := by
  obtain ⟨E, hE⟩ := exists_framedCapping h cap
  simpa only [hE] using D.existsUnique_hasFramedSign h hreg hrig E

end KnotContact

namespace ComplementaryLemmas

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {V : Type*} [Semiring V]
  [Algebra Coefficient V] {word : ConeDisc K J → V} {v : ReebChord K → V}

/-- **Sums over discs may be found with equations** that orient the capping operators. -/
theorem hasDiscSums_iff_framed (h : HasMorseChords K) : HasDiscSums word v ↔
    ∃ (N : ℝ → Space) (hN : IsSeifertNormal K N) (cap : ∀ c : ReebChord K, FramedCapping J c)
      (path : ∀ c : ReebChord K, CappingCoord K N c) (w : Space → Space) (hw : IsDualField K w),
    ∀ c : ReebChord K, IsSumOverClasses
      (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid) ConeDisc.IsSame
      (fun D σ m => D.HasFramedSign cap σ ∧ D.HasWeight hN path hw (turnExponents m)) word
        (v c) := by
  refine hasDiscSums_iff.trans (exists_congr fun N => exists_congr fun hN => ?_)
  constructor
  · rintro ⟨C, path, w, hw, hd⟩
    obtain ⟨E, hE⟩ := exists_framedCapping h C
    exact ⟨E, path, w, hw, by simpa only [hE] using hd⟩
  · rintro ⟨E, path, w, hw, hd⟩
    obtain ⟨C, hC⟩ := exists_cappingOperator h E
    exact ⟨C, path, w, hw, by simpa only [hC] using hd⟩

end ComplementaryLemmas

end
