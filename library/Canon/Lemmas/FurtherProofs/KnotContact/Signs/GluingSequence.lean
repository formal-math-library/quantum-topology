/-
The signs of rigid discs by the linear gluing sequence on the closed disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CoherentNecks
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialSigns

/-!
# The gluing sequence of a rigid disc

The linearised equation `L` at a disc with the chord `a` at infinity and the chords `b₁, …, bₘ` at
its finite punctures is closed at all its punctures by operators of these chords.  The source
orients it by the linear gluing sequence `C_a ⊕ L ⊕ C_{b₁} ⊕ ⋯ ⊕ C_{bₘ} ≈ F`, where `F` is the
trivial boundary condition on the closed disc, whose solutions are the real constants.  The sign
`LinkDisc.HasSign` compares `L ⊕ C_{b₁} ⊕ ⋯ ⊕ C_{bₘ}` with the capping operator of `a` instead.
Both signs agree when `C_a` is coherent with this operator.

## Main definitions

* `KnotContact.LinkDisc.HasGluingSign`: the sign of a disc closed at all its punctures.

## Main results

* `KnotContact.EndOperator.HasGluedSign.eventually_hasClosedSign`: problems with one end, closed by
  an operator.
* `KnotContact.LinkDisc.hasSign_iff_hasGluingSign`: both signs of a rigid regular disc agree.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The boundary condition and the term of order zero of a problem with one end, as an operator
without equations. -/
def EndProblem.toOperator (Z : EndProblem) : EndOperator :=
  (Z.frame, Z.potential, ⟨0, Fin.elim0⟩)

/-- The problem `Z` closed by the operator `C'`, which is turned about and comes first, at the scale
`lam`.  Translation by `r` at the neck, cut off on the side of `C'` at the radius `R`, is its first
unknown. -/
def EndProblem.closedBy (Z : EndProblem) (C' : EndOperator) (r : Vec) (R lam : ℝ) : EndProblem :=
  Z.neckStar C' (invertForm (C'.operator (neckVariation r R))) lam (closedFrame Z.toOperator C' lam)
    (closedPotential Z.toOperator C' lam)

variable {C C' : EndOperator} {r : Vec} {R : ℝ} {Z : EndProblem} {κ σ : ℤˣ}

/-- A problem over an operator has the opposite end where they agree. -/
theorem EndOperator.IsOpposite.toOperator (h : C.IsOpposite C' R)
    (hF : ∀ s : ℝ, R ≤ |s| → Z.frame s = C.frame s)
    (hB : ∀ z ∈ upperHalf, R ≤ ‖z‖ → Z.potential z = C.potential z) :
    Z.toOperator.IsOpposite C' R := by
  have hR := h.isStatic.1
  have h1 : Z.frame R = C.frame R := hF R (le_abs_self R)
  have h2 : Z.frame (-R) = C.frame (-R) := hF (-R) (by rw [abs_neg]; exact le_abs_self R)
  have hmul {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ upperHalf) : (t : ℂ) * z ∈ upperHalf := by
    rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul]
    exact mul_nonneg ht hz
  refine ⟨⟨hR, fun s hs => ?_, fun s hs => ?_, fun z hz hz' t ht => ?_⟩, h.isStatic_turned,
    h.frame_right.trans h1.symm, h.frame_left.trans h2.symm, fun z hz hz1 => ?_⟩
  · exact (hF s (le_trans hs (le_abs_self s))).trans ((h.isStatic.2.1 s hs).trans h1.symm)
  · exact (hF s (by linarith [neg_le_abs s])).trans ((h.isStatic.2.2.1 s hs).trans h2.symm)
  · have h3 := hB z hz hz'
    have h4 := hB (t * z) (hmul (by linarith) hz) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg z])
    change t • Z.potential (t * z) = Z.potential z
    rw [h3, h4, h.isStatic.2.2.2 z hz hz' t ht]
  · refine (hB (R * z) (hmul hR.le hz) ?_).trans (h.potential z hz hz1)
    rw [norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le]

/-- **A problem with one end, closed by an operator**, has the sign of the problem, up to that of
the two operators at the neck, and up to the sign of moving the translation at the neck past the
equations of the problem. -/
theorem EndOperator.HasGluedSign.eventually_hasClosedSign (hκ : C.HasGluedSign C' r R κ)
    (hC : C.IsCap r) (hC' : C'.IsCap r) (h : C.IsOpposite C' R) (hi : C.index + C'.index = 4)
    (hZ : Z.IsComparable C r) (hu : Even Z.unknowns) (hs : Z.HasSign C r σ) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      (Z.closedBy C' r R lam).HasClosedSign ((-1) ^ Z.equations * (κ * σ)) := by
  obtain ⟨δ₁, hδ₁, h1⟩ := hC.exists_isFramed_iff
  obtain ⟨δ₂, hδ₂, h2⟩ := hκ
  obtain ⟨δ, hδ⟩ := nonempty_Ioo.2 (lt_min hδ₁ hδ₂)
  obtain ⟨N, A, M, hp⟩ := (h1 δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ Z hZ.isOver hZ.isFramed.1
    hZ.image_far hZ.isFramed.2.1).1 hZ.isFramed
  obtain ⟨Λ, η, hη, h2⟩ := h2 δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ N A M
  obtain ⟨ρ, hF, hB⟩ := hZ.isOver.eq_top
  have hL : Z.toOperator.IsOpposite C' (max R ρ) := (h.mono (le_max_left R ρ)).toOperator
    (fun s hs => hF s ((le_max_right R ρ).trans hs))
    fun z hz hz' => hB z hz ((le_max_right R ρ).trans hz')
  have h3 {a : ℝ} (b : ℝ) (ha : 0 < a) : ∀ᶠ lam in 𝓝[>] (0 : ℝ), b * √lam < a := by
    refine nhdsWithin_le_nhds ?_
    exact (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const ha
  filter_upwards [self_mem_nhdsWithin, h3 (Real.exp (max Λ 0)) one_pos,
    h3 (2 * Real.exp (max Λ 0) * max R ρ) one_pos, h3 ρ (Real.exp_pos (-Λ))] with lam h0 h4 h5 h6
  have hlam : 0 < lam := h0
  have hsq : √lam * √lam = lam := Real.mul_self_sqrt hlam.le
  have hsq0 : 0 < √lam := Real.sqrt_pos.2 hlam
  have hst := hL.isClosedStar hZ.isOver.contDiff_frame hZ.isOver.contDiffOn_potential hC'.isFramed
    hlam (le_max_right Λ 0) hη.le h4.le (by linarith)
  have hst' : Z.IsClosedStar C' lam √lam Λ η (closedFrame Z.toOperator C' lam)
      (closedPotential Z.toOperator C' lam) :=
    EndProblem.IsClosedStar.mono ⟨hst.1, hst.2, hst.3, hst.4, hst.5, hst.6, hst.7, hst.8, hst.9,
      hst.10⟩ (le_max_left _ _) le_rfl
  have hfar {x : ℝ} (hx : Real.exp (-Λ) * √lam ≤ lam * x) : ρ < x := by
    have h7 : ρ * √lam * √lam < lam * x := (mul_lt_mul_of_pos_right h6 hsq0).trans_le hx
    rw [mul_assoc, hsq, mul_comm] at h7
    exact lt_of_mul_lt_mul_left h7 hlam.le
  have hcl : IsClose {-Complex.I} {z | Real.exp (-Λ) * √lam ≤ lam * ‖z‖} η C.frame Z.frame
      C.potential Z.potential := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩
    · have h7 : ρ < |s| := by simpa using hfar hs.1
      rw [hF s h7.le, sub_self, norm_zero]
      exact hη.le
    · have h7 : ρ < |s| := by simpa using hfar hs.1
      have h8 : Z.frame =ᶠ[𝓝 s] C.frame := by
        filter_upwards [continuous_abs.continuousAt.eventually_const_lt h7] with t ht using
          hF t ht.le
      rw [h8.deriv_eq, sub_self, norm_zero, mul_zero]
      exact hη.le
    · rw [hB z hz.1.2 (hfar hz.1.1).le, sub_self, norm_zero, mul_zero]
      exact hη.le
  have key := h2 _ Z σ lam √lam _ _ (hC'.image_neck_mem h.isStatic_turned)
    (C'.isNearNeck_self r R hη.le) hZ hu hs hZ.isFramed.1 hp hcl hst'
  refine (EndProblem.hasClosedSign_neckStar_iff
    (hst'.mem_closedPotentials hC'.isFramed.2.2.1)).2 ?_
  have hq : Z.equations = Z.unknowns + C.index :=
    (hC.exists_isGauge_iff hZ.isOver hZ.isFramed).1 hZ.exists_gauge
  have h7 : Even (Z.unknowns + Z.equations * C'.index + Z.equations) := by
    have h8 : Even C.index ↔ Even C'.index := by
      have : Even (C.index + C'.index) := hi ▸ by decide
      exact Nat.even_add.1 this
    simp only [hq, Nat.even_add, Nat.even_mul, hu, h8, true_iff]
    tauto
  rwa [← mul_assoc, ← pow_add, h7.neg_one_pow, one_mul]

namespace LinkDisc

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J)
  (cap cocap : LinkChord K p → EndOperator)

/-- The linearised equation at the disc, followed by the operators of its finite punctures in their
order, which are glued in at the scale `ε`. -/
def cappedProblem (Q : Fin 3 → (ℂ → Vec) → ℝ) (ε : ℝ) : EndProblem where
  frame := D.cappedFrame cap cocap ε
  potential := D.cappedPotential cap cocap ε
  unknowns := D.arity * 2
  image := D.endImage
  equations := (D.cappedForms cap cocap Q ε).length
  form := (D.cappedForms cap cocap Q ε).get

/-- **The sign of the gluing sequence** of a rigid disc.  The cocapping operator of the chord at
infinity comes first, then the linearised equation, oriented by its symmetries, and then the
operators of the finite punctures in their order.  Glued to the closed disc, they are carried to the
real constants with the sign `σ`, at all small scales and for all large radii of the neck.  The
factor is the sign of moving the translation at the neck, an unknown that belongs to the first
operator, past the equations of the others. -/
def HasGluingSign (σ : ℤˣ) : Prop :=
  (∃ Q, D.IsSymmetryFraming Q) ∧ ∀ Q, D.IsSymmetryFraming Q →
    ∀ᶠ R in atTop, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ((D.cappedProblem cap cocap Q ε).closedBy (cocap D.top) (D.top.radial J) R lam).HasClosedSign
        ((-1) ^ (D.cappedProblem cap cocap Q ε).equations * σ)

variable {D cap cocap} {σ τ : ℤˣ}

/-- A disc has at most one sign by the gluing sequence. -/
theorem HasGluingSign.unique (hσ : D.HasGluingSign cap cocap σ)
    (hτ : D.HasGluingSign cap cocap τ) : σ = τ := by
  obtain ⟨⟨Q, hQ⟩, h1⟩ := hσ
  obtain ⟨R, h2, h3⟩ := ((h1 Q hQ).and (hτ.2 Q hQ)).exists
  obtain ⟨ε, h4, h5⟩ := (h2.and h3).exists
  obtain ⟨lam, ⟨⟨Φ, hΦ⟩, h6⟩, -, h7⟩ := (h4.and h5).exists
  exact mul_left_cancel (Units.ext ((h6 Φ hΦ).unique (h7 Φ hΦ)))

/-- A disc with a sign has it by the gluing sequence too. -/
theorem HasSign.hasGluingSign (hσ : D.HasSign cap cocap σ) (h : HasMorseLinkChords K p)
    (hC' : IsCocapping J D.top (cocap D.top))
    (hc : AreCoherent J D.top (cap D.top) (cocap D.top)) : D.HasGluingSign cap cocap σ := by
  obtain ⟨hcap, hσ'⟩ := (D.hasSign_iff cap cocap σ).1 hσ
  refine ⟨hσ.2.1, fun Q hQ => ?_⟩
  have hE i : bif D.isPositive i then IsCocapping J (D.chord i) (D.insertedAt cap cocap i)
      else IsCapping J (D.chord i) (D.insertedAt cap cocap i) := by
    rw [insertedAt]
    cases hi : D.isPositive i
    · exact (hcap.2 i).1
    · exact ((hcap.2 i).2 hi).1
  have hEc i := (h.isCap (hE i)).1
  have htop := hcap.1.isCap h
  set P := (linkTarget K p J).problem D.puncture D.toFun (D.top.radial J)
  have hP : P.HasIndex _ := D.isDisc.hasIndex (T := linkTarget K p J) rfl hcap.1.2.1.1 subset_rfl
    (fun _ _ => rfl) h
  have hends : P.HasEnds (cap D.top) (D.insertedAt cap cocap) :=
    D.isDisc.hasEnds (T := linkTarget K p J) (s₀ := false) rfl subset_rfl (fun _ _ => rfl) h hcap.1
      hE
  have hs : P.HasSign (cap D.top) (D.insertedAt cap cocap) Q σ := hσ'.2 Q hQ
  have hZ i := (hEc i).isFramed.isComparable
  obtain ⟨ε₀, hε₀, h0⟩ := DiscProblem.exists_isComparable_filled hP htop hEc hends hQ.2.1
    (hs.add_eq hP htop hEc hends hQ.2.1) (fun i => .const (D.insertedAt cap cocap i).toProblem
      (hZ i).isOver (hZ i).isFramed.1 (hZ i).image_far (hZ i).isFramed.2.1) (fun i t _ => hZ i)
      (mem_univ 0)
  obtain ⟨ε₁, hε₁, h1⟩ := (DiscProblem.hasSign_iff ..).1 hs
  obtain ⟨R₀, ho⟩ := hcap.1.exists_isOpposite hC'
  filter_upwards [hc.eventually_hasGluedSign h hcap.1 hC', eventually_ge_atTop R₀] with R h2 h3
  filter_upwards [Ioo_mem_nhdsGT hε₀, Ioo_mem_nhdsGT hε₁] with ε h4 h5
  have h6 : (D.cappedProblem cap cocap Q ε).IsComparable (cap D.top) (D.top.radial J) :=
    (congrArg (EndProblem.IsComparable · (cap D.top) (D.top.radial J))
      (DiscProblem.capped_eq_filled (P := P) Q ε)).mpr (h0.self_of_nhdsWithin (mem_univ 0) ε h4)
  have h7 := h2.eventually_hasClosedSign htop (hC'.isCap h) (ho.mono h3) (hcap.1.index_add hC') h6
    (even_two.mul_left _) (h1 ε h5)
  rwa [one_mul] at h7

/-- **Both signs agree.**  A rigid regular disc has the sign `σ` against the capping operator at
infinity if and only if it has this sign by the gluing sequence, for a coherent cocapping operator
there. -/
theorem hasSign_iff_hasGluingSign (h : HasMorseLinkChords K p) (hreg : D.IsRegular)
    (hdim : D.dimension = 1) (hcap : D.HasCappingOperators cap cocap)
    (hC' : IsCocapping J D.top (cocap D.top))
    (hc : AreCoherent J D.top (cap D.top) (cocap D.top)) :
    D.HasSign cap cocap σ ↔ D.HasGluingSign cap cocap σ := by
  refine ⟨fun hσ => hσ.hasGluingSign h hC' hc, fun hσ => ?_⟩
  obtain ⟨τ, hτ, -⟩ := D.existsUnique_hasSign h hreg hdim hcap
  rwa [hσ.unique (HasSign.hasGluingSign hτ h hC' hc)]

end LinkDisc

end KnotContact

end
