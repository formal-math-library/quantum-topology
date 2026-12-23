/-
The degrees of the three maps of a surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.FormIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Maps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Model
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.UnitSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.CoreForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Degree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.HarmonicRank
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Parity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SlopeChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Betti
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Bundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Detection

/-!
# The degrees of the maps of a surgery triangle

The map of a bordism of the triangle has the degree of the index of real one-forms modulo two.  If
the first Betti numbers of the three manifolds are not the same, then one of them is larger by one
than the other two.  The index is odd for the bordism which ends at that manifold and even for the
one which begins there, since the ends detect closed forms.  The sum of the three indices is odd.

## Main results

* `FurtherProofs.InstantonKnot.Values.map_mem_part`: the degree of the map of a bordism.
* `FurtherProofs.InstantonKnot.IsTriangle.IsTrace.intCast_eq`: the indices modulo two.
* `FurtherProofs.InstantonKnot.IsTriangle.IsTrace.exists_degree`: the degrees of the maps.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit Join GaugeAnalysis InstantonFloer.Admissible

/-- The times of the parts between the arcs of two lines. -/
theorem Circuit.image_clock_Ioo (i : Fin 3) : clock '' Ioo (i : ℝ) (i + 1) = around (i + 2) := by
  have hpi := Real.pi_pos
  let c (v : ℝ) : ℝ := Real.cos (2 * Real.pi * v / 3)
  have hc (v : ℝ) : c (v + 3) = c v :=
    (congrArg Real.cos (by ring)).trans (Real.cos_add_two_pi (2 * Real.pi * v / 3))
  have h1 (v : ℝ) (j : Fin 3) : ((clock v : ℂ) * (starRingEnd ℂ) (root j : ℂ)).re = -c (v - j) := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, clock, root, ← Circle.exp_neg,
      ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_add_pi]
    congr 1
    ring
  have h2 (u : ℝ) : clock (i + u) ∈ around (i + 2) ↔ c (u + 1) < c (u - 1) ∧ c (u + 1) < c u := by
    have h3 := hc (u - 2)
    have h4 := hc (u - 1)
    ring_nf at h3 h4
    simp only [around, mem_ofPred_eq, h1, neg_lt_neg_iff]
    fin_cases i <;> simp [Fin.forall_fin_succ] <;> ring_nf <;> grind
  have h3 (v w : ℝ) : c v - c w =
      2 * Real.sin (Real.pi * (w - v) / 3) * Real.sin (Real.pi * (v + w) / 3) := by
    rw [Real.cos_sub_cos, show (2 * Real.pi * v / 3 - 2 * Real.pi * w / 3) / 2 =
      -(Real.pi * (w - v) / 3) by ring, Real.sin_neg]
    ring_nf
  have h4 (u : ℝ) : clock (i + u) ∈ around (i + 2) ↔
      0 < Real.sin (Real.pi * (2 * u) / 3) ∧ 0 < Real.sin (Real.pi * (2 * u + 1) / 3) := by
    rw [h2, ← sub_pos, ← sub_pos (b := c (u + 1)), h3, h3, mul_pos_iff_of_pos_left,
      mul_pos_iff_of_pos_left]
    · ring_nf
    all_goals exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [← add_sub_cancel (i : ℝ) v, h4]
    constructor <;> refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_ <;> nlinarith [hv.1, hv.2]
  · intro hz
    obtain ⟨v, rfl⟩ : ∃ v, clock v = z := ⟨3 / 2 * (Complex.arg z / Real.pi - 1), by
      rw [clock, ← Circle.exp_arg z]
      congr 1
      field_simp
      simp⟩
    have h5 : clock (i + 3 * Int.fract ((v - i) / 3)) = clock v :=
      clock_eq_clock_iff.2 ⟨-⌊(v - i) / 3⌋, by rw [Int.fract]; push_cast; ring⟩
    have h6 := Int.fract_nonneg ((v - i) / 3)
    have h7 := Int.fract_lt_one ((v - i) / 3)
    rw [← h5, h4] at hz
    refine ⟨_, ⟨?_, ?_⟩, h5⟩
    · by_contra! h8
      rw [show Int.fract ((v - i) / 3) = 0 by linarith] at hz
      simp at hz
    · by_contra! h8
      generalize Int.fract ((v - i) / 3) = f at *
      have h9 (x : ℝ) (hx : Real.pi ≤ x) (hx' : x ≤ 2 * Real.pi) : Real.sin x ≤ 0 := by
        rw [← neg_nonneg, ← Real.sin_sub_pi]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rcases le_total (1 / 2) f with h | h
      · exact hz.1.not_ge (h9 _ (by nlinarith) (by nlinarith))
      · exact hz.2.not_ge (h9 _ (by nlinarith) (by nlinarith))

/-- **The degree of the map of a bordism.** -/
theorem Values.map_mem_part (V : Values) {N N' : FloerSlice}
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N'} {G : N.homology →ₗ[ℂ] N'.homology} {c : ℂ}
    (hc : c ≠ 0) (hG : ∀ x ξ, V.value X x ξ = c * ξ () (G (x ()))) {s : ZMod 2} (hs : X.HasShift s)
    {p : ZMod 2} {x : N.homology} (hx : x ∈ N.part p) : G x ∈ N'.part (p + s) := by
  obtain ⟨β, _, b, d, hb, hb'⟩ := N'.exists_basis
  rw [← b.sum_repr (G x)]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : b.repr (G x) i = 0
  · rw [hi, zero_smul]
    exact zero_mem _
  · have h1 := V.degree_eq hs (x := fun _ => x) (ξ := fun _ => b.coord i) (p := fun _ => p)
      (q := fun _ => d i) (fun _ => hx) (fun _ => hb' i) (by rw [hG]; exact mul_ne_zero hc hi)
    have h2 : d i = p + s := by simpa using h1
    exact Submodule.smul_mem _ _ (h2 ▸ hb i)

namespace IsTriangle

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space} {h : IsTriangle N κ f ν f' ν' hτ ψ τ'}
  {T : MetricFrame (𝓡 4) (Circuit hτ) 4} {F : QuaternionBundle T}
  {W : ∀ i, Bordism (fun _ : Unit => N i) fun _ : Unit => N (i + 1)}

/-- In the manifold with the larger first Betti number a closed one-form is not exact on the core of
the solid torus. -/
theorem exists_notMem_exactForms (h : IsTriangle N κ f ν f' ν' hτ ψ τ') {i j : Fin 3}
    (hb : (N j).marked.betti < (N i).marked.betti) :
    ∃ α : (y : (N i).Space) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡 3) α ∧
      Manifold.extDeriv (𝓡 3) α = 0 ∧
        pullback (𝓡 1) (𝓡 3) (fun a => τ' i (a, 0)) α ∉ exactForms (𝓡 1) Circle 1 := by
  refine exists_notMem_exactForms_core (h.isFilling i).right (ψ := (ψ i).symm.trans (ψ j))
    (Eq.trans (inter_eq_left.2 fun y hy => ?_) (h.isFilling i).target_eq) hb
  exact ((h.isFilling i).source_eq.trans (h.isFilling j).source_eq.symm).le ((ψ i).map_target hy)

/-- Far out the slices of the bordisms are levels. -/
theorem IsTrace.exists_levels (hW : h.IsTrace F W) (i : Fin 3) (m : (W i).Model) :
    ∃ a : (W i).Space → Circuit hτ, IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ a ∧
      Function.Injective a ∧ range a = height hτ ⁻¹' around (i + 2) ∧
      (∃ t, 0 < (m.endAt (.inl ())).sign * t ∧ ∃ z ∈ arc i, ∀ y,
        levelMap hτ (ψ i) (τ' i) i (a ((m.endAt (.inl ())).map (t, y))) = (z, y)) ∧
      ∃ t, 0 < (m.endAt (.inr ())).sign * t ∧ ∃ z ∈ arc (i + 1), ∀ y,
        levelMap hτ (ψ (i + 1)) (τ' (i + 1)) (i + 1) (a ((m.endAt (.inr ())).map (t, y))) =
          (z, y) := by
  obtain ⟨a, ha⟩ := hW.exists_isEmbedded i
  have hs (x) : x ∈ a.source := ha.source_eq ▸ mem_univ x
  have h0 (r : ℝ) : 0 < (|r| + 2)⁻¹ := by positivity
  have h1 (r : ℝ) : (|r| + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [abs_nonneg r])
  refine ⟨a, fun x => ⟨⟨a.toPartialEquiv, a.open_source, a.open_target,
    ha.agreesAlong.isPositive.contMDiffOn, ha.agreesAlong.isPositive.contMDiffOn_symm⟩, hs x,
    fun _ _ => rfl⟩, fun x y h => a.injOn (hs x) (hs y) h, ?_, ?_, ?_⟩
  · rw [← image_clock_Ioo]
    refine Eq.trans ?_ ha.target_eq
    rw [← a.image_source_eq_target, ha.source_eq, image_univ]
  · obtain ⟨r, hr⟩ := m.exists_incoming ()
    have h2 : (|r| + 2)⁻¹ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [h0 r], h1 r⟩
    have h3 : -(|r| + 1) < -r := by linarith [le_abs_self r]
    have h4 : -(|r| + 1) < 0 := by linarith [abs_nonneg r]
    refine ⟨-(|r| + 1), ?_, _, (image_clock i).le ⟨_, h2, rfl⟩, fun y => ?_⟩
    · show 0 < -1 * (-(|r| + 1))
      linarith
    · rw [show (m.endAt (.inl ())).map (-(|r| + 1), y) = (W i).incoming () (-(|r| + 1), y) from
        hr _ h3, ha.incoming _ _ h4, earlyEnd_apply, show 1 - -(|r| + 1) = |r| + 2 by ring]
      exact levelMap_neck hτ (h.isFilling i) (by rw [source_neck]; exact ⟨h2, trivial⟩)
  · obtain ⟨r, hr⟩ := m.exists_outgoing ()
    have h2 : -(|r| + 2)⁻¹ ∈ Ioo (-1 : ℝ) 1 := ⟨neg_lt_neg (h1 r), by linarith [h0 r]⟩
    have h3 : r < |r| + 1 := by linarith [le_abs_self r]
    have h4 : 0 < |r| + 1 := by linarith [abs_nonneg r]
    refine ⟨|r| + 1, ?_, _, (image_clock (i + 1)).le ⟨_, h2, rfl⟩, fun y => ?_⟩
    · show 0 < 1 * (|r| + 1)
      linarith
    · rw [show (m.endAt (.inr ())).map (|r| + 1, y) = (W i).outgoing () (|r| + 1, y) from
        hr _ h3, ha.outgoing _ _ h4, lateEnd_apply, show 1 + (|r| + 1) = |r| + 2 by ring]
      exact levelMap_neck hτ (h.isFilling (i + 1)) (by rw [source_neck]; exact ⟨h2, trivial⟩)

/-- **The ends of the bordisms detect closed one-forms**, and the ends over the manifold with the
larger first Betti number detect closed two-forms. -/
theorem IsTrace.detects (hW : h.IsTrace F W) (i : Fin 3) [MeasurableSpace (W i).Space]
    [BorelSpace (W i).Space] (m : (W i).Model) :
    (∀ e, (m.endAt e).DetectsOneForms) ∧ ∀ j,
      ((N j).marked.betti < (N i).marked.betti → (m.endAt (.inl ())).DetectsTwoForms) ∧
        ((N j).marked.betti < (N (i + 1)).marked.betti → (m.endAt (.inr ())).DetectsTwoForms) := by
  obtain ⟨a, h1, h2, h3, ⟨t, ht, z, hz, hzt⟩, ⟨t', ht', z', hz', hzt'⟩⟩ := hW.exists_levels i m
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) (N 0).Space
  refine ⟨?_, fun j => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · rintro (_ | _)
    · exact Circuit.detectsOneForms hτ h1 h2 h3 (h.isFilling i) (by omega) ht hz hzt
    · exact Circuit.detectsOneForms hτ h1 h2 h3 (h.isFilling (i + 1)) (by omega) ht' hz' hzt'
  · obtain ⟨α, hα, hd, hα'⟩ := h.exists_notMem_exactForms hb
    exact Circuit.detectsTwoForms hτ h1 h2 h3 (h.isFilling i) (by omega) ht hz hzt hα hd hα'
  · obtain ⟨α, hα, hd, hα'⟩ := h.exists_notMem_exactForms hb
    exact Circuit.detectsTwoForms hτ h1 h2 h3 (h.isFilling (i + 1)) (by omega) ht' hz' hzt' hα hd
      hα'

/-- **The index of real one-forms** on the bordism is even if it begins at the manifold with the
larger first Betti number, and odd if it ends there. -/
theorem IsTrace.intCast_eq (hW : h.IsTrace F W) {i : Fin 3} {k : ℤ} (hk : (W i).HasFormIndex k) :
    (∀ j, (N j).marked.betti < (N i).marked.betti → (k : ZMod 2) = 0) ∧
      ((N (i + 1)).marked.betti = (N i).marked.betti + 1 → (k : ZMod 2) = 1) := by
  let _ := borel (W i).Space
  have : BorelSpace (W i).Space := ⟨rfl⟩
  obtain ⟨m⟩ := (W i).nonempty_model
  obtain ⟨h1, h2⟩ := hW.detects i m
  have := hW.preconnectedSpace i
  have : ConnectedSpace (W i).Space :=
    { toNonempty := ⟨(W i).incoming () (0, Classical.arbitrary _)⟩ }
  have hc (e) : ConnectedSpace (m.endAt e).Slice := by
    obtain _ | _ := e
    exacts [inferInstanceAs (ConnectedSpace (N i).Space),
      inferInstanceAs (ConnectedSpace (N (i + 1)).Space)]
  have hs : ¬(1 : ℝ) = -1 := by norm_num
  refine ⟨fun j hb => ?_, fun hb => ?_⟩
  · exact (HasFormIndex.eq_add (hk m) m.ends.isEndSystem (p := .inr ()) (q := .inl ()) (by simp)
      (by rintro (_ | _) <;> simp) hc (h1 _) ((h2 j).1 hb)).trans
        ((congrArg₂ (· + ·) (if_neg hs) (if_neg (hs ·.symm))).trans (add_zero 0))
  · refine (HasFormIndex.eq_add (hk m) m.ends.isEndSystem (p := .inl ()) (q := .inr ()) (by simp)
      (by rintro (_ | _) <;> simp) hc (h1 _) ((h2 i).2 (by omega))).trans
        ((congrArg₂ (· + ·) (if_pos rfl) (if_pos rfl)).trans ?_)
    show ((N i).frame.harmonicRank : ZMod 2) + (N (i + 1)).frame.harmonicRank = 1
    rw [FloerSlice.harmonicRank_eq, FloerSlice.harmonicRank_eq, hb]
    have h3 : (2 : ZMod 2) = 0 := rfl
    push_cast
    linear_combination ((N i).marked.betti + 1 : ZMod 2) * h3

/-- **The degrees of the maps of a surgery triangle** for the canonical gradings: if the first Betti
numbers are not the same, then only the map to the manifold with the larger one is odd. -/
theorem IsTrace.exists_degree (V : Values) (hF : h.IsBundle F) (hW : h.IsTrace F W)
    (hN : ∀ i, IsCanonicalParity (N i).orientation (N i).parity)
    {G : ∀ i, (N i).homology →ₗ[ℂ] (N (i + 1)).homology}
    (hG : ∀ i, ∃ c : ℂ, c ≠ 0 ∧ ∀ x ξ, V.value (W i) x ξ = c * ξ () (G i (x ())))
    (hodd : ∀ i, Nonempty (N i).data.CriticalClass → ∀ k : Fin 3 → ℤ,
      (∀ j, (W j).HasFormIndex (k j)) → Odd (∑ j, k j)) :
    ∃ degree : Fin 3 → ZMod 2, (∀ i {ε ε'}, IsCanonicalParity (N i).orientation ε →
      IsCanonicalParity (N (i + 1)).orientation ε' → ∀ p, ∀ x ∈ (N i).orientation.degreePart ε p,
        G i x ∈ (N (i + 1)).orientation.degreePart ε' (p + degree i)) ∧
      ∀ i j, (N (i + 1)).marked.betti = (N j).marked.betti + 1 → degree = Pi.single i 1 := by
  by_cases hc : ∃ i, Nonempty (N i).data.CriticalClass
  · choose k hk using fun i => (W i).exists_hasFormIndex
    refine ⟨fun i => k i, fun i ε ε' hε hε' p x hx => ?_, fun i j hb => ?_⟩
    · obtain ⟨Q, -, -, hQ⟩ := hF.exists_isOfLine
      obtain ⟨s, hs⟩ := hQ.exists_isUnitSection
      obtain ⟨a, ha⟩ := hW.exists_isEmbedded i
      obtain ⟨c, hc, hG⟩ := hG i
      have h1 := (hk i).hasShiftFor (ha.isUnitSection hs)
        (ε := fun e => (Sum.elim (fun _ : Unit => N i) (fun _ : Unit => N (i + 1)) e).parity) (by
          rintro (_ | _)
          exacts [hN i, hN (i + 1)])
      have h2 : ((Fintype.card (Unit ⊕ Unit) : ℕ) : ZMod 2) = 0 := rfl
      rw [h2, add_zero] at h1
      rw [isCanonicalParity_unique hε (hN i)] at hx
      rw [isCanonicalParity_unique hε' (hN (i + 1))]
      exact V.map_mem_part hc hG h1 hx
    · have h1 := (hW.intCast_eq (hk i)).2 (by rw [hb, h.betti_eq (k := i) (by simp) hb])
      have h2 := (hW.intCast_eq (hk (i + 1))).1 j (by omega)
      have h3 : ((∑ j, k j : ℤ) : ZMod 2) = 1 :=
        hc.elim fun l hl => ZMod.intCast_eq_one_iff_odd.2 (hodd l hl k hk)
      rw [← Equiv.sum_comp (Equiv.addLeft i), Fin.sum_univ_three] at h3
      simp only [Equiv.coe_addLeft, add_zero, Int.cast_add, h1, h2, add_eq_left] at h3
      funext l
      obtain rfl | rfl | rfl := eq_or i l
      · simp [h1]
      · simp [h2]
      · simp [h3]
  · have h0 (i) : Subsingleton (N i).homology := by
      have : IsEmpty (N i).data.CriticalClass := not_nonempty_iff.1 fun h => hc ⟨i, h⟩
      infer_instance
    have h1 (d : Fin 3 → ZMod 2) (i) {ε ε'} (p) (x : (N i).homology)
        (_ : x ∈ (N i).orientation.degreePart ε p) :
        G i x ∈ (N (i + 1)).orientation.degreePart ε' (p + d i) := by
      rw [Subsingleton.elim (G i x) 0]
      exact zero_mem _
    by_cases h2 : ∃ i j, (N (i + 1)).marked.betti = (N j).marked.betti + 1
    · obtain ⟨i, j, h2⟩ := h2
      refine ⟨Pi.single i 1, fun i _ _ _ _ => h1 _ i, fun l m h3 => ?_⟩
      obtain rfl : i = l := by_contra fun h4 => by
        have h5 := h.betti_eq (k := l + 1) (by simpa using Ne.symm h4) h2
        have h6 := h.betti_eq (k := i + 1) (by simpa using h4) h3
        omega
      rfl
    · exact ⟨0, fun i _ _ _ _ => h1 _ i, fun i j h3 => (h2 ⟨i, j, h3⟩).elim⟩

end IsTriangle

end FurtherProofs.InstantonKnot
