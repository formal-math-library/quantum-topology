/-
The degrees of cylinders and of surgeries for the canonical gradings.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Diffeomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Degrees

/-!
# Degrees of cylinders and surgeries

The map of a bordism from `K` to `N` has a degree for the canonical gradings.  It is zero for the
cylinder, whatever the data of its two ends, and the larger first Betti number decides the degrees
of the surgeries of a triangle.

## Main definitions and results

* `FurtherProofs.InstantonKnot.SliceIso.cylinder`: the cylinder between two slices.
* `FurtherProofs.InstantonKnot.SliceIso.hasShift_cylinder`: its degree.
* `FurtherProofs.InstantonKnot.IsTriangle.IsTrace.hasShift`: the degrees of surgeries.
-/

open scoped Manifold ContDiff
open Set Manifold GaugeAnalysis InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {K N : FloerSlice} (e : SliceIso K N)

/-- **The cylinder between two slices**, with the incoming end `K` and the outgoing end `N`. -/
def SliceIso.cylinder (he : e.HasSign true) :
    LineData N (fun _ : Unit => K) fun _ : Unit => N where
  time := .half
  side :=
    { toFun := Sum.elim (fun _ => false) fun _ => true
      invFun b := bif b then .inr () else .inl ()
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  incoming _ := e
  outgoing _ := .refl N
  hasSign_incoming _ := he
  hasSign_outgoing _ := SliceIso.hasSign_refl N
  turn := e.back (Iio 0)
  turn_mul := e.back_mul _
  measurable_turn := e.measurable_back _ measurableSet_Iio
  turn_incoming _ _ y p ht :=
    e.back_turn _ (neg_neg_iff_pos.2 (EndTime.half_pos (neg_pos.2 ht))) y p
  turn_outgoing _ _ _ p ht :=
    congrArg (fun f => f p) (e.back_of_notMem _ fun h => h.not_gt (EndTime.half_pos ht))

/-- **The index of real one-forms** on the cylinder is even. -/
theorem SliceIso.intCast_cylinder (he : e.HasSign true) {i : ℤ}
    (hi : (e.cylinder he).toBordism.HasFormIndex i) : (i : ZMod 2) = 0 := by
  let X := (e.cylinder he).toBordism
  let _ := borel X.Space
  have : BorelSpace X.Space := ⟨rfl⟩
  obtain ⟨m⟩ := X.nonempty_model
  have h1 : ∃ t, 0 < (m.endAt (.inl ())).sign * t ∧ ∀ q, DetectsForms (𝓡 3)
      (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => (m.endAt (.inl ())).map (t, y)) q := by
    obtain ⟨r, hr⟩ := m.exists_incoming ()
    refine ⟨-(|r| + 1), ?_, fun q => ?_⟩
    · show 0 < -1 * (-(|r| + 1))
      linarith [abs_nonneg r]
    have h2 (y) : (m.endAt (.inl ())).map (-(|r| + 1), y) = X.incoming () (-(|r| + 1), y) :=
      hr _ (by show -(|r| + 1) < -r; linarith [le_abs_self r])
    simp only [h2]
    exact detectsForms_level e.map ((e.cylinder he).time.incoming _ (-(|r| + 1))) q
  have h2 : ∃ t, 0 < (m.endAt (.inr ())).sign * t ∧ ∀ q, DetectsForms (𝓡 3)
      (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => (m.endAt (.inr ())).map (t, y)) q := by
    obtain ⟨r, hr⟩ := m.exists_outgoing ()
    refine ⟨|r| + 1, ?_, fun q => ?_⟩
    · show 0 < 1 * (|r| + 1)
      linarith [abs_nonneg r]
    have h2 (y) : (m.endAt (.inr ())).map (|r| + 1, y) = X.outgoing () (|r| + 1, y) :=
      hr _ (by show r < |r| + 1; linarith [le_abs_self r])
    simp only [h2]
    exact detectsForms_level (Diffeomorph.refl (𝓡 3) N.Space ∞)
      ((e.cylinder he).time.outgoing _ (|r| + 1)) q
  obtain ⟨t, ht, h1⟩ := h1
  obtain ⟨t', ht', h2⟩ := h2
  have : ConnectedSpace X.Space := inferInstanceAs (ConnectedSpace (ℝ × N.Space))
  have hs : ¬(1 : ℝ) = -1 := by norm_num
  exact (HasFormIndex.eq_add (hi m) m.ends.isEndSystem (p := .inr ()) (q := .inl ()) (by simp)
    (by rintro (_ | _) <;> simp)
    (by
      rintro (_ | _)
      exacts [inferInstanceAs (ConnectedSpace K.Space), inferInstanceAs (ConnectedSpace N.Space)])
    ((m.endAt _).detectsOneForms ht' (h2 1)) ((m.endAt _).detectsTwoForms ht (h1 2))).trans
      ((congrArg₂ (· + ·) (if_neg hs) (if_neg (hs ·.symm))).trans (add_zero 0))

/-- **The degree of a cylinder** is zero for the canonical gradings, whatever the data of its ends.
-/
theorem SliceIso.hasShift_cylinder (he : e.HasSign true)
    (hK : IsCanonicalParity K.orientation K.parity)
    (hN : IsCanonicalParity N.orientation N.parity) : (e.cylinder he).toBordism.HasShift 0 := by
  obtain ⟨i, hi⟩ := (e.cylinder he).toBordism.exists_hasFormIndex
  obtain ⟨s, hs⟩ := (e.cylinder he).exists_isUnitSection
  have h := hi.hasShiftFor hs
    (ε := fun k => (Sum.elim (fun _ : Unit => K) (fun _ : Unit => N) k).parity) (by
      rintro (_ | _)
      exacts [hK, hN])
  rw [e.intCast_cylinder he hi] at h
  have h2 : ((Fintype.card (Unit ⊕ Unit) : ℕ) : ZMod 2) = 0 := rfl
  rwa [h2, add_zero] at h

namespace IsTriangle

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space} {h : IsTriangle N κ f ν f' ν' hτ ψ τ'}
  {T : MetricFrame (𝓡 4) (Circuit hτ) 4} {F : QuaternionBundle T}
  {W : ∀ i, Bordism (fun _ : Unit => N i) fun _ : Unit => N (i + 1)}

/-- **The degree of a surgery** for the canonical gradings is one if it ends at the manifold with
the larger first Betti number, and zero if it begins there. -/
theorem IsTrace.hasShift (hF : h.IsBundle F) (hW : h.IsTrace F W)
    (hN : ∀ i, IsCanonicalParity (N i).orientation (N i).parity) (i : Fin 3) :
    ((N (i + 1)).marked.betti = (N i).marked.betti + 1 → (W i).HasShift 1) ∧
      ∀ j, (N j).marked.betti < (N i).marked.betti → (W i).HasShift 0 := by
  obtain ⟨k, hk⟩ := (W i).exists_hasFormIndex
  obtain ⟨Q, -, -, hQ⟩ := hF.exists_isOfLine
  obtain ⟨s, hs⟩ := hQ.exists_isUnitSection
  obtain ⟨a, ha⟩ := hW.exists_isEmbedded i
  have h1 := hk.hasShiftFor (ha.isUnitSection hs)
    (ε := fun e => (Sum.elim (fun _ : Unit => N i) (fun _ : Unit => N (i + 1)) e).parity) (by
      rintro (_ | _)
      exacts [hN i, hN (i + 1)])
  have h2 : ((Fintype.card (Unit ⊕ Unit) : ℕ) : ZMod 2) = 0 := rfl
  rw [h2, add_zero] at h1
  refine ⟨fun hb => ?_, fun j hb => ?_⟩
  · exact ((hW.intCast_eq hk).2 hb) ▸ h1
  · exact ((hW.intCast_eq hk).1 j hb) ▸ h1

end IsTriangle

end FurtherProofs.InstantonKnot
