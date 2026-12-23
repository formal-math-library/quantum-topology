/-
Lemmas only: negating the signs of a sampled start gives one of the negated piece and the
reversed link.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Assembly.SampledStart
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.ReversedCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Region
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.TautNeg

/-!
# The negated start

With the signs of a layered interface negated every square shows its other side: the two levels
change places, the regions are pure with the other sign and the curve between the signs runs
backwards.  So a sampled start of a piece with a curve of a link gives one of the piece with the
sign negated, which is taut with it, with a curve of the reversed link.

## Main results

* `FloerLinks.Lattice.IsTwoSided.isSampledStart_not`
* `FloerLinks.Lattice.IsTwoSided.hasSampledStart_not`
-/

noncomputable section

open Set Metric Function Canon.Sutured Grid Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff
open FloerLinks.Detection (outerFaces)

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {P : Finset Vertex} {σ : Square → Bool} {v : Vertex} {o : Octant}
  {p : Plane} {c₀ c : Vertex} {y : Space} {W : Piece SphereThree}

/-- Negated signs show the other sides. -/
theorem neg_signedLayout_not (s : Square) :
    (signedLayout P (fun s => !σ s)).neg s = !(signedLayout P σ).neg s := by
  simp only [signedLayout]
  cases σ s <;> cases decide (s.cubeOn true ∈ P) <;> rfl

/-- Negated signs are layered. -/
theorem IsLayeredSign.not (h : IsLayeredSign P σ) : IsLayeredSign P fun s => !σ s := fun v => by
  rcases h v with huni | ⟨r, t, hr⟩
  · exact .inl fun o o' p p' he he' => congrArg (!·) (huni o o' p p' he he')
  refine .inr ⟨r, !t, fun o p he => ⟨(hr o p he).1, (hr o p he).2.1, fun hside hsign => ?_⟩⟩
  have h' := (hr _ p (hr o p he).2.1).2.2 (by rw [Octant.side_flip_self, hside, Bool.not_not])
  rw [Octant.flip_flip] at h'
  simp only [Bool.not_eq_true'] at hsign ⊢
  by_contra ho
  rw [Bool.not_eq_false] at ho
  rw [h' ho] at hsign
  exact Bool.noConfusion hsign

/-- A face is seen negative with the negated signs just when it was seen positive. -/
theorem isNegFace_signedLayout_not (he : IsExposed (↑(outerFaces P) : Set Square) v o p) :
    IsNegFace (signedLayout P (fun s => !σ s)).sheets (signedLayout P (fun s => !σ s)).neg v o p ↔
      ¬IsNegFace (signedLayout P σ).sheets (signedLayout P σ).neg v o p := by
  simp only [IsNegFace, sheets_signedLayout, he, true_and, neg_signedLayout_not]
  cases (signedLayout P σ).neg (octantFace v o p) <;> cases o.side p <;> simp

/-- Points are pure with the other sign. -/
theorem isPureAt_signedLayout_not (b : Bool) :
    IsPureAt N κ (signedLayout P fun s => !σ s) y b ↔ IsPureAt N κ (signedLayout P σ) y !b := by
  unfold IsPureAt
  refine forall_congr' fun o => forall_congr' fun p => forall_congr' fun hs =>
    forall_congr' fun he => forall₂_congr fun _ _ => ?_
  rw [isNegFace_signedLayout_not he]
  cases b <;> simp

/-- The balance of the faces has the other slope with negated signs. -/
theorem balanceSlope_signedLayout_not (w : Space) :
    balanceSlope N κ (signedLayout P fun s => !σ s) y w =
      -balanceSlope N κ (signedLayout P σ) y w := by
  have hs : ∀ (v : Vertex) (o : Octant) (x : ℝ × ℝ × ℝ),
      signShare (signedLayout P fun s => !σ s).sheets (signedLayout P fun s => !σ s).neg v o x =
        -signShare (signedLayout P σ).sheets (signedLayout P σ).neg v o x := fun v o x => by
    rw [signShare, signShare, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f hf => ?_
    have he : IsExposed (↑(outerFaces P) : Set Square) v f.1 f.2 := (mem_sectorFaces.1 hf).2
    rw [← neg_mul]
    congr 1
    rw [faceUnit, faceUnit]
    split_ifs with h₁ h₂ h₂ <;> first
      | exact absurd h₂ ((isNegFace_signedLayout_not he).1 h₁)
      | exact absurd ((isNegFace_signedLayout_not he).2 h₂) h₁
      | norm_num
  simp only [balanceSlope, hs]
  simp only [sheets_signedLayout, fderiv_fun_neg, neg_apply]
  ring

/-- **The negated piece is modelled with negated signs.** -/
theorem IsModel.not {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (h : IsModel N κ (signedLayout P σ) c W e) :
    IsModel N κ (signedLayout P fun s => !σ s) c W.neg e where
  pos := h.pos
  le_one := h.le_one
  side := h.side
  edge := h.edge
  sign_neg x hx y hy hp :=
    neg_neg_iff_pos.2 (h.sign_pos x hx y hy ((isPureAt_signedLayout_not true).1 hp))
  sign_pos x hx y hy hp :=
    neg_pos.2 (h.sign_neg x hx y hy ((isPureAt_signedLayout_not false).1 hp))
  transverse x hx y hy h₁ h₂ := by
    obtain ⟨w, hsupp, hw, hw', hbal⟩ := h.transverse x hx y hy
      (fun hp => h₂ ((isPureAt_signedLayout_not false).2 hp))
      (fun hp => h₁ ((isPureAt_signedLayout_not true).2 hp))
    refine ⟨-w, fun q hq => by simp [hsupp q hq], ?_, ?_, ?_⟩
    · rw [map_neg, neg_eq_zero]
      exact hw
    · show 0 < fderiv ℝ (fun z => -W.sign (e.symm (Canon.toSphereThree z))) y (-w)
      rw [fderiv_fun_neg, _root_.neg_apply, map_neg, neg_neg]
      exact hw'
    · rw [balanceSlope_signedLayout_not]
      simp only [balanceSlope, map_neg] at hbal ⊢
      linarith

/-- A product region stays one with negated signs. -/
theorem IsProductRegion.not (h : IsProductRegion N (signedLayout P σ) c) :
    IsProductRegion N (signedLayout P fun s => !σ s) c := by
  obtain ⟨κ, hκ, hκ₁, h⟩ := h
  refine ⟨κ, hκ, hκ₁, fun b => ?_⟩
  obtain ⟨A, hA, hpath, hnot, hin, hloop⟩ := h !b
  refine ⟨A, hA, hpath, fun y hy hp => hnot y hy ?_, fun y hy hp => hin y hy ?_, hloop⟩
  · exact (isPureAt_signedLayout_not _).1 hp
  · exact (isPureAt_signedLayout_not _).1 hp

/-- A finished region stays one with negated signs. -/
theorem IsFinishedRegion.not (h : IsFinishedRegion N (signedLayout P σ) c) :
    IsFinishedRegion N (signedLayout P fun s => !σ s) c := by
  rcases h with ⟨W, κ, e, ht, hball, hconn, hm⟩ | h
  · exact .inl ⟨W.neg, κ, e, ht.neg, hball, Piece.sutures_neg (P := W) ▸ hconn, hm.not⟩
  · exact .inr h.not

namespace IsTwoSided

variable (h : IsTwoSided P)
include h

/-- **The negated boundary.**  The boundary of the negative squares is that of the positive ones
turned round. -/
theorem interfaceChain_not (u v : Vertex) :
    interfaceChain P (fun s => !σ s) u v = -interfaceChain P σ u v := by
  have hval : ∀ s, signedValue P (fun s => !σ s) s u v = -signedValue P σ s u v := fun s => by
    simp only [signedValue, Layout.orientation, neg_signedLayout_not]
    cases (signedLayout P σ).neg s <;> cases s.negSide 1 <;> simp
  have hfalse : ∑ s ∈ (outerFaces P).filter (fun s => σ s = false), signedValue P σ s u v =
      interfaceChain P σ u v := by
    by_cases hex : ∃ s ∈ outerFaces P, s.boundary u v ≠ 0
    · obtain ⟨s, hs, hb⟩ := hex
      obtain ⟨s', hs', hne, hb', -⟩ := h.exists_other_face σ hs hb
      rw [h.sum_filter_signedValue hs hb hs' hne hb' false,
        h.interfaceChain_eq hs hs' hne hb hb']
    · push Not at hex
      rw [interfaceChain, Finset.sum_eq_zero, Finset.sum_eq_zero]
      all_goals exact fun s hs => mul_eq_zero_of_right _ (hex s (Finset.mem_filter.1 hs).1)
  rw [← hfalse, interfaceChain, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr (Finset.filter_congr fun s _ => by simp) fun s _ => hval s

/-- **The negated layout is a sampled start of the negated piece.** -/
theorem isSampledStart_not (hσ : IsLayeredSign P σ)
    (hmixed : ∀ s ∈ outerFaces P, ∃ t ∈ outerFaces P, σ t ≠ σ s ∧ EdgeChained P s t)
    (hc₀ : c₀ ∉ P) (hW : IsSampledStart N (signedLayout P σ) c₀ W) :
    IsSampledStart N (signedLayout P fun s => !σ s) c₀ W.neg := by
  obtain ⟨S, next, -, -, hsampled⟩ := h.exists_isSampledAt_signedLayout hσ.not hW.nonempty
    (fun s hs => (hmixed s hs).imp fun t ht => ⟨ht.1, by simpa using ht.2.1, ht.2.2⟩) hc₀
  obtain ⟨κ, e, hm⟩ := hW.model
  exact ⟨hW.pos, h.isRegular_signedLayout hσ.not, h.isBalanced_signedLayout, hW.nonempty,
    ⟨κ, e, hm.not⟩, ⟨S, next, hsampled⟩, fun c hc => (hW.finished c hc).not⟩

variable {l : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
  {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- **Both starts exist on one interface.**  If the signed layout is a sampled start of the piece
with a curve of the link, the negated one is a sampled start of the negated piece with the same
curve followed backwards, which is one of the reversed link. -/
theorem hasSampledStart_not (hσ : IsLayeredSign P σ)
    (hmixed : ∀ s ∈ outerFaces P, ∃ t ∈ outerFaces P, σ t ≠ σ s ∧ EdgeChained P s t)
    (hc₀ : c₀ ∉ P) (hW : IsSampledStart N (signedLayout P σ) c₀ W) (hcurve : IsCurve S next)
    (hb : ∀ u v, ∑ s ∈ (signedLayout P σ).squares.filter
        (fun s => (signedLayout P σ).level s = 0),
      ((signedLayout P σ).orientation s : ℤ) * s.boundary u v = curveChain S next u v)
    (hK : IsCurveOf K S next) :
    IsSampledStart N (signedLayout P fun s => !σ s) c₀ W.neg ∧ IsCurve S next⁻¹ ∧
      (∀ u v, ∑ s ∈ (signedLayout P fun s => !σ s).squares.filter
          (fun s => (signedLayout P fun s => !σ s).level s = 0),
        ((signedLayout P fun s => !σ s).orientation s : ℤ) * s.boundary u v =
          curveChain S next⁻¹ u v) ∧
      IsCurveOf K.reverse S next⁻¹ ∧ HasSampledStart K.reverse W.neg := by
  have hstart := h.isSampledStart_not hσ hmixed hc₀ hW
  have hsum : ∀ u v, ∑ s ∈ (signedLayout P fun s => !σ s).squares.filter
          (fun s => (signedLayout P fun s => !σ s).level s = 0),
        ((signedLayout P fun s => !σ s).orientation s : ℤ) * s.boundary u v =
          curveChain S next⁻¹ u v := fun u v => by
    rw [sum_level_zero_signedLayout, h.interfaceChain_not, hcurve.curveChain_inv, ← hb,
      sum_level_zero_signedLayout]
  have hK' : IsCurveOf K.reverse S next⁻¹ := hK.reverse
  exact ⟨hstart, hcurve.inv, hsum, hK', N, _, c₀, S, next⁻¹, hstart, hcurve.inv, hsum, hK'⟩

end IsTwoSided

end FloerLinks.Lattice

end
