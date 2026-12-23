/-
Discs that are the same up to symmetries have the same signs.
-/
import Canon.Lemmas.FurtherNotions.KnotContact.LinkChoices
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.MovedSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.AffineDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.LinkDiscSigns

/-!
# Equal discs have equal signs

Discs that are the same up to affine maps of the half plane and scalings of the covectors have the
same signs, as these symmetries keep the signs of discs.

## Main results

* `KnotContact.LinkDisc.HasSign.of_isSame`, `KnotContact.ConeDisc.HasFramedSign.of_isSame`: rigid
  discs that are the same up to symmetries have the same signs.
* `KnotContact.LinkChoices.exists_hasSign_iff`: the sign of a class of discs.
-/

open Set Filter Topology UpperHalfPlane
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

namespace LinkDisc

variable {D E : LinkDisc K p J} {top : EndOperator} {C : Bool → LinkChord K p → EndOperator}
  {σ : ℤˣ}

/-- Discs that are the same up to symmetries have the same signs, if signs are continuous. -/
private theorem hasSign_congr_isSame (hp : ∀ s, K 0 s ≠ p) (hD : ¬D.IsCylinder)
    (H : (linkTarget K p J).HasDiscSigns (conormalCone K ∪ fibreCone p) (D.top.cylinder false)
      (fun i => (D.chord i).cylinder (D.isPositive i)) (D.top.radial J) top
        (fun i => C (D.isPositive i) (D.chord i)) 3)
    (h : D.IsSame E)
    (hσ : (linkTarget K p J).HasSign D.puncture D.toFun (D.top.radial J)
      ((linkTarget K p J).symmetryFields D.puncture D.toFun) top
        (fun i => C (D.isPositive i) (D.chord i)) σ) :
    (linkTarget K p J).HasSign E.puncture E.toFun (E.top.radial J)
      ((linkTarget K p J).symmetryFields E.puncture E.toFun) top
        (fun i => C (E.isPositive i) (E.chord i)) σ := by
  obtain ⟨a, ha, b, c, hc, hn, htop, hi, hE⟩ := h
  obtain ⟨n, x, hx, s, u, t, ch, h0, h1, h2, h3, h4, h5, h6, h7⟩ := E
  obtain rfl : D.arity = n := hn
  obtain rfl : D.top = t := htop
  obtain rfl : ch = D.chord := funext fun i => (hi i).1
  obtain rfl : s = D.isPositive := funext fun i => (hi i).2.1
  have hsym (x : Fin D.arity → ℝ) (u : ℂ → Phase) :
      (linkTarget K p J).symmetryFields x u = (linkTarget K p J).symmetries x u 3 := by
    funext i
    fin_cases i <;> rfl
  rw [hsym] at hσ ⊢
  have hmove (q : ℍ × ℝ) := (D.isDisc.comp_affine D.cylindrical.apply_apply
    ⟨_, D.top.isCylinderMap false⟩ (fun i => ⟨_, (D.chord i).isCylinderMap (D.isPositive i)⟩)
    q.1.im_pos q.1.re).scale D.cylindrical (Compactness.isLagrangianCone_union hp).scale_mem
    (Real.rpow_pos_of_pos hc q.2)
  have hq (q : ℍ × ℝ) (z : ℍ) : scaleFibre (c ^ q.2) (D.toFun (q.1.im * z + q.1.re)) =
      HalfMap.move q.1.toSL2R (c ^ q.2) D.isDisc.halfMap z := by
    rw [← coe_toSL2R_smul]
    rfl
  let w : ℍ := ⟨b + a * Complex.I, by simpa using ha⟩
  refine H.hasSign_move (fun {x u} hu => ?_) D.isDisc hc (fun q => ⟨_, _, hmove q, hq q⟩) hσ
    (LinkDisc.isDisc
      ⟨D.arity, x, hx, D.isPositive, u, D.top, D.chord, h0, h1, h2, h3, h4, h5, h6, h7⟩)
    (q := (w, 1)) fun z => ?_
  · let E : LinkDisc K p J := ⟨D.arity, x, hu.strictMono, D.isPositive, u, D.top, D.chord,
      D.shape, hu.contDiffOn, hu.fibre_ne_zero, hu.holomorphic, hu.boundary, hu.asymptotic_top,
      hu.asymptotic, D.cylindrical⟩
    rw [← hsym]
    exact ⟨E.isSolution_symmetryFields hp, E.linearIndependent_symmetryFields hD⟩
  · refine ((hE z (FramedTarget.coe_mem_puncturedHalf x z)).trans ?_).trans (hq (w, 1) z)
    simp [w, scaleFibre, UpperHalfPlane.im, UpperHalfPlane.re]

/-- Rigid discs are no cylinders. -/
private theorem not_isCylinder (hdim : D.dimension = 1) : ¬D.IsCylinder := fun ⟨h1, h2⟩ => by
  have h3 : ∑ i, (if D.isPositive i then ((D.chord i).degree : ℤ) else -(D.chord i).degree) =
      -D.top.degree := by
    simp [h2, h1]
  rw [dimension, h3, add_neg_cancel] at hdim
  exact zero_ne_one hdim

/-- Rigid discs that are the same up to symmetries have the same signs for any operators. -/
theorem hasSign_of_isSame (h : HasMorseLinkChords K p) (hJ : IsAdmissible J)
    (hreg : ∀ {x u}, IsDisc (conormalCone K ∪ fibreCone p) J x u (D.top.cylinder false)
      (fun i => (D.chord i).cylinder (D.isPositive i)) →
        ((linkTarget K p J).problem x u (D.top.radial J)).IsRegular)
    (hdim : D.dimension = 1) (hDE : D.IsSame E)
    (htop : IsCapping J D.top top)
    (hC : ∀ i, bif D.isPositive i then IsCocapping J (D.chord i) (C true (D.chord i))
      else IsCapping J (D.chord i) (C false (D.chord i)))
    (hσ : (linkTarget K p J).HasSign D.puncture D.toFun (D.top.radial J)
      ((linkTarget K p J).symmetryFields D.puncture D.toFun) top
        (fun i => C (D.isPositive i) (D.chord i)) σ) :
    (linkTarget K p J).HasSign E.puncture E.toFun (E.top.radial J)
      ((linkTarget K p J).symmetryFields E.puncture E.toFun) top
        (fun i => C (E.isPositive i) (E.chord i)) σ := by
  refine hasSign_congr_isSame h.notMem (not_isCylinder hdim)
    (h.hasDiscSigns hJ hreg ?_ htop fun i => ?_) hDE hσ
  · rw [dimension] at hdim
    push_cast
    linarith
  · have := hC i
    cases hi : D.isPositive i <;> rw [hi] at this <;> exact this

/-- **Rigid discs that are the same up to symmetries have the same signs.** -/
theorem HasSign.of_isSame (h : HasMorseLinkChords K p) (hJ : IsAdmissible J)
    (hreg : ∀ {x u}, IsDisc (conormalCone K ∪ fibreCone p) J x u (D.top.cylinder false)
      (fun i => (D.chord i).cylinder (D.isPositive i)) →
        ((linkTarget K p J).problem x u (D.top.radial J)).IsRegular)
    (hdim : D.dimension = 1) (hDE : D.IsSame E) {cap cocap : LinkChord K p → EndOperator}
    (hσ : D.HasSign cap cocap σ) : E.HasSign cap cocap σ := by
  rw [hasSign_iff] at hσ ⊢
  obtain ⟨⟨h1, h2⟩, hσ⟩ := hσ
  have h3 := hasSign_of_isSame (C := fun b c => bif b then cocap c else cap c) h hJ hreg hdim hDE h1
    (fun i => ?_) hσ
  · obtain ⟨a, ha, b, c, hc, hn, htop, hi, hE⟩ := hDE
    have h4 : cap E.top = cap D.top := congrArg cap htop.symm
    rw [h4]
    refine ⟨⟨htop ▸ h1, fun i => ?_⟩, h3⟩
    obtain ⟨i, rfl⟩ : ∃ j, Fin.cast hn j = i := ⟨Fin.cast hn.symm i, rfl⟩
    rw [(hi i).1, (hi i).2.1]
    exact h2 i
  · have := h2 i
    cases hi : D.isPositive i
    exacts [this.1, (this.2 hi).1]

end LinkDisc

section Torus

variable {D E : ConeDisc K J} {cap : ∀ c : ReebChord K, FramedCapping J c} {σ : ℤˣ}

open Classical in
/-- The operators of the chords of a conormal torus, for chords of a link. -/
private def pureCap (cap : ∀ c : ReebChord K, FramedCapping J c) (E : EndOperator) (_ : Bool)
    (c : LinkChord K p) : EndOperator :=
  if h : c.IsPure then (cap (c.toReebChord h)).toEndOperator else E

private theorem pureCap_toLinkChord (E : EndOperator) (b : Bool) (c : ReebChord K) :
    pureCap cap E b (c.toLinkChord p) = (cap c).toEndOperator :=
  dif_pos c.isPure_toLinkChord

private theorem hasSign_iff_pureCap (hp : ∀ s, K 0 s ≠ p) (T : EndOperator) :
    D.HasFramedSign cap σ ↔ (linkTarget K p J).HasSign D.puncture D.toFun
      ((D.positive.toLinkChord p).radial J) ((linkTarget K p J).symmetryFields D.puncture D.toFun)
        (cap D.positive).toEndOperator
          (fun i => pureCap cap T false ((D.negative i).toLinkChord p)) σ := by
  simp only [pureCap_toLinkChord]
  exact hasSign_torusDisc hp (linkDisc (W := fun _ _ _ => True) D) σ

/-- **Rigid discs of a conormal torus that are the same up to symmetries have the same signs.** -/
theorem ConeDisc.HasFramedSign.of_isSame (hJ : IsStandardRegular K J) (hD : D.IsRigid)
    (hDE : D.IsSame E) (hσ : D.HasFramedSign cap σ) : E.HasFramedSign cap σ := by
  obtain ⟨p, hp⟩ := hJ.transverse.1.hasMorseChords.exists_hasMorseLinkChords
  have htop : D.positive = E.positive := by
    obtain ⟨a, ha, b, c, hc, hn, htop, -⟩ := hDE
    exact htop
  rw [hasSign_iff_pureCap hp.notMem (cap D.positive).toEndOperator] at hσ ⊢
  rw [show (cap E.positive).toEndOperator = (cap D.positive).toEndOperator from htop ▸ rfl]
  refine LinkDisc.hasSign_of_isSame (D := D.toLinkDisc p) (E := E.toLinkDisc p)
    (C := pureCap cap (cap D.positive).toEndOperator) hp hJ.admissible (fun {x u} hu => ?_) ?_
      (ConeDisc.isSame_toLinkDisc.2 hDE) (isCapping_toEndOperator hp.notMem _) (fun i => ?_) hσ
  · let t : (linkKind (J := J) (fun _ _ _ => True) (ReebChord.toLinkChord p) fun c =>
        (cap c).toEndOperator).Disc :=
      ⟨⟨D.arity, x, hu.strictMono, fun _ => false, u, D.positive.toLinkChord p,
        fun i => (D.negative i).toLinkChord p, .inl fun _ => rfl, hu.contDiffOn,
        hu.fibre_ne_zero, hu.holomorphic, hu.boundary, hu.asymptotic_top, hu.asymptotic,
        D.cylindrical⟩,
        (D.positive, D.negative), rfl, fun _ => ⟨rfl, rfl⟩⟩
    exact (isRegular_torusDisc hp.notMem t).1 (hJ.transverse.2 _)
  · have h1 : (D.toLinkDisc p).dimension = ((D.positive.toLinkChord p).degree : ℤ) +
      ∑ i, -(((D.negative i).toLinkChord p).degree : ℤ) := rfl
    rw [h1, Finset.sum_neg_distrib, ReebChord.degree_toLinkChord, hD]
    simp only [ReebChord.degree_toLinkChord]
    push_cast
    ring
  · have h1 (c : ReebChord K) : IsCapping J (c.toLinkChord p)
        (pureCap cap (cap D.positive).toEndOperator false (c.toLinkChord p)) := by
      rw [pureCap_toLinkChord]
      exact isCapping_toEndOperator hp.notMem _
    exact h1 (D.negative i)

end Torus

/-- **The sign of a class of discs** that enhanced data count. -/
theorem LinkChoices.exists_hasSign_iff (D : LinkChoices K) (E : LinkDisc K D.point D.acs)
    (hE : E.IsDifferentialShape ∨ E.IsProductShape) (hdim : E.dimension = 1) :
    ∃ σ : ℤˣ, ∀ E', E.IsSame E' → ∀ σ' : ℤˣ,
      E'.HasSign D.cap (insertedCocap D.cap D.cocap) σ' ↔ σ' = σ := by
  have h := D.isRegular
  have hd := h.nondegenerate.hasMorseLinkChords
  have hcap (E : LinkDisc K D.point D.acs) (hE : E.IsDifferentialShape ∨ E.IsProductShape) :
      E.HasCappingOperators D.cap (insertedCocap D.cap D.cocap) := by
    refine ⟨D.isCapping _, fun i => ⟨D.isCapping _, fun hi => ?_⟩⟩
    have h1 : (E.chord i).IsFromKnot := by
      obtain h1 | ⟨-, h0, h1, h2, h3⟩ := hE
      · exact absurd ((h1 i).symm.trans hi) (by simp)
      · obtain h4 | h4 := (Nat.le_sub_one_of_lt i.2).lt_or_eq
        · exact absurd ((h3 i h4).symm.trans hi) (by simp)
        · rwa [show i = ⟨E.arity - 1, Nat.sub_one_lt_of_lt h0⟩ from Fin.ext h4]
    rw [insertedCocap, dif_pos h1]
    exact D.isCocapping ⟨_, h1⟩
  obtain ⟨σ, hσ, -⟩ := E.existsUnique_hasSign hd (h.regular E hE) hdim (hcap E hE)
  refine ⟨σ, fun E' hEE' σ' => ?_⟩
  have h1 := hσ.of_isSame hd ⟨h.cylindrical, h.standard_at_infinity⟩
    (fun {x u} hu => h.regular ⟨E.arity, x, hu.strictMono, E.isPositive, u, E.top, E.chord,
      E.shape, hu.contDiffOn, hu.fibre_ne_zero, hu.holomorphic, hu.boundary, hu.asymptotic_top,
      hu.asymptotic, h.cylindrical⟩ hE) hdim hEE'
  refine ⟨fun h2 => ?_, fun h2 => h2 ▸ h1⟩
  obtain ⟨a, ha, b, c, hc, hn, htop, hi, -⟩ := hEE'
  obtain ⟨n, x, hx, s, u, t, ch, h3, h4, h5, h6, h7, h8, h9, h10⟩ := E'
  obtain rfl : E.arity = n := hn
  obtain rfl : E.top = t := htop
  obtain rfl : ch = E.chord := funext fun i => (hi i).1
  obtain rfl : s = E.isPositive := funext fun i => (hi i).2.1
  let E' : LinkDisc K D.point D.acs :=
    ⟨E.arity, x, hx, E.isPositive, u, E.top, E.chord, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact (E'.existsUnique_hasSign hd (h.regular E' hE) hdim (hcap E' hE)).unique h2 h1

end KnotContact

end
