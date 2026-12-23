/-
Signs of the discs that are counted.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.TorusDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.PositiveFraming
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TargetSigns

/-!
# Signs of discs

The linearised equation of a regular disc, oriented by independent solutions, has exactly one sign
for operators of its chords glued in at its punctures.  So rigid regular discs of a link, of a
conormal torus and of a cobordism have exactly one sign.

## Main results

* `KnotContact.IsDisc.existsUnique_hasSign`, `KnotContact.Cobordism.existsUnique_hasSign`: discs
  oriented by independent solutions.
* `KnotContact.LinkDisc.existsUnique_hasSign`, `KnotContact.Cobordism.Disc.existsUnique_hasSign`,
  `KnotContact.ConeDisc.existsUnique_hasFramedSign`: rigid regular discs.
-/

open scoped ContDiff

noncomputable section

namespace KnotContact

variable {k n : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {v : Fin n → ℂ → Vec} {top : EndOperator}
  {E : Fin k → EndOperator}

section Disc

variable {K : SpaceKnot} {p : Space} {T : FramedTarget} {L : Set Phase} {a : LinkChord K p}
  {b : Fin k → LinkChord K p} {s : Fin k → Bool}

/-- The operators at the punctures of a disc on a link. -/
theorem HasMorseLinkChords.isCap (h : HasMorseLinkChords K p)
    {J : Phase → Phase →L[ℝ] Phase} {b : LinkChord K p} {s : Bool} {E : EndOperator}
    (hE : bif s then IsCocapping J b E else IsCapping J b E) :
    E.IsCap (b.radial J) ∧ (E.index : ℤ) = 2 - if s then (b.degree : ℤ) else -b.degree := by
  cases s
  · exact ⟨IsCapping.isCap h hE, by simp [hE.1, LinkChord.capIndex, add_comm]⟩
  · refine ⟨IsCocapping.isCap h hE, ?_⟩
    rw [hE.2.1, LinkChord.cocapIndex, Nat.cast_sub hE.1]
    rfl

/-- The indices of the operators of a disc on a link. -/
theorem HasMorseLinkChords.index_eq (h : HasMorseLinkChords K p)
    {J : Phase → Phase →L[ℝ] Phase}
    (hn : (n : ℤ) = a.degree + 2 + ∑ i, if s i then ((b i).degree : ℤ) else -(b i).degree)
    (htop : IsCapping J a top)
    (hE : ∀ i, bif s i then IsCocapping J (b i) (E i) else IsCapping J (b i) (E i)) :
    n + ∑ i, (E i).index = k * 2 + top.index := by
  zify
  simp only [fun i => (h.isCap (hE i)).2, Finset.sum_sub_distrib, hn, htop.1, LinkChord.capIndex]
  simp
  ring

/-- The linearised equation of a disc on a link and the operators of its chords. -/
private theorem IsDisc.signData (hT : T.frame = complexFrame T.acs)
    (hL : L ⊆ conormalCone K ∪ fibreCone p) (hb : ∀ y ∈ L, T.boundary y = linkFrame K p y)
    (h : HasMorseLinkChords K p)
    (hu : IsDisc L T.acs x u (a.cylinder false) fun i => (b i).cylinder (s i))
    (hn : (n : ℤ) = a.degree + 2 + ∑ i, if s i then ((b i).degree : ℤ) else -(b i).degree)
    (htop : IsCapping T.acs a top)
    (hE : ∀ i, bif s i then IsCocapping T.acs (b i) (E i) else IsCapping T.acs (b i) (E i)) :
    (∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x)) ∧
      (T.problem x u (a.radial T.acs)).HasIndex n ∧ (∀ i, (E i).IsCap ((b i).radial T.acs)) ∧
        n + ∑ i, (E i).index = k * 2 + top.index := by
  have hJ : IsCylindrical T.acs := htop.2.1.1
  exact ⟨hu.contDiffOn_endVariation ((isComplex_linkTarget (K := K) (p := p) hJ).congr rfl hT),
    hn ▸ hu.hasIndex hT hJ hL hb h, fun i => (h.isCap (hE i)).1, h.index_eq hn htop hE⟩

/-- Independent solutions, as many as the index, are positive for some framing. -/
private theorem IsDisc.exists_isPositiveFraming (hT : T.frame = complexFrame T.acs)
    (hJ : IsCylindrical T.acs)
    (hu : IsDisc L T.acs x u (a.cylinder false) fun i => (b i).cylinder (s i))
    (he : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x))
    (hn : (T.problem x u (a.radial T.acs)).HasIndex n)
    (hreg : (T.problem x u (a.radial T.acs)).IsRegular)
    (hv : ∀ i, T.IsSolution x u (a.radial T.acs) (v i)) (hli : LinearIndependent ℝ v) :
    ∃ Q, T.IsPositiveFraming x u (a.radial T.acs) v Q := by
  have hx := hu.strictMono.injective
  exact FramedTarget.exists_isPositiveFraming hn hreg he (setOf_cutoffRadius_lt_im hx)
    (fun z hz => cutoffRadius_lt_norm_sub _ hz) (fun ξ hξ c hc h0 => hu.eq_zero_of_eqOn hT hJ
      (isOpen_lt continuous_const Complex.continuous_im) (nonempty_cutoffRadius_lt_im hx)
      (fun z hz => cutoffRadius_lt_norm_sub _ hz) hξ hc fun z hz => h0 z hz.1) hv hli

/-- **Discs on a link have exactly one sign**, oriented by independent solutions. -/
theorem IsDisc.existsUnique_hasSign (hT : T.frame = complexFrame T.acs)
    (hL : L ⊆ conormalCone K ∪ fibreCone p) (hb : ∀ y ∈ L, T.boundary y = linkFrame K p y)
    (h : HasMorseLinkChords K p)
    (hu : IsDisc L T.acs x u (a.cylinder false) fun i => (b i).cylinder (s i))
    (hreg : (T.problem x u (a.radial T.acs)).IsRegular)
    (hn : (n : ℤ) = a.degree + 2 + ∑ i, if s i then ((b i).degree : ℤ) else -(b i).degree)
    (htop : IsCapping T.acs a top)
    (hE : ∀ i, bif s i then IsCocapping T.acs (b i) (E i) else IsCapping T.acs (b i) (E i))
    (hv : ∀ i, T.IsSolution x u (a.radial T.acs) (v i)) (hli : LinearIndependent ℝ v) :
    ∃! σ : ℤˣ, T.HasSign x u (a.radial T.acs) v top E σ := by
  obtain ⟨he, hind, hcap, hsum⟩ := hu.signData hT hL hb h hn htop hE
  exact FramedTarget.existsUnique_hasSign he hind (htop.isCap h) hcap
    (hu.hasEnds hT hL hb h htop hE) hsum hv
      (hu.exists_isPositiveFraming hT htop.2.1.1 he hind hreg hv hli)

/-- **Change of the solutions** for discs on a link. -/
theorem IsDisc.hasSign_of_det (hT : T.frame = complexFrame T.acs)
    (hL : L ⊆ conormalCone K ∪ fibreCone p) (hb : ∀ y ∈ L, T.boundary y = linkFrame K p y)
    (h : HasMorseLinkChords K p)
    (hu : IsDisc L T.acs x u (a.cylinder false) fun i => (b i).cylinder (s i))
    (hn : (n : ℤ) = a.degree + 2 + ∑ i, if s i then ((b i).degree : ℤ) else -(b i).degree)
    (htop : IsCapping T.acs a top)
    (hE : ∀ i, bif s i then IsCocapping T.acs (b i) (E i) else IsCapping T.acs (b i) (E i))
    (hv : ∀ i, T.IsSolution x u (a.radial T.acs) (v i)) {σ τ : ℤˣ}
    (hσ : T.HasSign x u (a.radial T.acs) v top E σ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : 0 < ((τ : ℤ) : ℝ) * A.det) :
    T.HasSign x u (a.radial T.acs) (fun i => ∑ j, A i j • v j) top E (τ * σ) := by
  obtain ⟨he, hind, hcap, -⟩ := hu.signData hT hL hb h hn htop hE
  exact hσ.of_det he hind (htop.isCap h) hcap (hu.hasEnds hT hL hb h htop hE) hv hA

variable {J : Phase → Phase →L[ℝ] Phase}

/-- **Rigid regular discs on a link have exactly one sign** for any operators of their chords. -/
theorem LinkDisc.existsUnique_hasSign_target (D : LinkDisc K p J)
    (h : HasMorseLinkChords K p) (hreg : D.IsRegular) (hdim : D.dimension = 1)
    {E : Fin D.arity → EndOperator} (htop : IsCapping J D.top top)
    (hE : ∀ i, bif D.isPositive i then IsCocapping J (D.chord i) (E i)
      else IsCapping J (D.chord i) (E i)) :
    ∃! σ : ℤˣ, (linkTarget K p J).HasSign D.puncture D.toFun (D.top.radial J)
      ((linkTarget K p J).symmetryFields D.puncture D.toFun) top E σ := by
  refine D.isDisc.existsUnique_hasSign (T := linkTarget K p J) rfl subset_rfl (fun _ _ => rfl) h
    hreg ?_ htop hE (D.isSolution_symmetryFields h.notMem)
      (D.linearIndependent_symmetryFields fun ⟨h1, h2⟩ => ?_)
  · rw [LinkDisc.dimension] at hdim
    push_cast
    linarith
  · have h3 : ∑ i, (if D.isPositive i then ((D.chord i).degree : ℤ) else -(D.chord i).degree) =
        -D.top.degree := by
      simp [h2, h1]
    rw [LinkDisc.dimension, h3, add_neg_cancel] at hdim
    exact zero_ne_one hdim

/-- **Rigid regular discs on a link have exactly one sign.** -/
theorem LinkDisc.existsUnique_hasSign (D : LinkDisc K p J) (h : HasMorseLinkChords K p)
    (hreg : D.IsRegular) (hdim : D.dimension = 1) {cap cocap : LinkChord K p → EndOperator}
    (hcap : D.HasCappingOperators cap cocap) : ∃! σ : ℤˣ, D.HasSign cap cocap σ := by
  simp only [hasSign_iff, hcap, true_and]
  refine D.existsUnique_hasSign_target h hreg hdim hcap.1 fun i => ?_
  rw [insertedAt]
  cases hi : D.isPositive i
  · exact (hcap.2 i).1
  · exact ((hcap.2 i).2 hi).1

/-- **Rigid regular discs on a conormal torus have exactly one sign.** -/
theorem ConeDisc.existsUnique_hasFramedSign (D : ConeDisc K J) (h : HasMorseChords K)
    (hreg : D.IsRegular) (hrig : D.IsRigid) (cap : ∀ c, FramedCapping J c) :
    ∃! σ : ℤˣ, D.HasFramedSign cap σ := by
  obtain ⟨p, hp⟩ := h.exists_hasMorseLinkChords
  let t : (linkKind (fun _ _ _ => True) (ReebChord.toLinkChord p) fun c =>
    (cap c).toEndOperator).Disc := linkDisc D
  refine (existsUnique_congr (hasSign_torusDisc hp.notMem t)).2
    (t.1.existsUnique_hasSign_target hp ((isRegular_torusDisc hp.notMem t).1 hreg) ?_
      (isCapping_toEndOperator hp.notMem _) fun i => isCapping_toEndOperator hp.notMem _)
  have h1 : t.1.dimension = ((D.positive.toLinkChord p).degree : ℤ) +
    ∑ i, -(((D.negative i).toLinkChord p).degree : ℤ) := rfl
  rw [h1, Finset.sum_neg_distrib, ReebChord.degree_toLinkChord, hrig]
  simp only [ReebChord.degree_toLinkChord]
  push_cast
  ring

end Disc

section Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) {a : LinkChord K₁ p₁}
  {b : Fin k → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁}

/-- The operators at the punctures of a disc of a cobordism. -/
theorem Cobordism.isCap_elim (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) {b : LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁}
    {E : EndOperator} (hE : b.elim (fun c => IsCapping J₀ c E) fun c => IsCocapping J₁ c E) :
    E.IsCap (b.elim (fun c => c.radial J₀) fun c => c.radial J₁) ∧
      (E.index : ℤ) = 2 - b.elim (fun c => -(c.degree : ℤ)) fun c => (c.degree : ℤ) := by
  rcases b with c | c
  · exact h₀.isCap (s := false) hE
  · exact h₁.isCap (s := true) hE

/-- The indices of the operators of a disc of a cobordism. -/
theorem Cobordism.index_eq (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁)
    (hn : (n : ℤ) = a.degree + 2 +
      ∑ i, (b i).elim (fun c => -(c.degree : ℤ)) fun c => (c.degree : ℤ))
    (htop : IsCapping J₁ a top)
    (hE : ∀ i, (b i).elim (fun c => IsCapping J₀ c (E i)) fun c => IsCocapping J₁ c (E i)) :
    n + ∑ i, (E i).index = k * 2 + top.index := by
  zify
  simp only [fun i => (Cobordism.isCap_elim h₀ h₁ (hE i)).2, Finset.sum_sub_distrib, hn, htop.1,
    LinkChord.capIndex]
  simp
  ring

/-- The linearised equation of a disc of a cobordism and the operators of its chords. -/
private theorem Cobordism.signData (hC : C.IsShort) (hJ₀ : IsCylindrical J₀)
    (h₀ : HasMorseLinkChords K₀ p₀) (h₁ : HasMorseLinkChords K₁ p₁)
    (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
      fun i => C.endCylinder (b i))
    (hn : (n : ℤ) = a.degree + 2 +
      ∑ i, (b i).elim (fun c => -(c.degree : ℤ)) fun c => (c.degree : ℤ))
    (htop : IsCapping J₁ a top)
    (hE : ∀ i, (b i).elim (fun c => IsCapping J₀ c (E i)) fun c => IsCocapping J₁ c (E i)) :
    (∀ j, ContDiffOn ℝ ∞ (C.target.endVariation x u j) (puncturedHalf x)) ∧
      (C.target.problem x u (a.radial J₁)).HasIndex n ∧
      (∀ i, (E i).IsCap ((b i).elim (fun c => c.radial J₀) fun c => c.radial J₁)) ∧
        n + ∑ i, (E i).index = k * 2 + top.index := by
  exact ⟨hu.contDiffOn_endVariation (C.isComplex_target hC),
    hn ▸ Disc.hasIndex ⟨k, x, u, a, b, hu⟩ hC hJ₀ htop.2.1.1 h₀ h₁,
    fun i => (Cobordism.isCap_elim h₀ h₁ (hE i)).1, Cobordism.index_eq h₀ h₁ hn htop hE⟩

/-- **Discs of a cobordism have exactly one sign**, oriented by independent solutions. -/
theorem Cobordism.existsUnique_hasSign (hC : C.IsShort) (hJ₀ : IsCylindrical J₀)
    (h₀ : HasMorseLinkChords K₀ p₀) (h₁ : HasMorseLinkChords K₁ p₁)
    (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
      fun i => C.endCylinder (b i))
    (hreg : (C.target.problem x u (a.radial J₁)).IsRegular)
    (hn : (n : ℤ) = a.degree + 2 +
      ∑ i, (b i).elim (fun c => -(c.degree : ℤ)) fun c => (c.degree : ℤ))
    (htop : IsCapping J₁ a top)
    (hE : ∀ i, (b i).elim (fun c => IsCapping J₀ c (E i)) fun c => IsCocapping J₁ c (E i))
    (hv : ∀ i, C.target.IsSolution x u (a.radial J₁) (v i)) (hli : LinearIndependent ℝ v) :
    ∃! σ : ℤˣ, C.target.HasSign x u (a.radial J₁) v top E σ := by
  obtain ⟨he, hind, hcap, hsum⟩ := C.signData hC hJ₀ h₀ h₁ hu hn htop hE
  exact FramedTarget.existsUnique_hasSign he hind (htop.isCap h₁) hcap
    (C.hasEnds hC h₀ h₁ hu htop hE) hsum hv (Disc.exists_isPositiveFraming ⟨k, x, u, a, b, hu⟩
      hC hJ₀ htop.2.1.1 hreg hind hv hli)

/-- **Change of the solutions** for discs of a cobordism. -/
theorem Cobordism.hasSign_of_det (hC : C.IsShort) (hJ₀ : IsCylindrical J₀)
    (h₀ : HasMorseLinkChords K₀ p₀) (h₁ : HasMorseLinkChords K₁ p₁)
    (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
      fun i => C.endCylinder (b i))
    (hn : (n : ℤ) = a.degree + 2 +
      ∑ i, (b i).elim (fun c => -(c.degree : ℤ)) fun c => (c.degree : ℤ))
    (htop : IsCapping J₁ a top)
    (hE : ∀ i, (b i).elim (fun c => IsCapping J₀ c (E i)) fun c => IsCocapping J₁ c (E i))
    (hv : ∀ i, C.target.IsSolution x u (a.radial J₁) (v i)) {σ τ : ℤˣ}
    (hσ : C.target.HasSign x u (a.radial J₁) v top E σ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : 0 < ((τ : ℤ) : ℝ) * A.det) :
    C.target.HasSign x u (a.radial J₁) (fun i => ∑ j, A i j • v j) top E (τ * σ) := by
  obtain ⟨he, hind, hcap, -⟩ := C.signData hC hJ₀ h₀ h₁ hu hn htop hE
  exact hσ.of_det he hind (htop.isCap h₁) hcap (C.hasEnds hC h₀ h₁ hu htop hE) hv hA

variable {C}

/-- **Rigid regular discs of a cobordism have exactly one sign.** -/
theorem Cobordism.Disc.existsUnique_hasSign (D : C.Disc) (hC : C.IsShort)
    (hJ₀ : IsCylindrical J₀) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) (hreg : D.problem.IsRegular)
    (hdim : (D.top.degree : ℤ) +
      ∑ i, (D.chord i).elim (fun c => -(c.degree : ℤ)) (fun c => (c.degree : ℤ)) = 0)
    {E : Fin D.arity → EndOperator} (htop : IsCapping J₁ D.top top)
    (hE : ∀ i, (D.chord i).elim (fun c => IsCapping J₀ c (E i)) fun c => IsCocapping J₁ c (E i)) :
    ∃! σ : ℤˣ, D.HasSign top E σ := by
  obtain ⟨h1, h2⟩ := D.isSolution_symmetryFields hC hJ₀ htop.2.1.1 h₀.notMem
  refine C.existsUnique_hasSign hC hJ₀ h₀ h₁ D.isDisc hreg ?_ htop hE h1 h2
  push_cast
  linarith

end Cobordism

end KnotContact

end
