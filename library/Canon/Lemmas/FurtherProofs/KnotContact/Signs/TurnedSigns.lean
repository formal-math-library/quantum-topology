/-
The signs of rigid discs of links and of cobordisms, turned about.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CoherentNecks
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedTargets

/-!
# Signs of rigid discs turned about

A rigid disc that is turned about has its first puncture at infinity, with a cocapping operator, and
a cocapping operator is glued in at the old infinity.  If these operators are coherent with those of
the disc, its sign follows from that of the disc.

## Main results

* `KnotContact.IsDisc.hasSign_turn`: discs of a link.
* `KnotContact.Cobordism.hasSign_turn`: discs of a cobordism.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open LinkCoordinates (turnedPoint)

variable {k : ℕ} {x : Fin (k + 1) → ℝ} {u : ℂ → Phase} {top top' C' : EndOperator}
  {E : Fin (k + 1) → EndOperator} {σ : ℤˣ}

/-- **The sign of a rigid disc of a link, turned about.** -/
theorem IsDisc.hasSign_turn {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    {a : LinkChord K p} {c : Fin (k + 1) → LinkChord K p}
    (hu : IsDisc (conormalCone K ∪ fibreCone p) J x u (a.cylinder false)
      fun i => (c i).cylinder false)
    (hJ : IsAdmissible J) (h : HasMorseLinkChords K p)
    (hreg : ((linkTarget K p J).problem x u (a.radial J)).IsRegular)
    (hdeg : a.degree = ∑ i, (c i).degree + 1) (htop : IsCapping J a top)
    (hE : ∀ i, IsCapping J (c i) (E i)) (hC' : IsCocapping J a C')
    (htop' : IsCocapping J (c 0) top') (hc : AreCoherent J a top C')
    (hc₀ : AreCoherent J (c 0) (E 0) top')
    (hσ : (linkTarget K p J).HasSign x u (a.radial J) ((linkTarget K p J).symmetries x u 3) top E
      σ) :
    (linkTarget K p J).HasSign (turnedPoint x) (fun z => u (x 0 - z⁻¹)) ((c 0).radial J)
      ((linkTarget K p J).symmetries (turnedPoint x) (fun z => u (x 0 - z⁻¹)) 3) top'
      (Fin.snoc (α := fun _ => EndOperator) (fun i => E i.succ) C') (-(-1) ^ (c 0).degree * σ) := by
  obtain ⟨D, hD, -, -, hDi, hD0, hDτ, hDσ⟩ := hc₀.exists_raised h (hE 0) htop'
  have hp := h.notMem
  have hF := isTame_linkTarget hJ.1 hp
  have hv := hu.turn_cylinder hJ.1.apply_apply
  have he := hu.hasInvariantEnds (T := linkTarget K p J) (b := fun _ => false) rfl hJ.1 subset_rfl
    (fun _ _ => rfl) hp
  have he' := hv.hasInvariantEnds (T := linkTarget K p J) rfl hJ.1 subset_rfl (fun _ _ => rfl) hp
  have hP : ((linkTarget K p J).problem x u (a.radial J)).HasIndex 3 := by
    have h1 := hu.hasIndex (T := linkTarget K p J) (b := fun _ => false) rfl hJ.1 subset_rfl
      (fun _ _ => rfl) h
    have h2 : (a.degree + 2 + ∑ i, if false then ((c i).degree : ℤ) else -(c i).degree : ℤ) =
        3 := by
      simp only [hdeg, Bool.false_eq_true, if_false, Finset.sum_neg_distrib]
      push_cast
      ring
    exact h2 ▸ h1
  have hcap (i) := (hE i).isCap h
  have hends := hu.hasEnds (T := linkTarget K p J) (s := fun _ => false) rfl subset_rfl
    (fun _ _ => rfl) h htop hE
  have hupd {Q : Fin 3 → (ℂ → Vec) → ℝ} (hQ : (linkTarget K p J).IsPositiveFraming x u (a.radial J)
      ((linkTarget K p J).symmetries x u 3) Q) :=
    hDσ (P := (linkTarget K p J).problem x u (a.radial J)) hP (htop.isCap h) hcap hends hQ.2.1 rfl
      (hσ.2 Q hQ)
  obtain ⟨R, hR⟩ := htop.exists_isOpposite hC'
  obtain ⟨Q, hQ⟩ := hσ.1
  have key := FramedTarget.HasSign.turn (E := Function.update E 0 D) (s := fun i => (c i).radial J)
    (.inr rfl) (fun _ => hJ.1) ⟨⟨Q, hQ⟩, fun Q hQ => (hupd hQ).2⟩ hu hF.toIsComplex he ?_ hv ?_ hP
    (hu.hasIndex_turn_of_isTame hF hv he' ((c 0).radial_ne_zero hJ.1) hP)
    ((hu.isRegular_turn_iff (T := linkTarget K p J) (b₀ := false) (b := fun _ => false) rfl hJ.1
      subset_rfl (fun _ _ => rfl) hp).2 hreg) (hupd hQ).1 ?_ (htop.isCap h) (hC'.isCap h) ?_
    (htop'.isCap h) ?_ ?_ hR (hc.eventually_hasGluedSign h htop hC') ?_ ?_ hC'.2.2.2.2
    (a.radial_ne_zero hJ.1) ((c 0).radial_ne_zero hJ.1)
  · simp only [Function.update_of_ne (Fin.succ_ne_zero _), Function.update_self, hDi, (hE 0).1]
      at key
    convert key using 1
    rw [neg_mul]
    congr 2
    refine neg_one_pow_congr ?_
    simp [LinkChord.capIndex, Nat.even_mul, Nat.even_add, show ¬Even 3 by decide]
  · rintro (_ | i)
    · simp [LinkChord.growth, LinkChord.length_pos, Real.pi_pos]
    · simp [LinkChord.growth, LinkChord.length_pos, Real.pi_pos]
  · refine (congrArg (FramedTarget.HasInvariantEnds (linkTarget K p J) _ _ _ _ _) ?_).mpr he'
    funext e
    cases e with
    | none => simp [turnedSpeeds, LinkChord.growth]
    | some i => induction i using Fin.lastCases <;> simp [turnedSpeeds, LinkChord.growth]
  · simp only [Function.update_of_ne (Fin.succ_ne_zero _)]
    refine hv.hasEnds (T := linkTarget K p J) rfl subset_rfl (fun _ _ => rfl) h htop'
      (Fin.lastCases ?_ fun i => ?_)
    · simp only [Fin.snoc_last]
      exact hC'
    · simp only [Fin.snoc_castSucc]
      exact hE i.succ
  · intro i
    obtain rfl | hi := eq_or_ne i 0
    · simpa using hD
    · simpa [hi] using hcap i
  · simp only [Function.update_of_ne (Fin.succ_ne_zero _), (hE _).1, hC'.2.1, htop'.2.1,
      LinkChord.capIndex, LinkChord.cocapIndex, Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ] at hdeg
    have h1 := hC'.1
    have h2 := htop'.1
    simp
    omega
  · simpa [hDi] using (hE 0).index_add htop'
  · simpa [hDi] using hDτ
  · rw [Function.update_self]
    exact hD0

/-- **The sign of a rigid disc of a cobordism, turned about.** -/
theorem Cobordism.hasSign_turn {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (hC : C.IsShort)
    {a : LinkChord K₁ p₁} {c : Fin (k + 1) → LinkChord K₀ p₀}
    (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
      fun i => (c i).cylinder false)
    (hJ₀ : IsAdmissible J₀) (hJ₁ : IsAdmissible J₁) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) (hreg : (C.target.problem x u (a.radial J₁)).IsRegular)
    (hdeg : a.degree = ∑ i, (c i).degree) (htop : IsCapping J₁ a top)
    (hE : ∀ i, IsCapping J₀ (c i) (E i)) (hC' : IsCocapping J₁ a C')
    (htop' : IsCocapping J₀ (c 0) top') (hc : AreCoherent J₁ a top C')
    (hc₀ : AreCoherent J₀ (c 0) (E 0) top')
    (hσ : C.target.HasSign x u (a.radial J₁) (C.target.symmetries x u 2) top E σ) :
    C.target.HasSign (turnedPoint x) (fun z => u (x 0 - z⁻¹)) ((c 0).radial J₀)
      (C.target.symmetries (turnedPoint x) (fun z => u (x 0 - z⁻¹)) 2) top'
      (Fin.snoc (α := fun _ => EndOperator) (fun i => E i.succ) C') (-σ) := by
  obtain ⟨D, hD, -, -, hDi, hD0, hDτ, hDσ⟩ := hc₀.exists_raised h₀ (hE 0) htop'
  have hu' : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
    fun i => C.endCylinder (.inl (c i)) := hu
  let D' : C.Disc := ⟨k + 1, x, u, a, fun i => .inl (c i), hu'⟩
  have hP : (C.target.problem x u (a.radial J₁)).HasIndex 2 := by
    have h1 : (C.target.problem x u (a.radial J₁)).HasIndex _ := D'.hasIndex hC hJ₀.1 hJ₁.1 h₀ h₁
    simpa [D', hdeg] using h1
  have hcap (i) := (hE i).isCap h₀
  have hends := C.hasEnds hC h₀ h₁ hu' htop hE
  have hupd {Q : Fin 2 → (ℂ → Vec) → ℝ} (hQ : C.target.IsPositiveFraming x u (a.radial J₁)
      (C.target.symmetries x u 2) Q) :=
    hDσ (P := C.target.problem x u (a.radial J₁)) hP (htop.isCap h₁) hcap hends hQ.2.1 rfl
      (hσ.2 Q hQ)
  obtain ⟨R, hR⟩ := htop.exists_isOpposite hC'
  obtain ⟨Q, hQ⟩ := hσ.1
  have hP' := hasIndex_turn hC hJ₀.1 hJ₁.1 hu' rfl h₀ h₁
  have key := FramedTarget.HasSign.turn (T := C.target) (E := Function.update E 0 D)
    (s := fun i => (c i).radial J₀) (.inl rfl) (fun h => by simp at h)
    ⟨⟨Q, hQ⟩, fun Q hQ => (hupd hQ).2⟩ hu' (C.isComplex_target hC)
    (D'.hasInvariantEnds hC hJ₀.1 hJ₁.1 h₀.notMem) ?_ (isDisc_turn hu')
    (hasInvariantEnds_turn hC hJ₀.1 hJ₁.1 hu' rfl h₀.notMem) hP ?_
    ((isRegular_turn_iff hC hJ₀.1 hJ₁.1 hu' rfl h₀.notMem).2 hreg) (hupd hQ).1 ?_ (htop.isCap h₁)
    (hC'.isCap h₁) ?_ (htop'.isCap h₀) ?_ ?_ hR (hc.eventually_hasGluedSign h₁ htop hC') ?_ ?_
    hC'.2.2.2.2 (a.radial_ne_zero hJ₁.1) ((c 0).radial_ne_zero hJ₀.1)
  · simp only [Function.update_of_ne (Fin.succ_ne_zero _), Function.update_self] at key
    rwa [pow_mul, neg_one_sq, one_pow, one_mul] at key
  · rintro (_ | i) <;> simp [D', LinkChord.growth, LinkChord.length_pos, Real.pi_pos]
  · simpa [hdeg] using hP'
  · simp only [Function.update_of_ne (Fin.succ_ne_zero _)]
    exact hasEnds_turn_disc hC hu' h₀ h₁ htop' (fun i => by simpa using hE i.succ)
      (by simpa using hC')
  · intro i
    obtain rfl | hi := eq_or_ne i 0
    · simpa using hD
    · simpa [hi] using hcap i
  · simp only [Function.update_of_ne (Fin.succ_ne_zero _), (hE _).1, hC'.2.1, htop'.2.1,
      LinkChord.capIndex, LinkChord.cocapIndex, Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ] at hdeg
    have h1 := hC'.1
    have h2 := htop'.1
    simp
    omega
  · simpa [hDi] using (hE 0).index_add htop'
  · simpa [hDi] using hDτ
  · rw [Function.update_self]
    exact hD0

end KnotContact

end
