import Canon.Lemmas.LinkHomotopy.Colouring.Detect
import Canon.Lemmas.LinkHomotopy.KernelSurjective
import Canon.Lemmas.LinkHomotopy.Plane.Deletion
import Canon.Lemmas.LinkHomotopy.Plane.InteriorArcs

/-!
# Straight strings cannot be adjoined to classes

Two string links with a straight string may differ, up to link homotopy, although they agree once
that string is deleted: another string can turn around it.  So adjoining a straight string to the
representatives that avoid it is no map between classes of string links, and the representatives
must be kept off an arc from the string to the circle.

## Main results

* `LinkHomotopy.exists_ne_one_sublinkHom_eq_one`: a nontrivial class that each of two deletions
  makes trivial.
* `LinkHomotopy.not_exists_adjoin_isStraight`: adjoining a straight string is not well defined.
-/

open Set Metric unitInterval DiscStringLink

noncomputable section

namespace LinkHomotopy

/-- Paths with the values of homotopic paths are homotopic. -/
theorem _root_.Path.HomotopicIn.of_forall_eq {X : Type*} [TopologicalSpace X] {S : Set X}
    {a b a' b' : X} {q r : Path a b} {q' r' : Path a' b'} (h : q'.HomotopicIn S r')
    (hq : ∀ t, q t = q' t) (hr : ∀ t, r t = r' t) : q.HomotopicIn S r :=
  ⟨fun t => hq t ▸ h.mem_left t, fun t => hr t ▸ h.mem_right t,
    Path.Homotopic.of_forall_eq (p' := q'.subtypeMk h.mem_left) (q' := r'.subtypeMk h.mem_right)
      (fun t => Subtype.ext (hq t)) (fun t => Subtype.ext (hr t)) h.2.2⟩

/-- Some nontrivial class becomes trivial when the last string is deleted, and also when the
`j`-th string is deleted. -/
theorem exists_ne_one_sublinkHom_eq_one {n : ℕ} (p : Fin (n + 1) ↪ openDisc) (j : Fin n) :
    ∃ x : HomotopyClass p, x ≠ 1 ∧ HomotopyClass.sublinkHom (Fin.last n).succAboveEmb x = 1 ∧
      HomotopyClass.sublinkHom j.castSucc.succAboveEmb x = 1 := by
  rcases n with _ | m
  · exact j.elim0
  have hlast : ∀ i : Fin (m + 1), p i.castSucc ≠ p (Fin.last (m + 1)) := fun i =>
    p.injective.ne (Fin.castSucc_lt_last i).ne
  have hb : (p (Fin.last (m + 1)) : ℂ) ∈ puncturedDisc fun j : Fin (m + 1) => (p j.castSucc : ℂ) :=
    ⟨mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 (p (Fin.last (m + 1))).2).le,
      fun ⟨i, hi⟩ => hlast i (Subtype.ext hi)⟩
  obtain ⟨a, ha⟩ := Plane.exists_isArcSystem (p := fun j : Fin (m + 1) => (p j.castSucc : ℂ))
    (b := p (Fin.last (m + 1)))
    (fun i k h => Fin.castSucc_injective _ (p.injective (Subtype.ext h)))
    (fun i => mem_ball_zero_iff.1 (p i.castSucc).2) (mem_ball_zero_iff.1 (p (Fin.last (m + 1))).2)
    fun i h => hlast i (Subtype.ext h)
  obtain ⟨e, he⟩ := Plane.exists_isMeridianHom (bs := ⟨_, hb⟩) ha
  choose τ hτ using Plane.exists_isMeridianAt ha
  have hej := (Plane.isMeridianHom_iff (p := fun i : Fin (m + 1) => (p i.castSucc : ℂ))
    (bs := ⟨_, hb⟩) ha hτ).1 he
  let l := Plane.meridianPath (a j) (p j.castSucc) (τ j) (ha.2.1 j).1
  obtain ⟨L, hL, -, l', hl', h⟩ := exists_discStringLink_of_loop (Fin.last (m + 1)) l fun t => by
    rw [image_compl_last]
    exact (hτ j).mem ha t
  have hL' : ∀ i : Fin (m + 1), L.IsStraight i.castSucc := fun i => hL _ (Fin.castSucc_ne_last i)
  refine ⟨.mk L, fun hx => ?_, sublinkHom_mk_of_isStraight hL', ?_⟩
  · have hl : l'.HomotopicIn (puncturedDisc fun i : Fin (m + 1) => (p i.castSucc : ℂ)) l :=
      h.mono (image_compl_last p ▸ subset_rfl)
    have hw : IsLastStringClass L (e (FreeGroup.of j)) :=
      ⟨hL', l'.subtypeMk hl.mem_left, hl',
        (hej j).trans (Plane.loopClass_eq (p := fun i : Fin (m + 1) => (p i.castSucc : ℂ))
          (bs := ⟨_, hb⟩) hl).symm⟩
    let φ : ReducedFreeGroup (Fin (m + 1)) →* Multiplicative ℤ :=
      ReducedFreeGroup.lift (fun _ => Multiplicative.ofAdd 1) fun _ _ => Commute.all _ _
    have h1 := mk_eq_of_linkHomotopic ha he hL' (L' := DiscStringLink.trivial p)
      (fun _ _ => rfl) hw (w' := 1) ⟨fun _ _ => rfl, Path.refl _, fun t => rfl, map_one e⟩ hx
    have h2 : φ (ReducedFreeGroup.mk _ (FreeGroup.of j)) = Multiplicative.ofAdd 1 :=
      FreeGroup.lift_apply_of
    exact one_ne_zero (α := ℤ) (h2.symm.trans ((congrArg φ h1).trans
      ((congrArg φ (map_one _)).trans (map_one φ))))
  · rw [HomotopyClass.sublinkHom_mk, HomotopyClass.one_def]
    refine HomotopyClass.mk_eq_mk_iff.2 (Config.homotopic_ofDisc_iff.1 ?_)
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Fin.castSucc_lt_last j).ne'
    have hne : ∀ k, k ≠ i → j.castSucc.succAbove k ≠ Fin.last (m + 1) := fun k hk e =>
      hk (Fin.succAbove_right_injective (e.trans hi.symm))
    refine Config.homotopic_of_horizontal (i := i)
      (fun k k' e => (j.castSucc.succAboveEmb.trans p).injective (Subtype.ext e))
      (fun k hk t => hL _ (hne k hk) t) (fun k _ t => rfl) ?_
    have hsub : ∀ {A B : Set ℂ}, A ⊆ B → closedBall (0 : ℂ) 1 \ B ⊆ closedBall 0 1 \ A :=
      fun h => sdiff_subset_sdiff_right h
    have h' := (h.mono (hsub (A := centres (j.castSucc.succAboveEmb.trans p) '' {i}ᶜ) (by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨_, hne k hk, rfl⟩))).trans (((hτ j).homotopicIn_refl ha).mono (hsub (by
      rintro _ ⟨k, hk, rfl⟩
      obtain ⟨k', hk'⟩ := Fin.exists_castSucc_eq.2 (hne k hk)
      obtain ⟨k'', rfl⟩ := Fin.exists_succAbove_eq (x := k') (y := j) fun e =>
        Fin.succAbove_ne j.castSucc k (hk'.symm.trans (congrArg _ e))
      exact ⟨k'', congrArg (fun k => (p k : ℂ)) hk'⟩)))
    refine h'.of_forall_eq (fun t => ?_) fun t => ?_
    · exact (congrArg (fun k => (L.strand k t : ℂ)) hi).trans (hl' t).symm
    · exact congrArg (fun k => (p k : ℂ)) hi

/-- **Adjoining a straight string is not well defined on classes**, for string links with at least
two strings. -/
theorem not_exists_adjoin_isStraight {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) ↪ openDisc)
    (i : Fin (n + 1)) :
    ¬ ∃ s : HomotopyClass (i.succAboveEmb.trans p) → HomotopyClass p,
      ∀ γ : DiscStringLink p, γ.IsStraight i →
        s (.mk (γ.sublink i.succAboveEmb)) = .mk γ := by
  rintro ⟨s, hs⟩
  have h1 : s 1 = 1 := hs (DiscStringLink.trivial p) fun _ => rfl
  have key : ∀ (k : Fin (n + 1)), i ≠ k → ∀ x : HomotopyClass p,
      HomotopyClass.sublinkHom i.succAboveEmb x = 1 →
      HomotopyClass.sublinkHom k.succAboveEmb x = 1 → x = 1 := fun k hk x hi hx => by
    obtain ⟨L, hL, rfl⟩ := exists_isStraight_mk_eq_of_sublinkHom_eq_one k hx
    rw [HomotopyClass.sublinkHom_mk] at hi
    rw [← hs L (hL i hk), hi, h1]
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨x, hx, hl, h0⟩ := exists_ne_one_sublinkHom_eq_one p (⟨0, hn⟩ : Fin n)
    exact hx (key _ (Fin.castSucc_lt_last _).ne' x hl h0)
  | cast j =>
    obtain ⟨x, hx, hl, h0⟩ := exists_ne_one_sublinkHom_eq_one p j
    exact hx (key _ (Fin.castSucc_lt_last _).ne x h0 hl)

end LinkHomotopy
