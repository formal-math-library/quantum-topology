/-
The kernel of deleting the last strand over points of a circle.
-/
import Canon.Lemmas.LinkHomotopy.Decide.CircleGenerators
import Canon.Lemmas.LinkHomotopy.Relation
import Canon.Lemmas.LinkHomotopy.Splitting.Assembly

/-!
# The kernel of deleting the last strand over points of a circle

The chords from the last point form an arc system, so the classes killed by deleting the last
strand form the reduced free group on the generators of the last strand.

## Main results

* `LinkHomotopy.OnCircle.isArcSystem_chord`.
* `LinkHomotopy.exists_genHom`: the isomorphism with the reduced free group.
-/

open Set Function Metric
open scoped unitInterval
open DiscStringLink (openDisc centres puncturedDisc IsArcSystem IsMeridianHom IsLastStringClass
  HomotopyClass)
open LinkHomotopy.Plane (straightArc straightArc_apply)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc}

/-- The chords from the last point to the others form an arc system. -/
theorem OnCircle.isArcSystem_chord (hp : OnCircle p) :
    IsArcSystem (fun j : Fin n => centres p j.castSucc) (centres p (Fin.last n))
      fun j => straightArc (centres p (Fin.last n)) (centres p j.castSucc) := by
  have hne : ∀ j : Fin n, Fin.last n ≠ j.castSucc := fun j => (Fin.castSucc_ne_last j).symm
  have hd : ∀ j : Fin n, centres p j.castSucc - centres p (Fin.last n) ≠ 0 := fun j =>
    sub_ne_zero.2 (centres_ne p (hne j).symm)
  refine ⟨mem_closedBall_zero_iff.2 ((hp _).trans_le (by norm_num)),
    fun j => ⟨by simp [straightArc_apply], by simp [straightArc_apply]⟩, fun j s t e => ?_,
    fun j t _ => (hp.norm_chord_le _ _ t).trans_lt (by norm_num), fun j l hjl s t e => ?_,
    fun j l t e => ?_⟩
  · simpa [straightArc_apply, hd j, Subtype.coe_inj] using e
  · rcases eq_or_ne s 0 with rfl | hs
    · refine ⟨rfl, ?_⟩
      simpa [straightArc_apply, hd l, Subtype.coe_inj] using e.symm
    rcases eq_or_ne t 0 with rfl | ht
    · refine absurd ?_ hs
      simpa [straightArc_apply, hd j, Subtype.coe_inj] using e
    simp only [straightArc_apply, add_right_inj] at e
    have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
    have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => ht (Subtype.ext h.symm)
    -- the nearer of the two ends lies on the longer chord
    have key : ∀ (a b : Fin n) (u v : ℝ), a ≠ b → 0 < u → 0 < v → u ≤ v →
        u • (centres p a.castSucc - centres p (Fin.last n)) =
          v • (centres p b.castSucc - centres p (Fin.last n)) → False := by
      intro a b u v hab hu hv huv e'
      have hw : u / v ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hv).2 huv⟩
      have hb' : straightArc (centres p (Fin.last n)) (centres p a.castSucc) ⟨u / v, hw⟩ =
          centres p b.castSucc := by
        show centres p (Fin.last n) + (u / v) • _ = _
        rw [div_eq_inv_mul, ← smul_smul, e', smul_smul,
          inv_mul_cancel₀ hv.ne', one_smul, add_sub_cancel]
      rcases eq_or_ne (⟨u / v, hw⟩ : I) 1 with h1 | h1
      · rw [h1] at hb'
        simp [straightArc_apply] at hb'
        exact hab hb'
      · exact hp.chord_ne_of_ne_one (hne a) h1 (hne b).symm hb'
    rcases le_total (s : ℝ) t with h | h
    · exact (key j l s t hjl hs0 ht0 h e).elim
    · exact (key l j t s hjl.symm ht0 hs0 h e.symm).elim
  · rcases eq_or_ne t 1 with rfl | ht
    · simp [straightArc_apply] at e
      exact e.symm
    · exact absurd e (hp.chord_ne_of_ne_one (hne j) ht (hne l).symm)

/-- **The kernel over points of a circle.**  The classes killed by deleting the last strand form
the reduced free group on the generators of the last strand. -/
theorem exists_genHom (hp : OnCircle p) :
    ∃ Φ : ReducedFreeGroup (Fin n) →* ConfigClass p, Injective Φ ∧
      (∀ x, restrictHom (Fin.last n).succAboveEmb x = 1 ↔ x ∈ range Φ) ∧
      ∀ l : Fin n, Φ (ReducedFreeGroup.mk _ (FreeGroup.of l)) =
        gen p (Fin.last n) l.castSucc := by
  let P : Fin n → ℂ := fun j => centres p j.castSucc
  let b : puncturedDisc P := ⟨centres p (Fin.last n),
    mem_closedBall_zero_iff.2 ((hp _).trans_le (by norm_num)),
    fun ⟨j, e⟩ => centres_ne p (Fin.castSucc_ne_last j) e⟩
  have ha := hp.isArcSystem_chord
  obtain ⟨e, he⟩ := Plane.exists_isMeridianHom (bs := b) ha
  have hb : (b : ℂ) = p (Fin.last n) := rfl
  obtain ⟨Ψ, hΨ⟩ := exists_kernelIso hb ha he fun L L' hL hL' w w' hw hw' h =>
    mk_eq_of_reducedFree_eq hb ha he hL hL' hw hw' h
  let Φ : ReducedFreeGroup (Fin n) →* ConfigClass p :=
    ((classEquiv p).toMonoidHom.comp (Submonoid.subtype _)).comp Ψ.symm.toMonoidHom
  refine ⟨Φ, (classEquiv p).injective.comp (Subtype.val_injective.comp Ψ.symm.injective),
    fun x => ⟨fun hx => ?_, ?_⟩, fun l => ?_⟩
  · obtain ⟨y, rfl⟩ := (classEquiv p).surjective x
    rw [restrictHom_classEquiv, MulEquiv.map_eq_one_iff] at hx
    exact ⟨Ψ ⟨y, hx⟩, by simp [Φ]⟩
  · rintro ⟨w, rfl⟩
    show restrictHom _ (classEquiv p (Ψ.symm w).1) = 1
    rw [restrictHom_classEquiv, MulEquiv.map_eq_one_iff]
    exact (Ψ.symm w).2
  · obtain ⟨Θ, hΘ0, hΘ, hrep⟩ := exists_kernelHom (p := p) hb
    obtain ⟨L, hL, hc, hLe⟩ := hrep (e (FreeGroup.of l))
    have hmem : HomotopyClass.sublinkHom (Fin.last n).succAboveEmb (HomotopyClass.mk L) = 1 :=
      sublinkHom_mk_of_isStraight hL
    rw [← hΨ L _ hmem hL hc]
    simp only [Φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      Submonoid.subtype_apply]
    show configClassHom p (HomotopyClass.mk L) = _
    have hτ' : ∀ i : Fin n, ∃ τ, IsLassoAt p (Fin.last n) i.castSucc τ := fun i =>
      exists_isLassoAt p (Fin.castSucc_ne_last i).symm
    choose τ hτ using hτ'
    have hM : ∀ i, Plane.IsMeridianAt P (straightArc (centres p (Fin.last n)) (P i)) i (τ i) := by
      intro i
      have h := hτ i
      refine ⟨norm_pos_iff.2 (sub_ne_zero.2 ?_), fun z hz => ?_, fun j hj hmem => ?_,
        fun t ht => ?_⟩
      · exact hp.chord_ne_of_ne_one h.1 h.2.1 h.1.symm
      · rw [mem_closedBall_iff_norm] at hz
        refine mem_closedBall_zero_iff.2 ?_
        linarith [norm_le_norm_add_norm_sub' z (P i), hp i.castSucc, h.2.2.1,
          show ‖P i‖ = 1 / 2 from hp _]
      · exact (h.2.2.2 _ fun e => hj (Fin.castSucc_injective _ e)).not_ge
          (mem_closedBall_iff_norm.1 hmem)
      · rw [mem_closedBall_iff_norm, norm_straightArc_sub, norm_straightArc_sub]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_left (Subtype.coe_le_coe.2 ht) 1)
          (norm_nonneg _)
    rw [← hLe, (Plane.isMeridianHom_iff ha hM).1 he l, configClassHom_kernelHom hb hrep,
      gen_eq hp (hτ l)]
    exact congrArg ConfigClass.mk (Config.ext fun j t => rfl)

end LinkHomotopy

end
