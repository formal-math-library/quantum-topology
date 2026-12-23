/-
The relators of the reduced free group act trivially on the classes of the last string.
-/
import Canon.Lemmas.GroupTheory.ReducedFree.Deletion
import Canon.Lemmas.LinkHomotopy.LastString
import Canon.Lemmas.LinkHomotopy.Plane.Motion
import Canon.Lemmas.LinkHomotopy.Relation.Neighbour

/-!
# The reduced free group acts on the classes of the last string

With the other strings straight, the class of the last string in the punctured disc determines
the string link up to link homotopy only through its image in the reduced free group: a meridian
commutes, as a class of configurations, with all its conjugates.  For this a motion of the disc
draws the puncture along its arc close to the base point.

## Main results

* `LinkHomotopy.commute_meridian`: a meridian commutes with its conjugates.
* `LinkHomotopy.kernelHom_eq_of_mk_eq`: the last-string homomorphism factors through the reduced
  free group.
* `LinkHomotopy.mk_eq_of_reducedFree_eq`: the same for string links.
-/

open Set Function Metric
open scoped unitInterval
open DiscStringLink (openDisc centres puncturedDisc IsArcSystem IsMeridianHom IsLastStringClass
  HomotopyClass)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc}

/-- Off the other points means off the first points, for the last point. -/
theorem otherFree_last (p : Fin (n + 1) ↪ openDisc) :
    otherFree p (Fin.last n) = puncturedDisc fun j : Fin n => (p j.castSucc : ℂ) := by
  rw [otherFree, puncturedDisc]
  exact congrArg _ (image_compl_last p)

variable {b : puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)}

/-- A loop of the punctured disc at the base point, as a loop of the last point. -/
theorem cast_mem_otherFree (hb : (b : ℂ) = p (Fin.last n)) {l : Path (b : ℂ) b}
    (hl : ∀ t, l t ∈ puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)) (t : I) :
    (l.cast hb.symm hb.symm : Path (centres p (Fin.last n)) (centres p (Fin.last n))) t ∈
      otherFree p (Fin.last n) := by
  rw [otherFree_last]
  exact hl t

/-- Every class of the punctured disc is the class of a loop. -/
theorem exists_loopClass_eq {k : ℕ} {q : Fin k → ℂ} {bs : puncturedDisc q}
    (c : (FundamentalGroup (puncturedDisc q) bs)ᵐᵒᵖ) :
    ∃ (l : Path (bs : ℂ) bs) (hl : ∀ t, l t ∈ puncturedDisc q), Plane.loopClass l hl = c := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
    (FundamentalGroup.toPath (MulOpposite.unop c))
  refine ⟨γ.map continuous_subtype_val, fun t => (γ t).2, ?_⟩
  rw [← MulOpposite.op_unop c]
  exact congrArg MulOpposite.op hγ

/-- The homomorphism of the last string, read in classes of configurations. -/
theorem configClassHom_kernelHom (hb : (b : ℂ) = p (Fin.last n))
    {Θ : (FundamentalGroup (puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)) b)ᵐᵒᵖ →*
      HomotopyClass p}
    (hΘ : ∀ c, ∃ L : DiscStringLink p, (∀ j : Fin n, L.IsStraight j.castSucc) ∧
      IsLastStringClass L c ∧ Θ c = HomotopyClass.mk L)
    {l : Path (b : ℂ) b} (hl : ∀ t, l t ∈ puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)) :
    configClassHom p (Θ (Plane.loopClass l hl)) =
      loopConfigClass (Fin.last n) (l.cast hb.symm hb.symm) (cast_mem_otherFree hb hl) := by
  obtain ⟨L, hL, ⟨-, l', hl', e⟩, hLΘ⟩ := hΘ (Plane.loopClass l hl)
  rw [hLΘ]
  refine configClassHom_mk_of_isStraight (fun j hj => ?_) ?_
  · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
    exact hL j'
  have hh : (l.subtypeMk hl).Homotopic l' :=
    Path.Homotopic.Quotient.eq.1 (MulOpposite.op_injective e)
  have h : (l'.map continuous_subtype_val).HomotopicIn
      (puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)) l :=
    ⟨fun t => (l' t).2, hl,
      (Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => Subtype.ext rfl) hh).symm⟩
  have e0 : (Config.ofDisc L).horizontal (Fin.last n) =
      (l'.map continuous_subtype_val).cast hb.symm hb.symm :=
    Path.ext (funext fun t => (hl' t).symm)
  rw [e0]
  exact (h.cast hb.symm hb.symm).mono (otherFree_last p).ge

/-- The meridian along a short straight arc, down to the base point. -/
theorem straight_meridian_homotopicIn {k : ℕ} {q : Fin k → ℂ} {i : Fin k} {b : ℂ}
    (hi : q i ≠ b) (hfar : ∀ l, l ≠ i → 4 * ‖q i - b‖ < ‖q l - b‖)
    (hin : ‖b‖ + 4 * ‖q i - b‖ < 1) {T : I} (hT : T ≠ 1) (hA : Plane.straightArc b (q i) 0 = b) :
    (Plane.meridianPath (Plane.straightArc b (q i)) (q i) 0 hA).HomotopicIn (puncturedDisc q)
      (Plane.meridianPath (Plane.straightArc b (q i)) (q i) T hA) := by
  have hε : 0 < ‖q i - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hi)
  have hmem : ∀ z, ‖z - b‖ ≤ 3 * ‖q i - b‖ → z ≠ q i → z ∈ puncturedDisc q := fun z hz hne => by
    refine ⟨mem_closedBall_zero_iff.2 (by linarith [norm_le_norm_add_norm_sub' z b]), ?_⟩
    rintro ⟨l, rfl⟩
    rcases eq_or_ne l i with rfl | hl
    · exact hne rfl
    · linarith [hfar l hl]
  have hn : ∀ s : I, ‖Plane.straightArc b (q i) s - b‖ ≤ ‖q i - b‖ := fun s => by
    rw [Plane.straightArc_apply, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg s.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) s.2.2
  have hne : ∀ s : I, s ≠ 1 → Plane.straightArc b (q i) s ≠ q i := fun s hs e => hs <| by
    rw [Plane.straightArc_apply] at e
    have h1 : (s : ℝ) • (q i - b) = (1 : ℝ) • (q i - b) := by
      rw [one_smul, eq_sub_iff_add_eq, add_comm, e]
    exact Subtype.ext (smul_left_injective ℝ (sub_ne_zero.2 hi) h1)
  let ρ : C(I, I) := ⟨fun u => Icc.convexComb 0 T u, by fun_prop⟩
  have hρ : ∀ u, ρ u ≤ T := fun u => by
    rw [← Subtype.coe_le_coe]
    simp only [ρ, ContinuousMap.coe_mk, Icc.coe_convexComb, Icc.coe_zero]
    nlinarith [T.2.1, u.2.1, u.2.2]
  have hlt : ∀ s, s ≤ T → s ≠ 1 := fun s hs e => hT (le_antisymm le_top (e ▸ hs))
  have h := Plane.meridianPath_homotopicIn (S := puncturedDisc q)
    (fun _ => Plane.straightArc b (q i))
    ((Plane.straightArc b (q i)).continuous.comp continuous_snd)
    (ContinuousMap.const I (q i)) ρ (fun _ => hA) fun u t => by
      refine Plane.meridianCurve_mem (fun s hs => hmem _ ?_ (hne s (hlt s (hs.trans (hρ u))))) ?_ t.2
      · linarith [hn s]
      intro z hz
      rw [mem_sphere_iff_norm] at hz
      have h1 : ‖Plane.straightArc b (q i) (ρ u) - q i‖ ≤ 2 * ‖q i - b‖ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub (Plane.straightArc b (q i) (ρ u)) b (q i),
          hn (ρ u), norm_sub_rev b (q i)]
      refine hmem _ ?_ fun e => ?_
      · simp only [ContinuousMap.const_apply] at hz
        linarith [norm_sub_le_norm_sub_add_norm_sub z (q i) b]
      · simp only [ContinuousMap.const_apply] at hz
        rw [e, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at hz
        exact hne _ (hlt _ (hρ u)) hz
  simpa [ρ] using h

/-- A homeomorphism of the disc that moves points to points gives an injective homomorphism of
classes. -/
theorem mapHom_homeomorph_injective {m : ℕ} {p q : Fin m ↪ openDisc}
    (Ψ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (hpq : ∀ i (z : closedBall (0 : ℂ) 1), (z : ℂ) = centres p i → (Ψ z : ℂ) = centres q i) :
    Injective (ConfigClass.mapHom (Ψ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1))
      Ψ.injective hpq) := by
  have hqp : ∀ i (z : closedBall (0 : ℂ) 1), (z : ℂ) = centres q i →
      (Ψ.symm z : ℂ) = centres p i := fun i z hz => by
    have h := hpq i ⟨centres p i, ball_subset_closedBall (centres_mem_ball p i)⟩ rfl
    rw [← hz] at h
    rw [← Subtype.ext h, Ψ.symm_apply_apply]
  refine LeftInverse.injective (g := ConfigClass.mapHom
    (Ψ.symm : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) Ψ.symm.injective hqp) fun x => ?_
  obtain ⟨c, rfl⟩ := x.exists_mk_eq
  refine congrArg ConfigClass.mk (Config.ext fun i t => Prod.ext ?_ rfl)
  show (Ψ.symm (Ψ _) : ℂ) = _
  rw [Ψ.symm_apply_apply]

variable {a : Fin n → C(I, ℂ)}

/-- **A meridian commutes with its conjugates.** -/
theorem commute_meridian (hb : (b : ℂ) = p (Fin.last n))
    (ha : IsArcSystem (fun j : Fin n => (p j.castSucc : ℂ)) b a) {i : Fin n} {τ : I}
    (hτ : Plane.IsMeridianAt (fun j : Fin n => (p j.castSucc : ℂ)) (a i) i τ)
    {π : Path (centres p (Fin.last n)) (centres p (Fin.last n))}
    (hπ : ∀ t, π t ∈ otherFree p (Fin.last n)) :
    let X := loopConfigClass (Fin.last n)
      ((Plane.meridianPath (a i) (p i.castSucc) τ (ha.2.1 i).1).cast hb.symm hb.symm)
      (cast_mem_otherFree hb (hτ.mem ha))
    Commute X (loopConfigClass (Fin.last n) π hπ * X *
      (loopConfigClass (Fin.last n) π hπ)⁻¹) := by
  intro X
  classical
  obtain ⟨δ, t, a', ha', hS, ht0, hline, hmer⟩ := Plane.exists_starArcs ha
  obtain ⟨τ₁, τ₂, hτ₁, hτ₂, hμ⟩ := hmer i
  obtain ⟨-, he, hinj, hnorm, -, hthrough⟩ := id ha'
  have hb1 : ‖(b : ℂ)‖ < 1 := hb ▸ mem_ball_zero_iff.1 (p (Fin.last n)).2
  have hbP : ∀ l : Fin n, 0 < ‖(p l.castSucc : ℂ) - b‖ := fun l =>
    norm_pos_iff.2 (sub_ne_zero.2 fun e => b.2.2 ⟨l, e⟩)
  -- how close the puncture comes
  obtain ⟨s, hs0, hs1, hsb, hsP⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ‖(b : ℂ)‖ + 4 * (s * δ) < 1 ∧
      ∀ l : Fin n, 4 * (s * δ) < ‖(p l.castSucc : ℂ) - b‖ := by
    have hc : Continuous fun x : ℝ => 4 * (x * δ) := by fun_prop
    have h0 : Filter.Tendsto (fun x : ℝ => 4 * (x * δ)) (nhds 0) (nhds 0) := by
      simpa using hc.tendsto 0
    obtain ⟨s, ⟨⟨h1, h2⟩, h3⟩, h4⟩ :=
      ((((h0.eventually (eventually_lt_nhds (sub_pos.2 hb1))).and (Filter.eventually_all.2 fun l =>
        h0.eventually (eventually_lt_nhds (hbP l)))).and
          (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds |>.and
            eventually_mem_nhdsWithin : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), _).exists
    exact ⟨s, h4, h3, by linarith, h2⟩
  let s' : I := ⟨s, hs0.le, hs1⟩
  have hti : (0 : ℝ) < t i := unitInterval.pos_iff_ne_zero.2 (ht0 i)
  let ρ : I → I := fun u => Icc.convexComb 1 (t i * s') u
  have hρ : ∀ u, ρ u ≠ 0 := fun u => by
    rw [← unitInterval.pos_iff_ne_zero, ← Subtype.coe_lt_coe]
    simp only [ρ, Icc.coe_convexComb, Icc.coe_zero, Icc.coe_one, Icc.coe_mul]
    nlinarith [u.2.1, u.2.2, mul_pos hti hs0, mul_le_one₀ (t i).2.2 hs0.le hs1,
      mul_nonneg u.2.1 (mul_pos hti hs0).le]
  -- the motion
  let P : Fin n → ℂ := fun l => (p l.castSucc : ℂ)
  let c : I → Fin n → ℂ := fun u => update P i (a' i (ρ u))
  have hci : ∀ u, c u i = a' i (ρ u) := fun u => update_self ..
  have hco : ∀ u l, l ≠ i → c u l = P l := fun u l hl => update_of_ne hl ..
  have hcinj : ∀ u, Injective (c u) := fun u l l' e => by
    rcases eq_or_ne l i with rfl | hl <;> rcases eq_or_ne l' l with rfl | hll
    · rfl
    · rw [hci, hco u l' hll] at e
      exact absurd (hthrough _ _ _ e) hll
    · rfl
    · rcases eq_or_ne l' i with rfl | hl'
      · rw [hco u l hl, hci] at e
        exact absurd (hthrough _ _ _ e.symm) hl
      · rw [hco u l hl, hco u l' hl'] at e
        exact Fin.castSucc_injective _ (p.injective (Subtype.ext e))
  have hc1 : ∀ u l, ‖c u l‖ < 1 := fun u l => by
    rcases eq_or_ne l i with rfl | hl
    · rw [hci]; exact hnorm _ _ (hρ u)
    · rw [hco u l hl]; exact mem_ball_zero_iff.1 (p l.castSucc).2
  have hcne : ∀ u l, c u l ≠ b := fun u l e => by
    rcases eq_or_ne l i with rfl | hl
    · rw [hci] at e
      exact hρ u (hinj _ (e.trans (he _).1.symm))
    · rw [hco u l hl] at e
      exact b.2.2 ⟨l, e⟩
  have hcc : Continuous c := continuous_const.update i (by fun_prop)
  obtain ⟨Φ, Ψ, hΦΨ, hmove, hfix, -, hΦ⟩ :=
    Plane.exists_homeomorph_of_motion hcc hcinj hc1 hb1.le hcne
  have hc0 : c 0 = P := by
    refine funext fun l => ?_
    rcases eq_or_ne l i with rfl | hl
    · rw [hci, show ρ 0 = 1 by simp [ρ]]; exact (he _).2
    · exact hco 0 l hl
  -- the close pair
  have hqi : c 1 i = b + s • (a' i (t i) - b) := by
    rw [hci, show ρ 1 = t i * s' by simp [ρ], hline, Plane.straightArc_apply]
  have hε : ‖c 1 i - b‖ = s * δ := by
    rw [hqi, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le, hS.dist_eq]
  let q : Fin (n + 1) ↪ openDisc :=
    ⟨fun l => Fin.lastCases (p (Fin.last n))
      (fun l' => (⟨c 1 l', mem_ball_zero_iff.2 (hc1 1 l')⟩ : openDisc)) l, fun l l' e => by
      induction l using Fin.lastCases with
      | last =>
        induction l' using Fin.lastCases with
        | last => rfl
        | cast l' =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at e
          exact absurd ((congrArg Subtype.val e).symm.trans hb.symm) (hcne 1 l')
      | cast l =>
        induction l' using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at e
          exact absurd ((congrArg Subtype.val e).trans hb.symm) (hcne 1 l)
        | cast l' =>
          simp only [Fin.lastCases_castSucc] at e
          rw [hcinj 1 (congrArg Subtype.val e)]⟩
  have hqlast : centres q (Fin.last n) = centres p (Fin.last n) :=
    congrArg Subtype.val (Fin.lastCases_last (motive := fun _ => openDisc))
  have hqb : centres q (Fin.last n) = b := hqlast.trans hb.symm
  have hql : ∀ l : Fin n, centres q l.castSucc = c 1 l := fun l =>
    congrArg Subtype.val (Fin.lastCases_castSucc (motive := fun _ => openDisc) l)
  have hfree : otherFree q (Fin.last n) = puncturedDisc (c 1) := by
    rw [otherFree_last]
    exact congrArg puncturedDisc (funext hql)
  have hfar : ∀ l, l ≠ i → 4 * ‖c 1 i - b‖ < ‖c 1 l - b‖ := fun l hl => by
    rw [hε, hco 1 l hl]; exact hsP l
  have hsδ : 0 < s * δ := mul_pos hs0 hS.pos
  have hclose : Relation.IsClosePair q i.castSucc (Fin.last n) := by
    refine ⟨Fin.castSucc_ne_last i, fun z hz => ?_, fun z hz l hli hll e => ?_⟩
    all_goals
      have hd : ‖z * (centres q (Fin.last n) - centres q i.castSucc)‖ < 4 * (s * δ) := by
        rw [norm_mul, hql, hqb, norm_sub_rev, hε]
        exact mul_lt_mul_of_pos_right hz hsδ
    · refine (norm_add_le _ _).trans_lt ?_
      rw [hqb] at hd ⊢
      linarith
    · obtain ⟨l', rfl⟩ := Fin.exists_castSucc_eq.2 hll
      have hl'i : l' ≠ i := fun h => hli (h ▸ rfl)
      have e' := congrArg (fun w => ‖w - centres q (Fin.last n)‖) e
      simp only [Relation.chart, add_sub_cancel_left] at e'
      rw [e', hql, hqb, hco 1 l' hl'i] at hd
      exact (hsP l').not_gt hd
  -- the map of classes
  have hpq : ∀ l (z : closedBall (0 : ℂ) 1), (z : ℂ) = centres p l → (Ψ z : ℂ) = centres q l := by
    intro l z hz
    induction l using Fin.lastCases with
    | last => rw [hfix z (hz.trans hb.symm), hqb]
    | cast l => rw [hmove l z (hz.trans (congrFun hc0 l).symm), hql]
  have hinjM := mapHom_homeomorph_injective Ψ hpq
  let M := ConfigClass.mapHom (Ψ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) Ψ.injective hpq
  let πq : Path (centres q (Fin.last n)) (centres q (Fin.last n)) :=
    { toFun := fun u => (Ψ ⟨π u, (hπ u).1⟩ : ℂ)
      continuous_toFun := continuous_subtype_val.comp
        (Ψ.continuous.comp (π.continuous.subtype_mk _))
      source' := hpq _ _ π.source
      target' := hpq _ _ π.target }
  have hπq : ∀ u, πq u ∈ otherFree q (Fin.last n) := fun u => by
    refine ⟨(Ψ _).2, ?_⟩
    rintro ⟨l, hl, e⟩
    have h1 := hpq l ⟨centres p l, ball_subset_closedBall (centres_mem_ball p l)⟩ rfl
    exact (hπ u).2 ⟨l, hl, congrArg Subtype.val (Ψ.injective (Subtype.ext (h1.trans e)) :
      (⟨centres p l, _⟩ : closedBall (0 : ℂ) 1) = ⟨π u, _⟩)⟩
  have eG : M (loopConfigClass (Fin.last n) π hπ) = loopConfigClass (Fin.last n) πq hπq :=
    mapHom_loopConfigClass _ _ _ hπ hπq fun _ => rfl
  -- the meridian under the motion
  let A : I → C(I, ℂ) := fun u => (a' i).comp ⟨fun x => ρ u * x, by fun_prop⟩
  have hAmem : ∀ u x, x ≠ 1 → A u x ∈ puncturedDisc (c u) := fun u x hx => by
    refine ⟨?_, ?_⟩
    · rcases eq_or_ne (ρ u * x) 0 with h | h
      · simp [A, h, (he i).1]
        exact hb1.le
      · exact mem_closedBall_zero_iff.2 (hnorm i _ h).le
    · rintro ⟨l, hl⟩
      replace hl : c u l = a' i (ρ u * x) := hl
      rcases eq_or_ne l i with rfl | hli
      · rw [hci] at hl
        have := congrArg Subtype.val (hinj _ hl)
        rw [Icc.coe_mul] at this
        refine hx (Subtype.ext (mul_left_cancel₀ (unitInterval.coe_ne_zero.2 (hρ u)) ?_))
        rw [Icc.coe_one, mul_one]
        exact this.symm
      · rw [hco u l hli] at hl
        exact hli (hthrough _ _ _ hl.symm)
  obtain ⟨T, hT, hT1, hm, l, hl, hh⟩ := hΦ i A
    (by show Continuous fun w : I × I => a' i (ρ w.1 * w.2); fun_prop)
    (fun u => by simp [A, (he i).1]) (fun u => by simp [A, hci]) hAmem τ₂ (hτ₂.ne_one ha')
  have hA0 : A 0 = a' i := ContinuousMap.ext fun x => by simp [A, ρ]
  have hA1 : A 1 = Plane.straightArc b (c 1 i) := ContinuousMap.ext fun x => by
    show a' i (ρ 1 * x) = _
    rw [show ρ 1 = t i * s' by simp [ρ], mul_assoc, hline, Plane.straightArc_apply,
      Plane.straightArc_apply, hqi, add_sub_cancel_left, smul_smul, Icc.coe_mul, mul_comm]
  have h1 : (Plane.meridianPath (a i) (p i.castSucc) τ (ha.2.1 i).1).HomotopicIn (puncturedDisc P)
      (Plane.meridianPath (a' i) (p i.castSucc) T (he i).1) :=
    ((hτ.homotopicIn ha hτ₁).trans hμ).trans (hτ₂.homotopicIn_of_le ha' hT hT1)
  have hA1b : Plane.straightArc (b : ℂ) (c 1 i) 0 = b := by simp [Plane.straightArc_apply]
  have h2 : l.HomotopicIn (puncturedDisc (c 1))
      (Plane.meridianPath (Plane.straightArc (b : ℂ) (c 1 i)) (c 1 i) 0 hA1b) := by
    simp only [hA1] at hh
    exact hh.trans (straight_meridian_homotopicIn (hcne 1 i) hfar (by rw [hε]; exact hsb) hT1
      hA1b).symm
  let μ := (Plane.meridianPath (Plane.straightArc (b : ℂ) (c 1 i)) (c 1 i) 0 hA1b).cast hqb hqb
  have hμm : ∀ u, μ u ∈ otherFree q (Fin.last n) := fun u => hfree ▸ h2.mem_right u
  have hμf : ∀ u : I, μ u = centres q i.castSucc +
      (centres q (Fin.last n) - centres q i.castSucc) *
        Circle.exp (2 * Real.pi * Relation.clamp (3 * (u : ℝ) - 1)) := by
    intro u
    show DiscStringLink.meridianCurve _ _ _ _ = _
    rw [hql, hqb]
    unfold DiscStringLink.meridianCurve
    split_ifs with g1 g2
    · rw [Relation.clamp_of_le_zero (by linarith)]
      simp [Plane.straightArc_apply]
    · rw [Relation.clamp, projIcc_of_mem _ ⟨by linarith, by linarith⟩]
      simp [Plane.straightArc_apply]
    · rw [Relation.clamp_of_one_le (by linarith)]
      simp [Plane.straightArc_apply]
  have hlm : ∀ u, (l.cast hqb hqb) u ∈ otherFree q (Fin.last n) :=
    fun u => hfree ▸ h2.mem_left u
  have eX : M X = loopConfigClass (Fin.last n) μ hμm := by
    have e1 : X = loopConfigClass (Fin.last n)
        ((Plane.meridianPath (a' i) (p i.castSucc) T (he i).1).cast hb.symm hb.symm)
        (cast_mem_otherFree hb h1.mem_right) :=
      loopConfigClass_congr ((h1.cast hb.symm hb.symm).mono (otherFree_last p).ge)
    rw [e1, show M _ = _ from mapHom_loopConfigClass
      (Ψ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) Ψ.injective hpq
      (l' := l.cast hqb hqb) (cast_mem_otherFree hb h1.mem_right) hlm fun u => ?_]
    · exact loopConfigClass_congr ((h2.cast hqb hqb).mono hfree.ge)
    · show _ = l u
      rw [hl, hΦΨ]
      refine congrArg (fun z => (Ψ z : ℂ)) (Subtype.ext ?_)
      show DiscStringLink.meridianCurve (a' i) (p i.castSucc) T u =
        DiscStringLink.meridianCurve (A 0) (c 0 i) T u
      rw [hA0, hc0]
  have key := Relation.commute_circle hclose hμf hμm hπq
  rw [← eX, ← eG, ← map_inv M, ← map_mul M, ← map_mul M] at key
  exact hinjM ((_root_.map_mul M _ _).trans (key.eq.trans (_root_.map_mul M _ _).symm))

variable {e : FreeGroup (Fin n) →*
  (FundamentalGroup (puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)) b)ᵐᵒᵖ}

/-- **The homomorphism of the last string factors through the reduced free group.** -/
theorem kernelHom_eq_of_mk_eq (hb : (b : ℂ) = p (Fin.last n))
    (ha : IsArcSystem (fun j : Fin n => (p j.castSucc : ℂ)) b a) (he : IsMeridianHom a e)
    {Θ : (FundamentalGroup (puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)) b)ᵐᵒᵖ →*
      HomotopyClass p}
    (hΘ : ∀ c, ∃ L : DiscStringLink p, (∀ j : Fin n, L.IsStraight j.castSucc) ∧
      IsLastStringClass L c ∧ Θ c = HomotopyClass.mk L)
    {w w' : FreeGroup (Fin n)}
    (h : ReducedFreeGroup.mk _ w = ReducedFreeGroup.mk _ w') : Θ (e w) = Θ (e w') := by
  refine configClassHom_injective p ?_
  let F : FreeGroup (Fin n) →* ConfigClass p := ((configClassHom p).comp Θ).comp e
  choose τ hτ using Plane.exists_isMeridianAt ha
  have hF : ∀ i, F (FreeGroup.of i) = loopConfigClass (Fin.last n)
      ((Plane.meridianPath (a i) (p i.castSucc) (τ i) (ha.2.1 i).1).cast hb.symm hb.symm)
      (cast_mem_otherFree hb ((hτ i).mem ha)) := fun i => by
    show configClassHom p (Θ (e _)) = _
    rw [(Plane.isMeridianHom_iff ha hτ).1 he i]
    exact configClassHom_kernelHom hb hΘ _
  have hlift : FreeGroup.lift (fun i => F (FreeGroup.of i)) = F :=
    FreeGroup.ext_hom _ _ fun i => FreeGroup.lift_apply_of
  have hcomm : ∀ i g, Commute (F (FreeGroup.of i))
      (FreeGroup.lift (fun i => F (FreeGroup.of i)) g * F (FreeGroup.of i) *
        (FreeGroup.lift (fun i => F (FreeGroup.of i)) g)⁻¹) := fun i g => by
    obtain ⟨l, hl, el⟩ := exists_loopClass_eq (e g)
    have hg : F g = loopConfigClass (Fin.last n) (l.cast hb.symm hb.symm)
        (cast_mem_otherFree hb hl) := by
      show configClassHom p (Θ (e g)) = _
      rw [← el]
      exact configClassHom_kernelHom hb hΘ hl
    rw [hlift, hF, hg]
    exact commute_meridian hb ha (hτ i) _
  show F w = F w'
  rw [← hlift, ← ReducedFreeGroup.lift_mk _ hcomm, ← ReducedFreeGroup.lift_mk _ hcomm, h]

/-- String links with straight first strings whose classes agree in the reduced free group are
link-homotopic. -/
theorem mk_eq_of_reducedFree_eq (hb : (b : ℂ) = p (Fin.last n))
    (ha : IsArcSystem (fun j : Fin n => (p j.castSucc : ℂ)) b a) (he : IsMeridianHom a e)
    {L L' : DiscStringLink p} (hL : ∀ j : Fin n, L.IsStraight j.castSucc)
    (hL' : ∀ j : Fin n, L'.IsStraight j.castSucc) {w w' : FreeGroup (Fin n)}
    (hw : IsLastStringClass L (e w)) (hw' : IsLastStringClass L' (e w'))
    (h : ReducedFreeGroup.mk _ w = ReducedFreeGroup.mk _ w') :
    HomotopyClass.mk L = HomotopyClass.mk L' := by
  obtain ⟨Θ, -, hΘ, hrep⟩ := exists_kernelHom (p := p) hb
  rw [← hΘ L _ hL hw, ← hΘ L' _ hL' hw']
  exact kernelHom_eq_of_mk_eq hb ha he hrep h

end LinkHomotopy

end
