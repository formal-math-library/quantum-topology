/-
The lasagna machine without quantum degrees: values of capped systems
(Evaluation, Independence).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Moves
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Independence

/-!
# Without quantum degrees: values of capped systems

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.Independence`,
whose other lemmas are used as they are.

## Main definitions and results

* `CappedSystem.fold_congr`
* `CappedSystem.fold_cons`
* `CappedSystem.fold_independent`
* `CappedSystem.fold_linkCast`
* `CappedSystem.fold_pull`
* `CappedSystem.fold_slab`
-/

open Set

noncomputable section

open Lasagna Lasagna.GlTwo Lasagna.GlTwo.CappedSystem

namespace FloerLinks.LasagnaMachine.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [DecidableEq ι]
  (X : CappedSystem P ι) {p : P} {a : ι → ℝ}

namespace IsSchedule

open Lasagna.GlTwo.CappedSystem Lasagna.GlTwo.CappedSystem.IsSchedule

variable {X} {J : Finset ι} {t τ : ℝ} {l : List ι}

variable [FiniteDimensional ℝ P]

end IsSchedule

variable [FiniteDimensional ℝ P] {k : Type} [Field k] {A : SpaceTheory k} (B : BallProduct A)
  (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) {d : ι → ℤ}
  (v : ∀ i, A.space (X.sectLink (ha i)) (d i))

/-- A slab before a schedule is absorbed. -/
theorem fold_slab : ∀ {J : Finset ι} {t t' : ℝ} {l : List ι} {τ : ℝ} (ht : t' ≤ t)
    (h : X.IsLevel J (p, t')) (hs : X.IsSchedule p a J t l τ) (hs' : X.IsSchedule p a J t' l τ)
    {n m : ℤ} (e : n + (l.map d).sum = m),
    CappedSystem.fold X B ha v J t' l τ hs' e = CappedSystem.fold X B ha v J t l τ hs e ∘ₗ X.slab A
        ht h hs.start n
  | J, t, t', [], τ, ht, h, hs, hs', n, m, e => by
    obtain rfl : n = m := by simpa using e
    obtain rfl : J = ∅ := hs.1
    simp only [fold]
    ext x
    simp only [LinearMap.comp_apply, SpaceTheory.castDeg_rfl]
    exact (LinearMap.congr_fun (X.pathMap_slab_join A ht hs.2.1 h hs.2.2.1 hs.2.2.2
      (X.isLevelLink_link _) (X.isLevelLink_link _) (X.isLevelLink_link _) n) x).symm
  | J, t, t', i :: l, τ, ht, h, hs, hs', n, m, e => by
    simp only [fold, LinearMap.comp_assoc]
    rw [X.slab_slab A ht hs.2.1]

/-- A schedule with a first point. -/
theorem fold_cons {J : Finset ι} {t τ : ℝ} {i : ι} {l : List ι}
    (hs : X.IsSchedule p a J (t) (i :: l) τ) {n c m : ℤ} (e : n + ((i :: l).map d).sum = m)
    (e₁ : n + d i = c) (e₂ : c + (l.map d).sum = m) :
    CappedSystem.fold X B ha v J t (i :: l) τ hs e =
      CappedSystem.fold X B ha v (J.erase i) (a i) l τ hs.2.2.2.2.2 e₂ ∘ₗ
        CappedSystem.ins X B hs.1 hs.2.2.2.1 hs.2.2.2.2.1 e₁ (v i) ∘ₗ X.slab A hs.2.1 hs.2.2.1
            hs.2.2.2.1 n := by
  subst e₁
  rfl

theorem fold_linkCast {J K : Finset ι} (he : J = K) {t τ : ℝ} {l : List ι}
    (hs : X.IsSchedule p a J t l τ) (hs' : X.IsSchedule p a K t l τ) {n m : ℤ}
    (e : n + (l.map d).sum = m) :
    CappedSystem.fold X B ha v K t l τ hs' e ∘ₗ X.linkCast A he hs.start hs'.start n =
      CappedSystem.fold X B ha v J t l τ hs e := by
  subst he
  rfl

theorem fold_congr {J : Finset ι} {t τ : ℝ} {l l' : List ι} (he : l = l')
    (hs : X.IsSchedule p a J t l τ) (hs' : X.IsSchedule p a J t l' τ) {n m : ℤ}
    (e : n + (l.map d).sum = m) (e' : n + (l'.map d).sum = m) :
    CappedSystem.fold X B ha v J t l τ hs e = CappedSystem.fold X B ha v J t l' τ hs' e' := by
  subst he
  rfl

/-- **Bringing a point to the front.** -/
theorem fold_pull {m : ι} : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ}
    (hs : X.IsSchedule p a J t l τ) (hm : m ∈ J) {u : ℝ} (htu : t ≤ u) (_ : ∀ i ∈ l, u ≤ a i)
    (hJu : X.IsLevel J (p, u)) (hdu : (p, u) ∈ (X.sect m).dom)
    (hs' : X.IsSchedule p a (J.erase m) u (l.erase m) τ) {n c M : ℤ}
    (e : n + (l.map d).sum = M) (e₁ : n + d m = c) (e₂ : c + ((l.erase m).map d).sum = M),
    CappedSystem.fold X B ha v J t l τ hs e = ((-1 : k) ^ passExp d m l) •
      (CappedSystem.fold X B ha v (J.erase m) u (l.erase m) τ hs' e₂ ∘ₗ
        CappedSystem.ins X B hm hJu hdu e₁ (X.sectMove A (ha m) hdu (d m) (v m)) ∘ₗ
          X.slab A htu hs.start hJu n)
  | J, t, [], τ, hs, hm, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [hs.1] at hm
  | J, t, i :: l, τ, hs, hm, u, htu, hu, hJu, hdu, hs', n, c, M, e, e₁, e₂ => by
    have hui : u ≤ a i := hu i (List.mem_cons_self)
    have hdi := IsSchedule.mem_sect_dom hm hdu hs.2.2.2.1 hui
    have hJi := hs.2.2.2.1
    by_cases him : i = m
    · subst him
      simp only [passExp, ↓reduceIte, zpow_zero, one_smul]
      have e₂' : c + (l.map d).sum = M := by simpa [List.erase_cons_head] using e₂
      have hs₀ : X.IsSchedule p a (J.erase i) u l τ := by simpa [List.erase_cons_head] using hs'
      rw [CappedSystem.fold_congr X B ha v (List.erase_cons_head i l) hs' hs₀ e₂ e₂',
          CappedSystem.fold_cons X B ha v hs e e₁ e₂', CappedSystem.fold_slab X B ha v hui
              hs₀.start hs.2.2.2.2.2 hs₀ e₂',
        ← X.slab_slab A htu hui hs.start hJu hJi]
      simp only [← LinearMap.comp_assoc]
      congr 1
      simp only [LinearMap.comp_assoc]
      rw [CappedSystem.slab_ins X B hm hui hJu hJi hdu hdi e₁, X.sectMove_apply A (ha i) hdu hdi,
          X.sectMove_self]
      simp only [LinearMap.id_apply]
    · have hml : m ∈ J.erase i := Finset.mem_erase.2 ⟨Ne.symm him, hm⟩
      have hil : i ∈ J.erase m := Finset.mem_erase.2 ⟨him, hs.1⟩
      have hlj : ∀ j ∈ l, a i ≤ a j := hs.2.2.2.2.2.le_height
      have hr := hs.2.2.2.2.2.erase hml hdi
      have hcons := List.erase_cons_tail (l := l) (show ¬(i == m) = true by simpa using him)
      simp only [passExp, if_neg him]
      have hs₀ : X.IsSchedule p a (J.erase m) u (i :: l.erase m) τ := hcons ▸ hs'
      have e₂₀ : c + ((i :: l.erase m).map d).sum = M := hcons ▸ e₂
      have hs'' := hs₀.2.2.2.2.2
      rw [CappedSystem.fold_congr X B ha v hcons hs' hs₀ e₂ e₂₀]
      have e₂' : c + d i + ((l.erase m).map d).sum = M := by
        simpa [hcons, add_assoc] using e₂
      have e' : n + d i + (l.map d).sum = M := by simpa [add_assoc] using e
      have em : n + d i + d m = c + d i := by rw [← e₁]; ring
      rw [CappedSystem.fold_cons X B ha v hs e rfl e',
        fold_pull hs.2.2.2.2.2 hml le_rfl hlj (hJi.erase hs.1 hs.2.2.2.2.1) hdi hr e' em e₂',
        X.slab_refl A, LinearMap.comp_id,
        ← CappedSystem.fold_linkCast X B ha v (Finset.erase_right_comm (a := i) (b := m)) hr hs''
            e₂']
      simp only [LinearMap.smul_comp, LinearMap.comp_assoc]
      rw [← LinearMap.comp_assoc (X.slab A _ _ _ n) (CappedSystem.ins X B hs.1 _ _ _ _),
        ← LinearMap.comp_assoc (X.slab A _ _ _ n) (_ ∘ₗ _) (X.linkCast A _ _ _ _),
        CappedSystem.ins_ins_cast X B him hs.1 hm hJi hs.2.2.2.2.1 hdi hml hil rfl e₁ em rfl,
        CappedSystem.fold_cons X B ha v hs₀ e₂₀ rfl e₂']
      simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, LinearMap.comp_assoc]
      rw [← zpow_add₀ (neg_ne_zero.2 (one_ne_zero (α := k))), add_comm (d i * d m),
        ← LinearMap.comp_assoc (X.slab A htu _ _ n) _ (X.slab A hui _ _ c),
        CappedSystem.slab_ins X B hm hui hJu hJi hdu hdi e₁, X.sectMove_apply A (ha m) hdu hdi,
        LinearMap.comp_assoc, X.slab_slab A htu hui]

/-- **The signed composite does not depend on the schedule.** -/
theorem fold_independent {a' : ι → ℝ} (ha' : ∀ i, (p, a' i) ∈ (X.sect i).dom)
    (v' : ∀ i, A.space (X.sectLink (ha' i)) (d i)) {r : ι → ℕ} (hr : Function.Injective r)
    (J : Finset ι) {t τ : ℝ} {l l' : List ι} (hs : X.IsSchedule p a J t l τ)
    (hs' : X.IsSchedule p a' J t l' τ)
    (hv : ∀ i ∈ J, v' i = X.sectMove A (ha i) (ha' i) (d i) (v i)) {n M : ℤ}
    (e : n + (l.map d).sum = M) (e' : n + (l'.map d).sum = M) :
    ((-1 : k) ^ koszulExp d r l) • CappedSystem.fold X B ha v J t l τ hs e =
      ((-1 : k) ^ koszulExp d r l') • CappedSystem.fold X B ha' v' J t l' τ hs' e' := by
  match l, l', hs, hs', e, e' with
  | [], [], hs, hs', e, e' => rfl
  | [], j :: l', hs, hs', _, _ => exact absurd hs'.1 (by simp [hs.1])
  | i :: l, [], hs, hs', _, _ => exact absurd hs.1 (by simp [hs'.1])
  | i :: l, j :: l', hs, hs', e, e' =>
    obtain ⟨m, hm, hmin⟩ := J.exists_min_image (fun i => X.height i p) ⟨i, hs.1⟩
    have hui : ∀ q ∈ i :: l, a i ≤ a q := fun q hq => by
      rcases List.mem_cons.1 hq with rfl | h
      exacts [le_rfl, hs.2.2.2.2.2.le_height q h]
    have huj : ∀ q ∈ j :: l', a' j ≤ a' q := fun q hq => by
      rcases List.mem_cons.1 hq with rfl | h
      exacts [le_rfl, hs'.2.2.2.2.2.le_height q h]
    obtain ⟨u, htu, hui', huj', hJu, hdu⟩ : ∃ u, t ≤ u ∧ u ≤ a i ∧ u ≤ a' j ∧
        X.IsLevel J (p, u) ∧ (p, u) ∈ (X.sect m).dom := by
      have low : ∀ {b : ι → ℝ} {q : ι}, q ∈ J → (p, b q) ∈ (X.sect q).dom →
          X.IsLevel J (p, b q) → (p, b q) ∈ (X.sect m).dom := fun {b q} hq hb hl => by
        rw [X.dom_sect'] at hb ⊢
        exact ⟨lt_of_le_of_lt (hmin q hq) hb.1, ((X.dom_family' J _).1 hl.mem).1 m hm⟩
      rcases le_total (a i) (a' j) with h | h
      · exact ⟨a i, hs.2.1, le_rfl, h, hs.2.2.2.1, low hs.1 hs.2.2.2.2.1 hs.2.2.2.1⟩
      · exact ⟨a' j, hs'.2.1, h, le_rfl, hs'.2.2.2.1, low hs'.1 hs'.2.2.2.2.1 hs'.2.2.2.1⟩
    have hru : X.IsSchedule p a J u (i :: l) τ :=
      ⟨hs.1, hui', hJu, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
    have hru' : X.IsSchedule p a' J u (j :: l') τ :=
      ⟨hs'.1, huj', hJu, hs'.2.2.2.1, hs'.2.2.2.2.1, hs'.2.2.2.2.2⟩
    have f : n + d m + (((i :: l).erase m).map d).sum = M := by
      rw [add_assoc, sum_map_erase d ((hs.mem_iff m).2 hm), e]
    have f' : n + d m + (((j :: l').erase m).map d).sum = M := by
      rw [add_assoc, sum_map_erase d ((hs'.mem_iff m).2 hm), e']
    have ih := fold_independent ha' v' hr (J.erase m) (hru.erase hm hdu) (hru'.erase hm hdu)
      (fun q hq => hv q (Finset.mem_of_mem_erase hq)) f f'
    rw [CappedSystem.fold_pull X B ha v hs hm htu (fun q hq => hui'.trans (hui q hq)) hJu hdu
        (hru.erase hm hdu) e rfl f,
      CappedSystem.fold_pull X B ha' v' hs' hm htu (fun q hq => huj'.trans (huj q hq)) hJu hdu
        (hru'.erase hm hdu) e' rfl f', smul_smul, smul_smul,
      neg_one_zpow_koszulExp_erase d r hr hs.nodup ((hs.mem_iff m).2 hm),
      neg_one_zpow_koszulExp_erase d r hr hs'.nodup ((hs'.mem_iff m).2 hm),
      hs.toFinset_eq.2, hs'.toFinset_eq.2, hv m hm, X.sectMove_apply A (ha m) (ha' m) hdu,
      mul_smul, mul_smul, ← LinearMap.smul_comp, ← LinearMap.smul_comp, ih]
    simp only [LinearMap.smul_comp]
termination_by J.card
decreasing_by exact Finset.card_erase_lt_of_mem hm

end FloerLinks.LasagnaMachine.CappedSystem

end
