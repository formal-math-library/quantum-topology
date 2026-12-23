import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.Exactness

/-!
# The laws on named cups, caps and dots give the laws on all generators

A normalised family in which cups in two places commute exactly satisfies all the laws of a
family of values.

## Main results

* `FoamCat.GenFamily.IsNormalised.isExact`.
-/

noncomputable section

open CategoryTheory

namespace FoamCat

variable {r : ℕ}

/-- A turnback does not change the shifts. -/
theorem eq_of_degree_zero {i : Fin r} {g : DottedTLGen} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (hg : g ≠ .dot) (hd : g.degree = t i - t' i) (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) :
    t' = t :=
  funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rcases g with ⟨⟨⟩⟩ | _ | _
      · exact absurd rfl hg
      all_goals exact (sub_eq_zero.1 hd.symm).symm
    · exact (ho j hj).1.symm

/-- A step determines its lower end. -/
theorem IsTurnStep.left_unique {i : Fin r} {m m' n : Fin r → ℕ} (h : IsTurnStep i m n)
    (h' : IsTurnStep i m' n) : m = m' :=
  funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · have := h.self.symm.trans h'.self
      omega
    · rw [← h.other j hj, h'.other j hj]

namespace GenFamily

variable {C : Type*} [Category C] {F : GenFamily C r} {i : Fin r} {a b : ℕ} {t t' : Fin r → ℤ}
  {m m' : Fin r → ℕ}

/-- Every cup is a named one. -/
theorem gen_cup (hn hm hd ho) : ∃ (h : a ≤ m i) (hs : IsTurnStep i m m') (e : t' = t),
    F.gen (t := t) (t' := t') (m := m) (m' := m') i .cup a b hn hm hd ho =
      F.cup t h hs ≫ eqToHom (congrArg (F.obj · m') e.symm) := by
  obtain rfl := eq_of_degree_zero Sum.inr_ne_inl hd ho
  have h : a ≤ m i := by simp [DottedTLGen.dom] at hn; omega
  have hs : IsTurnStep i m m' :=
    ⟨by simp [DottedTLGen.dom, DottedTLGen.cod] at hn hm; omega, fun j hj => (ho j hj).2.symm⟩
  exact ⟨h, hs, rfl, by rw [eqToHom_refl, Category.comp_id, cup_eq h hs rfl hn hm hd ho]⟩

/-- Every cap is a named one. -/
theorem gen_cap (hn hm hd ho) : ∃ (h : a ≤ m' i) (hs : IsTurnStep i m' m) (e : t' = t),
    F.gen (t := t) (t' := t') (m := m) (m' := m') i .cap a b hn hm hd ho =
      F.cap t h hs ≫ eqToHom (congrArg (F.obj · m') e.symm) := by
  obtain rfl := eq_of_degree_zero Sum.inr_ne_inl hd ho
  have h : a ≤ m' i := by simp [DottedTLGen.cod] at hm; omega
  have hs : IsTurnStep i m' m :=
    ⟨by simp [DottedTLGen.dom, DottedTLGen.cod] at hn hm; omega, fun j hj => (ho j hj).2⟩
  exact ⟨h, hs, rfl, by rw [eqToHom_refl, Category.comp_id, cap_eq h hs rfl hn hm hd ho]⟩

/-- Every dot is a named one. -/
theorem gen_dot (hn hm hd ho) : ∃ (h : a < m i) (hs : IsDotStep i t t') (e : m' = m),
    F.gen (t := t) (t' := t') (m := m) (m' := m') i .dot a b hn hm hd ho =
      F.dot m h hs ≫ eqToHom (congrArg (F.obj t') e.symm) := by
  obtain rfl : m' = m := funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp [DottedTLGen.dom, DottedTLGen.cod] at hn hm; omega
    · exact (ho j hj).2.symm
  have h : a < m' i := by simp [DottedTLGen.dom] at hn; omega
  have hs : IsDotStep i t t' := ⟨hd.symm, fun j hj => (ho j hj).1.symm⟩
  exact ⟨h, hs, rfl, by rw [eqToHom_refl, Category.comp_id, dot_eq h hs rfl hn hm hd ho]⟩

variable {k : Type} [Field k] [CharZero k] [Preadditive C] [Linear k C]

/-- **A normalised family in which cups in two places commute exactly satisfies all the laws.** -/
theorem IsNormalised.isExact (hF : F.IsNormalised k)
    (hsq : ∀ {i j : Fin r} {a c : ℕ} {t : Fin r → ℤ} {m m₁ m₂ m₃ : Fin r → ℕ} (_ : i ≠ j)
      (ha : a ≤ m i) (hc : c ≤ m j) (hi : IsTurnStep i m m₁) (hj : IsTurnStep j m m₂)
      (ha' : a ≤ m₂ i) (hc' : c ≤ m₁ j) (hi' : IsTurnStep i m₂ m₃) (hj' : IsTurnStep j m₁ m₃),
      F.cup t ha hi ≫ F.cup t hc' hj' = F.cup t hc hj ≫ F.cup t ha' hi') :
    F.IsExact k where
  interchange i g g' a q b {t t₁ t₂ t₃ m m₁ m₂ m₃} hn hm hd ho hn₁ hm₁ hd₁ ho₁ hn' hm' hd' ho'
      hn₂ hm₂ hd₂ ho₂ := by
    rcases g with ⟨⟨⟩⟩ | _ | _ <;> rcases g' with ⟨⟨⟩⟩ | _ | _
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_dot hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_dot hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_dot hn' hm' hd' ho'
      obtain ⟨h₄, s₄, _, e₄⟩ := F.gen_dot hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      exact hF.dot_dot h₁ h₂ s₁ s₂ s₃ s₄
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_dot hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_cup hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_cup hn' hm' hd' ho'
      obtain ⟨h₄, s₄, rfl, e₄⟩ := F.gen_dot hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      exact hF.dot_cup (if_neg fun h =>
        Nat.not_succ_le_self a ((Nat.le_add_right (a + 1) q).trans h.2)).symm
        h₂ s₂ h₁ h₄ s₁
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_dot hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_cap hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_cap hn' hm' hd' ho'
      obtain ⟨h₄, s₄, rfl, e₄⟩ := F.gen_dot hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      exact (hF.cap_dot (if_neg fun h =>
        Nat.not_succ_le_self a ((Nat.le_add_right (a + 1) q).trans h.2)).symm
        h₂ s₂ h₄ h₁ s₁).symm
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_cup hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_dot hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_dot hn' hm' hd' ho'
      obtain ⟨h₄, s₄, rfl, e₄⟩ := F.gen_cup hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      refine (hF.dot_cup ?_ h₁ s₁ h₃ h₂ s₂).symm
      simp [DottedTLGen.dom, DottedTLGen.cod, pastTurn]
      omega
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_cup hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_cup hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_cup hn' hm' hd' ho'
      obtain ⟨h₄, s₄, _, e₄⟩ := F.gen_cup hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      obtain rfl : m₂ = m₁ := s₃.eq_addTwo.trans s₁.eq_addTwo.symm
      refine hF.cup_cup_exact ?_ ?_ h₁ h₃ s₁ h₄ h₂ s₄
      all_goals simp [DottedTLGen.dom, DottedTLGen.cod] <;> omega
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_cup hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_cap hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_cap hn' hm' hd' ho'
      obtain ⟨h₄, s₄, _, e₄⟩ := F.gen_cup hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      obtain rfl : m₃ = m := s₂.left_unique s₁
      refine hF.cup_cap_exact ?_ ?_ h₄ h₃ s₄ h₁ h₂ s₁
      all_goals simp [DottedTLGen.dom, DottedTLGen.cod] <;> omega
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_cap hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_dot hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_dot hn' hm' hd' ho'
      obtain ⟨h₄, s₄, rfl, e₄⟩ := F.gen_cap hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      refine hF.cap_dot ?_ h₁ s₁ h₂ h₃ s₂
      simp [DottedTLGen.dom, DottedTLGen.cod, pastTurn]
      omega
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_cap hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_cup hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_cup hn' hm' hd' ho'
      obtain ⟨h₄, s₄, _, e₄⟩ := F.gen_cap hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      obtain rfl : m₃ = m := s₂.eq_addTwo.trans s₁.eq_addTwo.symm
      refine hF.cap_cup_exact ?_ ?_ h₁ h₂ s₁ h₄ h₃ s₃
      all_goals simp [DottedTLGen.dom, DottedTLGen.cod] <;> omega
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_cap hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_cap hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_cap hn' hm' hd' ho'
      obtain ⟨h₄, s₄, _, e₄⟩ := F.gen_cap hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      obtain rfl : m₂ = m₁ := (s₄.eq_addTwo).trans s₂.eq_addTwo.symm
      refine hF.cap_cap_exact ?_ ?_ h₄ h₂ s₂ h₁ h₃ s₁
      all_goals simp [DottedTLGen.dom, DottedTLGen.cod] <;> omega
  comm {i j} hij g g' a b c d {t t₁ t₂ t₃ m m₁ m₂ m₃} hn hm hd ho hn₁ hm₁ hd₁ ho₁ hn' hm' hd' ho'
      hn₂ hm₂ hd₂ ho₂ := by
    rcases g with ⟨⟨⟩⟩ | _ | _ <;> rcases g' with ⟨⟨⟩⟩ | _ | _
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_dot hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_dot hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_dot hn' hm' hd' ho'
      obtain ⟨h₄, s₄, _, e₄⟩ := F.gen_dot hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      exact hF.dot_dot h₁ h₂ s₁ s₂ s₃ s₄
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_dot hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_cup hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_cup hn' hm' hd' ho'
      obtain ⟨h₄, s₄, rfl, e₄⟩ := F.gen_dot hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      exact hF.dot_cup (if_neg fun h => hij h.1).symm h₂ s₂ h₁ h₄ s₁
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_dot hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_cap hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_cap hn' hm' hd' ho'
      obtain ⟨h₄, s₄, rfl, e₄⟩ := F.gen_dot hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      exact (hF.cap_dot (if_neg fun h => hij h.1).symm h₂ s₂ h₄ h₁ s₁).symm
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_cup hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_dot hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_dot hn' hm' hd' ho'
      obtain ⟨h₄, s₄, rfl, e₄⟩ := F.gen_cup hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      exact (hF.dot_cup (if_neg fun h => hij h.1.symm).symm h₁ s₁ h₃ h₂ s₂).symm
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_cup hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_cup hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_cup hn' hm' hd' ho'
      obtain ⟨h₄, s₄, _, e₄⟩ := F.gen_cup hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      exact hsq hij h₁ h₃ s₁ s₃ h₄ h₂ s₄ s₂
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_cup hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_cap hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_cap hn' hm' hd' ho'
      obtain ⟨h₄, s₄, _, e₄⟩ := F.gen_cup hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      simpa using hF.cup_cap_of_square (K := 1) hij h₄ h₃ s₄ s₃ h₁ h₂ s₁ s₂
        (by simpa using hsq hij h₄ h₃ s₄ s₃ h₁ h₂ s₁ s₂)
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_cap hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_dot hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_dot hn' hm' hd' ho'
      obtain ⟨h₄, s₄, rfl, e₄⟩ := F.gen_cap hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      exact hF.cap_dot (if_neg fun h => hij h.1.symm).symm h₁ s₁ h₂ h₃ s₂
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_cap hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_cup hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_cup hn' hm' hd' ho'
      obtain ⟨h₄, s₄, _, e₄⟩ := F.gen_cap hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      simpa using (hF.cup_cap_of_square (K := 1) hij.symm h₂ h₁ s₂ s₁ h₃ h₄ s₃ s₄
        (by simpa using hsq hij.symm h₂ h₁ s₂ s₁ h₃ h₄ s₃ s₄)).symm
    · obtain ⟨h₁, s₁, rfl, e₁⟩ := F.gen_cap hn hm hd ho
      obtain ⟨h₂, s₂, rfl, e₂⟩ := F.gen_cap hn₁ hm₁ hd₁ ho₁
      obtain ⟨h₃, s₃, rfl, e₃⟩ := F.gen_cap hn' hm' hd' ho'
      obtain ⟨h₄, s₄, _, e₄⟩ := F.gen_cap hn₂ hm₂ hd₂ ho₂
      simp only [e₁, e₂, e₃, e₄, eqToHom_refl, Category.comp_id]
      simpa using hF.cap_cap_of_square (K := 1) hij h₄ h₂ s₄ s₂ h₁ h₃ s₁ s₃
        (by simpa using hsq hij h₄ h₂ s₄ s₂ h₁ h₃ s₁ s₃)
  zigzag i a b {t m m'} hn hm hd ho hn' hm' hd' ho' := by
    obtain ⟨h, hs, _, e⟩ := F.gen_cup hn hm hd ho
    obtain ⟨h', hs', _, e'⟩ := F.gen_cap hn' hm' hd' ho'
    rw [e, e', eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]
    exact hF.zigzag t h' hs
  zigzag' i a b {t m m'} hn hm hd ho hn' hm' hd' ho' := by
    obtain ⟨h, hs, _, e⟩ := F.gen_cup hn hm hd ho
    obtain ⟨h', hs', _, e'⟩ := F.gen_cap hn' hm' hd' ho'
    rw [e, e', eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]
    exact hF.zigzag' t h hs
  circle i a b {t m m'} hn hm hd ho hn' hm' hd' ho' := by
    obtain ⟨h, hs, _, e⟩ := F.gen_cup hn hm hd ho
    obtain ⟨h', hs', _, e'⟩ := F.gen_cap hn' hm' hd' ho'
    rw [e, e', eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]
    exact hF.circle t h hs
  dotCap i a b {t t' m m'} hn hm hd ho hn' hm' hd' ho' hn₃ hm₃ hd₃ ho₃ := by
    obtain ⟨h, hs, _, e⟩ := F.gen_dot hn hm hd ho
    obtain ⟨h', hs', _, e'⟩ := F.gen_dot hn' hm' hd' ho'
    obtain ⟨h₃, hs₃, _, e₃⟩ := F.gen_cap hn₃ hm₃ hd₃ ho₃
    simp only [e, e', e₃, eqToHom_refl, Category.comp_id]
    exact hF.dotCap h₃ hs₃ hs h h'
  dotCup i a b {t t' m m'} hn hm hd ho hn' hm' hd' ho' hn₃ hm₃ hd₃ ho₃ := by
    obtain ⟨h, hs, _, e⟩ := F.gen_dot hn hm hd ho
    obtain ⟨h', hs', _, e'⟩ := F.gen_dot hn' hm' hd' ho'
    obtain ⟨h₃, hs₃, _, e₃⟩ := F.gen_cup hn₃ hm₃ hd₃ ho₃
    simp only [e, e', e₃, eqToHom_refl, Category.comp_id]
    exact hF.dotCup h₃ hs₃ hs h h'
  dotSq i a b {t t' t'' m} hn hm hd ho hn' hm' hd' ho' := by
    obtain ⟨h, hs, _, e⟩ := F.gen_dot hn hm hd ho
    obtain ⟨h', hs', _, e'⟩ := F.gen_dot hn' hm' hd' ho'
    simp only [e, e', eqToHom_refl, Category.comp_id]
    exact hF.dotSq h hs hs'
  neck i a b {t t' m m'} hn hm hd ho hn' hm' hd' ho' hn₃ hm₃ hd₃ ho₃ hn₄ hm₄ hd₄ ho₄ hn₅ hm₅ hd₅
      ho₅ hn₆ hm₆ hd₆ ho₆ := by
    obtain ⟨h, hs, _, e⟩ := F.gen_dot hn hm hd ho
    obtain ⟨h', hs', _, e'⟩ := F.gen_dot hn' hm' hd' ho'
    obtain ⟨h₃, hs₃, _, e₃⟩ := F.gen_cap hn₃ hm₃ hd₃ ho₃
    obtain ⟨h₄, hs₄, _, e₄⟩ := F.gen_cup hn₄ hm₄ hd₄ ho₄
    obtain ⟨h₅, hs₅, _, e₅⟩ := F.gen_cap hn₅ hm₅ hd₅ ho₅
    obtain ⟨h₆, hs₆, _, e₆⟩ := F.gen_cup hn₆ hm₆ hd₆ ho₆
    simp only [e, e', e₃, e₄, e₅, e₆, eqToHom_refl, Category.comp_id]
    exact hF.neck_exact h₃ hs₃ hs h h'

end GenFamily

end FoamCat
