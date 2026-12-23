/-
Multilinear functors that agree on cups, caps and one dot up to scalars.
-/
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.GeneratorUniqueness
import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.Rigidity

/-!
# Multilinear functors up to scalars on the generators

By the neck relation, the scalar by which the dots on one strand correspond under isomorphisms of
two functors is that of the dots on the next strand.  So functors of tuples are isomorphic if their
cups and caps correspond up to any scalars and the dots on the first strands up to scalars that do
not depend on the shifts.

## Main results

* `FurtherNotions.KirbyFixes.nonempty_iso_of_generatorMaps`.
-/

open CategoryTheory FoamCat FoamCat.ShiftedDottedTL

noncomputable section

namespace FurtherNotions.KirbyFixes

section OnePlace

variable {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  {G G' : ShiftedDottedTL k ⥤ C} {e : ∀ X, G.obj X ≅ G'.obj X}

/-- Sums of maps that correspond up to one scalar do so too. -/
private theorem intertwines_add [G.Additive] [G'.Additive] {X Y : ShiftedDottedTL k} {f g : X ⟶ Y}
    {c : k} (hf : Intertwines e f c) (hg : Intertwines e g c) : Intertwines e (f + g) c := by
  rw [Intertwines, G.map_add, G'.map_add, Preadditive.add_comp, Preadditive.comp_add, smul_add]
  exact congrArg₂ _ hf hg

/-- Differences of maps that correspond up to one scalar do so too. -/
private theorem intertwines_sub [G.Additive] [G'.Additive] {X Y : ShiftedDottedTL k} {f g : X ⟶ Y}
    {c : k} (hf : Intertwines e f c) (hg : Intertwines e g c) : Intertwines e (f - g) c := by
  rw [Intertwines, G.map_sub, G'.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, smul_sub]
  exact congrArg₂ _ hf hg

variable [CharZero k]

/-- An endomorphism whose square is its double corresponds exactly, if it does so up to a unit. -/
private theorem intertwines_one_of_sq [G.Additive] [G.Linear k] [G'.Additive] [G'.Linear k]
    {X : ShiftedDottedTL k} {f : X ⟶ X} (hf : f ≫ f = (2 : k) • f) {c : kˣ}
    (hc : Intertwines e f (c : k)) : Intertwines e f (1 : k) := by
  by_cases h0 : G.map f = 0
  · rw [Intertwines, h0, Limits.zero_comp, eq_comm, smul_eq_zero, or_iff_right c.ne_zero] at hc
    rw [Intertwines, h0, hc, Limits.zero_comp, smul_zero]
  · have h2 : Intertwines e (f ≫ f) (c : k) := by
      rw [hf, Intertwines, G.map_smul, G'.map_smul, Linear.smul_comp, hc, Linear.comp_smul,
        smul_comm]
    have := (hc.comp hc).unique (by
      rw [hf, G.map_smul]
      exact smul_ne_zero two_ne_zero h0) h2
    rwa [show (c : k) = 1 from mul_left_cancel₀ c.ne_zero (this.trans (mul_one _).symm)] at hc

variable [G.Additive] [G.Linear k] [G'.Additive] [G'.Linear k]

/-- **The scalar of a dot is that of the dot on the next strand**, if the caps and cups between the
two strands correspond up to units. -/
theorem intertwines_dot_succ {t s : ℤ} {n m a b : ℕ}
    (h₁ : a + DottedTLGen.dot.dom + (b + 1) = n) (h₂ : a + DottedTLGen.dot.cod + (b + 1) = n)
    (h₃ : a + 1 + DottedTLGen.dot.dom + b = n) (h₄ : a + 1 + DottedTLGen.dot.cod + b = n)
    (h₅ : a + DottedTLGen.cap.dom + b = n) (h₆ : a + DottedTLGen.cap.cod + b = m)
    (h₇ : a + DottedTLGen.cup.dom + b = m) (h₈ : a + DottedTLGen.cup.cod + b = n)
    (hd : DottedTLGen.dot.degree = t - s)
    (hcap : ∀ u, ∃ c : kˣ,
      Intertwines e (gen (t := u) (s := u) .cap a b h₅ h₆ (sub_self u).symm) (c : k))
    (hcup : ∀ u, ∃ c : kˣ,
      Intertwines e (gen (t := u) (s := u) .cup a b h₇ h₈ (sub_self u).symm) (c : k))
    {c : k} (hc : Intertwines e (gen .dot a (b + 1) h₁ h₂ hd) c) :
    Intertwines e (gen .dot (a + 1) b h₃ h₄ hd) c := by
  let v (u : ℤ) : obj k u n ⟶ obj k u n :=
    gen (t := u) (s := u) .cap a b h₅ h₆ (sub_self u).symm ≫
      gen (s := u) .cup a b h₇ h₈ (sub_self u).symm
  have turn : ∀ u, Intertwines e (v u) (1 : k) := fun u => by
    obtain ⟨x, hx⟩ := hcap u
    obtain ⟨y, hy⟩ := hcup u
    refine intertwines_one_of_sq (c := x * y) ?_ (by rw [Units.val_mul]; exact hx.comp hy)
    have h : gen (k := k) (t := u) (s := u) .cup a b h₇ h₈ (sub_self u).symm ≫
        gen (s := u) .cap a b h₅ h₆ (sub_self u).symm = (2 : k) • 𝟙 _ :=
      Subtype.ext (DottedTL.cup_cap_self rfl rfl h₇ h₈ h₅ h₆)
    simp only [v, Category.assoc]
    rw [reassoc_of% h, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  have neck : gen (k := k) .dot (a + 1) b h₃ h₄ hd =
      gen .dot a (b + 1) h₁ h₂ hd ≫ v s + v t ≫ gen .dot a (b + 1) h₁ h₂ hd -
        gen .dot a (b + 1) h₁ h₂ hd := by
    refine eq_sub_of_add_eq' (Eq.trans ?_ (congrArg (_ + ·) (Category.assoc _ _ _).symm))
    exact Subtype.ext (DottedTL.neck_cut rfl rfl rfl rfl h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈)
  rw [neck]
  exact intertwines_sub (intertwines_add (by simpa using hc.comp (turn s))
    (by simpa using (turn t).comp hc)) hc

end OnePlace

section Places

variable {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C] {r : ℕ}
  {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ C} (e : ∀ X, Φ.obj X ≅ Φ'.obj X)

/-- A generator in one place corresponds up to the same scalars as in the functors of that place. -/
private theorem intertwines_line_iff {i : Fin r} {g : DottedTLGen} {a b l l' : ℕ} {u v : ℤ}
    {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} (hn : a + g.dom + b = l) (hm : a + g.cod + b = l')
    (hd : g.degree = u - v) (ht : t i = u) (ht' : t' i = v) (hl : m i = l) (hl' : m' i = l')
    (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) {rest : {j : Fin r // j ≠ i} → ShiftedDottedTL k}
    (hr : ∀ j : {j : Fin r // j ≠ i}, rest j = obj k (t j) (m j)) {c : k} :
    Intertwines (Φ := Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ)
        (Φ' := Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ') (fun _ => e _)
        (gen g a b hn hm hd) c ↔
      Intertwines e (genAt (t := t) (t' := t') (m := m) (m' := m') i g a b (hn.trans hl.symm)
        (hm.trans hl'.symm) (by rw [ht, ht', hd]) ho) c := by
  have move : ∀ {X Y : Fin r → ShiftedDottedTL k} (h : X = Y), Intertwines e (eqToHom h) (1 : k) :=
    fun h => by subst h; simp [Intertwines]
  obtain ⟨h₁, h₂, h⟩ := line_map_gen (k := k) i g a b hn hm hd rest ht ht' hl hl' ho hr
  change Intertwines e ((Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i).map
    (gen g a b hn hm hd)) c ↔ _
  rw [h]
  refine ⟨fun hc => ?_, fun hc => by simpa using (move h₁).comp (hc.comp (move h₂))⟩
  simpa using (move h₁.symm).comp (hc.comp (move h₂.symm))

/-- **The dots in one place correspond up to the scalar of the dot on the first strand**, if all
caps and cups correspond up to units. -/
theorem intertwines_dot [CharZero k] (hΦ : LinearInEach Φ) (hΦ' : LinearInEach Φ')
    (hturn : ∀ {i : Fin r} {g : DottedTLGen} {a b : ℕ} {t : Fin r → ℤ} {m m' : Fin r → ℕ}
      (hn hm hd ho), g ≠ .dot → ∃ c : kˣ, Intertwines e
        (genAt (t := t) (t' := t) (m := m) (m' := m') i g a b hn hm hd ho) (c : k))
    {i : Fin r} {t t' : Fin r → ℤ} {m : Fin r → ℕ} {c : k}
    (hdot : ∀ {b : ℕ} (hn hm hd ho),
      Intertwines e (genAt (t := t) (t' := t') (m := m) (m' := m) i .dot 0 b hn hm hd ho) c)
    {a b : ℕ} (hn hm hd ho) :
    Intertwines e (genAt (t := t) (t' := t') (m := m) (m' := m) i .dot a b hn hm hd ho) c := by
  induction a generalizing b with
  | zero => exact hdot hn hm hd ho
  | succ a ih =>
    have h1 : a + DottedTLGen.dot.dom + (b + 1) = m i := by rw [← hn]; omega
    let rest : {j : Fin r // j ≠ i} → ShiftedDottedTL k := fun j => obj k (t j) (m j)
    have := (hΦ i rest).1
    have := (hΦ i rest).2
    have := (hΦ' i rest).1
    have := (hΦ' i rest).2
    have h5 : a + DottedTLGen.cap.dom + b = m i := by
      rw [← hn]; simp only [DottedTLGen.dom]
    refine (intertwines_line_iff e hn hm hd rfl rfl rfl rfl ho fun _ => rfl).1
      (intertwines_dot_succ h1 h1 hn hm h5 (m := a + b) rfl rfl h5 hd (fun u => ?_) (fun u => ?_)
        ((intertwines_line_iff e h1 h1 hd rfl rfl rfl rfl ho fun _ => rfl).2 (ih h1 h1)))
    · obtain ⟨x, hx⟩ := hturn (t := Function.update t i u) (m := m)
        (m' := Function.update m i (a + b)) (i := i) (g := .cap) (a := a) (b := b) h5
        (by simp [DottedTLGen.cod]) (by simp [DottedTLGen.degree]) (fun j hj => by simp [hj]) nofun
      exact ⟨x, (intertwines_line_iff e h5 rfl (sub_self u).symm (Function.update_self ..)
        (Function.update_self ..) rfl (Function.update_self ..) (fun j hj => by simp [hj])
        fun j => by simp [j.2]).2 hx⟩
    · obtain ⟨x, hx⟩ := hturn (t := Function.update t i u) (m := Function.update m i (a + b))
        (m' := m) (i := i) (g := .cup) (a := a) (b := b)
        (by simp [DottedTLGen.dom]) h5 (by simp [DottedTLGen.degree]) (fun j hj => by simp [hj])
        nofun
      exact ⟨x, (intertwines_line_iff e (g := .cup) rfl h5 (sub_self u).symm
        (Function.update_self ..) (Function.update_self ..) (Function.update_self ..) rfl
        (fun j hj => by simp [hj]) fun j => by simp [j.2]).2 hx⟩

end Places

open KirbyColour

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

variable {n : ℕ} {k : Type} [Field k] [CharZero k] {Φ Φ' : MultilinearFunctor k n}

/-- **Multilinear functors that agree on the generators up to scalars are isomorphic**: given
isomorphisms at the tuples of powers, the cups and caps may correspond up to any scalars, and the
dots on the first strands up to scalars that do not depend on the shifts. -/
theorem nonempty_iso_of_generatorMaps
    (e : ∀ t m, Φ.toFunctor.obj (powers k t m) ≅ Φ'.toFunctor.obj (powers k t m))
    (hcup : ∀ t m i j, ∀ hj : j ≤ m i, ∃ c : kˣ,
      Φ.toFunctor.map (cupAt t m i j hj) ≫ (e t (addPair m i)).hom =
        (c : k) • ((e t m).hom ≫ Φ'.toFunctor.map (cupAt t m i j hj)))
    (hcap : ∀ t m i j, ∀ hj : j ≤ m i, ∃ c : kˣ,
      Φ.toFunctor.map (capAt t m i j hj) ≫ (e t m).hom =
        (c : k) • ((e t (addPair m i)).hom ≫ Φ'.toFunctor.map (capAt t m i j hj)))
    (hdot : ∀ m i, ∀ h : 0 < m i, ∃ c : kˣ, ∀ t,
      Φ.toFunctor.map (dotAt t m ⟨i, ⟨0, h⟩⟩) ≫ (e (t - Pi.single i 2) m).hom =
        (c : k) • ((e t m).hom ≫ Φ'.toFunctor.map (dotAt t m ⟨i, ⟨0, h⟩⟩))) :
    Nonempty (Φ.toFunctor ≅ Φ'.toFunctor) := by
  choose T M hTM using exists_eq_powerTuple (k := k) (r := n)
  let e' (X : Fin n → ShiftedDottedTL k) : Φ.toFunctor.obj X ≅ Φ'.toFunctor.obj X :=
    Φ.toFunctor.mapIso (eqToIso (hTM X)) ≪≫ e (T X) (M X) ≪≫
      Φ'.toFunctor.mapIso (eqToIso (hTM X).symm)
  have he' : ∀ t m, e' (powerTuple k t m) = e t m := by
    intro t m
    have key : ∀ (T M) (h : powers k t m = powers k T M),
        Φ.toFunctor.mapIso (eqToIso h) ≪≫ e T M ≪≫ Φ'.toFunctor.mapIso (eqToIso h.symm) =
          e t m := by
      intro T M h
      obtain ⟨rfl, rfl⟩ := powerTuple_inj h
      simp
    exact key _ _ (hTM _)
  have turn : ∀ {i : Fin n} {g : DottedTLGen} {a b : ℕ} {t t' : Fin n → ℤ} {m m' : Fin n → ℕ}
      (hn hm hd ho), g ≠ .dot → ∃ c : kˣ, Intertwines e'
        (genAt (t := t) (t' := t') (m := m) (m' := m') i g a b hn hm hd ho) (c : k) := by
    intro i g a b t t' m m' hn hm hd ho hg
    simp only [Intertwines, he']
    obtain rfl : t' = t := funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · have : g.degree = 0 := by rcases g with ⟨⟨⟩⟩ | _ | _ <;> first | exact absurd rfl hg | rfl
        omega
      · exact (ho l h).1.symm
    rcases g with ⟨⟨⟩⟩ | (_ | _)
    · exact absurd rfl hg
    · obtain rfl : m' = addPair m i := funext fun l => by
        rcases eq_or_ne l i with rfl | h
        · simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm; simp [addPair]; omega
        · simp [addPair, h, (ho l h).2]
      simp only [DottedTLGen.dom] at hn
      obtain rfl : b = m i - a := by omega
      rw [← cupAt_eq_genAt t' m i a (by omega) hn hm hd ho]
      exact hcup _ _ _ _ _
    · obtain rfl : m = addPair m' i := funext fun l => by
        rcases eq_or_ne l i with rfl | h
        · simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm; simp [addPair]; omega
        · simp [addPair, h, (ho l h).2]
      simp only [DottedTLGen.cod] at hm
      obtain rfl : b = m' i - a := by omega
      rw [← capAt_eq_genAt t' m' i a (by omega) hn hm hd ho]
      exact hcap _ _ _ _ _
  choose δ hδ using hdot
  have dot : ∀ {i : Fin n} {a b : ℕ} {t t' : Fin n → ℤ} {m m' : Fin n → ℕ} (hn hm hd ho),
      Intertwines e' (genAt (t := t) (t' := t') (m := m) (m' := m') i .dot a b hn hm hd ho)
        ((if h : 0 < m i then δ m i h else 1 : kˣ) : k) := by
    intro i a b t t' m m' hn hm hd ho
    have hi : 0 < m i := by simp only [DottedTLGen.dom] at hn; omega
    obtain rfl : m' = m := funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · exact hm.symm.trans hn
      · exact (ho l h).2.symm
    refine intertwines_dot e' Φ.linearInEach Φ'.linearInEach turn (fun {b'} hn hm hd ho => ?_)
      hn hm hd ho
    obtain rfl : t' = t - Pi.single i 2 := funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · simp only [DottedTLGen.degree] at hd; simp; omega
      · simp [h, (ho l h).1]
    obtain rfl : b' = m' i - 1 - 0 := by simp only [DottedTLGen.dom] at hn; omega
    rw [dif_pos hi, ← dotAt_eq_genAt t m' ⟨i, ⟨0, hi⟩⟩ hn hm hd ho]
    simp only [Intertwines, he']
    exact hδ m' i hi t
  refine nonempty_iso_of_generators Φ.linearInEach Φ'.linearInEach e
    (fun i m => if h : 0 < m i then δ m i h else 1) (fun g t m i a b hn hg => ?_)
    fun t m i a b hn => ?_
  · simpa only [genAt_eq_tupleGen, Intertwines, he'] using
      turn (t := t) (t' := Function.update t i (t i - g.degree)) (m := m)
        (m' := Function.update m i (a + g.cod + b)) hn (by simp) (by simp)
        (fun j hj => by simp [hj]) hg
  · simpa only [genAt_eq_tupleGen, Intertwines, he'] using
      dot (t := t) (t' := Function.update t i (t i - DottedTLGen.dot.degree)) (m := m)
        (m' := Function.update m i (a + DottedTLGen.dot.cod + b)) hn (by simp) (by simp)
        (fun j hj => by simp [hj])

end FurtherNotions.KirbyFixes

end
