import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.Lines
import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.Potential
import Mathlib.Algebra.CharZero.Defs

/-!
# Functors of tuples that agree on generators up to scalars

Two functors of tuples, linear in each place, with isomorphic objects, such that cups and caps
correspond up to invertible scalars and dots exactly, are naturally isomorphic. Zigzags and circles
make the scalars of a cup independent of its position, and the potential of these scalars rescales
the isomorphisms; a dot that is not zero forces equal scalars at its two ends.

## Main results

* `FoamCat.nonempty_iso_of_dots_exact`.
-/

noncomputable section

open CategoryTheory

namespace FoamCat

open ShiftedDottedTL

section Intertwines

variable {k : Type} [Field k] {D : Type*} [Category D] {C : Type*} [Category C] [Preadditive C]
  [Linear k C] {Φ Φ' : D ⥤ C}

/-- The images of `f` correspond under the isomorphisms `e` up to the scalar `c`. -/
def Intertwines (e : ∀ X, Φ.obj X ≅ Φ'.obj X) {X Y : D} (f : X ⟶ Y) (c : k) : Prop :=
  Φ.map f ≫ (e Y).hom = c • ((e X).hom ≫ Φ'.map f)

variable {e : ∀ X, Φ.obj X ≅ Φ'.obj X} {X Y Z : D}

/-- Scalars multiply under composition. -/
theorem Intertwines.comp {f : X ⟶ Y} {g : Y ⟶ Z} {c d : k} (hf : Intertwines e f c)
    (hg : Intertwines e g d) : Intertwines e (f ≫ g) (c * d) := by
  rw [Intertwines, Φ.map_comp, Category.assoc, hg, Linear.comp_smul, ← Category.assoc, hf,
    Linear.smul_comp, smul_smul, Φ'.map_comp, Category.assoc, mul_comm]

/-- The scalar of a map that is not killed is unique. -/
theorem Intertwines.unique {f : X ⟶ Y} {c d : k} (hf : Φ.map f ≠ 0) (hc : Intertwines e f c)
    (hd : Intertwines e f d) : c = d := by
  by_contra hne
  have h : (c - d) • ((e X).hom ≫ Φ'.map f) = 0 := by rw [sub_smul, ← hc, ← hd, sub_self]
  rw [smul_eq_zero, or_iff_right (sub_ne_zero.2 hne)] at h
  rw [Intertwines, h, smul_zero] at hc
  exact hf ((cancel_mono (e Y).hom).1 (hc.trans Limits.zero_comp.symm))

/-- A map whose two images are the same nonzero multiple of the identity corresponds exactly. -/
theorem Intertwines.eq_one {f : X ⟶ X} {c q : k} (hX : 𝟙 (Φ.obj X) ≠ 0) (hq : q ≠ 0)
    (hΦ : Φ.map f = q • 𝟙 (Φ.obj X)) (hΦ' : Φ'.map f = q • 𝟙 (Φ'.obj X))
    (hc : Intertwines e f c) : c = 1 := by
  refine hc.unique ?_ ?_
  · rw [hΦ, ne_eq, smul_eq_zero, not_or]
    exact ⟨hq, hX⟩
  · simp [Intertwines, hΦ, hΦ']

end Intertwines

variable {k : Type} [Field k] {r : ℕ} {C : Type*} [Category C] [Preadditive C] [Linear k C]

variable {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ C}

/-- Two generators in one place that compose to a multiple of the identity do so in the image. -/
theorem LinearInEach.map_genAt_comp (hlin : LinearInEach Φ) {i : Fin r} {g g' : DottedTLGen}
    {a b a' b' : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} (hn : a + g.dom + b = m i)
    (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
    (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) (hn' : a' + g'.dom + b' = m' i)
    (hm' : a' + g'.cod + b' = m i) (hd' : g'.degree = t' i - t i)
    (ho' : ∀ j, j ≠ i → t' j = t j ∧ m' j = m j) (c : k)
    (h : gen (k := k) g a b hn hm hd ≫ gen g' a' b' hn' hm' hd' = c • 𝟙 _) :
    Φ.map (genAt i g a b hn hm hd ho ≫ genAt i g' a' b' hn' hm' hd' ho') =
      c • 𝟙 (Φ.obj (powerTuple k t m)) := by
  let rest : {j : Fin r // j ≠ i} → ShiftedDottedTL k := fun j => obj k (t j) (m j)
  let L := Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i
  obtain ⟨h₁, h₂, e₁⟩ := line_map_gen (t := t) (t' := t') (m := m) (m' := m') i g a b hn hm hd rest
    rfl rfl rfl rfl ho fun _ => rfl
  obtain ⟨h₃, h₄, e₂⟩ := line_map_gen (t := t') (t' := t) (m := m') (m' := m) i g' a' b' hn' hm'
    hd' rest rfl rfl rfl rfl ho' fun j => by simp [rest, ho j j.2]
  have e : genAt i g a b hn hm hd ho ≫ genAt i g' a' b' hn' hm' hd' ho' =
      eqToHom h₁.symm ≫ L.map (gen g a b hn hm hd ≫ gen g' a' b' hn' hm' hd') ≫
        eqToHom h₁ := by
    rw [L.map_comp, e₁, e₂]
    simp
  have hid : L.map (𝟙 (obj k (t i) (m i))) = 𝟙 _ := L.map_id _
  rw [e, h, Φ.map_comp, Φ.map_comp]
  erw [(hlin i rest).2.map_smul (𝟙 _) c]
  rw [Linear.smul_comp, Linear.comp_smul]
  change c • (_ ≫ Φ.map (L.map (𝟙 _)) ≫ _) = _
  rw [hid, Φ.map_id]
  simp [eqToHom_map]

/-- A cup then the cap at the same place is twice the identity. -/
theorem LinearInEach.map_cup_cap_self (hlin : LinearInEach Φ) {i : Fin r} {a b : ℕ}
    {t : Fin r → ℤ} {m m' : Fin r → ℕ} (hn : a + DottedTLGen.cup.dom + b = m i)
    (hm : a + DottedTLGen.cup.cod + b = m' i) (ho : ∀ j, j ≠ i → t j = t j ∧ m j = m' j)
    (hn' : a + DottedTLGen.cap.dom + b = m' i) (hm' : a + DottedTLGen.cap.cod + b = m i)
    (ho' : ∀ j, j ≠ i → t j = t j ∧ m' j = m j) (hd : DottedTLGen.cup.degree = t i - t i)
    (hd' : DottedTLGen.cap.degree = t i - t i) :
    Φ.map (genAt i .cup a b hn hm hd ho ≫ genAt i .cap a b hn' hm' hd' ho') =
      (2 : k) • 𝟙 (Φ.obj (powerTuple k t m)) :=
  hlin.map_genAt_comp hn hm hd ho hn' hm' hd' ho' 2
    (Subtype.ext (DottedTL.cup_cap_self rfl rfl hn hm hn' hm'))

/-- A cup then the cap one place to the left is the identity. -/
theorem LinearInEach.map_cup_cap_zigzag (hlin : LinearInEach Φ) {i : Fin r} {a b : ℕ}
    {t : Fin r → ℤ} {m m' : Fin r → ℕ} (hn : (a + 1) + DottedTLGen.cup.dom + b = m i)
    (hm : (a + 1) + DottedTLGen.cup.cod + b = m' i) (ho : ∀ j, j ≠ i → t j = t j ∧ m j = m' j)
    (hn' : a + DottedTLGen.cap.dom + (b + 1) = m' i)
    (hm' : a + DottedTLGen.cap.cod + (b + 1) = m i)
    (ho' : ∀ j, j ≠ i → t j = t j ∧ m' j = m j) (hd : DottedTLGen.cup.degree = t i - t i)
    (hd' : DottedTLGen.cap.degree = t i - t i) :
    Φ.map (genAt i .cup (a + 1) b hn hm hd ho ≫ genAt i .cap a (b + 1) hn' hm' hd' ho') =
      (1 : k) • 𝟙 (Φ.obj (powerTuple k t m)) :=
  hlin.map_genAt_comp hn hm hd ho hn' hm' hd' ho' 1 (by
    rw [one_smul]
    exact Subtype.ext (DottedTL.cup_cap_right rfl rfl hn hm hn' hm'))

variable [CharZero k]

/-- A cup after a map that is not killed does not kill it. -/
theorem LinearInEach.map_comp_cup_ne_zero (hlin : LinearInEach Φ) {i : Fin r} {b : ℕ}
    {t : Fin r → ℤ} {m : Fin r → ℕ} {W : Fin r → ShiftedDottedTL k} (h : W ⟶ powerTuple k t m)
    (hn : 0 + DottedTLGen.cup.dom + b = m i) (hm : 0 + DottedTLGen.cup.cod + b = addTwo m i i)
    (hd : DottedTLGen.cup.degree = t i - t i) (ho : ∀ j, j ≠ i → t j = t j ∧ m j = addTwo m i j)
    (hne : Φ.map h ≠ 0) : Φ.map (h ≫ genAt i .cup 0 b hn hm hd ho) ≠ 0 := by
  intro h0
  have hn' : 0 + DottedTLGen.cap.dom + b = addTwo m i i := by
    rw [← hm]; rfl
  have hm' : 0 + DottedTLGen.cap.cod + b = m i := by rw [← hn]; rfl
  have := hlin.map_cup_cap_self hn hm ho hn' hm' (fun j hj => ⟨rfl, (ho j hj).2.symm⟩) hd hd
  have e := congrArg (Φ.map h ≫ ·) this
  simp only [← Φ.map_comp, ← Category.assoc] at e
  rw [Φ.map_comp, h0, Limits.zero_comp, Linear.comp_smul, Category.comp_id, eq_comm,
    smul_eq_zero] at e
  exact e.elim two_ne_zero hne

/-- Two functors linear in each place whose objects correspond, with cups and caps up to
invertible scalars and dots exactly, are isomorphic. -/
theorem nonempty_iso_of_dots_exact (hΦ : LinearInEach Φ) (hΦ' : LinearInEach Φ')
    (e : ∀ X, Φ.obj X ≅ Φ'.obj X)
    (hturn : ∀ (i : Fin r) (g : DottedTLGen) (a b : ℕ) (t t' : Fin r → ℤ) (m m' : Fin r → ℕ)
      (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
      (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j), g ≠ .dot →
        ∃ c : kˣ, Intertwines e (genAt (k := k) i g a b hn hm hd ho) (c : k))
    (hdot : ∀ (i : Fin r) (a b : ℕ) (t t' : Fin r → ℤ) (m m' : Fin r → ℕ)
      (hn : a + DottedTLGen.dot.dom + b = m i) (hm : a + DottedTLGen.dot.cod + b = m' i)
      (hd : DottedTLGen.dot.degree = t i - t' i) (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j),
        Intertwines e (genAt (k := k) i .dot a b hn hm hd ho) (1 : k)) :
    Nonempty (Φ ≅ Φ') := by
  classical
  let NZ (t : Fin r → ℤ) (m : Fin r → ℕ) : Prop := 𝟙 (Φ.obj (powerTuple k t m)) ≠ 0
  have addTwo_self : ∀ (m : Fin r → ℕ) i, addTwo m i i = m i + 2 := fun m i =>
    Function.update_self ..
  have addTwo_other : ∀ (m : Fin r → ℕ) {i j}, j ≠ i → addTwo m i j = m j := fun m _ _ h =>
    Function.update_of_ne h ..
  have exCup : ∀ i (t : Fin r → ℤ) (m : Fin r → ℕ), ∃ c : kˣ,
      Intertwines e (genAt (k := k) (t := t) (t' := t) (m := m) (m' := addTwo m i) i .cup 0 (m i)
        (Nat.zero_add _) (by rw [addTwo_self]; exact Nat.add_comm _ _) (sub_self _).symm
        fun j hj => ⟨rfl, (addTwo_other m hj).symm⟩) (c : k) := fun i t m =>
    hturn i .cup 0 (m i) t t m (addTwo m i) _ _ _ _ Sum.inr_ne_inl
  choose u hu using exCup
  -- a cup at the first place, whatever the proofs
  have hu0 : ∀ i t (m : Fin r → ℕ) b hn hm hd ho,
      Intertwines e (genAt (k := k) (t := t) (t' := t) (m := m) (m' := addTwo m i) i .cup 0 b
        hn hm hd ho) (u i t m : k) := by
    intro i t m b hn hm hd ho
    obtain rfl : b = m i := by simpa [DottedTLGen.dom] using hn
    exact hu i t m
  have nzUp : ∀ i t m, NZ t m → NZ t (addTwo m i) := by
    intro i t m h h0
    have hne := hΦ.map_comp_cup_ne_zero (W := powerTuple k t m) (𝟙 _) (i := i) (b := m i)
      (Nat.zero_add _) (by rw [addTwo_self]; exact Nat.add_comm _ _) (sub_self (t i)).symm
      (fun j hj => ⟨rfl, (addTwo_other m hj).symm⟩) (by rwa [Φ.map_id])
    rw [← Category.comp_id (_ ≫ _), Φ.map_comp, Φ.map_id, h0, Limits.comp_zero] at hne
    exact hne rfl
  -- the scalar of a turnback does not depend on its place
  have turn : ∀ i t m, NZ t m → ∀ a b, a + b = m i → ∀ hn hm hd ho hn' hm' hd' ho',
      Intertwines e (genAt (k := k) (t := t) (t' := t) (m := m) (m' := addTwo m i) i .cup a b
          hn hm hd ho) (u i t m : k) ∧
        Intertwines e (genAt (k := k) (t := t) (t' := t) (m := addTwo m i) (m' := m) i .cap a b
          hn' hm' hd' ho') ((u i t m)⁻¹ : kˣ).val := by
    intro i t m hnz
    have capOf : ∀ a b hn hm hd ho hn' hm' hd' ho',
        Intertwines e (genAt (k := k) (t := t) (t' := t) (m := m) (m' := addTwo m i) i .cup a b
          hn hm hd ho) (u i t m : k) →
        Intertwines e (genAt (k := k) (t := t) (t' := t) (m := addTwo m i) (m' := m) i .cap a b
          hn' hm' hd' ho') ((u i t m)⁻¹ : kˣ).val := by
      intro a b hn hm hd ho hn' hm' hd' ho' hc
      obtain ⟨d, hd₀⟩ := hturn i .cap a b t t (addTwo m i) m hn' hm' hd' ho'
        Sum.inr_ne_inl
      have h1 := (hc.comp hd₀).eq_one hnz two_ne_zero
        (hΦ.map_cup_cap_self hn hm ho hn' hm' ho' hd hd')
        (hΦ'.map_cup_cap_self hn hm ho hn' hm' ho' hd hd')
      rwa [← (mul_eq_one_iff_inv_eq.1 (Units.ext h1 : u i t m * d = 1))] at hd₀
    intro a
    induction a with
    | zero =>
      intro b hb hn hm hd ho hn' hm' hd' ho'
      have hc := hu0 i t m b hn hm hd ho
      exact ⟨hc, capOf _ _ _ _ _ _ hn' hm' hd' ho' hc⟩
    | succ a ih =>
      intro b hb hn hm hd ho hn' hm' hd' ho'
      have key : Intertwines e (genAt (k := k) (t := t) (t' := t) (m := m) (m' := addTwo m i) i
          .cup (a + 1) b hn hm hd ho) (u i t m : k) := by
        have hm2 := addTwo_self m i
        have gn : a + DottedTLGen.cap.dom + (b + 1) = addTwo m i i := by
          simp [DottedTLGen.dom]; omega
        have gm : a + DottedTLGen.cap.cod + (b + 1) = m i := by
          simp [DottedTLGen.cod]; omega
        obtain ⟨-, hcap⟩ := ih (b + 1) (by omega) (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod]; omega) hd ho gn gm hd' ho'
        obtain ⟨c, hc⟩ := hturn i .cup (a + 1) b t t m (addTwo m i) hn hm hd ho
          Sum.inr_ne_inl
        have h1 := (hc.comp hcap).eq_one hnz one_ne_zero
          (hΦ.map_cup_cap_zigzag hn hm ho gn gm ho' hd hd')
          (hΦ'.map_cup_cap_zigzag hn hm ho gn gm ho' hd hd')
        rwa [mul_inv_eq_one.1 (Units.ext h1 : c * (u i t m)⁻¹ = 1)] at hc
      exact ⟨key, capOf _ _ _ _ _ _ hn' hm' hd' ho' key⟩
  -- the potential
  let edge (t t' : Fin r → ℤ) (m : Fin r → ℕ) : Prop :=
    ∃ (i : Fin r) (a b : ℕ) (hn : a + DottedTLGen.dot.dom + b = m i)
      (hm : a + DottedTLGen.dot.cod + b = m i) (hd : DottedTLGen.dot.degree = t i - t' i)
      (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m j),
      Φ.map (genAt (k := k) i .dot a b hn hm hd ho) ≠ 0
  have edgeUp : ∀ t t' m, edge t t' m → ∀ j,
      edge t t' (addTwo m j) ∧ u j t m = u j t' m := by
    rintro t t' m ⟨i, a, b, hn, hm, hd, ho, hne⟩ j
    have hm2 := addTwo_self m j
    have cn : 0 + DottedTLGen.cup.dom + m j = m j := Nat.zero_add _
    have cm : 0 + DottedTLGen.cup.cod + m j = addTwo m j j := by
      simp [DottedTLGen.cod]; omega
    have co : ∀ (t : Fin r → ℤ) l, l ≠ j → t l = t l ∧ m l = addTwo m j l :=
      fun t l hl => ⟨rfl, (addTwo_other m hl).symm⟩
    have hne' := hΦ.map_comp_cup_ne_zero (genAt (k := k) i .dot a b hn hm hd ho) cn cm
      (sub_self (t' j)).symm (co t') hne
    have hc₂ := (hdot i a b t t' m m hn hm hd ho).comp (hu0 j t' m (m j) cn cm
      (sub_self _).symm (co t'))
    have main : ∀ a' b' hn' hm' hd' ho',
        genAt (k := k) (t := t) (t' := t) j .cup 0 (m j) cn cm (sub_self _).symm (co t) ≫
            genAt (t' := t') (m := addTwo m j) (m' := addTwo m j) i .dot a' b' hn' hm' hd' ho' =
          genAt i .dot a b hn hm hd ho ≫
            genAt j .cup 0 (m j) cn cm (sub_self _).symm (co t') →
        edge t t' (addTwo m j) ∧ u j t m = u j t' m := by
      intro a' b' hn' hm' hd' ho' heq
      refine ⟨⟨i, a', b', hn', hm', hd', ho', fun h0 => hne' ?_⟩, Units.ext ?_⟩
      · rw [← heq, Φ.map_comp, h0, Limits.comp_zero]
      · have hc₁ := (hu0 j t m (m j) cn cm (sub_self _).symm (co t)).comp
          (hdot i a' b' t t' _ _ hn' hm' hd' ho')
        rw [heq] at hc₁
        simpa using hc₁.unique hne' hc₂
    rcases eq_or_ne i j with rfl | hij
    · have hb : m i = a + 1 + b := hn.symm
      have dn : a + 2 + DottedTLGen.dot.dom + b = addTwo m i i := by
        simp [DottedTLGen.dom]; omega
      have dm : a + 2 + DottedTLGen.dot.cod + b = addTwo m i i := by
        simp [DottedTLGen.cod]; omega
      refine main (a + 2) b dn dm hd (fun l hl => ⟨(ho l hl).1, rfl⟩) ?_
      have cupCongr : ∀ (t : Fin r → ℤ) q cn' cm', genAt (k := k) (t := t) (t' := t) (m := m)
          (m' := addTwo m i) i .cup 0 (m i) cn cm (sub_self _).symm (co t) =
            genAt i .cup 0 q cn' cm' (sub_self _).symm (co t) := by
        intro t q cn' cm'
        obtain rfl : q = m i := by simpa [DottedTLGen.dom] using cn'
        rfl
      rw [cupCongr t (a + 1 + b) (by simp [DottedTLGen.dom, hb]) (by
          simp [DottedTLGen.cod]; omega),
        cupCongr t' (a + 1 + b) (by simp [DottedTLGen.dom, hb]) (by
          simp [DottedTLGen.cod]; omega)]
      exact genAt_cup_dot _ _ _ _ dn dm hd _ hn hm _ _ _
    · have hmi : addTwo m j i = m i := addTwo_other m hij
      refine main a b (by rw [hmi]; exact hn) (by rw [hmi]; exact hm) hd
        (fun l hl => ⟨(ho l hl).1, rfl⟩) ?_
      exact genAt_comm (Ne.symm hij) .cup .dot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨f, hf, hfR⟩ := exists_potential
    (G := kˣ) (T := (Fin r → ℤ) × (Fin r → ℕ))
    (fun i τ s => u i τ.1 (τ.2 + 2 • s)) (fun τ s => NZ τ.1 (τ.2 + 2 • s))
    (fun τ s i h => by
      have e : addTwo (τ.2 + 2 • s) i = τ.2 + 2 • stepUp s i := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [addTwo_self, stepUp]; omega
        · simp [addTwo_other _ hj, stepUp, hj]
      exact e ▸ nzUp i _ _ h)
    (fun τ s i j hnz => by
      have step : ∀ (s : Fin r → ℕ) i, τ.2 + 2 • stepUp s i = addTwo (τ.2 + 2 • s) i := by
        intro s i
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [addTwo_self, stepUp]; omega
        · simp [addTwo_other _ hj, stepUp, hj]
      rcases eq_or_ne i j with rfl | hij
      · rfl
      simp only [step]
      generalize τ.2 + 2 • s = m at hnz ⊢
      generalize τ.1 = t at hnz ⊢
      have cn : ∀ (m : Fin r → ℕ) l, 0 + DottedTLGen.cup.dom + m l = m l := fun m l =>
        Nat.zero_add _
      have cm : ∀ (m : Fin r → ℕ) l, 0 + DottedTLGen.cup.cod + m l = addTwo m l l := by
        intro m l; rw [addTwo_self]; exact Nat.add_comm _ _
      have co : ∀ (m : Fin r → ℕ) l l', l' ≠ l → t l' = t l' ∧ m l' = addTwo m l l' :=
        fun m l l' h => ⟨rfl, (addTwo_other m h).symm⟩
      have hd : ∀ l, DottedTLGen.cup.degree = t l - t l := fun l => (sub_self _).symm
      have hji : addTwo m i j = m j := addTwo_other m (Ne.symm hij)
      have hij' : addTwo m j i = m i := addTwo_other m hij
      have hcomm : addTwo (addTwo m j) i = addTwo (addTwo m i) j := by
        rw [addTwo, addTwo, addTwo, addTwo, Function.update_of_ne hij,
          Function.update_of_ne (Ne.symm hij), Function.update_comm hij]
      have hu₁ : ∀ (m m' : Fin r → ℕ) l, m' = addTwo m l → ∀ q hn hm hd' ho,
          Intertwines e (genAt (k := k) (t := t) (t' := t) (m := m) (m' := m') l .cup 0 q
            hn hm hd' ho) (u l t m : k) := by
        rintro m _ l rfl
        exact hu0 l t m
      have cm₂ : 0 + DottedTLGen.cup.cod + addTwo m j i = addTwo (addTwo m i) j i := by
        rw [← hcomm]; exact cm _ i
      have co₂ : ∀ l, l ≠ i → t l = t l ∧ addTwo m j l = addTwo (addTwo m i) j l := by
        rw [← hcomm]; exact co _ i
      have c₁ := (hu0 i t m _ (cn m i) (cm m i) (hd i) (co m i)).comp
        (hu0 j t (addTwo m i) _ (cn _ j) (cm _ j) (hd j) (co _ j))
      have c₂ := (hu0 j t m _ (cn m j) (cm m j) (hd j) (co m j)).comp
        (hu₁ (addTwo m j) (addTwo (addTwo m i) j) i hcomm.symm (addTwo m j i) (cn _ i) cm₂
          (hd i) co₂)
      have hne₁ := hΦ.map_comp_cup_ne_zero (genAt (k := k) (t := t) (t' := t) (m := m)
        (m' := addTwo m i) i .cup 0 (m i) (cn m i) (cm m i) (hd i) (co m i)) (cn _ j) (cm _ j)
        (hd j) (co _ j) (by
          have := hΦ.map_comp_cup_ne_zero (𝟙 (powerTuple k t m)) (cn m i) (cm m i) (hd i)
            (co m i) (by rwa [Φ.map_id])
          rwa [Category.id_comp] at this)
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul]
      refine c₁.unique hne₁ ?_
      convert c₂ using 1
      have cupCongr : ∀ l (m₀ m₀' : Fin r → ℕ) q q' hn hm hd' ho hn' hm', q = q' →
          genAt (k := k) (t := t) (t' := t) (m := m₀) (m' := m₀') l .cup 0 q hn hm hd' ho =
            genAt l .cup 0 q' hn' hm' hd' ho := by
        rintro l m₀ m₀' q _ hn hm hd' ho hn' hm' rfl
        rfl
      rw [cupCongr j (addTwo m i) _ _ (m j) (cn _ j) (cm _ j) _ _ (hji ▸ cn _ j)
          (hji ▸ cm _ j) hji,
        cupCongr i (addTwo m j) (addTwo (addTwo m i) j) _ (m i) (cn _ i) cm₂ _ _ (hij' ▸ cn _ i)
          (hij' ▸ cm₂) hij']
      exact genAt_comm hij .cup .cup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (fun τ τ' s => τ.2 = τ'.2 ∧ edge τ.1 τ'.1 (τ.2 + 2 • s))
    (fun τ τ' s ⟨hp, he⟩ i => by
      have e : τ.2 + 2 • stepUp s i = addTwo (τ.2 + 2 • s) i := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [addTwo_self, stepUp]; omega
        · simp [addTwo_other _ hj, stepUp, hj]
      obtain ⟨h₁, h₂⟩ := edgeUp _ _ _ he i
      exact ⟨⟨hp, e ▸ h₁⟩, hp ▸ h₂⟩)
  -- the rescaled isomorphisms
  let p (m : Fin r → ℕ) : Fin r → ℕ := fun j => m j % 2
  let h (m : Fin r → ℕ) : Fin r → ℕ := fun j => m j / 2
  have split : ∀ m, p m + 2 • h m = m := fun m => funext fun j => by
    simp [p, h]; omega
  let w (t : Fin r → ℤ) (m : Fin r → ℕ) : kˣ := (f (t, p m) (h m))⁻¹
  have w_cup : ∀ i t m, NZ t m → w t (addTwo m i) * u i t m = w t m := by
    intro i t m hnz
    have hp : p (addTwo m i) = p m := funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp [p, addTwo_self]
      · simp [p, addTwo_other _ hj]
    have hh : h (addTwo m i) = stepUp (h m) i := funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp [h, stepUp, addTwo_self]
      · simp [h, addTwo_other _ hj, stepUp, hj]
    have e := hf (t, p m) (h m) i (by simpa only [split] using hnz)
    simp only [split] at e
    simp only [w, hp, hh, e, mul_inv_rev]
    rw [inv_mul_cancel_right]
  have w_dot : ∀ t t' m, edge t t' m → w t m = w t' m := by
    intro t t' m he
    have hnz : NZ t m ∧ NZ t' m := by
      obtain ⟨i, a, b, hn, hm, hd, ho, hne⟩ := he
      refine ⟨fun h0 => hne ?_, fun h0 => hne ?_⟩
      · rw [← Category.id_comp (Φ.map _), h0, Limits.zero_comp]
      · rw [← Category.comp_id (Φ.map _), h0, Limits.comp_zero]
    simp only [w]
    rw [hfR (t, p m) (t', p m) (h m) (by simpa only [split] using hnz.1)
      (by simpa only [split] using hnz.2) ⟨rfl, by simpa only [split] using he⟩]
  let W (X : Fin r → ShiftedDottedTL k) : kˣ :=
    w (fun j => (X j).shift) fun j => (X j).hom.1.length
  have hW : ∀ t m, W (powerTuple k t m) = w t m := by
    intro t m
    have : (fun j => (powerTuple k t m j).hom.1.length) = m :=
      funext fun j => List.length_replicate
    simp only [W, this]
  let α (X : Fin r → ShiftedDottedTL k) : Φ.obj X ⟶ Φ'.obj X := (W X : k) • (e X).hom
  let P {X Y : Fin r → ShiftedDottedTL k} (f : X ⟶ Y) : Prop :=
    Φ.map f ≫ α Y = α X ≫ Φ'.map f
  have ofScalar : ∀ {X Y} {f : X ⟶ Y} {c : k}, Intertwines e f c → (W Y : k) * c = W X → P f := by
    intro X Y f c hc hw
    simp only [P, α, Linear.comp_smul, Linear.smul_comp]
    rw [hc, smul_smul, hw]
  have ofZero : ∀ {X Y} {f : X ⟶ Y} (c : kˣ), Intertwines e f (c : k) → Φ.map f = 0 → P f := by
    intro X Y f c hc h0
    rw [Intertwines, h0, Limits.zero_comp, eq_comm, smul_eq_zero,
      or_iff_right (Units.ne_zero c)] at hc
    simp only [P, α, Linear.comp_smul, Linear.smul_comp, h0, Limits.zero_comp, hc, smul_zero]
  have onGen : ∀ i g a b t t' m m' hn hm hd ho,
      P (genAt (k := k) (t := t) (t' := t') (m := m) (m' := m') i g a b hn hm hd ho) := by
    intro i g a b t t' m m' hn hm hd ho
    have ht : g ≠ .dot → t' = t := fun hg => funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rcases g with ⟨⟨⟩⟩ | _ | _
        · exact absurd rfl hg
        all_goals exact (sub_eq_zero.1 hd.symm).symm
      · exact (ho j hj).1.symm
    rcases g with ⟨⟨⟩⟩ | _ | _
    · obtain rfl : m' = m := funext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simp [DottedTLGen.dom, DottedTLGen.cod] at hn hm; omega
        · exact (ho j hj).2.symm
      have hc := hdot i a b t t' m' m' hn hm hd ho
      by_cases h0 : Φ.map (genAt (k := k) i .dot a b hn hm hd ho) = 0
      · exact ofZero 1 (by simpa using hc) h0
      · refine ofScalar hc ?_
        rw [hW, hW, w_dot t t' m' ⟨i, a, b, hn, hm, hd, ho, h0⟩, mul_one]
    · obtain rfl := ht Sum.inr_ne_inl
      obtain rfl : m' = addTwo m i := funext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simp [DottedTLGen.dom, DottedTLGen.cod, addTwo_self] at hn hm ⊢; omega
        · exact (ho j hj).2.symm.trans (addTwo_other m hj).symm
      by_cases hnz : NZ t' m
      · have hab : a + b = m i := by simpa [DottedTLGen.dom] using hn
        refine ofScalar ((turn i t' m hnz a b hab hn hm hd ho
          (by simp [DottedTLGen.dom, addTwo_self]; omega) (by simp [DottedTLGen.cod]; omega)
          (sub_self _).symm fun j hj => ⟨rfl, addTwo_other m hj⟩).1) ?_
        rw [hW, hW, ← Units.val_mul, w_cup i t' m hnz]
      · obtain ⟨c, hc⟩ := hturn i .cup a b t' t' m (addTwo m i) hn hm hd ho Sum.inr_ne_inl
        refine ofZero c hc ?_
        rw [← Category.id_comp (Φ.map _), not_ne_iff.1 hnz, Limits.zero_comp]
    · obtain rfl := ht Sum.inr_ne_inl
      obtain rfl : m = addTwo m' i := funext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simp [DottedTLGen.dom, DottedTLGen.cod, addTwo_self] at hn hm ⊢; omega
        · exact (ho j hj).2.trans (addTwo_other m' hj).symm
      by_cases hnz : NZ t' m'
      · have hab : a + b = m' i := by simpa [DottedTLGen.cod] using hm
        refine ofScalar ((turn i t' m' hnz a b hab (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod, addTwo_self]; omega) (sub_self _).symm
          (fun j hj => ⟨rfl, (addTwo_other m' hj).symm⟩) hn hm hd ho).2) ?_
        rw [hW, hW, ← Units.val_mul, ← w_cup i t' m' hnz, mul_inv_eq_iff_eq_mul.2 rfl]
      · obtain ⟨c, hc⟩ := hturn i .cap a b t' t' (addTwo m' i) m' hn hm hd ho
          Sum.inr_ne_inl
        refine ofZero c hc ?_
        rw [← Category.comp_id (Φ.map _), not_ne_iff.1 hnz, Limits.comp_zero]
  refine ⟨NatIso.ofComponents (fun X => ⟨α X, ((W X)⁻¹ : kˣ).val • (e X).inv, ?_, ?_⟩) fun f =>
    natural_of_genAt hΦ hΦ' α (fun {i g a b t t' m m'} hn hm hd ho =>
      onGen i g a b t t' m m' hn hm hd ho) f⟩
  · simp [α, smul_smul]
  · simp [α, smul_smul]

end FoamCat
