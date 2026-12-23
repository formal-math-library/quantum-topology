/-
The foams of the diagrams of two colours respect interchange and the given relations.
-/
import Canon.Lemmas.FoamCategories.Bending.ThinWebs
import Canon.Lemmas.FoamCategories.Foamation.GeneratorFoams

/-!
# Diagrams of two colours as foams

* `FoamCat.thinFoam_mem`: the foam of a diagram lies between the two ladders.
* `FoamCat.thinFoam_eq_of_mem_ideal`: if the relations of `B` between ladders that fit go to
  zero, so do all 2-morphisms that vanish in `B`.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ}

/-- A rung of colour `0` in natural labels. -/
theorem thinRung_zero {a b : ℕ} {p q r : ℤ} (hp : p = a) (hq : q = b + 1) (ha : a + 1 ≤ n)
    (hb : b + 1 ≤ n) :
    thinRung n L 0 (p, q, r) = eRung L a b 1 := by
  subst hp hq
  rw [thinRung, if_pos ⟨by omega, by omega, by omega, by omega⟩]
  congr 1

/-- A rung of colour `1` in natural labels. -/
theorem thinRung_one {x b c : ℕ} {p q r : ℤ} (hp : p.toNat = x) (hq : q = b) (hr : r = c + 1)
    (hb : b + 1 ≤ n) (hc : c + 1 ≤ n) : thinRung n L 1 (p, q, r) = eRung (L ++ [x]) b c 1 := by
  subst hp hq hr
  rw [thinRung, if_pos ⟨by omega, by omega, by omega, by omega⟩]
  congr 1

/-- The ladder of one letter. -/
theorem thinWord_one (c : Fin 2) (s : ℤ × ℤ × ℤ) : thinWord n L [c] s = thinRung n L c s := by
  simp [thinWord]

/-- The ladder of two letters. -/
theorem thinWord_two (c d : Fin 2) (s : ℤ × ℤ × ℤ) :
    thinWord n L [c, d] s = thinRung n L c (s + colourShift d) ++ thinRung n L d s := by
  simp [thinWord]

/-- The foam of a generator goes between its ladders, when both fit. -/
theorem thinGenFoam_mem (g : HalfGen (Fin 2)) (s : ℤ × ℤ × ℤ) (hd : WordFits n g.dom s)
    (hc : WordFits n g.cod s) :
    thinGenFoam L R k g s ∈ foamCells k n (thinLabels L R s) (thinWord n L g.dom s)
      (thinWord n L g.cod s) := by
  obtain ⟨p, q, r⟩ := s
  match g, hd, hc with
  | (0, none), ⟨_, h⟩, _ =>
    rw [wordShift_nil, add_zero] at h
    obtain ⟨hp, hp', hq, hq'⟩ := h
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = b + 1 := ⟨(q - 1).toNat, by omega⟩
    simp only [HalfGen.dom, HalfGen.cod, thinWord_one, thinRung_zero (show ((a : ℤ)) = a from rfl)
      (show (b : ℤ) + 1 = b + 1 from rfl) (show a + 1 ≤ n by omega) (show b + 1 ≤ n by omega)]
    simpa [thinGenFoam, thinLabels] using dotFoam_mem (k := k) (n := n) L a b (r.toNat :: R)
  | (1, none), ⟨_, h⟩, _ =>
    rw [wordShift_nil, add_zero] at h
    obtain ⟨hq, hq', hr, hr'⟩ := h
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    obtain ⟨c, rfl⟩ : ∃ c : ℕ, r = c + 1 := ⟨(r - 1).toNat, by omega⟩
    simp only [HalfGen.dom, HalfGen.cod, thinWord_one,
      thinRung_one (show p.toNat = p.toNat from rfl)
      (show (b : ℤ) = b from rfl) (show (c : ℤ) + 1 = c + 1 from rfl) (show b + 1 ≤ n by omega)
      (show c + 1 ≤ n by omega)]
    simpa [thinGenFoam, thinLabels] using dotFoam_mem (k := k) (n := n) (L ++ [p.toNat]) b c R
  | (0, some 0), ⟨⟨_, h⟩, h'⟩, _ =>
    simp only [wordShift_nil, wordShift_cons, add_zero, colourShift, Prod.mk_add_mk] at h h'
    obtain ⟨hp, hp', hq, hq'⟩ := h
    obtain ⟨h1, h2, h3⟩ := h'
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = b + 2 := ⟨(q - 2).toNat, by omega⟩
    have e₁ := thinRung_zero (n := n) (L := L) (a := a) (b := b + 1) (r := r) rfl
      (show (b : ℤ) + 2 = (b + 1 : ℕ) + 1 by omega) (by omega) (by omega)
    have e₂ := thinRung_zero (n := n) (L := L) (a := a + 1) (b := b) (r := r + 0)
      (show (a : ℤ) + 1 = (a + 1 : ℕ) by omega)
      (show (b : ℤ) + 2 + -1 = b + 1 by omega) (by omega) (by omega)
    simp only [HalfGen.dom, HalfGen.cod, thinWord_two, colourShift, Prod.mk_add_mk, e₁, e₂]
    simpa [thinGenFoam, thinLabels, eeWeb, add_comm 1 b,
      show ((b : ℤ) + 2).toNat = b + 2 by omega] using
      crossSameFoam_mem (k := k) (n := n) L a b (r.toNat :: R) (by omega)
  | (1, some 1), ⟨⟨_, h⟩, h'⟩, _ =>
    simp only [wordShift_nil, wordShift_cons, add_zero, colourShift, Prod.mk_add_mk] at h h'
    obtain ⟨hq, hq', hr, hr'⟩ := h
    obtain ⟨h1, h2, h3⟩ := h'
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    obtain ⟨c, rfl⟩ : ∃ c : ℕ, r = c + 2 := ⟨(r - 2).toNat, by omega⟩
    have e₁ := thinRung_one (n := n) (L := L) (b := b) (c := c + 1) (p := p) rfl rfl
      (show (c : ℤ) + 2 = (c + 1 : ℕ) + 1 by omega) (by omega) (by omega)
    have e₂ := thinRung_one (n := n) (L := L) (x := p.toNat) (b := b + 1) (c := c) (p := p + 0)
      (by simp) (show (b : ℤ) + 1 = (b + 1 : ℕ) by omega)
      (show (c : ℤ) + 2 + -1 = c + 1 by omega) (by omega) (by omega)
    simp only [HalfGen.dom, HalfGen.cod, thinWord_two, colourShift, Prod.mk_add_mk, e₁, e₂]
    simpa [thinGenFoam, thinLabels, eeWeb, add_comm 1 c,
      show ((c : ℤ) + 2).toNat = c + 2 by omega] using
      crossSameFoam_mem (k := k) (n := n) (L ++ [p.toNat]) b c R (by omega)
  | (0, some 1), ⟨⟨_, hd⟩, hd'⟩, ⟨⟨_, hc⟩, hc'⟩ =>
    simp only [wordShift_nil, wordShift_cons, add_zero, colourShift, Prod.mk_add_mk]
      at hd hd' hc hc'
    obtain ⟨hq, hq', hr, hr'⟩ := hd
    obtain ⟨hp, hp', hq'', hq₂⟩ := hc
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = b + 1 := ⟨(q - 1).toNat, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c : ℕ, r = c + 1 := ⟨(r - 1).toNat, by omega⟩
    have u₁ := thinRung_one (n := n) (L := L) (x := a) (b := b + 1) (c := c) (p := (a : ℤ))
      (by simp) (show (b : ℤ) + 1 = (b + 1 : ℕ) by omega) rfl (by omega) (by omega)
    have u₂ := thinRung_zero (n := n) (L := L) (a := a) (b := b + 1) (r := (c : ℤ) + 1 + -1)
      (show (a : ℤ) + 0 = a by omega) (show (b : ℤ) + 1 + 1 = (b + 1 : ℕ) + 1 by omega)
      (by omega) (by omega)
    have d₁ := thinRung_zero (n := n) (L := L) (a := a) (b := b) (r := (c : ℤ) + 1) rfl rfl
      (by omega) (by omega)
    have d₂ := thinRung_one (n := n) (L := L) (x := a + 1) (b := b) (c := c) (p := (a : ℤ) + 1)
      (by omega) (show (b : ℤ) + 1 + -1 = b by omega) (show (c : ℤ) + 1 + 0 = c + 1 by omega)
      (by omega) (by omega)
    simp only [HalfGen.dom, HalfGen.cod, thinWord_two, colourShift, Prod.mk_add_mk, u₁, u₂, d₁, d₂]
    simpa [thinGenFoam, thinLabels, upWeb, downWeb] using
      crossUpFoam_mem (k := k) (n := n) L a b c R (by omega) (by omega)
  | (1, some 0), ⟨⟨_, hd⟩, hd'⟩, ⟨⟨_, hc⟩, hc'⟩ =>
    simp only [wordShift_nil, wordShift_cons, add_zero, colourShift, Prod.mk_add_mk]
      at hd hd' hc hc'
    obtain ⟨hp, hp', hq'', hq₂⟩ := hd
    obtain ⟨hq, hq', hr, hr'⟩ := hc
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = b + 1 := ⟨(q - 1).toNat, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c : ℕ, r = c + 1 := ⟨(r - 1).toNat, by omega⟩
    have u₁ := thinRung_one (n := n) (L := L) (x := a) (b := b + 1) (c := c) (p := (a : ℤ))
      (by simp) (show (b : ℤ) + 1 = (b + 1 : ℕ) by omega) rfl (by omega) (by omega)
    have u₂ := thinRung_zero (n := n) (L := L) (a := a) (b := b + 1) (r := (c : ℤ) + 1 + -1)
      (show (a : ℤ) + 0 = a by omega) (show (b : ℤ) + 1 + 1 = (b + 1 : ℕ) + 1 by omega)
      (by omega) (by omega)
    have d₁ := thinRung_zero (n := n) (L := L) (a := a) (b := b) (r := (c : ℤ) + 1) rfl rfl
      (by omega) (by omega)
    have d₂ := thinRung_one (n := n) (L := L) (x := a + 1) (b := b) (c := c) (p := (a : ℤ) + 1)
      (by omega) (show (b : ℤ) + 1 + -1 = b by omega) (show (c : ℤ) + 1 + 0 = c + 1 by omega)
      (by omega) (by omega)
    simp only [HalfGen.dom, HalfGen.cod, thinWord_two, colourShift, Prod.mk_add_mk, u₁, u₂, d₁, d₂]
    simpa [thinGenFoam, thinLabels, upWeb, downWeb] using
      crossDownFoam_mem (k := k) (n := n) L a b c R (by omega) (by omega)

/-- A combination of diagrams that is not zero keeps the change of the uprights. -/
theorem wordShift_eq_of_mem_cells {x y : List (Fin 2)}
    {m : PreCell k (Fin 2) (HalfGen (Fin 2))}
    (hm : m ∈ cells k (fun (_ : Fin 2) (a : Unit) => a) (fun _ => ()) HalfGen.dom HalfGen.cod ()
      x y) : m = 0 ∨ wordShift x = wordShift y := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    refine Or.inr ?_
    induction d generalizing x with
    | nil =>
      rw [isDiag_nil_iff] at hd
      rw [hd]
    | cons l d ih =>
      obtain ⟨-, -, rfl, h4⟩ := hd
      rw [← ih h4]
      simp only [wordShift_append, wordShift_cod]
  | zero => exact Or.inl rfl
  | add m m' _ _ ih ih' =>
    rcases ih with rfl | h
    · simpa using ih'
    · exact Or.inr h
  | smul c m _ ih =>
    rcases ih with rfl | h
    · exact Or.inl (smul_zero c)
    · exact Or.inr h

/-- The foam of a layer goes between the ladders of its two words. -/
theorem thinFoam_ι_mem (a b : ℤ × ℤ × ℤ) (l : Layer (Fin 2) (HalfGen (Fin 2)))
    (hb : b = a + wordShift (l.1 ++ l.2.1.dom ++ l.2.2)) :
    thinFoam n L R k a b (FreeAlgebra.ι k l) ∈ foamCells k n (thinLabels L R a)
      (thinWord n L (l.1 ++ l.2.1.dom ++ l.2.2) a)
      (thinWord n L (l.1 ++ l.2.1.cod ++ l.2.2) a) := by
  obtain ⟨u, g, v⟩ := l
  rw [thinFoam_ι]
  split_ifs with h
  · dsimp only at h hb ⊢
    obtain ⟨hd, hc⟩ := h
    rw [wordFits_append] at hd hc
    refine whisk_mem _ _ (thinGenFoam_mem g _ hd.2 hc.2) (wordAct_thinWord hd.1) ?_ ?_ <;>
    · subst hb
      simp only [wordShift_append, wordShift_cod, thinWord_append, List.append_assoc]
      abel_nf
  · exact zero_mem _

/-- The foam of a diagram goes between the ladders of its two words. -/
theorem thinFoam_mem {x y : List (Fin 2)} {m : PreCell k (Fin 2) (HalfGen (Fin 2))}
    (hm : m ∈ cells k (fun (_ : Fin 2) (a : Unit) => a) (fun _ => ()) HalfGen.dom HalfGen.cod ()
      x y) {a b : ℤ × ℤ × ℤ} (hb : b = a + wordShift x) :
    thinFoam n L R k a b m ∈ foamCells k n (thinLabels L R a) (thinWord n L x a)
      (thinWord n L y a) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simpa using one_mem_cells (k := k) (act := webAct n) (reg := FoamGen.reg)
        (dom := FoamGen.dom) (cod := FoamGen.cod) (thinLabels L R a) (thinWord n L x a)
    | cons l d ih =>
      obtain ⟨-, -, rfl, h4⟩ := hd
      rw [List.map_cons, List.prod_cons, map_mul]
      refine mul_mem_cells (thinFoam_ι_mem a b l hb) (ih ?_ h4)
      simp only [hb, wordShift_append, wordShift_cod]
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

/-- The two orders of two generators side by side give equal foams. -/
theorem thinFoam_eq_of_mem_exch {x y : List (Fin 2)} {ρ : PreCell k (Fin 2) (HalfGen (Fin 2))}
    (hρ : ρ ∈ exch k (fun (_ : Fin 2) (a : Unit) => a) (fun _ => ()) HalfGen.dom HalfGen.cod ()
      x y) {a b : ℤ × ℤ × ℤ} (hb : b = a + wordShift x) :
    FoamEq k n (thinLabels L R a) (thinWord n L x a) (thinWord n L y a)
      (thinFoam n L R k a b ρ) 0 := by
  obtain ⟨p, g, q, g', r, ⟨-, -, rfl, -, -, -, h7⟩, -, rfl⟩ := hρ
  rw [isDiag_nil_iff] at h7
  dsimp only at h7 hb
  subst h7 hb
  rw [map_sub, map_mul, map_mul]
  simp only [thinFoam_ι]
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = a + wordShift r := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s, s = s₁ + wordShift g'.dom + wordShift q := ⟨_, rfl⟩
  have e₂ : a + wordShift (q ++ g'.dom ++ r) = s₂ := by
    simp only [hs₁, hs₂, wordShift_append]
    abel
  have e₂' : a + wordShift (q ++ g'.cod ++ r) = s₂ := by
    rw [← e₂]
    simp only [wordShift_append, wordShift_cod]
  by_cases h' : WordFits n (g'.dom ++ r) a ∧ WordFits n (g'.cod ++ r) a
  swap
  · rw [if_neg h', mul_zero, if_neg h', zero_mul, sub_zero]
  obtain ⟨hd', hc'⟩ := (id h')
  rw [wordFits_append, ← hs₁] at hd' hc'
  have hA : ∀ w, WordFits n (w ++ (q ++ g'.dom ++ r)) a ↔
      WordFits n q (s₁ + wordShift g'.dom) ∧ WordFits n w s₂ := fun w => by
    rw [wordFits_append, e₂, List.append_assoc, wordFits_append, wordShift_append,
      add_comm (wordShift g'.dom), ← add_assoc, ← hs₁]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h'.1, h.1⟩, h.2⟩⟩
  have hB : ∀ w, WordFits n (w ++ (q ++ g'.cod ++ r)) a ↔
      WordFits n q (s₁ + wordShift g'.dom) ∧ WordFits n w s₂ := fun w => by
    rw [wordFits_append, e₂', List.append_assoc, wordFits_append, wordShift_append, wordShift_cod,
      add_comm (wordShift g'.dom), ← add_assoc, ← hs₁]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h'.2, h.1⟩, h.2⟩⟩
  simp only [if_pos h', e₂, e₂', ← hs₁]
  by_cases hg : WordFits n q (s₁ + wordShift g'.dom) ∧ WordFits n g.dom s₂ ∧ WordFits n g.cod s₂
  swap
  · rw [if_neg fun hc => hg ⟨((hA _).1 hc.1).1, ((hA _).1 hc.1).2, ((hA _).1 hc.2).2⟩,
      if_neg fun hc => hg ⟨((hB _).1 hc.1).1, ((hB _).1 hc.1).2, ((hB _).1 hc.2).2⟩,
      zero_mul, mul_zero, sub_zero]
  obtain ⟨hq, h⟩ := hg
  rw [if_pos ⟨(hA _).2 ⟨hq, h.1⟩, (hA _).2 ⟨hq, h.2⟩⟩,
    if_pos ⟨(hB _).2 ⟨hq, h.1⟩, (hB _).2 ⟨hq, h.2⟩⟩]
  have hm := whisk_mem (X := thinWord n L g'.dom s₁ ++ thinWord n L r a)
    (Y := thinWord n L g'.cod s₁ ++ thinWord n L r a) ([] : List WebStep) (thinWord n L r a)
    (thinGenFoam_mem (k := k) (L := L) (R := R) g' s₁ hd'.2 hc'.2)
    ((wordAct_thinWord hd'.1).trans (by rw [hs₁])) rfl rfl
  have ho : wordAct (webAct n) (thinWord n L g'.dom s₁ ++ thinWord n L r a) (thinLabels L R a) =
      thinLabels L R (s₁ + wordShift g'.dom) := by
    rw [wordAct_append, wordAct_thinWord hd'.1, ← hs₁, wordAct_thinWord hd'.2]
  have hp := whisk_mem
    (X := thinWord n L p (s₂ + wordShift g.dom) ++ thinWord n L g.dom s₂ ++
      thinWord n L q (s₁ + wordShift g'.dom))
    (Y := thinWord n L p (s₂ + wordShift g.dom) ++ thinWord n L g.cod s₂ ++
      thinWord n L q (s₁ + wordShift g'.dom))
    (thinWord n L p (s₂ + wordShift g.dom)) (thinWord n L q (s₁ + wordShift g'.dom))
    (thinGenFoam_mem (k := k) (L := L) (R := R) g s₂ h.1 h.2)
    ((wordAct_thinWord hq).trans (by rw [hs₂])) rfl rfl
  have key := FoamEq.exchange hm ho hp
  simp only [whisk_whisk, List.nil_append, List.append_nil] at key
  have f₁ : a + wordShift (p ++ g.dom ++ (q ++ g'.dom ++ r)) - wordShift p =
      s₂ + wordShift g.dom := by
    simp only [hs₁, hs₂, wordShift_append]
    abel
  have f₂ : a + wordShift (p ++ g.dom ++ (q ++ g'.dom ++ r)) - wordShift (p ++ g.dom ++ q) =
      s₁ + wordShift g'.dom := by
    simp only [hs₁, wordShift_append]
    abel
  have f₃ : a + wordShift (p ++ g.dom ++ (q ++ g'.dom ++ r)) - wordShift (p ++ g.cod ++ q) =
      s₁ + wordShift g'.dom := by
    rw [← f₂]
    simp only [wordShift_append, wordShift_cod]
  rw [f₁, f₂, f₃, FoamEq, sub_zero]
  simp only [FoamEq, thinWord_append, wordShift_append, wordShift_cod, List.append_assoc, hs₁, hs₂,
    add_assoc, add_comm, add_left_comm] at key ⊢
  exact key

/-- **All vanishing combinations of diagrams go to zero**, if the relations do. -/
theorem thinFoam_eq_of_mem_ideal {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k}
    (hR : ∀ (a : ℤ × ℤ × ℤ) (x y : List (Fin 2)) (ρ : PreCell k (Fin 2) (HalfGen (Fin 2))),
      ρ ∈ halfRel k Q x y →
      ρ ∈ cells k (fun (_ : Fin 2) (a : Unit) => a) (fun _ => ()) HalfGen.dom HalfGen.cod () x y →
      WordFits n x a → FoamEq k n (thinLabels L R a) (thinWord n L x a) (thinWord n L y a)
        (thinFoam n L R k a (a + wordShift x) ρ) 0)
    {x y : List (Fin 2)} {m : PreCell k (Fin 2) (HalfGen (Fin 2))}
    (hm : m ∈ ideal k (fun (_ : Fin 2) (a : Unit) => a) (fun _ => ()) HalfGen.dom HalfGen.cod
      (fun _ x y => halfRel k Q x y) () x y) {a b : ℤ × ℤ × ℤ} (hb : b = a + wordShift x) :
    FoamEq k n (thinLabels L R a) (thinWord n L x a) (thinWord n L y a)
      (thinFoam n L R k a b m) 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨p, q, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
    have hαm := thinFoam_mem (n := n) (L := L) (R := R) hα hb
    have hs := wordShift_eq_of_mem_cells hα
    rw [map_mul, map_mul]
    rcases hs with rfl | hs
    · simp [FoamEq.refl]
    have hρw := whisk_mem_cells (k := k) p q (a := ()) hρ
    have hρm := thinFoam_mem (n := n) (L := L) (R := R) hρw (hb.trans (by rw [hs]))
    rcases wordShift_eq_of_mem_cells hρw with h0 | hs'
    · simp [h0, FoamEq.refl]
    have hβm := thinFoam_mem (n := n) (L := L) (R := R) hβ (hb.trans (by rw [hs, hs']))
    by_cases hfit : WordFits n (p ++ x' ++ q) a
    swap
    · exact (FoamEq.mul_of_none (wordAct_thinWord_of_not hfit) hαm hρm).mul_right hβm |>.trans
        (FoamEq.of_eq (zero_mul _))
    have hq := ((wordFits_append n q a (p ++ x')).1 hfit).1
    have hx' := ((wordFits_append n x' (a + wordShift q) p).1
      ((wordFits_append n q a (p ++ x')).1 hfit).2).1
    rw [thinFoam_whisk n L R k a b p q hq]
    have hend : b - wordShift p = a + wordShift q + wordShift x' := by
      rw [hb, hs, wordShift_append, wordShift_append]
      abel
    have key : FoamEq k n (thinLabels L R (a + wordShift q)) (thinWord n L x' (a + wordShift q))
        (thinWord n L y' (a + wordShift q))
        (thinFoam n L R k (a + wordShift q) (b - wordShift p) ρ) 0 := by
      rw [hend]
      rcases hρR with hρR | hρR
      · exact hR _ _ _ _ hρR hρ hx'
      · exact thinFoam_eq_of_mem_exch hρR rfl
    have e := key.whisk (thinWord n L p (b - wordShift p)) (thinWord n L q a)
      (wordAct_thinWord hq) (X := thinWord n L (p ++ x' ++ q) a)
      (Y := thinWord n L (p ++ y' ++ q) a) ?_ ?_
    · rw [map_zero] at e
      have e' := (FoamEq.mul_left hαm e).mul_right hβm
      simpa using e'
    · rw [hend, thinWord_append, thinWord_append]
    · rw [hend, thinWord_append, thinWord_append]
      rcases wordShift_eq_of_mem_cells hρ with h0 | hs₀
      · subst h0
        simp [wordShift_append] at hs'
        simp [hs']
      · rw [hs₀]
  | zero => simp [FoamEq.refl]
  | add m m' _ _ ih ih' =>
    rw [map_add, ← add_zero (0 : FoamCell k)]
    exact ih.add ih'
  | smul c m _ ih =>
    rw [map_smul, ← smul_zero c]
    exact ih.smul c

end FoamCat
