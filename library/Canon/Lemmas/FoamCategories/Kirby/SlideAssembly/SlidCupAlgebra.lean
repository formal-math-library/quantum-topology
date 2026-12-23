/-
A cup at the slid component commutes with the saddles out, algebraically.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandMaps

/-!
# A cup at the slid component and the saddles out

A cup at the slid component makes the band two wider.  Followed by saddles out down to a level it
is, up to a unit, saddles out of the narrower band, the cup, a cup beside the band and the saddle
back.  Before compatible maps the last two and the saddle out after them are a step, so the cup
commutes with the saddles out up to a unit.

## Main results

* `FoamCat.BandLevels.exists_cup_back_downs`: a cup beside the band and the saddles after it.
* `FoamCat.BandLevels.exists_fwdMap_cup_natural`: the cup commutes with the saddles out.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace FoamCat

open ShiftedDottedTL

variable {k : Type} [Field k] [CharZero k]

namespace BandLevels

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  {F F' F₁ F₁' : ShiftedDottedTL k ⥤ E} {w w₁ : ℕ} [F₁'.Additive] [F₁'.Linear k]
  (L : BandLevels k E F F' w) (L₁ : BandLevels k E F₁ F₁' w₁)

/-- **A cup beside the band, the saddle back and the saddles out** are the saddles out and a step,
up to a unit, if the cup passes the dot on the band. -/
theorem exists_cup_back_downs {j : ℕ} (hj : j < w₁) {t s : ℤ} {n p n' M M' : ℕ}
    (hn : 0 + DottedTLGen.cup.dom + n = n) (hp : 0 + DottedTLGen.cup.cod + n = p)
    (hs : t - s = 1) (hn' : n' + 1 = p) (hM : n' + (j + 1) = M) (hu : s - -(M : ℤ) = (j + 1 : ℕ))
    (hM' : n + j = M') (hu' : t - -(M' : ℤ) = j)
    (hdot : ∀ {u v : ℤ} (hd : DottedTLGen.dot.degree = u - v), ∃ e : k,
      L₁.gen j .cup 0 n hn hp (degree_cup u) ≫ L₁.bandDot j j hd =
        e • (L₁.bandDot j j hd ≫ L₁.gen j .cup 0 n hn hp (degree_cup v))) :
    ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F₁'.obj (strandPower k n) ⟶ Z}, IsStepCocone F₁' h →
      L₁.gen j .cup 0 n hn hp (degree_cup t) ≫ L₁.back j hs hn' ≫ L₁.downs (j + 1) hu hM ≫
          (L₁.bot _ M).hom ≫ h M =
        (c : k) • (L₁.downs j hu' hM' ≫ (L₁.bot _ M').hom ≫ h M') := by
  have d₁ := hp
  simp only [DottedTLGen.cod] at d₁
  obtain rfl : p = n + 2 := by omega
  obtain rfl : M' = n + j := by omega
  obtain rfl : n' = n + 1 := by omega
  obtain rfl : M = n + j + 2 := by omega
  obtain rfl : t = -(n : ℤ) := by push_cast at hu'; omega
  obtain rfl : s = -(n : ℤ) - 1 := by omega
  obtain ⟨c, e, he⟩ := L₁.back_down j hj (t := -(n : ℤ)) (t₁ := -(n : ℤ) - 1)
    (t₂ := -(n : ℤ) - 2) hs (by omega) (n := n + 1) (m := n + 2) rfl
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.degree]; omega)
  obtain ⟨u₁, hu₁⟩ := L₁.gen_downs j (by omega) (t := -(n : ℤ)) (s := -(n : ℤ) - 2)
    (t' := -((n + j : ℕ) : ℤ)) (s' := -((n + j + 2 : ℕ) : ℤ)) (n' := n + j + 2)
    (m' := n + j + 2) .dot 0 j (n + 1) (n := n + 2) (m := n + 2)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.degree]; omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.degree]; omega)
  obtain ⟨u₂, hu₂⟩ := L₁.gen_downs j (by omega) (t := -(n : ℤ)) (s := -(n : ℤ))
    (t' := -((n + j : ℕ) : ℤ)) (s' := -((n + j : ℕ) : ℤ)) (n' := n + j)
    (m' := n + j + 2) .cup 0 j n hn hp (degree_cup _) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (degree_cup _)
  obtain ⟨u₃, hu₃⟩ := L₁.gen_downs j (by omega) (t := -(n : ℤ) - 2) (s := -(n : ℤ) - 2)
    (t' := -((n + j + 2 : ℕ) : ℤ)) (s' := -((n + j + 2 : ℕ) : ℤ)) (n' := n + j)
    (m' := n + j + 2) .cup 0 j n hn hp (degree_cup _) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (degree_cup _)
  obtain ⟨e', he'⟩ := hdot (u := -(n : ℤ)) (v := -(n : ℤ) - 2)
    (by simp only [DottedTLGen.degree]; omega)
  obtain ⟨v, hv⟩ := L₁.exists_gen_bot_cup_dot (n := n + j) (m := n + j + 2) (a := j) (b := n)
    (a₁ := j) (b₁ := n + 1) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (Or.inl rfl)
    (by simp only [DottedTLGen.degree]; omega)
  refine ⟨c * u₁ * u₂ * v, fun {Z h} hh => ?_⟩
  rw [L₁.downs_succ j _ _ (t₁ := -(n : ℤ) - 2) (n₁ := n + 2) (by omega) rfl]
  simp only [Category.assoc]
  rw [reassoc_of% he]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]
  simp only [reassoc_of% hu₁, Linear.smul_comp, Linear.comp_smul, Category.assoc]
  simp only [reassoc_of% hu₂, reassoc_of% he', Linear.smul_comp, Category.assoc]
  simp only [reassoc_of% hu₃, Linear.smul_comp, Linear.comp_smul, Category.assoc,
    L₁.gen_bot_cup hh, hv hh, comp_zero, smul_zero, add_zero, smul_smul, Units.val_mul]
  congr 1
  ring

/-- **The cup commutes with the saddles out**, before compatible maps and up to a unit. -/
theorem exists_fwdMap_cup_natural (hw : w₁ = w + 2) {m : ℕ}
    (τ : F.obj (strandPower k m) ⟶ F₁.obj (strandPower k m))
    (τ' : F'.obj (strandPower k (m + w)) ⟶ F₁'.obj (strandPower k (m + w)))
    {j : ℕ} (hj : j ≤ w) {t s : ℤ} {n p n' : ℕ} (hn : 0 + DottedTLGen.cup.dom + n = n)
    (hp : 0 + DottedTLGen.cup.cod + n = p) (hs : t - s = 1) (hn' : n' + 1 = p)
    (ht : t - -((m + w : ℕ) : ℤ) = j) (hnj : n + j = m + w)
    (hu : s - -((m + w₁ : ℕ) : ℤ) = (j + 1 : ℕ)) (hM : n' + (j + 1) = m + w₁)
    (P : L.X w (-(m : ℤ)) m ⟶ L.X j t n) (R : L.X j t n ⟶ L₁.X j t n)
    (hP : ∃ c : kˣ, P ≫ L.downs j ht hnj =
      (c : k) • L.downs w (t := -(m : ℤ)) (n := m) (s := -((m + w : ℕ) : ℤ))
        (by push_cast; omega) rfl)
    (hdot : ∀ {u v : ℤ} (hd : DottedTLGen.dot.degree = u - v), ∃ e : k,
      L₁.gen j .cup 0 n hn hp (degree_cup u) ≫ L₁.bandDot j j hd =
        e • (L₁.bandDot j j hd ≫ L₁.gen j .cup 0 n hn hp (degree_cup v)))
    (htop : ∃ c : kˣ, τ ≫ (L₁.top _ _).inv ≫ L₁.downs w₁ (t := -(m : ℤ)) (n := m)
        (s := -((m + w₁ : ℕ) : ℤ)) (by push_cast; omega) rfl ≫ (L₁.bot _ _).hom =
      (c : k) • ((L.top _ _).inv ≫ P ≫ R ≫ L₁.gen j .cup 0 n hn hp (degree_cup t) ≫
        L₁.back j hs hn' ≫ L₁.downs (j + 1) hu hM ≫ (L₁.bot _ _).hom))
    (hbot : ∃ c : kˣ, R ≫ L₁.downs j ht hnj ≫ (L₁.bot _ _).hom =
      (c : k) • (L.downs j ht hnj ≫ (L.bot _ _).hom ≫ τ')) :
    ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F₁'.obj (strandPower k n) ⟶ Z}, IsStepCocone F₁' h →
      τ ≫ L₁.fwdMap m ≫ h (m + w₁) = (c : k) • (L.fwdMap m ≫ τ' ≫ h (m + w)) := by
  obtain ⟨cP, hP⟩ := hP
  obtain ⟨ct, htop⟩ := htop
  obtain ⟨cb, hbot⟩ := hbot
  obtain ⟨cs, hcs⟩ := L₁.exists_cup_back_downs (show j < w₁ by omega) hn hp hs hn'
    (M := m + w₁) (M' := m + w) hM hu hnj ht hdot
  refine ⟨ct * cs * cb * cP, fun {Z h} hh => ?_⟩
  simp only [fwdMap, Category.assoc]
  rw [reassoc_of% htop]
  simp only [Linear.smul_comp, Category.assoc, hcs hh, Linear.comp_smul, reassoc_of% hbot,
    reassoc_of% hP, smul_smul, Units.val_mul, mul_assoc]

end BandLevels

end FoamCat

end
