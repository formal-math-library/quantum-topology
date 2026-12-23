/-
The levels of a band at a site as levels of band slides.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteGen

/-!
# The ladder of a band at a site

The dots at the free parallels pass the saddles of the levels exactly, the free parallel `a` of
one level being the parallel `a + 1` of the level below.

## Main definitions

* `FoamCat.TangleMarking.ladderShift`: the shifts of the ladder.
* `FoamCat.TangleMarking.IsBandSite.bandLadder`: the levels.

## Main results

* `FoamCat.TangleMarking.IsBandSite.levelGen_dot_down`,
  `FoamCat.TangleMarking.IsBandSite.levelGen_dot_back`: dots pass saddles.
* `FoamCat.TangleMarking.IsBandSite.exists_levelGen_back_down`: a saddle back and the saddle.
-/

open CategoryTheory BarNatan Diagram.Layered
open FoamCat.ShiftedDottedTL (degree_cup degree_cap)

noncomputable section

universe v' u'

namespace FoamCat.TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (i : Fin r)

/-- The shifts below the cut of the ladder at the shifts `t` of the other components. -/
def ladderShift (t : Fin r → ℤ) : ℕ → ℤ := M.levelShift fun c => if c = i then 0 else -t c

/-- The shifts above the cut: those below, but none at the level of the mark. -/
def ladderShift' (t : Fin r → ℤ) (l : ℕ) : ℤ :=
  if l = (M.point i).1 then 0 else M.ladderShift i t l

/-- **The shifts of the ladder are those of the cables of colours**, whatever the shift of `i`. -/
theorem isCutShift_ladderShift (t : Fin r → ℤ) :
    M.IsCutShift i t (M.ladderShift i t) (M.ladderShift' i t) (0 - t i) := by
  have off : ∀ l, l ≠ (M.point i).1 → M.ladderShift i t l = M.levelShift (fun c => -t c) l :=
    fun l hl => by
      simp only [ladderShift, levelShift]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c = i
      · subst hc
        simp [Ne.symm hl]
      · simp [hc]
  refine ⟨fun l hl => off l hl.ne, fun l hl => ?_, ?_⟩
  · rw [ladderShift', if_neg hl.ne', off l hl.ne']
  · have e : M.levelShift (fun c => -t c) (M.point i).1 =
        M.ladderShift i t (M.point i).1 + -t i := by
      simp only [ladderShift, levelShift]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [if_true, zero_add]
      rw [add_comm]
      exact congrArg (· + _) (Finset.sum_congr rfl fun c hc => by
        simp [(Finset.mem_erase.1 hc).1])
    simp only [ladderShift', if_true]
    omega

/-- The shift of `i` does not enter them. -/
theorem ladderShift_update (t : Fin r → ℤ) (x : ℤ) :
    M.ladderShift i (Function.update t i x) = M.ladderShift i t ∧
      M.ladderShift' i (Function.update t i x) = M.ladderShift' i t := by
  have e : M.ladderShift i (Function.update t i x) = M.ladderShift i t :=
    congrArg M.levelShift (funext fun c => by by_cases hc : c = i <;> simp [hc])
  exact ⟨e, funext fun l => by simp only [ladderShift', e]⟩

end FoamCat.TangleMarking

namespace FoamCat.TangleMarking.IsBandSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {i : Fin r} {P₀ : ℕ} {m : Fin r → ℕ} {a w : ℕ} (h : M.IsBandSite m i a P₀)
  (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  {k : Type} [Field k] {q q' : ℕ → ℤ} (g₀ : ℤ)

include h hw

/-- The generator of a dot is the dot at the bottom end of its parallel. -/
theorem levelGen_dot {j a b n : ℕ} {t s : ℤ} (hn : a + DottedTLGen.dot.dom + b = n)
    (hm : a + DottedTLGen.dot.cod + b = n) (hd : DottedTLGen.dot.degree = t - s) :
    h.levelGen hw k q q' g₀ j .dot a b hn hm hd =
      h.bandDotAt hw k q q' (n + j) j (g₀ - t) (g₀ - s)
        (M.parallelStrand i P₀ (n + j) w j a) := by
  simp only [levelGen]

/-- **A dot passes a saddle out of the band.** -/
theorem levelGen_dot_down {j a b n n' : ℕ} {t s t' s' : ℤ} (hn₁ : n + 1 = n')
    (hn : a + DottedTLGen.dot.dom + b = n) (hm : a + DottedTLGen.dot.cod + b = n)
    (hd : DottedTLGen.dot.degree = t - s) (ht : t - t' = 1) (hs : s - s' = 1)
    (hn' : a + 1 + DottedTLGen.dot.dom + b = n') (hm' : a + 1 + DottedTLGen.dot.cod + b = n')
    (hd' : DottedTLGen.dot.degree = t' - s') :
    h.levelGen hw k q q' g₀ (j + 1) .dot a b hn hm hd ≫ h.levelDown hw k q q' g₀ j hs hn₁ =
      h.levelDown hw k q q' g₀ j ht hn₁ ≫
        h.levelGen hw k q q' g₀ j .dot (a + 1) b hn' hm' hd' := by
  have d₁ := hd
  have d₂ := hd'
  simp only [DottedTLGen.degree] at d₁ d₂
  rw [h.levelGen_dot hw, h.levelGen_dot hw,
    show M.parallelStrand i P₀ (n' + j) w j (a + 1) =
      M.parallelStrand i P₀ (n + (j + 1)) w (j + 1) a by
      simp only [parallelStrand]; split_ifs <;> omega]
  exact h.bandDotAt_saddle hw _ (by omega) (by omega) _

/-- **A dot passes a saddle back.** -/
theorem levelGen_dot_back {j a b n n' : ℕ} {t s t' s' : ℤ} (hn₁ : n + 1 = n')
    (hn : a + DottedTLGen.dot.dom + b = n) (hm : a + DottedTLGen.dot.cod + b = n)
    (hd : DottedTLGen.dot.degree = t - s) (ht : t' - t = 1) (hs : s' - s = 1)
    (hn' : a + 1 + DottedTLGen.dot.dom + b = n') (hm' : a + 1 + DottedTLGen.dot.cod + b = n')
    (hd' : DottedTLGen.dot.degree = t' - s') :
    h.levelGen hw k q q' g₀ j .dot (a + 1) b hn' hm' hd' ≫ h.levelBack hw k q q' g₀ j hs hn₁ =
      h.levelBack hw k q q' g₀ j ht hn₁ ≫
        h.levelGen hw k q q' g₀ (j + 1) .dot a b hn hm hd := by
  have d₁ := hd
  have d₂ := hd'
  simp only [DottedTLGen.degree] at d₁ d₂
  rw [h.levelGen_dot hw, h.levelGen_dot hw,
    show M.parallelStrand i P₀ (n + (j + 1)) w (j + 1) a =
      M.parallelStrand i P₀ (n' + j) w j (a + 1) by
      simp only [parallelStrand]; split_ifs <;> omega]
  exact h.bandDotAt_saddle hw _ (by omega) (by omega) _

/-- **A saddle back and the saddle** are the dot at the parallel next to the band and a dot on
the band. -/
theorem exists_levelGen_back_down {j : ℕ} (hj : j < w) {t t₁ t₂ : ℤ} {n n' : ℕ}
    (h₁ : t - t₁ = 1) (h₂ : t₁ - t₂ = 1) (hn : n + 1 = n')
    (hd₁ : 0 + DottedTLGen.dot.dom + n = n') (hd₂ : 0 + DottedTLGen.dot.cod + n = n')
    (hd : DottedTLGen.dot.degree = t - t₂) :
    ∃ (c : kˣ) (e : k), h.levelBack hw k q q' g₀ j h₁ hn ≫ h.levelDown hw k q q' g₀ j h₂ hn =
      (c : k) • h.levelGen hw k q q' g₀ j .dot 0 n hd₁ hd₂ hd +
        e • h.levelDot hw k q q' g₀ j j hd :=
  h.exists_levelBack_down hw g₀ hj h₁ h₂ hn hd
    ⟨1, by rw [Units.val_one, one_smul, h.levelGen_dot hw, parallelStrand_zero]⟩

variable (k q q') in
/-- **The levels of the band**, from the identities of the rings and the two ends. -/
def bandLadder {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]
    (G : ((⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩) ⥤ E) [G.Additive] [G.Linear k]
    {F F' : ShiftedDottedTL k ⥤ E}
    (bot : ∀ t n, G.obj (h.bandLevel hw k q q' g₀ 0 t n) ≅ F'.obj (ShiftedDottedTL.obj k t n))
    (top : ∀ t n, G.obj (h.bandLevel hw k q q' g₀ w t n) ≅ F.obj (ShiftedDottedTL.obj k t n))
    (gen_bot : ∀ {n n' : ℕ} {t s : ℤ} (g : DottedTLGen) {a b a' b' : ℕ}
      (_ : a' = bif M.isMirrored i P₀ then b else a) (_ : b' = bif M.isMirrored i P₀ then a else b)
      (hn : a + g.dom + b = n) (hm : a + g.cod + b = n') (hd : g.degree = t - s)
      (hn' : a' + g.dom + b' = n) (hm' : a' + g.cod + b' = n'),
      ∃ c : kˣ, G.map (h.levelGen hw k q q' g₀ 0 g a b hn hm hd) ≫ (bot s n').hom =
        (c : k) • ((bot t n).hom ≫ F'.map (ShiftedDottedTL.gen g a' b' hn' hm' hd)))
    (gen_top : ∀ {n n' : ℕ} {t s : ℤ} (g : DottedTLGen) {a b a' b' : ℕ}
      (_ : a' = bif M.isMirrored i P₀ then b else a) (_ : b' = bif M.isMirrored i P₀ then a else b)
      (hn : a + g.dom + b = n) (hm : a + g.cod + b = n') (hd : g.degree = t - s)
      (hn' : a' + g.dom + b' = n) (hm' : a' + g.cod + b' = n'),
      ∃ c : kˣ, G.map (h.levelGen hw k q q' g₀ w g a b hn hm hd) ≫ (top s n').hom =
        (c : k) • ((top t n).hom ≫ F.map (ShiftedDottedTL.gen g a' b' hn' hm' hd)))
    (ring_down : ∀ j < w, ∀ {t s t' s' : ℤ} {n n₁ n₂ n₃ : ℕ} (g : DottedTLGen), g ≠ .dot →
      ∀ (a b : ℕ) (hn : a + g.dom + b = n) (hm : a + g.cod + b = n₁) (hd : g.degree = t - s)
      (ht : t - t' = 1) (hs : s - s' = 1) (hn₂ : n + 1 = n₂) (hn₃ : n₁ + 1 = n₃)
      (hn' : a + 1 + g.dom + b = n₂) (hm' : a + 1 + g.cod + b = n₃) (hd' : g.degree = t' - s'),
      ∃ c : kˣ, h.levelGen hw k q q' g₀ (j + 1) g a b hn hm hd ≫
          h.levelDown hw k q q' g₀ j hs hn₃ =
        (c : k) • (h.levelDown hw k q q' g₀ j ht hn₂ ≫
          h.levelGen hw k q q' g₀ j g (a + 1) b hn' hm' hd'))
    (cup_back : ∀ j < w, ∀ {t s t' s' : ℤ} {n n₁ n₂ n₃ : ℕ} (a b : ℕ)
      (hn : a + DottedTLGen.cup.dom + b = n) (hm : a + DottedTLGen.cup.cod + b = n₁)
      (hd : DottedTLGen.cup.degree = t - s) (ht : t' - t = 1) (hs : s' - s = 1)
      (hn₂ : n + 1 = n₂) (hn₃ : n₁ + 1 = n₃) (hn' : a + 1 + DottedTLGen.cup.dom + b = n₂)
      (hm' : a + 1 + DottedTLGen.cup.cod + b = n₃) (hd' : DottedTLGen.cup.degree = t' - s'),
      ∃ c : kˣ, h.levelGen hw k q q' g₀ j .cup (a + 1) b hn' hm' hd' ≫
          h.levelBack hw k q q' g₀ j hs hn₃ =
        (c : k) • (h.levelBack hw k q q' g₀ j ht hn₂ ≫
          h.levelGen hw k q q' g₀ (j + 1) .cup a b hn hm hd))
    (cap_cup : ∀ j < w, ∀ {t t₁ t₂ : ℤ} {n n₁ l : ℕ} (h₁ : t - t₁ = 1) (h₂ : t₁ - t₂ = 1)
      (hn : n + 1 = n₁) (hc₁ : 0 + DottedTLGen.cap.dom + l = n₁)
      (hc₂ : 0 + DottedTLGen.cap.cod + l = l) (hu₁ : 0 + DottedTLGen.cup.dom + l = l)
      (hu₂ : 0 + DottedTLGen.cup.cod + l = n₁) (hd₁ : 0 + DottedTLGen.dot.dom + l = n)
      (hd₂ : 0 + DottedTLGen.dot.cod + l = n) (hd : DottedTLGen.dot.degree = t - t₂),
      ∃ (c : kˣ) (e : k), h.levelDown hw k q q' g₀ j h₁ hn ≫
          h.levelGen hw k q q' g₀ j .cap 0 l hc₁ hc₂ (degree_cap t₁) ≫
          h.levelGen hw k q q' g₀ j .cup 0 l hu₁ hu₂ (degree_cup t₁) ≫
          h.levelBack hw k q q' g₀ j h₂ hn =
        (c : k) • h.levelGen hw k q q' g₀ (j + 1) .dot 0 l hd₁ hd₂ hd +
          e • h.levelDot hw k q q' g₀ (j + 1) j hd)
    (cap_dot : ∀ j < w, ∀ {t s : ℤ} {n n₁ a b : ℕ} (hc₁ : 0 + DottedTLGen.cap.dom + n₁ = n)
      (hc₂ : 0 + DottedTLGen.cap.cod + n₁ = n₁) (hd₁ : a + DottedTLGen.dot.dom + b = n₁)
      (hd₂ : a + DottedTLGen.dot.cod + b = n₁) (hd₃ : a + 2 + DottedTLGen.dot.dom + b = n)
      (hd₄ : a + 2 + DottedTLGen.dot.cod + b = n) (hd : DottedTLGen.dot.degree = t - s),
      ∃ c : kˣ, h.levelGen hw k q q' g₀ j .cap 0 n₁ hc₁ hc₂ (degree_cap t) ≫
          h.levelGen hw k q q' g₀ j .dot a b hd₁ hd₂ hd =
        (c : k) • (h.levelGen hw k q q' g₀ j .dot (a + 2) b hd₃ hd₄ hd ≫
          h.levelGen hw k q q' g₀ j .cap 0 n₁ hc₁ hc₂ (degree_cap s)))
    (bandDot_cap : ∀ j < w, ∀ p < w, ∀ {t s : ℤ} {n n₁ : ℕ}
      (hc₁ : 0 + DottedTLGen.cap.dom + n₁ = n) (hc₂ : 0 + DottedTLGen.cap.cod + n₁ = n₁)
      (hd : DottedTLGen.dot.degree = t - s),
      ∃ e : k, h.levelGen hw k q q' g₀ j .cap 0 n₁ hc₁ hc₂ (degree_cap t) ≫
          h.levelDot hw k q q' g₀ j p hd =
        e • (h.levelDot hw k q q' g₀ j p hd ≫
          h.levelGen hw k q q' g₀ j .cap 0 n₁ hc₁ hc₂ (degree_cap s)))
    (bandDot_cup : ∀ j, j = 0 ∨ j = w → ∀ p < w, ∀ {t s : ℤ} {n n₁ a b : ℕ}
      (hn : a + DottedTLGen.cup.dom + b = n) (hm : a + DottedTLGen.cup.cod + b = n₁)
      (hd : DottedTLGen.dot.degree = t - s),
      ∃ e : k, h.levelGen hw k q q' g₀ j .cup a b hn hm (degree_cup t) ≫
          h.levelDot hw k q q' g₀ j p hd =
        e • (h.levelDot hw k q q' g₀ j p hd ≫
          h.levelGen hw k q q' g₀ j .cup a b hn hm (degree_cup s)))
    (bandDot_dot : ∀ p < w, ∀ {t x x' s : ℤ} {n a b : ℕ}
      (hn : a + DottedTLGen.dot.dom + b = n) (hm : a + DottedTLGen.dot.cod + b = n)
      (h₁ : DottedTLGen.dot.degree = t - x) (h₂ : DottedTLGen.dot.degree = x - s)
      (h₃ : DottedTLGen.dot.degree = t - x') (h₄ : DottedTLGen.dot.degree = x' - s),
      ∃ e : k, h.levelGen hw k q q' g₀ w .dot a b hn hm h₁ ≫ h.levelDot hw k q q' g₀ w p h₂ =
        e • (h.levelDot hw k q q' g₀ w p h₃ ≫
          h.levelGen hw k q q' g₀ w .dot a b hn hm h₄)) :
    BandLevels k E F F' w where
  mirror := M.isMirrored i P₀
  X j t n := G.obj (h.bandLevel hw k q q' g₀ j t n)
  gen j _ _ _ _ g a b hn hm hd := G.map (h.levelGen hw k q q' g₀ j g a b hn hm hd)
  bot := bot
  top := top
  gen_bot := gen_bot
  gen_top := gen_top
  down j _ _ _ _ ht hn := G.map (h.levelDown hw k q q' g₀ j ht hn)
  back j _ _ _ _ ht hn := G.map (h.levelBack hw k q q' g₀ j ht hn)
  bandDot j p _ _ _ hd := G.map (h.levelDot hw k q q' g₀ j p hd)
  gen_down j hj _ _ _ _ n n₁ n₂ n₃ g a b hn hm hd ht hs hn₂ hn₃ hn' hm' hd' := by
    by_cases hg : g = .dot
    · subst hg
      obtain rfl : n₁ = n := by simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm; omega
      obtain rfl : n₃ = n₂ := by omega
      exact ⟨1, by rw [Units.val_one, one_smul, ← G.map_comp,
        h.levelGen_dot_down hw g₀ hn₂ hn hm hd ht hs hn', G.map_comp]⟩
    · obtain ⟨c, hc⟩ := ring_down j hj g hg a b hn hm hd ht hs hn₂ hn₃ hn' hm' hd'
      exact ⟨c, by simp only [← G.map_comp, hc, G.map_smul]⟩
  gen_back j hj _ _ _ _ n n₁ n₂ n₃ g hg a b hn hm hd ht hs hn₂ hn₃ hn' hm' hd' := by
    match g, hg with
    | .cap, hg => exact absurd rfl hg
    | .cup, _ =>
      obtain ⟨c, hc⟩ := cup_back j hj a b hn hm hd ht hs hn₂ hn₃ hn' hm' hd'
      exact ⟨c, by simp only [← G.map_comp, hc, G.map_smul]⟩
    | .dot, _ =>
      obtain rfl : n₁ = n := by simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm; omega
      obtain rfl : n₃ = n₂ := by omega
      exact ⟨1, by rw [Units.val_one, one_smul, ← G.map_comp,
        h.levelGen_dot_back hw g₀ hn₂ hn hm hd ht hs hn', G.map_comp]⟩
  back_down j hj _ _ _ _ _ h₁ h₂ hn hd₁ hd₂ hd := by
    obtain ⟨c, e, hc⟩ := h.exists_levelGen_back_down hw (k := k) (q := q) (q' := q') g₀ hj h₁ h₂ hn
      hd₁ hd₂ hd
    exact ⟨c, e, by simp only [← G.map_comp, hc, G.map_add, G.map_smul]⟩
  cap_cup j hj _ _ _ _ _ _ h₁ h₂ hn hc₁ hc₂ hu₁ hu₂ hd₁ hd₂ hd := by
    obtain ⟨c, e, hc⟩ := cap_cup j hj h₁ h₂ hn hc₁ hc₂ hu₁ hu₂ hd₁ hd₂ hd
    exact ⟨c, e, by simp only [← G.map_comp, hc, G.map_add, G.map_smul]⟩
  cap_dot j hj _ _ _ _ _ _ hc₁ hc₂ hd₁ hd₂ hd₃ hd₄ hd := by
    obtain ⟨c, hc⟩ := cap_dot j hj hc₁ hc₂ hd₁ hd₂ hd₃ hd₄ hd
    exact ⟨c, by simp only [← G.map_comp, hc, G.map_smul]⟩
  bandDot_back j _ p _ _ _ _ _ _ _ ht hs hn hd hd' :=
    ⟨1, by simp only [← G.map_comp, h.levelDot_back hw g₀ j p ht hs hn hd hd', one_smul]⟩
  bandDot_down j _ p _ _ _ _ _ _ _ ht hs hn hd hd' :=
    ⟨1, by simp only [← G.map_comp, h.levelDot_down hw g₀ j p ht hs hn hd hd', one_smul]⟩
  bandDot_cap j hj p hp _ _ _ _ hc₁ hc₂ hd := by
    obtain ⟨e, he⟩ := bandDot_cap j hj p hp hc₁ hc₂ hd
    exact ⟨e, by simp only [← G.map_comp, he, G.map_smul]⟩
  bandDot_cup j hj p hp _ _ _ _ _ _ hn hm hd := by
    obtain ⟨e, he⟩ := bandDot_cup j hj p hp hn hm hd
    exact ⟨e, by simp only [← G.map_comp, he, G.map_smul]⟩
  bandDot_dot p hp _ _ _ _ _ _ _ hn hm h₁ h₂ h₃ h₄ := by
    obtain ⟨e, he⟩ := bandDot_dot p hp hn hm h₁ h₂ h₃ h₄
    exact ⟨e, by simp only [← G.map_comp, he, G.map_smul]⟩

end FoamCat.TangleMarking.IsBandSite

end
