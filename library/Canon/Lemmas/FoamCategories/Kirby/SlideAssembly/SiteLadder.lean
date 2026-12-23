/-
The levels of the bands at a site as the levels of a band slide.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandLadder
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LevelSquares
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.RingDots
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.RingFingers

/-!
# Levels from the two ends

The squares of the levels at a site make levels of a band slide out of the identifications of the
two ends.  Their map forth is one saddle between the straight level and that of all caps, read
through the ends.

## Main definitions

* `FoamCat.TangleMarking.IsBandSite.endLevels`: the levels.

## Main results

* `FoamCat.TangleMarking.IsBandSite.map_downs`: all the saddles out are one saddle.
* `FoamCat.TangleMarking.IsBandSite.fwdMap_endLevels`: **their map forth is one saddle**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

universe v' u'

namespace FoamCat.TangleMarking.IsBandSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {i : Fin r} {P₀ : ℕ} {m : Fin r → ℕ} {a w : ℕ} (h : M.IsBandSite m i a P₀)
  (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  {k : Type} [Field k] {q q' : ℕ → ℤ} (g₀ : ℤ)
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]
  (G : ((⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩) ⥤ E) [G.Additive] [G.Linear k]

include h hw

omit [G.Additive] [G.Linear k] in
/-- **All the saddles out of a level are one saddle**, read through any functor. -/
theorem map_downs {F F' : ShiftedDottedTL k ⥤ E} (L : BandLevels k E F F' w)
    (e : ∀ j t n, L.X j t n = G.obj (h.bandLevel hw k q q' g₀ j t n))
    (hdown : ∀ j {t s : ℤ} {n m' : ℕ} (ht : t - s = 1) (hn : n + 1 = m'),
      L.down j ht hn ≫ eqToHom (e j s m') =
        eqToHom (e (j + 1) t n) ≫ G.map (h.levelDown hw k q q' g₀ j ht hn)) :
    ∀ (j : ℕ), j ≤ w → ∀ {t s : ℤ} {n m' : ℕ} (ht : t - s = j) (hn : n + j = m'),
      L.downs j ht hn ≫ eqToHom (e 0 s m') = eqToHom (e j t n) ≫
        G.map (h.bandSaddle hw k q q' (show n + j = m' + 0 by omega) j 0 (g₀ - t) (g₀ - s)) := by
  intro j
  induction j with
  | zero =>
    intro _ t s n m' ht hn
    obtain rfl : s = t := by omega
    obtain rfl : m' = n := by omega
    rw [h.bandSaddle_self hw ⟨Nat.zero_le _, Nat.zero_le _⟩]
    simp only [BandLevels.downs, eqToHom_refl, Category.id_comp, G.map_id]
    exact (Category.comp_id _).symm
  | succ j ih =>
    intro hj t s n m' ht hn
    rw [L.downs_succ j ht hn (t₁ := t - 1) (n₁ := n + 1) (by omega) rfl, Category.assoc,
      ih (by omega) _ _, reassoc_of% hdown, ← G.map_comp]
    refine congrArg (fun x => _ ≫ G.map x) (h.bandSaddle_comp hw _ _ ?_ ?_ ?_ (Or.inr ?_) ?_ ?_)
    all_goals omega

omit [G.Additive] [G.Linear k] in
/-- Levels with these saddles and ends as given carry the stage across one saddle. -/
theorem fwdMap_eq {F F' : ShiftedDottedTL k ⥤ E} (L : BandLevels k E F F' w)
    (e : ∀ j t n, L.X j t n = G.obj (h.bandLevel hw k q q' g₀ j t n))
    (hdown : ∀ j {t s : ℤ} {n m' : ℕ} (ht : t - s = 1) (hn : n + 1 = m'),
      L.down j ht hn ≫ eqToHom (e j s m') =
        eqToHom (e (j + 1) t n) ≫ G.map (h.levelDown hw k q q' g₀ j ht hn)) (n : ℕ) :
    L.fwdMap n = (L.top _ _).inv ≫ eqToHom (e w _ _) ≫
      G.map (h.bandSaddle hw k q q' (show n + w = (n + w) + 0 by omega) w 0
        (g₀ - -(n : ℤ)) (g₀ - -((n + w : ℕ) : ℤ))) ≫ eqToHom (e 0 _ _).symm ≫ (L.bot _ _).hom := by
  rw [← reassoc_of% (h.map_downs hw g₀ G L e hdown w le_rfl (t := -(n : ℤ))
    (s := -((n + w : ℕ) : ℤ)) (by push_cast; omega) rfl)]
  simp [BandLevels.fwdMap]


variable (k q q') in
/-- **The levels between two ends**, with all squares. -/
def endLevels {F F' : ShiftedDottedTL k ⥤ E}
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
        (c : k) • ((top t n).hom ≫ F.map (ShiftedDottedTL.gen g a' b' hn' hm' hd))) :
    BandLevels k E F F' w :=
  h.bandLadder hw k q q' g₀ G bot top gen_bot gen_top
    (fun j hj {_ _ _ _ _ _ _ _} g hg a b hn hm hd ht hs hn₂ hn₃ hn' hm' hd' =>
      h.exists_levelRing_down hw hj g hg hn hm hd ht hs hn₂ hn₃ hn' hm' hd')
    (fun j hj {_ _ _ _ _ _ _ _} a b hn hm hd ht hs hn₂ hn₃ hn' hm' hd' =>
      h.exists_levelCup_back hw hj hn hm hd ht hs hn₂ hn₃ hn' hm' hd')
    (fun j hj {_ _ _ _ _ _} h₁ h₂ hn hc₁ hc₂ hu₁ hu₂ hd₁ hd₂ hd =>
      h.exists_levelGen_cap_cup hw g₀ hj h₁ h₂ hn hc₁ hc₂ hu₁ hu₂ hd₁ hd₂ hd)
    (fun j hj {_ _ _ _ _ _} hc₁ hc₂ hd₁ hd₂ hd₃ hd₄ hd =>
      h.exists_levelCap_dot hw g₀ hj hc₁ hc₂ hd₁ hd₂ hd₃ hd₄ hd)
    (fun j hj p hp {_ _ _ _} hc₁ hc₂ hd => h.exists_levelDot_cap hw g₀ hj hp hc₁ hc₂ hd)
    (fun j hj p hp {_ _ _ _ _ _} hn hm hd => h.exists_levelDot_cup hw g₀ (by omega) hp hn hm hd)
    (fun p hp {_ _ _ _ _ _ _} hn hm h₁ h₂ h₃ h₄ =>
      h.exists_levelDot_dot hw g₀ hp hn hm h₁ h₂ h₃ h₄)

/-- **Their map forth** is one saddle, read through the ends. -/
theorem fwdMap_endLevels {F F' : ShiftedDottedTL k ⥤ E}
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
        (c : k) • ((top t n).hom ≫ F.map (ShiftedDottedTL.gen g a' b' hn' hm' hd))) (n : ℕ) :
    (h.endLevels hw k q q' g₀ G bot top gen_bot gen_top).fwdMap n = (top _ _).inv ≫
      G.map (h.bandSaddle hw k q q' (show n + w = (n + w) + 0 by omega) w 0
        (g₀ - -(n : ℤ)) (g₀ - -((n + w : ℕ) : ℤ))) ≫ (bot _ _).hom := by
  refine (h.fwdMap_eq hw g₀ G (h.endLevels hw k q q' g₀ G bot top gen_bot gen_top)
    (fun _ _ _ => rfl) (fun _ {_ _ _ _} _ _ => ?_) n).trans ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine congrArg (_ ≫ ·) ?_
    erw [Category.id_comp, Category.id_comp]
    rfl

end FoamCat.TangleMarking.IsBandSite

end
