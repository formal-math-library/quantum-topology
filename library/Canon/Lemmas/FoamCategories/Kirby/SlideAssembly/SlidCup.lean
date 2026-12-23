/-
The cup at the component slid over, through the levels of a slide.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidBottom

/-!
# The cup of the slid component on the levels

A cup at the component beside the mark is, at the level of as many caps as parallels between its
place and the band, a ring there.  So where the cup of the band sum, followed by the saddles out,
goes through that ring, the cup at the band and the saddle back, the cup passes the map forth.

## Main results

* `FoamCat.TangleMarking.exists_slidCup_of_top`: **the cup passes the map forth**.
-/

open CategoryTheory CategoryTheory.Limits BarNatan Diagram.Layered

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

namespace FoamCat.TangleMarking

open ShiftedDottedTL (degree_cup)

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {u v : List Bool}
  {T T' : FramedTangle (n + 1) u v} {i : Fin (n + 1)} {J : Option (Fin (n + 1))}
  {M : TangleMarking T} {M' : TangleMarking T'} {P₀ : ℕ}
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a P₀)
  (hwidth : ∀ m : Fin (n + 1) → ℕ, (M.siteLevel m i)[M.besidePlace i P₀]? = some (cableBase m J))
  {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
  (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m)
  (e' : ∀ t m, Φ'.obj (powerTuple k t m) ≅ M'.cableObj k t m)
  (θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    ladderLevel (k := k) hsite hwidth t μ 0 x N)
  (θ₁ : ∀ t μ x N, M'.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
  (hwin : ∀ t μ x N, IsWindowIso (2 * (M.point i).1) 1 3 (θ₀ t μ x N).hom)
  (hbot : ∀ t μ, ∀ {N N' : ℕ} {x y : ℤ} (g : DottedTLGen) {a b a' b' : ℕ}
      (_ : a' = bif M.isMirrored i P₀ then b else a)
      (_ : b' = bif M.isMirrored i P₀ then a else b)
      (hn : a + g.dom + b = N) (hm : a + g.cod + b = N') (hd : g.degree = x - y)
      (hn' : a' + g.dom + b' = N) (hm' : a' + g.cod + b' = N'),
      ∃ c : kˣ, (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map
          ((hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).levelGen (hwidth _) k
            (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0 0 g a b
            hn hm hd) ≫ (M.stageIso e i t μ (θ₀ t μ y N')).hom =
        (c : k) • ((M.stageIso e i t μ (θ₀ t μ x N)).hom ≫
          (indLine i Φ t μ).map (ShiftedDottedTL.gen g a' b' hn' hm' hd)))
  (htop : ∀ t μ, ∀ {N N' : ℕ} {x y : ℤ} (g : DottedTLGen) {a b a' b' : ℕ}
      (_ : a' = bif M.isMirrored i P₀ then b else a)
      (_ : b' = bif M.isMirrored i P₀ then a else b)
      (hn : a + g.dom + b = N) (hm : a + g.cod + b = N') (hd : g.degree = x - y)
      (hn' : a' + g.dom + b' = N) (hm' : a' + g.cod + b' = N'),
      ∃ c : kˣ, (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map
          ((hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).levelGen (hwidth _) k
            (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0
            (cableBase (i.insertNth 0 μ) J) g a b hn hm hd) ≫
            (M'.stageIso e' i t μ (θ₁ t μ y N')).hom =
        (c : k) • ((M'.stageIso e' i t μ (θ₁ t μ x N)).hom ≫
          (indLine i Φ' t μ).map (ShiftedDottedTL.gen g a' b' hn' hm' hd)))

include hwin

/-- **The cup of the slid component passes the map forth**, as band slides need, once the cup of
the band sum and the saddles out go through the ring at the level of `p` caps, `p` the place of
the cup from the band, the cup at the band and the saddle back. -/
theorem exists_slidCup_of_top (hΦ : LinearInEach Φ) (he : M.IsSatelliteAt Φ e)
    (he' : M'.IsSatelliteAt Φ' e') {j : Fin n} (hJ : some (i.succAbove j) = J)
    (hc : M.point (i.succAbove j) = ((M.point i).1, M.besidePlace i P₀))
    (t : Fin n → ℤ) (μ : Fin n → ℕ) (a b : ℕ) (hn : a + DottedTLGen.cup.dom + b = μ j) (m : ℕ)
    (hT : let t₁ := Function.update t j (t j - DottedTLGen.cup.degree)
      let μ₁ := Function.update μ j (a + DottedTLGen.cup.cod + b)
      let w := cableBase (i.insertNth 0 μ) J
      ∀ (N N₁ p l : ℕ) (hN : m + w = N) (hN₁ : m + cableBase (i.insertNth 0 μ₁) J = N₁)
        (hl : l + p = N) (hl₁ : l + 1 + (p + 1) = N₁),
        p = M.ringPlace (i.succAbove j) P₀ 0 a b → p ≤ w →
      ∀ (hJs : M.IsBandSite (Function.update (i.insertNth 0 μ) i N) (i.succAbove j) 0 P₀)
        (hwJ : (M.siteLevel (Function.update (i.insertNth 0 μ) i N)
          (i.succAbove j))[M.besidePlace (i.succAbove j) P₀]? = some N)
        (E : ladderLevel (k := k) hsite hwidth t μ p (-(l : ℤ)) l =
          hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
            (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p))
        (E' : hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
            (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p + 2) =
          ladderLevel (k := k) hsite hwidth t₁ μ₁ p (-(l : ℤ)) l)
        (R : hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
            (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p) ⟶
          hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
            (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p + 2)),
        hJs.IsLevelCup hwJ k (M.ladderShift i (i.insertNth 0 t))
            (M.ladderShift' i (i.insertNth 0 t)) 0 p
            (M.ringPlace (i.succAbove j) P₀ p 0 (μ j - p)) R →
        ∀ f, M'.IsGenMap DottedTLGen.cup (i.succAbove j) a (i.insertNth (-(m : ℤ)) t)
            (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ) (i.insertNth m μ₁) f →
          ∃ c : kˣ, f ≫ (θ₁ t₁ μ₁ (-(m : ℤ)) m).hom ≫ ladderSaddle hsite hwidth t₁ μ₁ m N₁ hN₁ =
            (c : k) • ((θ₁ t μ (-(m : ℤ)) m).hom ≫
              (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandSaddle (hwidth _) k
                (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t))
                (show m + w = l + p by omega) w p (0 - -(m : ℤ)) (0 - -(l : ℤ)) ≫
              (eqToHom E ≫ R ≫ eqToHom E') ≫
              (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).levelGen (hwidth _) k
                (M.ladderShift i (i.insertNth 0 t₁)) (M.ladderShift' i (i.insertNth 0 t₁)) 0 p .cup
                0 l (t := -(l : ℤ)) (s := -(l : ℤ)) (n := l) (n' := l + 2)
                (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod, Nat.add_comm])
                (degree_cup _) ≫
              (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).levelBack (hwidth _) k
                (M.ladderShift i (i.insertNth 0 t₁)) (M.ladderShift' i (i.insertNth 0 t₁)) 0 p
                (t := -(l : ℤ)) (s := -(l : ℤ) - 1) (n := l + 1) (m' := l + 2)
                (sub_sub_cancel _ _) rfl ≫
              ladderOut hsite hwidth t₁ μ₁ (p + 1) (-(l : ℤ) - 1) (l + 1) N₁ hl₁)) :
    ∃ c : kˣ, (DottedTLGen.cup = DottedTLGen.dot → c = 1) ∧
      ∀ {Z : Ind (TangleHomotopyCategory k (u.length + v.length))}
        (h : ∀ l, (indLine i Φ (Function.update t j (t j - DottedTLGen.cup.degree))
          (Function.update μ j (a + DottedTLGen.cup.cod + b))).obj (strandPower k l) ⟶ Z),
      IsStepCocone (indLine i Φ (Function.update t j (t j - DottedTLGen.cup.degree))
        (Function.update μ j (a + DottedTLGen.cup.cod + b))) h →
      Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k m)).map
          ((otherPlaces _ i).map (tupleGen DottedTLGen.cup t μ j a b hn)) ≫
          bandFwd (slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop) _ _ m) ≫
          h (m + cableBase (i.insertNth 0
            (Function.update μ j (a + DottedTLGen.cup.cod + b))) J) =
        (c : k) • (Ind.yoneda.map (bandFwd (slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop) t μ m ≫
          ((insertPowers i Φ).obj (strandPower k (m + cableBase (i.insertNth 0 μ) J))).map
            ((otherPlaces _ i).map (tupleGen DottedTLGen.cup t μ j a b hn))) ≫
              h (m + cableBase (i.insertNth 0 μ) J)) := by
  have hw : cableBase (i.insertNth 0 μ) J = μ j := cableBase_insertNth_slid hJ
  have hab : a + b = μ j := by simpa [DottedTLGen.dom] using hn
  have hw₁ : cableBase (i.insertNth 0 (Function.update μ j (a + DottedTLGen.cup.cod + b))) J =
      μ j + 2 := by
    rw [cableBase_insertNth_slid hJ, Function.update_self]
    simp only [DottedTLGen.cod]
    omega
  obtain ⟨p, hp⟩ : ∃ p, p = M.ringPlace (i.succAbove j) P₀ 0 a b := ⟨_, rfl⟩
  have hpw : p ≤ cableBase (i.insertNth 0 μ) J := by
    simp only [hp, ringPlace, hw]
    split_ifs <;> omega
  obtain ⟨l, hl⟩ : ∃ l, l + p = m + cableBase (i.insertNth 0 μ) J :=
    ⟨m + cableBase (i.insertNth 0 μ) J - p, by omega⟩
  obtain ⟨hJs, hwJ, E, E', R, hR, hB⟩ := exists_slidRing_bottom hsite hwidth θ₀ hwin hJ hc t
    (t₁ := Function.update t j (t j - DottedTLGen.cup.degree)) (by simp [DottedTLGen.degree]) μ
    (μ₁ := Function.update μ j (a + DottedTLGen.cup.cod + b)) hab
    (by congr 1; simp only [DottedTLGen.cod]; omega) hp hl
  exact exists_slidCup_bandFwd hsite hwidth e e' θ₀ θ₁ hbot htop hΦ he he' hJ t μ a b hn m
    _ _ rfl rfl p l hpw hl (by omega) _ (eqToHom E ≫ R ≫ eqToHom E')
    ⟨1, by rw [bandSaddle_ladderOut hsite hwidth t μ m p l _ hpw rfl hl, Units.val_one, one_smul]⟩
    (hT _ _ p l rfl rfl hl (by omega) hp hpw hJs hwJ E E' R hR) hB

end FoamCat.TangleMarking

end
