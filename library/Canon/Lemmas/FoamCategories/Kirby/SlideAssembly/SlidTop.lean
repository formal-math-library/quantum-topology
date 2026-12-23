/-
The cup of the slid component of a band sum and the saddles out, at the levels of a slide.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidGen
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCup

/-!
# The cup of a band sum at the slid component and the saddles out

Through identifications of the cables of the band sum with the levels of all caps the cup at the
slid component is, up to a unit, the ring of the band sum.  So with the saddles out it is the
saddles to the level of as many caps as parallels between its place and the band, the ring of the
slid component there, the cup at the band, a saddle back and the saddles out: the cup passes the
map forth of the levels.

## Main results

* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_slidTop`: the square at a site.
* `FoamCat.TangleMarking.exists_slidTop`: **the top square of the cup on the levels of a slide**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking

open ShiftedDottedTL (degree_cup)

section Site

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {m m' : Fin r → ℕ} {i c : Fin r} {a₀ a₁ P₀ w w' j n N N₁ : ℕ}
  (h : M.IsBandSite m i a₀ P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  (hc : M.point c = ((M.point i).1, M.besidePlace i P₀)) (hci : c ≠ i) (hmc : m c = w)
  (ew : w' = w + 2) (hm' : m' = Function.update m c w') (h₁ : M.IsBandSite m' i a₁ P₀)
  (hw₁ : (M.siteLevel m' i)[M.besidePlace i P₀]? = some w') {q q' : ℕ → ℤ}

include h hw hc hci hmc ew hm' h₁ hw₁

/-- **A map that is the ring of a band sum through two identifications**, and the saddles out: the
saddles to the band of `j` caps, the two rings there, the saddle back and the saddles out. -/
theorem IsBandSite.eqUpToUnit_slidTop (hj : j ≤ w) (hN : w ≤ N) (eN : N = n + j)
    (eN₁ : n + 1 + (j + 1) = N₁) {g₀ tw t s s₀ : ℤ} (htw : t - tw = j - (w : ℤ))
    (hts : t - s = 1) (hs₀ : s - s₀ = (j + 1 : ℕ))
    (hJ : M.IsBandSite (Function.update m i N) c 0 P₀)
    (hwJ : (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? = some N)
    (E : h.bandArrow hw k q q' (n + j) j (g₀ - t) = hJ.bandLevel hwJ k q q' g₀ j t (w - j))
    (E' : hJ.bandLevel hwJ k q q' g₀ j t (w - j + 2) =
      h₁.bandArrow hw₁ k q q' (n + j) j (g₀ - t))
    {R : hJ.bandLevel hwJ k q q' g₀ j t (w - j) ⟶ hJ.bandLevel hwJ k q q' g₀ j t (w - j + 2)}
    (hR : hJ.IsLevelCup hwJ k q q' g₀ j (M.ringPlace c P₀ j 0 (w - j)) R)
    {X X' : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩}
    (θ : X ⟶ h.bandArrow hw k q q' N w (g₀ - tw))
    (θ' : X' ⟶ h₁.bandArrow hw₁ k q q' N₁ w' (g₀ - tw)) (f : X ⟶ X')
    (hring : ∀ (hw₂ : (M.siteLevel m' i)[M.besidePlace i P₀]? = some (w + 2))
        (e : h₁.bandArrow hw₁ k q q' N₁ w' (g₀ - tw) =
          h₁.bandArrow hw₂ k q q' (N + 2) (w + 2) (g₀ - tw)),
      ∃ F, h.IsBandSumRing k hw h₁ hw₂ (c := c) q q' j N F ∧
        EqUpToUnit k (f ≫ θ' ≫ eqToHom e) (θ ≫ F)) :
    EqUpToUnit k
      (f ≫ θ' ≫ h₁.bandSaddle hw₁ k q q' (rfl : N₁ = N₁) w' 0 (g₀ - tw) (g₀ - s₀))
      (θ ≫ h.bandSaddle hw k q q' eN w j (g₀ - tw) (g₀ - t) ≫
        (eqToHom E ≫ R ≫ eqToHom E') ≫
        h₁.levelGen hw₁ k q q' g₀ j .cup 0 n (t := t) (s := t) (n := n) (n' := n + 2)
          (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod, Nat.add_comm]) (degree_cup _) ≫
        h₁.levelBack hw₁ k q q' g₀ j (t := t) (s := s) (n := n + 1) (m' := n + 2) hts rfl ≫
        h₁.bandSaddle hw₁ k q q' eN₁ (j + 1) 0 (g₀ - s) (g₀ - s₀)) := by
  subst ew eN eN₁
  obtain ⟨F, hF, hf⟩ := hring hw₁ (by rw [show n + 1 + (j + 1) = n + j + 2 by omega])
  have key := h.eqUpToUnit_bandSumRing_saddles hw hc hci hmc hm' h₁ hw₁ hj hN htw hts hJ hwJ E E'
    hR hF
  have split : ∀ {N' : ℕ} (e : n + j + 2 = N')
      (e₂ : h₁.bandArrow hw₁ k q q' N' (w + 2) (g₀ - tw) =
        h₁.bandArrow hw₁ k q q' (n + j + 2) (w + 2) (g₀ - tw)),
      eqToHom e₂ ≫ h₁.bandSaddle hw₁ k q q' e (w + 2) (j + 1) (g₀ - tw) (g₀ - s) ≫
          h₁.bandSaddle hw₁ k q q' (rfl : N' = N') (j + 1) 0 (g₀ - s) (g₀ - s₀) =
        h₁.bandSaddle hw₁ k q q' (rfl : N' = N') (w + 2) 0 (g₀ - tw) (g₀ - s₀) := by
    intro N' e e₂
    subst e
    rw [eqToHom_refl, Category.id_comp]
    exact h₁.bandSaddle_comp hw₁ _ _ ⟨by omega, le_rfl⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ (Or.inr ⟨by omega, by omega⟩) (by omega) (by omega)
  rw [← split (show n + j + 2 = n + 1 + (j + 1) by omega)
    (by rw [show n + 1 + (j + 1) = n + j + 2 by omega])]
  have s₁ := hf.comp_right
    (h₁.bandSaddle hw₁ k q q' (show n + j + 2 = n + 1 + (j + 1) by omega) (w + 2) (j + 1)
        (g₀ - tw) (g₀ - s) ≫
      h₁.bandSaddle hw₁ k q q' (rfl : n + 1 + (j + 1) = n + 1 + (j + 1)) (j + 1) 0 (g₀ - s)
        (g₀ - s₀))
  have s₂ := (key.comp_right (h₁.bandSaddle hw₁ k q q'
    (rfl : n + 1 + (j + 1) = n + 1 + (j + 1)) (j + 1) 0 (g₀ - s) (g₀ - s₀))).comp_left θ
  simp only [Category.assoc] at s₁ s₂ ⊢
  exact s₁.trans s₂

end Site

variable {k : Type} [Field k] {n : ℕ} {u v : List Bool}
  {T T' : FramedTangle (n + 1) u v} {i : Fin (n + 1)} {J : Option (Fin (n + 1))}
  {M : TangleMarking T} {M' : TangleMarking T'} {P₀ : ℕ}
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a P₀)
  (hwidth : ∀ m : Fin (n + 1) → ℕ, (M.siteLevel m i)[M.besidePlace i P₀]? = some (cableBase m J))
  (θ₁ : ∀ t μ x N, M'.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)

/-- **The cup of the band sum at the slid component passes the saddles out** as the cup case of a
band slide needs, once it is the ring of the band sum at the levels of all caps. -/
theorem exists_slidTop {j : Fin n} (hJ : some (i.succAbove j) = J)
    (hc : M.point (i.succAbove j) = ((M.point i).1, M.besidePlace i P₀))
    (t : Fin n → ℤ) {t₁ : Fin n → ℤ} (ht : t₁ = t) (μ : Fin n → ℕ) (a b : ℕ)
    (hn : a + DottedTLGen.cup.dom + b = μ j) (m : ℕ)
    (hring : let μ₁ := Function.update μ j (a + DottedTLGen.cup.cod + b)
      let w := cableBase (i.insertNth 0 μ) J
      ∀ f : M'.colourArrow k (i.insertNth (-(m : ℤ)) t) (i.insertNth m μ) ⟶
          M'.colourArrow k (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ₁),
        M'.IsGenMap DottedTLGen.cup (i.succAbove j) a (i.insertNth (-(m : ℤ)) t)
          (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ) (i.insertNth m μ₁) f →
      ∀ (hw₂ : (M.siteLevel (i.insertNth 0 μ₁) i)[M.besidePlace i P₀]? = some (w + 2))
        (e : ladderLevel (k := k) hsite hwidth t₁ μ₁ (cableBase (i.insertNth 0 μ₁) J) (-(m : ℤ)) m =
          (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).bandArrow hw₂ k
            (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) (m + w + 2)
            (w + 2) (0 - -(m : ℤ))),
      ∃ F, (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).IsBandSumRing k (hwidth _)
          (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)) hw₂ (c := i.succAbove j)
          (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t))
          (M.ringPlace (i.succAbove j) P₀ 0 a b) (m + w) F ∧
        EqUpToUnit k (f ≫ (θ₁ t₁ μ₁ (-(m : ℤ)) m).hom ≫ eqToHom e)
          ((θ₁ t μ (-(m : ℤ)) m).hom ≫ F)) :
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
            ladderOut hsite hwidth t₁ μ₁ (p + 1) (-(l : ℤ) - 1) (l + 1) N₁ hl₁) := by
  subst ht
  intro μ₁ w N N₁ p l hN hN₁ hl hl₁ hp hpw hJs hwJ E E' R hR f hf
  subst hN hN₁ hp
  have hring' := hring f hf
  clear hring
  have hw : w = μ j := cableBase_insertNth_slid hJ
  have hw₁ : cableBase (i.insertNth 0 μ₁) J = w + 2 := by
    rw [cableBase_insertNth_slid hJ, hw]
    simp only [μ₁, Function.update_self, DottedTLGen.cod, DottedTLGen.dom] at hn ⊢
    omega
  have hm : i.insertNth (α := fun _ => ℕ) 0 μ₁ = Function.update (i.insertNth 0 μ) (i.succAbove j)
      (cableBase (i.insertNth 0 μ₁) J) := by
    rw [cableBase_insertNth_slid hJ]
    funext l
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨q, rfl⟩
    · simp
    · rcases eq_or_ne q j with rfl | hq
      · simp
      · simp [μ₁, hq]
  revert E E' R
  rw [← hw]
  intro E E' R hR
  exact (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).eqUpToUnit_slidTop (hwidth _) hc
    (Fin.succAbove_ne i j) (by simp [cableBase_insertNth_slid hJ]) hw₁ hm
    (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)) (hwidth _) hpw (Nat.le_add_left w m)
    (g₀ := 0) (tw := -(m : ℤ)) (t := -(l : ℤ)) (s := -(l : ℤ) - 1)
    (s₀ := -((m + cableBase (i.insertNth 0 μ₁) J : ℕ) : ℤ)) hl.symm hl₁ (by omega)
    (sub_sub_cancel _ _) (by omega) hJs hwJ E E' hR (θ₁ t₁ μ _ m).hom (θ₁ t₁ μ₁ _ m).hom f
    fun hw₂ e => hring' hw₂ e

end FoamCat.TangleMarking

end
