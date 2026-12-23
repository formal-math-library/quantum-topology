/-
The rings of the component slid over at the straight level of a band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidRings
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteEnds
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidExit

/-!
# Rings beside the mark at the straight level

At the level without a band the cables are those of the marking, cut at the level of the mark.
Read through such a cut, a ring of the component beside the mark is an annulus of that component,
so a ring born next to a band and followed by the saddles out is the saddles out followed by the
annulus born, and a ring closed at the straight level is the annulus dying.

## Main results

* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_slidCup_annulus`,
  `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_slidCap_annulus`: rings at the straight level.
* `FoamCat.TangleMarking.IsBandSite.exists_slidRing_birth`: **rings next to a band and the annulus
  born**.
* `FoamCat.TangleMarking.exists_slidRing_bottom`: the same on the levels of a slide.
-/

open CategoryTheory CategoryTheory.Limits BarNatan Diagram.Layered

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

namespace FoamCat.TangleMarking.IsBandSite

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {m m' : Fin r → ℕ} {i c : Fin r} {a₀ a' P₀ w w' N : ℕ}
  (h : M.IsBandSite m i a₀ P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  (hc : M.point c = ((M.point i).1, M.besidePlace i P₀)) {q q' : ℕ → ℤ}

include h hw hc

/-- A window isomorphism onto the cable of a band, read from the component beside the mark. -/
theorem isWindowIso_beside {m₁ : Fin r → ℕ} {a₁ : ℕ} (h₁ : M.IsBandSite m₁ c a₁ P₀)
    (hw₁ : (M.siteLevel m₁ c)[M.besidePlace c P₀]? = some N)
    (e : Function.update m₁ c w = Function.update m i N) {g : ℤ} {t : Fin r → ℤ}
    {mm : Fin r → ℕ} {θ : M.colourArrow k t mm ⟶ h.bandArrow hw k q q' N 0 g}
    (hθ : IsWindowIso (2 * (M.point i).1) 1 3 θ)
    (E : h.bandArrow hw k q q' N 0 g = h₁.bandArrow hw₁ k q q' w 0 g) :
    IsWindowIso (2 * (M.point c).1) 1 3 (θ ≫ eqToHom E) := by
  have eT : M.siteTower (Function.update m i N) i P₀ q q' g (M.levelBand i P₀ N w 0) =
      M.siteTower (Function.update m₁ c w) c P₀ q q' g (M.levelBand c P₀ w N 0) := by
    rw [(siteTower_beside hc _ g _).1, e, levelBand_beside hc h.mark]
  have := hθ.conj_eqToHom rfl eT (M.towerAfter_colourTower t mm)
    ((h₁.colour w).towerAfter_siteTower q q' g (h₁.isSiteWord_levelBand hw₁ w 0))
  rw [hc]
  simpa using this

variable (hmc : m c = w) (hm' : m' = Function.update m c w') (h' : M.IsBandSite m' i a' P₀)
  (hw' : (M.siteLevel m' i)[M.besidePlace i P₀]? = some w') (hci : c ≠ i)
  (hJ : M.IsBandSite (Function.update m i N) c 0 P₀)
  (hwJ : (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? = some N)
  {t : Fin r → ℤ} {g₀ s : ℤ} (hs : M.IsCutShift i t q q' (g₀ - s)) {mm mm' : Fin r → ℕ}
  (em : mm = Function.update m i N) (em' : mm' = Function.update m' i N)
  (θ : M.colourArrow k t mm ≅ h.bandArrow hw k q q' N 0 (g₀ - s))
  (θ' : M.colourArrow k t mm' ≅ h'.bandArrow hw' k q q' N 0 (g₀ - s))
  (hθ : IsWindowIso (2 * (M.point i).1) 1 3 θ.hom)
  (hθ' : IsWindowIso (2 * (M.point i).1) 1 3 θ'.hom) {a : ℕ}

include hmc hm' h' hw' hci hs em em' hθ hθ'

/-- **A ring of the component beside the mark at the straight level is an annulus born.** -/
theorem eqUpToUnit_slidCup_annulus {f : M.colourArrow k t mm ⟶ M.colourArrow k t mm'}
    (hf : IsBirthMovie M t t mm mm' c a (M.towerAfter_colourTower t mm)
      (M.towerAfter_colourTower t mm') f)
    {R : hJ.bandLevel hwJ k q q' g₀ 0 s w ⟶ hJ.bandLevel hwJ k q q' g₀ 0 s w'}
    (hR : hJ.IsLevelCup hwJ k q q' g₀ 0 a R)
    (E : h.bandArrow hw k q q' N 0 (g₀ - s) = hJ.bandLevel hwJ k q q' g₀ 0 s w)
    (E' : hJ.bandLevel hwJ k q q' g₀ 0 s w' = h'.bandArrow hw' k q q' N 0 (g₀ - s)) :
    EqUpToUnit k (eqToHom E ≫ R ≫ eqToHom E') (θ.inv ≫ f ≫ θ'.hom) := by
  have e : Function.update (Function.update m i N) c w = Function.update m i N := by
    rw [Function.update_comm hci.symm, ← hmc, Function.update_eq_self]
  have e' : Function.update (Function.update m i N) c w' = Function.update m' i N := by
    rw [hm', Function.update_comm hci.symm]
  obtain rfl : mm = Function.update (Function.update m i N) c w := em.trans e.symm
  obtain rfl : mm' = Function.update (Function.update m i N) c w' := em'.trans e'.symm
  have hθc := h.isWindowIso_beside hw hc hJ hwJ e hθ E
  have hθc' := h'.isWindowIso_beside hw' hc hJ hwJ e' hθ' E'.symm
  have hsc : M.IsCutShift c t q q' (g₀ - s) := by
    simpa only [IsCutShift, hc] using hs
  have key := ((hJ.eqUpToUnit_levelCup_annulus hwJ hsc hθc hθc' hf hR).comp_right
    (eqToHom E')).comp_left θ.inv
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    Iso.inv_hom_id_assoc] at key
  exact key.symm

/-- **A ring of the component beside the mark closed at the straight level is an annulus
dying.** -/
theorem eqUpToUnit_slidCap_annulus {f : M.colourArrow k t mm' ⟶ M.colourArrow k t mm}
    (hf : IsDeathMovie M t t mm' mm c a (M.towerAfter_colourTower t mm')
      (M.towerAfter_colourTower t mm) f)
    {R : hJ.bandLevel hwJ k q q' g₀ 0 s w' ⟶ hJ.bandLevel hwJ k q q' g₀ 0 s w}
    (hR : hJ.IsLevelCap hwJ k q q' g₀ 0 a R)
    (E : h'.bandArrow hw' k q q' N 0 (g₀ - s) = hJ.bandLevel hwJ k q q' g₀ 0 s w')
    (E' : hJ.bandLevel hwJ k q q' g₀ 0 s w = h.bandArrow hw k q q' N 0 (g₀ - s)) :
    EqUpToUnit k (eqToHom E ≫ R ≫ eqToHom E') (θ'.inv ≫ f ≫ θ.hom) := by
  have e : Function.update (Function.update m i N) c w = Function.update m i N := by
    rw [Function.update_comm hci.symm, ← hmc, Function.update_eq_self]
  have e' : Function.update (Function.update m i N) c w' = Function.update m' i N := by
    rw [hm', Function.update_comm hci.symm]
  obtain rfl : mm = Function.update (Function.update m i N) c w := em.trans e.symm
  obtain rfl : mm' = Function.update (Function.update m i N) c w' := em'.trans e'.symm
  have hθc := h.isWindowIso_beside hw hc hJ hwJ e hθ E'.symm
  have hθc' := h'.isWindowIso_beside hw' hc hJ hwJ e' hθ' E
  have hsc : M.IsCutShift c t q q' (g₀ - s) := by
    simpa only [IsCutShift, hc] using hs
  have key := ((hJ.eqUpToUnit_levelCap_annulus hwJ hsc hθc hθc' hf hR).comp_right
    (eqToHom E')).comp_left θ'.inv
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    Iso.inv_hom_id_assoc] at key
  exact key.symm

omit hmc hm' h' hw' hci hs em em' hθ hθ'

/-- **A ring next to a band and the saddles out are the saddles out and the annulus born**, read
through cuts of the cables at the straight level. -/
theorem exists_slidRing_birth (hci : c ≠ i) (hmc : m c = w) (ew : w' = w + 2)
    (hm' : m' = Function.update m c w') (h' : M.IsBandSite m' i a' P₀)
    (hw' : (M.siteLevel m' i)[M.besidePlace i P₀]? = some w') {j : ℕ} (hjN : j ≤ N)
    (hjw : j ≤ w) {g₀ x s : ℤ} (hx : x - s = j) :
    ∃ (hJ : M.IsBandSite (Function.update m i N) c 0 P₀)
      (hwJ : (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? = some N)
      (E : h.bandArrow hw k q q' N j (g₀ - x) = hJ.bandLevel hwJ k q q' g₀ j x (w - j))
      (E' : hJ.bandLevel hwJ k q q' g₀ j x (w - j + 2) = h'.bandArrow hw' k q q' N j (g₀ - x))
      (f : hJ.bandLevel hwJ k q q' g₀ j x (w - j) ⟶ hJ.bandLevel hwJ k q q' g₀ j x (w - j + 2)),
      hJ.IsLevelCup hwJ k q q' g₀ j (M.ringPlace c P₀ j 0 (w - j)) f ∧
      ∀ {t : Fin r → ℤ} (_ : M.IsCutShift i t q q' (g₀ - s)) {mm mm' : Fin r → ℕ}
        (_ : mm = Function.update m i N) (_ : mm' = Function.update m' i N)
        (θ : M.colourArrow k t mm ≅ h.bandArrow hw k q q' N 0 (g₀ - s))
        (θ' : M.colourArrow k t mm' ≅ h'.bandArrow hw' k q q' N 0 (g₀ - s))
        (_ : IsWindowIso (2 * (M.point i).1) 1 3 θ.hom)
        (_ : IsWindowIso (2 * (M.point i).1) 1 3 θ'.hom)
        (f₁ : M.colourArrow k t mm ⟶ M.colourArrow k t mm'),
        IsBirthMovie M t t mm mm' c (M.ringPlace c P₀ 0 j (w - j))
            (M.towerAfter_colourTower t mm) (M.towerAfter_colourTower t mm') f₁ →
          EqUpToUnit k
            ((eqToHom E ≫ f ≫ eqToHom E') ≫
              h'.bandSaddle hw' k q q' (rfl : N = N) j 0 (g₀ - x) (g₀ - s) ≫ θ'.inv)
            (h.bandSaddle hw k q q' (rfl : N = N) j 0 (g₀ - x) (g₀ - s) ≫ θ.inv ≫ f₁) := by
  subst ew
  obtain ⟨hJ, hwJ, E, E', E₀, E₀', f, f₀, hf, hf₀, key⟩ :=
    h.exists_slidRing hw hc hci hmc hm' h' hw' (k := k) (q := q) (q' := q') (g₀ := g₀) hjN hjw hx
  refine ⟨hJ, hwJ, E, E', f, hf, fun {t} hs {mm mm'} em em' θ θ' hθ hθ' f₁ hf₁ => ?_⟩
  have low := (h.eqUpToUnit_slidCup_annulus hw hc hmc hm' h' hw' hci hJ hwJ hs em em' θ θ' hθ hθ'
    hf₁ hf₀ E₀ E₀').comp_right θ'.inv
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at low
  have key' := key.comp_right θ'.inv
  simp only [Category.assoc] at key' ⊢
  exact key'.trans (low.comp_left _)

end FoamCat.TangleMarking.IsBandSite

namespace FoamCat.TangleMarking

variable {k : Type} [Field k] {n : ℕ} {u v : List Bool} {T : FramedTangle (n + 1) u v}
  {i : Fin (n + 1)} {J : Option (Fin (n + 1))} {M : TangleMarking T} {P₀ : ℕ}
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a P₀)
  (hwidth : ∀ m : Fin (n + 1) → ℕ, (M.siteLevel m i)[M.besidePlace i P₀]? = some (cableBase m J))
  (θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    ladderLevel (k := k) hsite hwidth t μ 0 x N)
  (hwin : ∀ t μ x N, IsWindowIso (2 * (M.point i).1) 1 3 (θ₀ t μ x N).hom)
  {j : Fin n} (hJ : some (i.succAbove j) = J)
  (hc : M.point (i.succAbove j) = ((M.point i).1, M.besidePlace i P₀))

include hwin hJ hc

/-- **A cup at the slid component at the straight level**: a ring next to the band of `p` caps and
the saddles out are the saddles out and the cup of the marking, `p` being its place from the
band. -/
theorem exists_slidRing_bottom (t : Fin n → ℤ) {t₁ : Fin n → ℤ} (ht : t₁ = t) (μ : Fin n → ℕ)
    {μ₁ : Fin n → ℕ} {a b : ℕ} (hn : a + b = μ j) (hμ : μ₁ = Function.update μ j (μ j + 2))
    {p l N : ℕ} (hp : p = M.ringPlace (i.succAbove j) P₀ 0 a b) (hl : l + p = N) :
    ∃ (hJs : M.IsBandSite (Function.update (i.insertNth 0 μ) i N) (i.succAbove j) 0 P₀)
      (hwJ : (M.siteLevel (Function.update (i.insertNth 0 μ) i N)
        (i.succAbove j))[M.besidePlace (i.succAbove j) P₀]? = some N)
      (E : ladderLevel (k := k) hsite hwidth t μ p (-(l : ℤ)) l =
        hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p))
      (E' : hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p + 2) =
        ladderLevel (k := k) hsite hwidth t₁ μ₁ p (-(l : ℤ)) l)
      (f : hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p) ⟶
        hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p (-(l : ℤ)) (μ j - p + 2)),
      hJs.IsLevelCup hwJ k (M.ladderShift i (i.insertNth 0 t))
          (M.ladderShift' i (i.insertNth 0 t)) 0 p
          (M.ringPlace (i.succAbove j) P₀ p 0 (μ j - p)) f ∧
      ∀ f₁, M.IsGenMap DottedTLGen.cup (i.succAbove j) a (i.insertNth (-(N : ℤ)) t)
          (i.insertNth (-(N : ℤ)) t₁) (i.insertNth N μ) (i.insertNth N μ₁) f₁ →
        ∃ c : kˣ, (eqToHom E ≫ f ≫ eqToHom E') ≫ ladderOut hsite hwidth t₁ μ₁ p (-(l : ℤ)) l N hl ≫
            (θ₀ t₁ μ₁ (-(N : ℤ)) N).inv =
          (c : k) • (ladderOut hsite hwidth t μ p (-(l : ℤ)) l N hl ≫
            (θ₀ t μ (-(N : ℤ)) N).inv ≫ f₁) := by
  subst ht hl
  have hple : p ≤ μ j ∧ M.ringPlace (i.succAbove j) P₀ 0 p (μ j - p) = a := by
    subst hp
    simp only [ringPlace]
    cases M.isMirrored (i.succAbove j) P₀ <;> simp <;> omega
  have hw : cableBase (i.insertNth 0 μ) J = μ j := cableBase_insertNth_slid hJ
  have hw₁ : cableBase (i.insertNth 0 μ₁) J = μ j + 2 := by
    rw [cableBase_insertNth_slid hJ, hμ, Function.update_self]
  have hm : i.insertNth (α := fun _ => ℕ) 0 μ₁ = Function.update (i.insertNth 0 μ) (i.succAbove j)
      (cableBase (i.insertNth 0 μ₁) J) := by
    rw [hw₁]
    subst hμ
    funext l
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨q, rfl⟩
    · simp
    · rcases eq_or_ne q j with rfl | hq <;> simp [*]
  rw [← hw]
  obtain ⟨hJs, hwJ, E, E', f, hf, key⟩ :=
    (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).exists_slidRing_birth
      (k := k) (N := l + p) (q := M.ladderShift i (i.insertNth 0 t₁))
      (q' := M.ladderShift' i (i.insertNth 0 t₁)) (g₀ := 0) (j := p)
      (x := -(l : ℤ)) (s := -((l + p : ℕ) : ℤ)) (hwidth _) hc
      (Fin.succAbove_ne i j) (by simp [hw]) (show cableBase (i.insertNth 0 μ₁) J = _ by omega)
      hm
      (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)) (hwidth _)
      (Nat.le_add_left p l) (hw ▸ hple.1) (by push_cast; omega)
  refine ⟨hJs, hwJ, E, E', f, hf, fun f₁ hf₁ => ?_⟩
  exact key (isCutShift_insertNth t₁ _) (Fin.update_insertNth ..).symm
    (Fin.update_insertNth ..).symm (θ₀ t₁ μ _ _) (θ₀ t₁ μ₁ _ _) (hwin _ _ _ _) (hwin _ _ _ _) f₁
    (by rw [hw, hple.2]; exact hf₁)

/-- **A cap at the slid component at the straight level**: a ring closed there is the cap of the
marking. -/
theorem eqUpToUnit_slidCap_bottom (t : Fin n → ℤ) {t₁ : Fin n → ℤ} (ht : t₁ = t) {μ : Fin n → ℕ}
    {μ₁ : Fin n → ℕ} (h₂ : μ₁ j + 2 = μ j) (hμ : μ₁ = Function.update μ j (μ₁ j)) {a : ℕ}
    (x : ℤ) (N : ℕ)
    (hJs : M.IsBandSite (Function.update (i.insertNth 0 μ₁) i N) (i.succAbove j) 0 P₀)
    (hwJ : (M.siteLevel (Function.update (i.insertNth 0 μ₁) i N)
      (i.succAbove j))[M.besidePlace (i.succAbove j) P₀]? = some N)
    (E : ladderLevel (k := k) hsite hwidth t μ 0 x N =
      hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
        (M.ladderShift' i (i.insertNth 0 t)) 0 0 x (μ j))
    (E' : hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
        (M.ladderShift' i (i.insertNth 0 t)) 0 0 x (μ₁ j) =
      ladderLevel (k := k) hsite hwidth t₁ μ₁ 0 x N)
    {R : hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
        (M.ladderShift' i (i.insertNth 0 t)) 0 0 x (μ j) ⟶
      hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t))
        (M.ladderShift' i (i.insertNth 0 t)) 0 0 x (μ₁ j)}
    (hR : hJs.IsLevelCap hwJ k (M.ladderShift i (i.insertNth 0 t))
      (M.ladderShift' i (i.insertNth 0 t)) 0 0 a R)
    {f : M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ⟶
      M.colourArrow k (i.insertNth x t₁) (i.insertNth N μ₁)}
    (hf : M.IsGenMap DottedTLGen.cap (i.succAbove j) a (i.insertNth x t) (i.insertNth x t₁)
      (i.insertNth N μ) (i.insertNth N μ₁) f) :
    EqUpToUnit k (eqToHom E ≫ R ≫ eqToHom E') ((θ₀ t μ x N).inv ≫ f ≫ (θ₀ t₁ μ₁ x N).hom) := by
  subst ht
  have hw : cableBase (i.insertNth 0 μ) J = μ j := cableBase_insertNth_slid hJ
  have hw₁ : cableBase (i.insertNth 0 μ₁) J = μ₁ j := cableBase_insertNth_slid hJ
  have hm : i.insertNth (α := fun _ => ℕ) 0 μ = Function.update (i.insertNth 0 μ₁) (i.succAbove j)
      (cableBase (i.insertNth 0 μ) J) := by
    rw [hw]
    funext l
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨q, rfl⟩
    · simp
    · rcases eq_or_ne q j with rfl | hq
      · simp
      · rw [hμ]
        simp [hq]
  revert E E' R
  rw [← hw, ← hw₁]
  intro E E' R hR
  exact (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).eqUpToUnit_slidCap_annulus (hwidth _) hc
    (by simp [hw₁]) hm (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
    (Fin.succAbove_ne i j) hJs hwJ (isCutShift_insertNth t₁ x) (Fin.update_insertNth ..).symm
    (Fin.update_insertNth ..).symm (θ₀ t₁ μ₁ x N) (θ₀ t₁ μ x N) (hwin _ _ _ _) (hwin _ _ _ _)
    hf hR E E'

end FoamCat.TangleMarking

end
