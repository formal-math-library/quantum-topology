/-
The cap at the component slid over on the levels of two bands.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCapSteps
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidGen

/-!
# A cap of the slid component at the levels

The cable with two parallels more beside the component has maps to the narrower one at the levels
of the bands.  Up to the level of `p` caps these are rings of the slid component closed at one
place, and they pass the saddles back; above, they lose a cap and are steps.  The first step is a
saddle out, the cap of the component by the band and the ring beside; steps pass the saddles back;
and the last saddle back followed by the ring of the band sum closed is the last step.

## Main definitions

* `FoamCat.TangleMarking.IsBandSite.IsSlidCap`: the rings closed below.
* `FoamCat.TangleMarking.IsBandSite.IsSlidCapStep`: the steps at the levels.
* `FoamCat.TangleMarking.IsBandSite.IsBandSumRingDeath`: the ring of the band sum closed.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_levelCap_back`: caps pass the saddles back.
* `FoamCat.TangleMarking.IsBandSite.exists_slidCapMaps`: **the maps of a cap at the slid
  component**, as its square needs them.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking.IsBandSite

open ShiftedDottedTL (degree_cap)

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {m m' : Fin r → ℕ} {i c : Fin r} {a₀ a₁ P₀ w p j : ℕ}
  (h : M.IsBandSite m i a₀ P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  (hc : M.point c = ((M.point i).1, M.besidePlace i P₀)) (hci : c ≠ i) (hmc : m c = w)
  (hm' : m' = Function.update m c (w + 2)) (h₁ : M.IsBandSite m' i a₁ P₀)
  (hw₁ : (M.siteLevel m' i)[M.besidePlace i P₀]? = some (w + 2))
  {q q' : ℕ → ℤ}

variable (k q q')

/-- **A ring of the slid component closed** below the level of `p` caps, read at the cables. -/
def IsSlidCap (p : ℕ) {g₀ t : ℤ} {j N : ℕ}
    (F : h₁.bandArrow hw₁ k q q' N j (g₀ - t) ⟶ h.bandArrow hw k q q' N j (g₀ - t)) : Prop :=
  ∃ (hJ : M.IsBandSite (Function.update m i N) c 0 P₀)
    (hwJ : (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? = some N)
    (E : h₁.bandArrow hw₁ k q q' N j (g₀ - t) = hJ.bandLevel hwJ k q q' g₀ j t (w - j + 2))
    (E' : hJ.bandLevel hwJ k q q' g₀ j t (w - j) = h.bandArrow hw k q q' N j (g₀ - t))
    (R : hJ.bandLevel hwJ k q q' g₀ j t (w - j + 2) ⟶ hJ.bandLevel hwJ k q q' g₀ j t (w - j)),
    hJ.IsLevelCap hwJ k q q' g₀ j (M.ringPlace c P₀ j (p - j) (w - p)) R ∧
      F = eqToHom E ≫ R ≫ eqToHom E'

/-- **A step at the levels**, from the band of `j + 1` caps to that of `j` in the narrower
cable. -/
def IsSlidCapStep (p j : ℕ) {N N₂ : ℕ} {g g₁ : ℤ}
    (F : h₁.bandArrow hw₁ k q q' N₂ (j + 1) g ⟶ h.bandArrow hw k q q' N j g₁) : Prop :=
  ∃ (_ : p ≤ j) (_ : N + 2 = N₂)
    (hJ : M.IsBandSite (Function.update m i N) c (M.ringPlace c P₀ p 0 (w - p)) P₀)
    (h' : M.IsBandSite (Function.update m' i N) i (M.ringPlace i P₀ p 0 (N - p)) P₀)
    (hBt : M.IsSiteWord (Function.update (Function.update m' i N) i
      (Function.update m' i N i + 2)) i P₀ (M.levelBand i P₀ N₂ (w + 2) (j + 1)))
    (hW₀ : M.IsSiteWord (Function.update m i N) c P₀ (M.levelBand i P₀ N w j))
    (e : h₁.bandArrow hw₁ k q q' N₂ (j + 1) g = h'.update.siteArrow k q q' g hBt)
    (e' : hJ.siteArrow k q q' g₁ hW₀ = h.bandArrow hw k q q' N j g₁)
    (f : h'.update.siteArrow k q q' g hBt ⟶ hJ.siteArrow k q q' g₁ hW₀),
    h'.IsSlidStep hJ (decide ((M.point i).2 = P₀)) w p (j - p) hBt hW₀ f ∧
      F = eqToHom e ≫ f ≫ eqToHom e'

/-- **The ring of a band sum closed at the slid component**: out of the band of all caps, back
over the way of the other component, across the band and back round the slid one, closed. -/
def IsBandSumRingDeath (p N : ℕ) {g : ℤ}
    (F : h₁.bandArrow hw₁ k q q' (N + 2) (w + 2) g ⟶ h.bandArrow hw k q q' N w g) : Prop :=
  ∃ (hJ : M.IsBandSite (Function.update m i N) c (M.ringPlace c P₀ p 0 (w - p)) P₀)
    (h' : M.IsBandSite (Function.update m' i N) i (M.ringPlace i P₀ p 0 (N - p)) P₀)
    (hW : M.IsSiteWord (Function.update m i N) c P₀ (M.levelBand i P₀ N w w))
    (hμ : IsPlanarWord hJ.siteWidth hJ.siteWidth'
      (M.ringWord (Function.update m i N) c (M.ringPlace c P₀ p 0 (w - p)) P₀
        (M.levelBand i P₀ N w w)))
    (hβ : IsPlanarWord h'.siteWidth h'.siteWidth'
      (slidContinued (decide ((M.point i).2 = P₀)) (M.runsUp (M.point i)) N w p))
    (hBp : M.IsSiteWord (Function.update (Function.update m' i N) i
      (Function.update m' i N i + 2)) i P₀ (M.levelBand i P₀ (N + 2) (w + 2) (w + 2)))
    (e : h₁.bandArrow hw₁ k q q' (N + 2) (w + 2) g = h'.update.siteArrow k q q' g hBp)
    (e' : hJ.siteArrow k q q' g hW = h.bandArrow hw k q q' N w g)
    (E : h'.update.siteArrow k q q' g hBp ⟶ h'.passArrow k h'.passEnd q q' (g + 1) hβ)
    (θ : h'.passArrow k h'.passStart q q' (g + 1) hβ ⟶
      hJ.passArrow k hJ.passEnd q q' (g + 1) hμ)
    (B : hJ.passArrow k hJ.passStart q q' (g + 1) hμ ⟶ hJ.siteArrow k q q' g hW),
    IsStageMove (2 * (M.point i).1) _ _ (h'.update.towerAfter_siteTower q q' g hBp)
      (h'.towerAfter_passTower h'.passEnd hβ q q' (g + 1)) E ∧
    IsStageMove (2 * (M.point c).1) _ _ (h'.towerAfter_passTower h'.passStart hβ q q' (g + 1))
      (hJ.towerAfter_passTower hJ.passEnd hμ q q' (g + 1)) θ ∧
    IsStageMove (2 * (M.point c).1) _ _ (hJ.towerAfter_passTower hJ.passStart hμ q q' (g + 1))
      (hJ.towerAfter_siteTower q q' g hW) B ∧
    F = eqToHom e ≫ (E ≫ inv (h'.wayFamily k q q' (g + 1) _ hβ) ≫ θ ≫
      inv (hJ.wayFamily k q q' (g + 1) _ hμ) ≫ B) ≫ eqToHom e'

variable {k q q'}

omit hc hci hmc hm' h₁ hw₁ in
/-- **Caps pass a saddle back**, at the levels. -/
theorem exists_levelCap_back {g₀ t s : ℤ} {a b n n' l l' : ℕ} (hj : j < w) (ht : t - s = 1)
    (hn₁ : n + 1 = n') (hl₁ : l + 1 = l') (hn : a + DottedTLGen.cap.dom + b = n)
    (hl : a + DottedTLGen.cap.cod + b = l) (hn' : a + 1 + DottedTLGen.cap.dom + b = n')
    (hl' : a + 1 + DottedTLGen.cap.cod + b = l') :
    ∃ e : kˣ, h.levelBack hw k q q' g₀ j ht hn₁ ≫
        h.levelGen hw k q q' g₀ (j + 1) .cap a b (t := s) (s := s) hn hl (degree_cap s) =
      (e : k) • (h.levelGen hw k q q' g₀ j .cap (a + 1) b (t := t) (s := t) hn' hl' (degree_cap t) ≫
        h.levelBack hw k q q' g₀ j ht hl₁) := by
  have en := hl
  have en' := hl'
  simp only [DottedTLGen.cod] at en en'
  exact (h.eqUpToUnit_bandSaddle_levelCap hw hj.le hj (Or.inl rfl) (a := a + 1) (b := b)
    (a' := a) (b' := b) (by omega) (by omega) (by simp only [ringPlace]; split_ifs <;> omega) ht
    _ _ (h.isLevelCap_levelGen_cap hw hj.le hn' hl' (degree_cap t))
    (h.isLevelCap_levelGen_cap hw hj hn hl (degree_cap s))).symm

include h hw hc hci hmc hm' h₁ hw₁

/-- **The rings closed exist.** -/
theorem exists_slidCap (hjp : j ≤ p) (hpw : p ≤ w) {g₀ t : ℤ} {N : ℕ} (hjN : j ≤ N) :
    ∃ F : h₁.bandArrow hw₁ k q q' N j (g₀ - t) ⟶ h.bandArrow hw k q q' N j (g₀ - t),
      h.IsSlidCap k hw h₁ hw₁ (c := c) q q' p F := by
  have hJ := h.beside hc hci (m' := Function.update m i N) (a' := 0) (Nat.zero_le _)
  have hwJ : (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? = some N := by
    simpa using siteLevel_beside hc h.mark (Function.update m i N)
  obtain ⟨R, hR⟩ := hJ.exists_levelCap hwJ (k := k) (q := q) (q' := q') (g₀ := g₀) (j := j)
    (a := p - j) (b := w - p) (n := w - j) (n' := w - j + 2) (t := t) hjN (by omega) rfl
  refine ⟨_, hJ, hwJ, (bandLevel_beside hc hJ h₁ hw₁ hwJ ?_ (g₀ := g₀)
    (show w - j + 2 + j = w + 2 by omega) t).symm, bandLevel_beside hc hJ h hw hwJ ?_ (g₀ := g₀)
      (show w - j + j = w by omega) t, R, hR, rfl⟩
  · rw [hm', Function.update_comm hci.symm]
  · rw [Function.update_comm hci.symm, ← hmc, Function.update_eq_self]

/-- **The rings closed pass a saddle back.** -/
theorem eqUpToUnit_slidCap_back (hjp : j < p) (hpw : p ≤ w) {g₀ t s : ℤ} {N N' : ℕ}
    (eN : N = N') (hjN : j + 1 ≤ N) (ht : t - s = 1)
    {F : h₁.bandArrow hw₁ k q q' N j (g₀ - t) ⟶ h.bandArrow hw k q q' N j (g₀ - t)}
    (hF : h.IsSlidCap k hw h₁ hw₁ (c := c) q q' p F)
    {F' : h₁.bandArrow hw₁ k q q' N' (j + 1) (g₀ - s) ⟶ h.bandArrow hw k q q' N' (j + 1) (g₀ - s)}
    (hF' : h.IsSlidCap k hw h₁ hw₁ (c := c) q q' p F') :
    EqUpToUnit k (h₁.bandSaddle hw₁ k q q' eN j (j + 1) (g₀ - t) (g₀ - s) ≫ F')
      (F ≫ h.bandSaddle hw k q q' eN j (j + 1) (g₀ - t) (g₀ - s)) := by
  subst eN
  obtain ⟨hJ, hwJ, E, E', R, hR, rfl⟩ := hF
  obtain ⟨_, _, E₁, E₁', R', hR', rfl⟩ := hF'
  exact h.eqUpToUnit_slidCap_saddle hw hc hci hmc hm' h₁ hw₁ hJ hwJ (Or.inl rfl)
    (show j ≤ N ∧ j ≤ w by omega) (show j + 1 ≤ N ∧ j + 1 ≤ w by omega)
    (show p - j + (w - p) = w - j by omega) (show p - (j + 1) + (w - p) = w - (j + 1) by omega)
    (by omega) (by omega) (by simp only [ringPlace]; split_ifs <;> omega) ht hR hR' E E' E₁ E₁'

omit hw h₁ hw₁ in
/-- The component beside at a step: its site, its parallels and those beside it. -/
theorem slidStep_setting (N : ℕ) :
    (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? =
        some (Function.update m' i N i) ∧ Function.update m i N c = w ∧
      Function.update (Function.update m i N) c (Function.update m i N c + 2) =
        Function.update m' i N := by
  refine ⟨?_, by rw [Function.update_of_ne hci, hmc], colour_beside hci hmc hm' N⟩
  simpa using siteLevel_beside hc h.mark (Function.update m i N)

/-- **Steps at the levels exist.** -/
theorem exists_slidCapStep (hpj : p ≤ j) (hjw : j ≤ w) {N N₂ : ℕ} (hjN : j ≤ N) (hN₂ : N + 2 = N₂)
    {g g₁ : ℤ} (hg : g - g₁ = -1) :
    ∃ F : h₁.bandArrow hw₁ k q q' N₂ (j + 1) g ⟶ h.bandArrow hw k q q' N j g₁,
      h.IsSlidCapStep k hw h₁ hw₁ (c := c) q q' p j F := by
  subst hN₂
  obtain ⟨hwJ, hmJ, em⟩ := h.slidStep_setting hc hci hmc hm' N
  have hJ := h.beside hc hci (m' := Function.update m i N)
    (a' := M.ringPlace c P₀ p 0 (w - p)) (by
      simp only [ringPlace, Function.update_of_ne hci, hmc]; split_ifs <;> omega)
  have h' := h₁.colourAt N (M.ringPlace i P₀ p 0 (N - p)) (by
    simp only [ringPlace]; split_ifs <;> omega)
  have hBt : M.IsSiteWord (Function.update (Function.update m' i N) i
      (Function.update m' i N i + 2)) i P₀ (M.levelBand i P₀ (N + 2) (w + 2) (j + 1)) := by
    rw [Function.update_idem, Function.update_self]
    exact h₁.isSiteWord_levelBand hw₁ (N + 2) (j + 1)
  have hW₀ : M.IsSiteWord (Function.update m i N) c P₀ (M.levelBand i P₀ N w j) :=
    isSiteWord_beside hc (h.isSiteWord_levelBand hw N j)
  obtain ⟨f, hf⟩ := h'.exists_slidStep hJ (k := k) (q := q) (q' := q') (o := j - p)
    (g := g) (g₁ := g₁) (hBt := hBt) (hW₀ := hW₀) (h₁.siteLevel_colour hw₁ N) rfl hc hwJ hmJ em
    rfl (by simp) (by simp; omega) (by omega)
    (by rw [Function.update_self, show p + (j - p) = j by omega])
    (by rw [Function.update_self, show p + (j - p) = j by omega]) hg
  exact ⟨_, hpj, rfl, hJ, h', hBt, hW₀,
    towerArrow_congr (by rw [Function.update_idem, Function.update_self]) _ _,
    towerArrow_congr (siteTower_beside hc _ g₁ _).1 _ _, f, hf, rfl⟩

/-- **Steps pass a saddle back.** -/
theorem eqUpToUnit_slidCapStep_back (hjw : j < w) {N N' N₂ N₂' : ℕ} (eN : N = N')
    (eN₂ : N₂ = N₂') (hjN : j < N) {g g₁ g₀ : ℤ} (hg : g - g₁ = -1) (hg₁ : g₁ - g₀ = -1)
    {F : h₁.bandArrow hw₁ k q q' N₂ (j + 1) g ⟶ h.bandArrow hw k q q' N j g₁}
    (hF : h.IsSlidCapStep k hw h₁ hw₁ (c := c) q q' p j F)
    {F₁ : h₁.bandArrow hw₁ k q q' N₂' (j + 1 + 1) g₁ ⟶ h.bandArrow hw k q q' N' (j + 1) g₀}
    (hF₁ : h.IsSlidCapStep k hw h₁ hw₁ (c := c) q q' p (j + 1) F₁) :
    EqUpToUnit k (h₁.bandSaddle hw₁ k q q' eN₂ (j + 1) (j + 1 + 1) g g₁ ≫ F₁)
      (F ≫ h.bandSaddle hw k q q' eN j (j + 1) g₁ g₀) := by
  subst eN eN₂
  obtain ⟨hpj, rfl, hJ, h', hBt, hW₀, e, e', f, hf, rfl⟩ := hF
  obtain ⟨-, -, _, _, hBp, hW₁, e₁, e₁', f₁, hf₁, rfl⟩ := hF₁
  obtain ⟨o, rfl⟩ : ∃ o, j = p + o := ⟨j - p, by omega⟩
  rw [show p + o + 1 - p = o + 1 by omega] at hf₁
  rw [show p + o - p = o by omega] at hf
  obtain ⟨hwJ, hmJ, em⟩ := h.slidStep_setting hc hci hmc hm' N
  obtain ⟨V, R, hV, hR, eR⟩ := h₁.exists_lift_band hw₁ (k := k) (q := q) (q' := q') h'.update rfl
    (N := N + 2) (by rw [Function.update_idem, Function.update_self])
    (show p + o + 1 ≤ N + 2 ∧ p + o + 1 ≤ w + 2 by omega)
    (show p + o + 1 + 1 ≤ N + 2 ∧ p + o + 1 + 1 ≤ w + 2 by omega) (g := g) (g' := g₁) (by omega)
    e.symm e₁.symm
  obtain ⟨VJ, RJ, hVJ, hRJ, eRJ⟩ := h.exists_lift_band hw (k := k) (q := q) (q' := q') hJ
    (by rw [hc]) rfl (show p + o ≤ N ∧ p + o ≤ w by omega)
    (show p + o + 1 ≤ N ∧ p + o + 1 ≤ w by omega) (g := g₁) (g' := g₀) (by omega) e' e₁'
  have key := IsSlidStep.eqUpToUnit_saddle (h₁.siteLevel_colour hw₁ N) rfl hc hmJ em rfl (by simp)
    (show p + o + 1 ≤ Function.update m' i N i by simp; omega) hjw (by simp) (by simp) (by simp)
    (by simp) hg hg₁ hV hR hVJ hRJ hf hf₁
  have eR' : h₁.bandSaddle hw₁ k q q' (rfl : N + 2 = N + 2) (p + o + 1) (p + o + 1 + 1) g g₁ ≫
      eqToHom e₁ = eqToHom e ≫ R := by
    have := congrArg (fun x => eqToHom e ≫ x ≫ eqToHom e₁) eR
    simpa using this
  have s := (key.comp_right (eqToHom e₁')).comp_left (eqToHom e)
  simp only [Category.assoc] at s ⊢
  rw [reassoc_of% eR', eRJ]
  exact s

/-- **The first step** is the saddle out, the cap of the component by the band and the ring
closed. -/
theorem eqUpToUnit_slidCapStep_first (hpw : p ≤ w) {g₀ t s : ℤ} {n n₁ b N₂ : ℕ}
    (eN : N₂ = n₁ + p) (hn₁ : 0 + DottedTLGen.cap.dom + b = n₁)
    (hn : 0 + DottedTLGen.cap.cod + b = n) (ht : t - s = 1)
    {F : h₁.bandArrow hw₁ k q q' N₂ (p + 1) (g₀ - t) ⟶ h.bandArrow hw k q q' (n + p) p (g₀ - s)}
    (hF : h.IsSlidCapStep k hw h₁ hw₁ (c := c) q q' p p F)
    {K : h₁.bandArrow hw₁ k q q' (n + p) p (g₀ - s) ⟶ h.bandArrow hw k q q' (n + p) p (g₀ - s)}
    (hK : h.IsSlidCap k hw h₁ hw₁ (c := c) q q' p K) :
    EqUpToUnit k F
      (h₁.bandSaddle hw₁ k q q' eN (p + 1) p (g₀ - t) (g₀ - s) ≫
        h₁.levelGen hw₁ k q q' g₀ p .cap 0 b (t := s) (s := s) hn₁ hn (degree_cap s) ≫ K) := by
  subst eN
  obtain rfl : b = n := by simpa [DottedTLGen.cod] using hn
  obtain rfl : n₁ = b + 2 := by simp only [DottedTLGen.dom] at hn₁; omega
  obtain ⟨-, -, hJ, h', hBt, hW₀, e, e', f, hf, rfl⟩ := hF
  obtain ⟨hJ₀, hwJ₀, E, E', R, hR, rfl⟩ := hK
  rw [show p - p = 0 by omega] at hR hf
  obtain ⟨haR, -, hμR, hWR, eR, fR, hfR, rfl⟩ := hR
  obtain ⟨haI, -, hμI, hWI, eI, fI, hfI, efI⟩ := h₁.isLevelCap_levelGen_cap hw₁ (k := k) (q := q)
    (q' := q') (g₀ := g₀) (j := p) (a := 0) (b := b) (n := b) (n' := b + 2) (t := s) (by omega)
    hn₁ hn (degree_cap s)
  rw [efI]
  obtain ⟨hwJ, hmJ, em⟩ := h.slidStep_setting hc hci hmc hm' (b + p)
  have main : ∀ {m₂ : Fin r → ℕ} {a₂ a₃ : ℕ} (h₂ : M.IsBandSite m₂ c a₂ P₀)
      (h₃ : M.IsBandSite (Function.update m' i (b + p)) i a₃ P₀)
      (_ : m₂ = Function.update m i (b + p)) (_ : a₂ = M.ringPlace c P₀ p 0 (w - p))
      (_ : a₃ = M.ringPlace i P₀ p 0 (b + p - p)) {β W W₃ : List PlanarPiece}
      (_ : β = M.levelBand i P₀ (b + p) w p) (_ : W = M.levelBand i P₀ (b + p) (w + 2) p)
      (_ : W₃ = M.levelBand i P₀ (b + p) (w + 2) p)
      {hβ₂ : M.IsSiteWord m₂ c P₀ β}
      {hμ₂ : IsPlanarWord h₂.siteWidth h₂.siteWidth' (M.ringWord m₂ c a₂ P₀ β)}
      {hW₂ : M.IsSiteWord (Function.update m₂ c (m₂ c + 2)) c P₀ W}
      {f₂ : h₂.update.siteArrow k q q' (g₀ - s) hW₂ ⟶ h₂.siteArrow k q q' (g₀ - s) hβ₂}
      (_ : h₂.IsRingDeath hβ₂ hμ₂ hW₂ f₂)
      {hW₃ : M.IsSiteWord (Function.update m' i (b + p)) i P₀ W₃}
      {hμ₃ : IsPlanarWord h₃.siteWidth h₃.siteWidth'
        (M.ringWord (Function.update m' i (b + p)) i a₃ P₀ W₃)}
      {hBp : M.IsSiteWord (Function.update (Function.update m' i (b + p)) i
        (Function.update m' i (b + p) i + 2)) i P₀ (M.levelBand i P₀ (b + 2 + p) (w + 2) p)}
      {f₃ : h₃.update.siteArrow k q q' (g₀ - s) hBp ⟶ h₃.siteArrow k q q' (g₀ - s) hW₃}
      (_ : h₃.IsRingDeath hW₃ hμ₃ hBp f₃)
      (E₁ : h₁.bandArrow hw₁ k q q' (b + 2 + p) p (g₀ - s) =
        h₃.update.siteArrow k q q' (g₀ - s) hBp)
      (E₂ : h₃.siteArrow k q q' (g₀ - s) hW₃ = h₂.update.siteArrow k q q' (g₀ - s) hW₂)
      (E₃ : h₂.siteArrow k q q' (g₀ - s) hβ₂ = h.bandArrow hw k q q' (b + p) p (g₀ - s)),
      EqUpToUnit k (eqToHom e ≫ f ≫ eqToHom e')
        (h₁.bandSaddle hw₁ k q q' rfl (p + 1) p (g₀ - t) (g₀ - s) ≫ eqToHom E₁ ≫ f₃ ≫
          eqToHom E₂ ≫ f₂ ≫ eqToHom E₃) := by
    rintro m₂ a₂ a₃ h₂ h₃ rfl rfl rfl β W W₃ rfl rfl rfl hβ₂ hμ₂ hW₂ f₂ hf₂ hW₃ hμ₃ hBp f₃ hf₃
      E₁ E₂ E₃
    obtain ⟨V, Rs, hV, hRs, eRs⟩ := h₁.exists_lift_band hw₁ (k := k) (q := q) (q' := q')
      h'.update rfl (N := b + 2 + p)
      (by rw [Function.update_idem, Function.update_self, show b + p + 2 = b + 2 + p by omega])
      (show p + 1 ≤ b + 2 + p ∧ p + 1 ≤ w + 2 by omega)
      (show p ≤ b + 2 + p ∧ p ≤ w + 2 by omega) (g := g₀ - t) (g' := g₀ - s) (by omega)
      e.symm E₁.symm
    have key := IsSlidStep.eqUpToUnit_zero (h₁.siteLevel_colour hw₁ (b + p)) rfl hc hmJ em rfl
      (by simp) (show p ≤ Function.update m' i (b + p) i by simp) hpw
      (by rw [Function.update_self, show b + p + 2 = b + 2 + p by omega])
      (by rw [Function.update_self, show b + p + 2 = b + 2 + p by omega]) (by simp) (by simp)
      (show g₀ - t - (g₀ - s) = -1 by omega) hV hRs hf₃ hf₂ E₂ hf
    have eRs' : h₁.bandSaddle hw₁ k q q' rfl (p + 1) p (g₀ - t) (g₀ - s) ≫ eqToHom E₁ =
        eqToHom e ≫ Rs := by
      have := congrArg (fun x => eqToHom e ≫ x ≫ eqToHom E₁) eRs
      simpa using this
    have s₁ := (key.comp_right (eqToHom e')).comp_left (eqToHom e)
    simp only [Category.assoc] at s₁ ⊢
    rwa [reassoc_of% eRs']
  have s₁ := main (hJ₀.colourAt (w - p + p) _ haR) (h₁.colourAt (b + p) _ haI)
    (by rw [Nat.sub_add_cancel hpw]; simp [← hmc, Function.update_comm hci.symm]) rfl (by simp)
    (by rw [levelBand_beside hc h.mark]; simp [Nat.sub_add_cancel hpw])
    (by rw [levelBand_beside hc h.mark, show w - p + 2 + p = w + 2 by omega]) rfl
    hfR hfI eI (E.trans eR) E'
  simpa [Category.assoc, eqToHom_trans_assoc] using s₁

/-- **The last saddle back and the ring of the band sum closed** are the last step. -/
theorem eqUpToUnit_saddle_bandSumRingDeath (hpw : p ≤ w) {N N₂ : ℕ} (eN₂ : N₂ = N + 2)
    (hwN : w ≤ N) {g g₁ : ℤ} (hg : g - g₁ = -1)
    {F : h₁.bandArrow hw₁ k q q' (N + 2) (w + 2) g₁ ⟶ h.bandArrow hw k q q' N w g₁}
    (hF : h.IsBandSumRingDeath k hw h₁ hw₁ (c := c) q q' p N F)
    {F' : h₁.bandArrow hw₁ k q q' N₂ (w + 1) g ⟶ h.bandArrow hw k q q' N w g₁}
    (hF' : h.IsSlidCapStep k hw h₁ hw₁ (c := c) q q' p w F') :
    EqUpToUnit k (h₁.bandSaddle hw₁ k q q' eN₂ (w + 1) (w + 2) g g₁ ≫ F) F' := by
  subst eN₂
  obtain ⟨hJ, h', hW, hμ, hβ, hBp, e, e', E, θ, B, hE, hθ, hB, rfl⟩ := hF
  obtain ⟨-, -, _, _, hBt, hW₀, e₁, e₁', f, hf, rfl⟩ := hF'
  obtain ⟨hwJ, hmJ, em⟩ := h.slidStep_setting hc hci hmc hm' N
  obtain ⟨V, R, hV, hR, eR⟩ := h₁.exists_lift_band hw₁ (k := k) (q := q) (q' := q') h'.update rfl
    (N := N + 2) (by rw [Function.update_idem, Function.update_self])
    (show w + 1 ≤ N + 2 ∧ w + 1 ≤ w + 2 by omega)
    (show w + 2 ≤ N + 2 ∧ w + 2 ≤ w + 2 by omega) (g := g) (g' := g₁) (by omega) e₁.symm e.symm
  have key : ∀ {β : List PlanarPiece}
      (_ : β = slidContinued (decide ((M.point i).2 = P₀)) (M.runsUp (M.point i))
        (Function.update m' i N i) w p)
      {hβ : IsPlanarWord h'.siteWidth h'.siteWidth' β}
      {E : h'.update.siteArrow k q q' g₁ hBp ⟶ h'.passArrow k h'.passEnd q q' (g₁ + 1) hβ}
      {θ : h'.passArrow k h'.passStart q q' (g₁ + 1) hβ ⟶
        hJ.passArrow k hJ.passEnd q q' (g₁ + 1) hμ}
      (_ : IsStageMove (2 * (M.point i).1) _ _ (h'.update.towerAfter_siteTower q q' g₁ hBp)
        (h'.towerAfter_passTower h'.passEnd hβ q q' (g₁ + 1)) E)
      (_ : IsStageMove (2 * (M.point c).1) _ _
        (h'.towerAfter_passTower h'.passStart hβ q q' (g₁ + 1))
        (hJ.towerAfter_passTower hJ.passEnd hμ q q' (g₁ + 1)) θ),
      EqUpToUnit k (R ≫ E ≫ inv (h'.wayFamily k q q' (g₁ + 1) _ hβ) ≫ θ ≫
        inv (hJ.wayFamily k q q' (g₁ + 1) _ hμ) ≫ B) f := by
    rintro β rfl hβ E θ hE hθ
    exact IsSlidStep.eqUpToUnit_top (h₁.siteLevel_colour hw₁ N) rfl hc hmJ em rfl (by simp)
      (show w ≤ Function.update m' i N i by simp; omega) hpw (by simp) (by simp) (by simp) hg
      (show g₁ - (g₁ + 1) = -1 by ring) hV hR hE hθ hB hf
  have eR' : h₁.bandSaddle hw₁ k q q' (rfl : N + 2 = N + 2) (w + 1) (w + 2) g g₁ ≫ eqToHom e =
      eqToHom e₁ ≫ R := by
    have := congrArg (fun x => eqToHom e₁ ≫ x ≫ eqToHom e) eR
    simpa using this
  have s := ((key (by simp) hE hθ).comp_right (eqToHom e')).comp_left (eqToHom e₁)
  simp only [Category.assoc] at s ⊢
  rwa [reassoc_of% eR']

/-- **The maps of a cap at the slid component**: rings closed up to the level of `p` caps, where
they pass the saddles back, and steps above, the first through the cap of the component by the
band, the last the ring of the band sum closed. -/
theorem exists_slidCapMaps (hpw : p ≤ w) (g₀ : ℤ) :
    ∃ (K : ∀ (j : ℕ) (t : ℤ) (n : ℕ),
        h₁.bandLevel hw₁ k q q' g₀ j t n ⟶ h.bandLevel hw k q q' g₀ j t n)
      (S : ∀ (j : ℕ) {t s : ℤ} {n n' : ℕ}, t - s = 1 → n' + 1 = n →
        (h₁.bandLevel hw₁ k q q' g₀ (j + 1) t n ⟶ h.bandLevel hw k q q' g₀ j s n')),
      (∀ t n, h.IsSlidCap k hw h₁ hw₁ (c := c) q q' p (K 0 t n)) ∧
      (∀ j < p, ∀ {t s : ℤ} {n n' : ℕ} (ht : t - s = 1) (hn : n + 1 = n'),
        ∃ e : kˣ, h₁.levelBack hw₁ k q q' g₀ j ht hn ≫ K (j + 1) s n =
          (e : k) • (K j t n' ≫ h.levelBack hw k q q' g₀ j ht hn)) ∧
      (∀ {t s : ℤ} {n n₁ n' b : ℕ} (ht : t - s = 1) (hn : n' + 1 = n) (hn₁ : n + 1 = n₁)
        (h₂ : 0 + DottedTLGen.cap.dom + b = n₁) (h₃ : 0 + DottedTLGen.cap.cod + b = n'),
        ∃ e : kˣ, S p ht hn = (e : k) • (h₁.levelDown hw₁ k q q' g₀ p ht hn₁ ≫
          h₁.levelGen hw₁ k q q' g₀ p .cap 0 b (t := s) (s := s) h₂ h₃ (degree_cap s) ≫
            K p s n')) ∧
      (∀ j, p ≤ j → j < w → ∀ {t t₁ s : ℤ} {n l l' : ℕ} (ht : t - t₁ = 1) (hs : t₁ - s = 1)
        (hn : l + 1 = n) (hl : l' + 1 = l),
        ∃ e : kˣ, h₁.levelBack hw₁ k q q' g₀ (j + 1) ht hn ≫ S (j + 1) hs hl =
          (e : k) • (S j ht hn ≫ h.levelBack hw k q q' g₀ j hs hl)) ∧
      ∀ {t s : ℤ} {n n' l : ℕ} (ht : t - s = 1) (hn : n' + 1 = n) (hl : l + 1 = n)
        (E : h₁.bandLevel hw₁ k q q' g₀ (w + 2) s l =
          h₁.bandArrow hw₁ k q q' (n' + w + 2) (w + 2) (g₀ - s))
        {F : h₁.bandArrow hw₁ k q q' (n' + w + 2) (w + 2) (g₀ - s) ⟶
          h.bandLevel hw k q q' g₀ w s n'},
        h.IsBandSumRingDeath k hw h₁ hw₁ (c := c) q q' p (n' + w) F →
          EqUpToUnit k (h₁.levelBack hw₁ k q q' g₀ (w + 1) ht hl ≫ eqToHom E ≫ F)
            (S w ht hn) := by
  choose C hC using fun (j : ℕ) (hj : j ≤ p) (t : ℤ) (n : ℕ) =>
    h.exists_slidCap hw hc hci hmc hm' h₁ hw₁ (k := k) (q := q) (q' := q') (g₀ := g₀) (t := t)
      (N := n + j) hj hpw (Nat.le_add_left j n)
  choose D hD using fun (j : ℕ) (hj : p ≤ j ∧ j ≤ w) (t s : ℤ) (n n' : ℕ) (ht : t - s = 1)
      (hn : n' + 1 = n) => h.exists_slidCapStep hw hc hci hmc hm' h₁ hw₁ (k := k) (q := q)
    (q' := q') (N := n' + j) (N₂ := n + (j + 1)) (g := g₀ - t) (g₁ := g₀ - s) hj.1 hj.2
    (Nat.le_add_left j n') (by omega) (by omega)
  refine ⟨fun j t n => if hj : j ≤ p then C j hj t n else 0,
    fun j {t s n n'} ht hn => if hj : p ≤ j ∧ j ≤ w then D j hj t s n n' ht hn else 0,
    fun t n => ?_, fun j hj {t s n n'} ht hn => ?_, fun {t s n n₁ n' b} ht hn hn₁ h₂ h₃ => ?_,
    fun j hpj hjw {t t₁ s n l l'} ht hs hn hl => ?_,
    fun {t s n n' l} ht hn hl E {F} hF => ?_⟩
  · simp only [Nat.zero_le, dite_true]
    exact hC ..
  · simp only [show j ≤ p by omega, show j + 1 ≤ p by omega, dite_true]
    exact h.eqUpToUnit_slidCap_back hw hc hci hmc hm' h₁ hw₁ hj hpw _ (by omega) ht (hC ..)
      (hC ..)
  · simp only [le_refl, hpw, and_self, dite_true]
    exact h.eqUpToUnit_slidCapStep_first hw hc hci hmc hm' h₁ hw₁ hpw _ h₂ h₃ ht (hD ..) (hC ..)
  · simp only [show p ≤ j ∧ j ≤ w by omega, show p ≤ j + 1 ∧ j + 1 ≤ w by omega, dite_true,
      and_self]
    exact h.eqUpToUnit_slidCapStep_back hw hc hci hmc hm' h₁ hw₁ hjw _ _ (by omega) (by omega)
      (by omega) (hD ..) (hD ..)
  · simp only [hpw, le_refl, and_self, dite_true]
    obtain rfl : l = n' := by omega
    have cast : ∀ {A B C' : ℕ} (e₁ : A = B) (e₂ : A = C')
        (E : h₁.bandArrow hw₁ k q q' B (w + 2) (g₀ - s) =
          h₁.bandArrow hw₁ k q q' C' (w + 2) (g₀ - s)),
        h₁.bandSaddle hw₁ k q q' e₁ (w + 1) (w + 2) (g₀ - t) (g₀ - s) ≫ eqToHom E =
          h₁.bandSaddle hw₁ k q q' e₂ (w + 1) (w + 2) (g₀ - t) (g₀ - s) := by
      intro A B C' e₁ e₂ E
      subst e₁ e₂
      simp
    have key := h.eqUpToUnit_saddle_bandSumRingDeath hw hc hci hmc hm' h₁ hw₁ hpw
      (show n + (w + 1) = l + w + 2 by omega) (Nat.le_add_left w l)
      (show g₀ - t - (g₀ - s) = -1 by omega) hF (hD w ⟨hpw, le_rfl⟩ t s n l ht hn)
    rw [← cast (show n + (w + 1) = l + (w + 2) by omega) _ E, Category.assoc] at key
    exact key

end FoamCat.TangleMarking.IsBandSite

end
