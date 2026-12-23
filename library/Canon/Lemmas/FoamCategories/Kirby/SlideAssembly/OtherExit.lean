/-
The generators at the other components through the top cuts.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandGenDots
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TopCut
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherSquares

/-!
# The exit at the other components

The levels of a slide at the top cuts and at bottom cuts that are window isomorphisms carry the
generators at a component off the bundles: an annulus of the band sum becomes, through the saddle,
a unit times that of the first diagram, and a dot becomes its dot exactly.  So their maps on the
levels pass the saddle, as band slides need.

## Main results

* `FoamCat.BandFrame.IsTopCut.comm_markDot`: **a dot at another component at top cuts**.
* `FoamCat.BandFrame.exists_otherExit`: **the maps of the levels at the other components**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))

include F hi hJ

/-- **A dot at another component at top cuts**: through the saddle and the level without a band it
is exactly the dot of the first diagram. -/
theorem IsTopCut.comm_markDot {c : Fin r} (hc : c ≠ i) (hcJ : some c ≠ J) {m : Fin r → ℕ}
    {a₀ W l x : ℕ} (hx : x < m c) {h : M.IsBandSite m i a₀ (min posZ posW)}
    {hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W} {k : Type} [Field k]
    {τ τ' : Fin r → ℤ} (hne : ∀ e, e ≠ c → τ' e = τ e) (hstep : τ c = τ' c + 2)
    {p p' p₁ p₁' : ℕ → ℤ} (ep : p = M.ladderShift i τ) (ep' : p' = M.ladderShift' i τ)
    (ep₁ : p₁ = M.ladderShift i τ') (ep₁' : p₁' = M.ladderShift' i τ')
    {s s₁ : ℤ} (hs : s - s₁ = -(W : ℤ))
    {θ : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l) ⟶
      h.bandArrow hw k p p' (l + W) W s} [IsIso θ]
    {θ' : (F.pushedMarking M hi hJ).colourArrow k τ' (Function.update m i l) ⟶
      h.bandArrow hw k p₁ p₁' (l + W) W s}
    (hθ : F.IsTopCut M hi hJ h hw τ l θ) (hθ' : F.IsTopCut M hi hJ h hw τ' l θ')
    {Θ : ∀ (t : Fin r → ℤ) (q q' : ℕ → ℤ) (g : ℤ), M.IsCutShift i t q q' g →
      (M.colourArrow k t (Function.update m i (l + W)) ⟶ h.bandArrow hw k q q' (l + W) 0 g)}
    (hΘ : ∀ {t t' : Fin r → ℤ} {q q' q₁ q₁' : ℕ → ℤ} {g : ℤ} (hq : M.IsCutShift i t q q' g)
      (hq₁ : M.IsCutShift i t' q₁ q₁' g) {pos pos' : ℕ} {P : ℕ ⊕ ℕ},
      (pos < 2 * (M.point i).1 ∧ pos' = pos ∨ 2 * (M.point i).1 < pos ∧ pos' = pos + 2) ∧
          q₁ (M.point i).1 = q (M.point i).1 ∧ q₁' (M.point i).1 = q' (M.point i).1 ∨
        pos = 2 * (M.point i).1 ∧ pos' = pos ∧ (∃ x, P = Sum.inl x) ∧
          q₁ (M.point i).1 = q (M.point i).1 + 2 ∧ q₁' (M.point i).1 = q' (M.point i).1 →
      ∀ {f : M.colourArrow k t (Function.update m i (l + W)) ⟶
          M.colourArrow k t' (Function.update m i (l + W))}
        {D : h.bandArrow hw k q q' (l + W) 0 g ⟶ h.bandArrow hw k q₁ q₁' (l + W) 0 g},
        IsPointDot pos P f → IsPointDot pos' P D → f ≫ Θ t' q₁ q₁' g hq₁ = Θ t q q' g hq ≫ D)
    {τ₀ τ₀' : Fin r → ℤ} (hc₀ : M.IsCutShift i τ₀ p p' s₁)
    (hc₀' : M.IsCutShift i τ₀' p₁ p₁' s₁) [IsIso (Θ _ _ _ _ hc₀)] [IsIso (Θ _ _ _ _ hc₀')]
    {f' : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l) ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ' (Function.update m i l)}
    (hf' : IsPointDot (2 * ((F.pushedMarking M hi hJ).point c).1)
      (Sum.inl ((F.pushedMarking M hi hJ).markedStrand (Function.update m i l) c x)) f')
    {f : M.colourArrow k τ₀ (Function.update m i (l + W)) ⟶
      M.colourArrow k τ₀' (Function.update m i (l + W))}
    (hf : IsPointDot (2 * (M.point c).1)
      (Sum.inl (M.markedStrand (Function.update m i (l + W)) c x)) f) :
    f' ≫ θ' ≫ h.bandSaddle hw k p₁ p₁' (rfl : l + W = l + W) W 0 s s₁ ≫
        inv (Θ _ _ _ _ hc₀') =
      θ ≫ h.bandSaddle hw k p p' (rfl : l + W = l + W) W 0 s s₁ ≫
        inv (Θ _ _ _ _ hc₀) ≫ f := by
  subst ep ep' ep₁ ep₁'
  obtain rfl := F.width_eq M hi hw
  obtain ⟨mid, Ml, Mu, st, θA, Φ, hmid, hA, hΦ, eθ⟩ := hθ
  obtain ⟨mid', Ml', Mu', st', θA', Φ', hmid', hA', hΦ', eθ'⟩ := hθ'
  obtain rfl : mid' = mid :=
    (List.append_inj' ((List.append_inj' (st'.layers.symm.trans st.layers) rfl).1)
      (hmid'.trans hmid.symm)).2
  obtain ⟨eMl, eMu⟩ := middle_straight st
  obtain ⟨eMl', eMu'⟩ := middle_straight st'
  obtain rfl : Ml' = Ml := eMl'.trans eMl.symm
  obtain rfl : Mu' = Mu := eMu'.trans eMu.symm
  obtain ⟨hγ, -⟩ := F.isStageBlock_topStage M hi hJ st
  have : IsIso θA := by
    have := hΦ.isIso
    have : IsIso (θA ≫ θ) := eθ ▸ this
    exact IsIso.of_isIso_comp_right θA θ
  exact F.markDot_square M hi hJ hc hcJ h hw (Nat.le_add_left _ _) (F.cabledWidth_update m l)
    hne hstep (by rwa [Function.update_of_ne hc]) hmid st st' hγ hs hA hA' (eθ ▸ hΦ) (eθ' ▸ hΦ')
    Θ hΘ hc₀ hc₀' hf' hf

end FoamCat.BandFrame

namespace FoamCat.BandFrame

variable {k : Type} [Field k] {n : ℕ} {u v : List Bool} {T T' : FramedTangle (n + 1) u v}
  {i : Fin (n + 1)} {J : Option (Fin (n + 1))} {side flip : Bool} {j₀ d : ℕ}
  {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand (n + 1)} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a (min posZ posW))
  (hwidth : ∀ m : Fin (n + 1) → ℕ,
    (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some (cableBase m J))

include F hi hJ

/-- **Dots at the other components through the two ends**: top cuts and bottom cuts from a family
that passes dots off its middle give their squares exactly. -/
theorem markDot_square_cuts
    {μ : Fin n → ℕ} {j : Fin n} (hj : some (i.succAbove j) ≠ J) {t t₁ : Fin n → ℤ}
    (et : t₁ = Function.update t j (t j - DottedTLGen.dot.degree)) {b l N : ℕ} (hb : b < μ j)
    (hN : l + cableBase (i.insertNth 0 μ) J = N)
    {Θ : ∀ (t : Fin (n + 1) → ℤ) (q q' : ℕ → ℤ) (g : ℤ), M.IsCutShift i t q q' g →
      (M.colourArrow k t (Function.update (i.insertNth 0 μ) i N) ⟶
        (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandArrow (hwidth _) k q q' N 0 g)}
    (hiso : ∀ t q q' g hs, IsIso (Θ t q q' g hs))
    (hΘ : ∀ {t t' : Fin (n + 1) → ℤ} {q q' p p' : ℕ → ℤ} {g : ℤ} (hs : M.IsCutShift i t q q' g)
      (hs' : M.IsCutShift i t' p p' g) {pos pos' : ℕ} {P : ℕ ⊕ ℕ},
      (pos < 2 * (M.point i).1 ∧ pos' = pos ∨ 2 * (M.point i).1 < pos ∧ pos' = pos + 2) ∧
          p (M.point i).1 = q (M.point i).1 ∧ p' (M.point i).1 = q' (M.point i).1 ∨
        pos = 2 * (M.point i).1 ∧ pos' = pos ∧ (∃ x, P = Sum.inl x) ∧
          p (M.point i).1 = q (M.point i).1 + 2 ∧ p' (M.point i).1 = q' (M.point i).1 →
      ∀ {f : M.colourArrow k t (Function.update (i.insertNth 0 μ) i N) ⟶
          M.colourArrow k t' (Function.update (i.insertNth 0 μ) i N)}
        {D : (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandArrow (hwidth _) k q q' N 0 g ⟶
          (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandArrow (hwidth _) k p p' N 0 g},
        IsPointDot pos P f → IsPointDot pos' P D → f ≫ Θ t' p p' g hs' = Θ t q q' g hs ≫ D)
    {m₁ m₂ : Fin (n + 1) → ℕ} (e₁ : m₁ = Function.update (i.insertNth 0 μ) i N)
    (e₂ : m₂ = Function.update (i.insertNth 0 μ) i l)
    {θ : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth (-(l : ℤ)) t) m₂ ≅
      TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J)
        (-(l : ℤ)) l}
    {θ' : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth (-(l : ℤ)) t₁) m₂ ≅
      TangleMarking.ladderLevel (k := k) hsite hwidth t₁ μ (cableBase (i.insertNth 0 μ) J)
        (-(l : ℤ)) l}
    (hθ : F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
      (i.insertNth (-(l : ℤ)) t) l (eqToHom (by rw [e₂]) ≫ θ.hom))
    (hθ' : F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
      (i.insertNth (-(l : ℤ)) t₁) l (eqToHom (by rw [e₂]) ≫ θ'.hom))
    {η : M.colourArrow k (i.insertNth (-(N : ℤ)) t) m₁ ≅
      TangleMarking.ladderLevel (k := k) hsite hwidth t μ 0 (-(N : ℤ)) N}
    {η' : M.colourArrow k (i.insertNth (-(N : ℤ)) t₁) m₁ ≅
      TangleMarking.ladderLevel (k := k) hsite hwidth t₁ μ 0 (-(N : ℤ)) N}
    (hη : η.hom = eqToHom (by rw [e₁]) ≫
      Θ _ _ _ _ (TangleMarking.isCutShift_insertNth t (-(N : ℤ))))
    (hη' : η'.hom = eqToHom (by rw [e₁]) ≫
      Θ _ _ _ _ (TangleMarking.isCutShift_insertNth t₁ (-(N : ℤ))))
    {f f₀}
    (hf : (F.pushedMarking M hi hJ).IsGenMap .dot (i.succAbove j) b
      (i.insertNth (-(l : ℤ)) t) (i.insertNth (-(l : ℤ)) t₁) m₂ m₂ f)
    (hf₀ : M.IsGenMap .dot (i.succAbove j) b (i.insertNth (-(N : ℤ)) t)
      (i.insertNth (-(N : ℤ)) t₁) m₁ m₁ f₀) :
    f ≫ θ'.hom ≫ TangleMarking.ladderSaddle hsite hwidth t₁ μ l N hN ≫ η'.inv =
      θ.hom ≫ TangleMarking.ladderSaddle hsite hwidth t μ l N hN ≫ η.inv ≫ f₀ := by
  subst e₁ e₂ hN
  simp only [eqToHom_refl, Category.id_comp] at hθ hθ' hη hη'
  have i₁ := hiso _ _ _ _ (TangleMarking.isCutShift_insertNth (M := M) (i := i) t
    (-((l + cableBase (i.insertNth 0 μ) J : ℕ) : ℤ)))
  have i₂ := hiso _ _ _ _ (TangleMarking.isCutShift_insertNth (M := M) (i := i) t₁
    (-((l + cableBase (i.insertNth 0 μ) J : ℕ) : ℤ)))
  obtain rfl : η = @asIso _ _ _ _ _ i₁ := Iso.ext hη
  obtain rfl : η' = @asIso _ _ _ _ _ i₂ := Iso.ext hη'
  refine BandFrame.IsTopCut.comm_markDot F M hi hJ (Fin.succAbove_ne i j) hj (by simpa using hb)
    (fun e he => ?_) ?_ (TangleMarking.ladderShift_insertNth t _).1.symm
    (TangleMarking.ladderShift_insertNth t _).2.symm
    (TangleMarking.ladderShift_insertNth t₁ _).1.symm
    (TangleMarking.ladderShift_insertNth t₁ _).2.symm (by push_cast; ring) hθ hθ' hΘ
    (TangleMarking.isCutShift_insertNth t _) (TangleMarking.isCutShift_insertNth t₁ _)
    hf.isPointDot hf₀.isPointDot
  · rcases Fin.eq_self_or_eq_succAbove i e with rfl | ⟨p, rfl⟩
    · simp
    · have hp : p ≠ j := fun h => he (h ▸ rfl)
      simp [et, hp]
  · simp [et, DottedTLGen.degree]

/-- **The maps of the levels at the other components**, from the squares of annuli and of dots
through the two ends. -/
theorem exists_otherExit
    (θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
      TangleMarking.ladderLevel (k := k) hsite hwidth t μ 0 x N)
    (θ₁ : ∀ t μ x N, (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
      TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
    (hwin : ∀ t μ x N, IsWindowIso (2 * (M.point i).1) 1 3 (θ₀ t μ x N).hom)
    (hcut : ∀ t μ x N, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
      (i.insertNth x t) N (eqToHom (by rw [Fin.update_insertNth]) ≫ (θ₁ t μ x N).hom))
    (hannulus : ∀ {m m' : Fin (n + 1) → ℕ} {a a' W W' : ℕ}
      (h : M.IsBandSite m i a (min posZ posW))
      (hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W)
      (h' : M.IsBandSite m' i a' (min posZ posW))
      (hw' : (M.siteLevel m' i)[M.besidePlace i (min posZ posW)]? = some W') (_ : W' = W)
      {τ τ₀ : Fin (n + 1) → ℤ} {p p' : ℕ → ℤ} {s s₀ : ℤ} (_ : M.IsCutShift i τ p p' s)
      (_ : M.IsCutShift i τ₀ p p' s₀) (_ : s - s₀ = -(W : ℤ))
      {l N : ℕ} (hN : l + W = N + 0) (hN' : l + W' = N + 0)
      {mX mX' mY mY' : Fin (n + 1) → ℕ} (eX : mX = Function.update m i l)
      (eX' : mX' = Function.update m' i l) (_ : mY = Function.update m i N)
      (_ : mY' = Function.update m' i N)
      (θ : (F.pushedMarking M hi hJ).colourArrow k τ mX ≅ h.bandArrow hw k p p' (l + W) W s)
      (θ' : (F.pushedMarking M hi hJ).colourArrow k τ mX' ≅
        h'.bandArrow hw' k p p' (l + W') W' s)
      (η : M.colourArrow k τ₀ mY ≅ h.bandArrow hw k p p' (N + 0) 0 s₀)
      (η' : M.colourArrow k τ₀ mY' ≅ h'.bandArrow hw' k p p' (N + 0) 0 s₀),
      F.IsTopCut M hi hJ h hw τ l (eqToHom (by rw [eX]) ≫ θ.hom) →
      F.IsTopCut M hi hJ h' hw' τ l (eqToHom (by rw [eX']) ≫ θ'.hom) →
      IsWindowIso (2 * (M.point i).1) 1 3 η.hom → IsWindowIso (2 * (M.point i).1) 1 3 η'.hom →
      ∀ {g : DottedTLGen}, g ≠ .dot → ∀ {c : Fin (n + 1)}, c ≠ i → some c ≠ J → ∀ {b : ℕ} f f₀,
        (F.pushedMarking M hi hJ).IsGenMap g c b τ τ mX mX' f →
        M.IsGenMap g c b τ₀ τ₀ mY mY' f₀ →
          EqUpToUnit k
            (f ≫ θ'.hom ≫ h'.bandSaddle hw' k p p' hN' W' 0 s s₀ ≫ η'.inv)
            (θ.hom ≫ h.bandSaddle hw k p p' hN W 0 s s₀ ≫ η.inv ≫ f₀))
    (hΘ : ∀ (μ : Fin n → ℕ) (N : ℕ),
      let h := hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)
      ∃ Θ : ∀ (t : Fin (n + 1) → ℤ) (q q' : ℕ → ℤ) (g : ℤ), M.IsCutShift i t q q' g →
          (M.colourArrow k t (Function.update (i.insertNth 0 μ) i N) ⟶
            h.bandArrow (hwidth _) k q q' N 0 g),
        (∀ t q q' g hs, IsIso (Θ t q q' g hs)) ∧
        (∀ {t t' : Fin (n + 1) → ℤ} {q q' p p' : ℕ → ℤ} {g : ℤ} (hs : M.IsCutShift i t q q' g)
          (hs' : M.IsCutShift i t' p p' g) {pos pos' : ℕ} {P : ℕ ⊕ ℕ},
          (pos < 2 * (M.point i).1 ∧ pos' = pos ∨
              2 * (M.point i).1 < pos ∧ pos' = pos + 2) ∧
              p (M.point i).1 = q (M.point i).1 ∧ p' (M.point i).1 = q' (M.point i).1 ∨
            pos = 2 * (M.point i).1 ∧ pos' = pos ∧ (∃ x, P = Sum.inl x) ∧
              p (M.point i).1 = q (M.point i).1 + 2 ∧ p' (M.point i).1 = q' (M.point i).1 →
          ∀ {f : M.colourArrow k t (Function.update (i.insertNth 0 μ) i N) ⟶
              M.colourArrow k t' (Function.update (i.insertNth 0 μ) i N)}
            {D : h.bandArrow (hwidth _) k q q' N 0 g ⟶ h.bandArrow (hwidth _) k p p' N 0 g},
            IsPointDot pos P f → IsPointDot pos' P D →
              f ≫ Θ t' p p' g hs' = Θ t q q' g hs ≫ D) ∧
        ∀ (t : Fin n → ℤ) (x : ℤ), (θ₀ t μ x N).hom = eqToHom (by rw [Fin.update_insertNth]) ≫
          Θ _ _ _ _ (TangleMarking.isCutShift_insertNth t x)) :
    ∀ (j : Fin n), some (i.succAbove j) ≠ J → ∀ (g : DottedTLGen) (t : Fin n → ℤ)
      (μ : Fin n → ℕ) (a b : ℕ), a + g.dom + b = μ j →
      let t₁ := Function.update t j (t j - g.degree)
      let μ₁ := Function.update μ j (a + g.cod + b)
      ∀ (m N : ℕ) (hN : m + cableBase (i.insertNth 0 μ) J = N)
        (hN₁ : m + cableBase (i.insertNth 0 μ₁) J = N),
      ∃ (Γ : TangleMarking.ladderLevel (k := k) hsite hwidth t μ
            (cableBase (i.insertNth 0 μ) J) (-(m : ℤ)) m ⟶
          TangleMarking.ladderLevel (k := k) hsite hwidth t₁ μ₁
            (cableBase (i.insertNth 0 μ₁) J) (-(m : ℤ)) m)
        (Γ' : TangleMarking.ladderLevel (k := k) hsite hwidth t μ 0 (-(N : ℤ)) N ⟶
          TangleMarking.ladderLevel (k := k) hsite hwidth t₁ μ₁ 0 (-(N : ℤ)) N),
        (∀ f, (F.pushedMarking M hi hJ).IsGenMap g (i.succAbove j) a (i.insertNth (-(m : ℤ)) t)
            (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ) (i.insertNth m μ₁) f →
          ∃ c : kˣ, (g = .dot → c = 1) ∧
            f ≫ (θ₁ t₁ μ₁ _ m).hom = (c : k) • ((θ₁ t μ _ m).hom ≫ Γ)) ∧
        (∃ c : kˣ, (g = .dot → c = 1) ∧
          Γ ≫ TangleMarking.ladderSaddle hsite hwidth t₁ μ₁ m N hN₁ =
            (c : k) • (TangleMarking.ladderSaddle hsite hwidth t μ m N hN ≫ Γ')) ∧
        ∀ f, M.IsGenMap g (i.succAbove j) a (i.insertNth (-(N : ℤ)) t)
            (i.insertNth (-(N : ℤ)) t₁) (i.insertNth N μ) (i.insertNth N μ₁) f →
          ∃ c : kˣ, (g = .dot → c = 1) ∧
            f ≫ (θ₀ t₁ μ₁ _ N).hom = (c : k) • ((θ₀ t μ _ N).hom ≫ Γ') := by
  intro j hj g t μ a b hn t₁ μ₁ m N hN hN₁
  refine TangleMarking.exists_otherSquares hsite hwidth θ₀ θ₁ j g t μ a b hn m N hN hN₁
    fun f f₀ hf hf₀ => ?_
  by_cases hg : g = .dot
  · subst hg
    have e : μ₁ = μ := by
      simp only [μ₁]
      rw [show a + DottedTLGen.dot.cod + b = μ j from hn, Function.update_eq_self]
    refine ⟨1, fun _ => rfl, ?_⟩
    rw [Units.val_one, one_smul]
    have key : ∀ μ' (_ : μ' = μ) (hN' : m + cableBase (i.insertNth 0 μ') J = N) f f₀,
        (F.pushedMarking M hi hJ).IsGenMap .dot (i.succAbove j) a (i.insertNth (-(m : ℤ)) t)
          (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ) (i.insertNth m μ') f →
        M.IsGenMap .dot (i.succAbove j) a (i.insertNth (-(N : ℤ)) t)
          (i.insertNth (-(N : ℤ)) t₁) (i.insertNth N μ) (i.insertNth N μ') f₀ →
        f ≫ (θ₁ t₁ μ' _ m).hom ≫ TangleMarking.ladderSaddle hsite hwidth t₁ μ' m N hN' ≫
            (θ₀ t₁ μ' _ N).inv =
          (θ₁ t μ _ m).hom ≫ TangleMarking.ladderSaddle hsite hwidth t μ m N hN ≫
            (θ₀ t μ _ N).inv ≫ f₀ := by
      rintro _ rfl hN' f f₀
      obtain ⟨Θ, hiso, hoff, heq⟩ := hΘ _ N
      exact F.markDot_square_cuts M hi hJ hsite hwidth hj rfl
        (by rw [← hn]; simp [DottedTLGen.dom]; omega) hN hiso hoff
        (Fin.update_insertNth (α := fun _ => ℕ) i 0 N _).symm
        (Fin.update_insertNth (α := fun _ => ℕ) i 0 m _).symm
        (hcut _ _ _ _) (hcut _ _ _ _) (heq t _) (heq _ _)
    exact key μ₁ e hN₁ f f₀ hf hf₀
  · have et : t₁ = t := by
      have e : g.degree = 0 := by
        rcases g with ⟨⟩ | _ | _
        exacts [absurd rfl hg, rfl, rfl]
      simp only [t₁, e, sub_zero, Function.update_eq_self]
    have hW : cableBase (i.insertNth 0 μ₁) J = cableBase (i.insertNth 0 μ) J :=
      TangleMarking.cableBase_insertNth_update hj _
    have key : ∀ t' (_ : t' = t) f f₀,
        (F.pushedMarking M hi hJ).IsGenMap g (i.succAbove j) a (i.insertNth (-(m : ℤ)) t)
          (i.insertNth (-(m : ℤ)) t') (i.insertNth m μ) (i.insertNth m μ₁) f →
        M.IsGenMap g (i.succAbove j) a (i.insertNth (-(N : ℤ)) t)
          (i.insertNth (-(N : ℤ)) t') (i.insertNth N μ) (i.insertNth N μ₁) f₀ →
        EqUpToUnit k
          (f ≫ (θ₁ t' μ₁ _ m).hom ≫ TangleMarking.ladderSaddle hsite hwidth t' μ₁ m N hN₁ ≫
            (θ₀ t' μ₁ _ N).inv)
          ((θ₁ t μ _ m).hom ≫ TangleMarking.ladderSaddle hsite hwidth t μ m N hN ≫
            (θ₀ t μ _ N).inv ≫ f₀) := by
      rintro _ rfl f f₀ hf hf₀
      exact hannulus (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
        (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)) (hwidth _) hW
        (TangleMarking.isCutShift_insertNth _ _) (TangleMarking.isCutShift_insertNth _ _)
        (by omega) (by omega) (by omega) (by rw [Fin.update_insertNth]) (by rw [Fin.update_insertNth])
        (by rw [Fin.update_insertNth]) (by rw [Fin.update_insertNth])
        (θ₁ _ μ _ m) (θ₁ _ μ₁ _ m) (θ₀ _ μ _ N) (θ₀ _ μ₁ _ N)
        (hcut _ _ _ _) (hcut _ _ _ _) (hwin _ _ _ _) (hwin _ _ _ _) hg (Fin.succAbove_ne i j) hj
        f f₀ hf hf₀
    obtain ⟨c, e⟩ := key t₁ et f f₀ hf hf₀
    exact ⟨c, fun h => absurd h hg, e⟩

end FoamCat.BandFrame

end
