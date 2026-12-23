/-
Annuli of the components away from a moved mark.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkShift
import Canon.Lemmas.FoamCategories.Kirby.Windows.ShiftMove
import Canon.Lemmas.FoamCategories.Kirby.Windows.SplitMoves

/-!
# Annuli away from a moved mark

When the mark of one component moves along a segment, the cables in which an annulus of another
component grows or shrinks differ only by the shift that moves through the layer of the segment.
Local moves pass moves of shifts, and in a window of straight parallels all isomorphisms are one up
to units, so the isomorphisms of the cables take the maps of such annuli to the new ones up to
units.

## Main results

* `FoamCat.IsMoveSequence.exists_shifted`: movies pass moves of shifts.
* `FoamCat.TangleMarking.IsMarkTurn.eqUpToUnit_windowIso`: isomorphisms of the cables in the
  window of the step.
* `FoamCat.TangleMarking.IsMarkTurn.exists_smul_away`: annuli of the other components.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- A move of a shift is an isomorphism of a window. -/
theorem IsShiftMove.isWindowIso {k : Type} [CommRing k] {n b pos : ℕ} {a : ℤ}
    {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {e : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (he : IsShiftMove pos a e) :
    IsWindowIso pos 3 3 e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, l⟩ := he
  exact ⟨_, _, _, _, _, _, _, rfl, rfl, inferInstance, l⟩

/-- **A movie passes moves of shifts** that all its towers have. -/
theorem IsMoveSequence.exists_shifted {k : Type} [CommRing k] {n b j : ℕ} {A : ℤ} {lev : ℕ → ℕ}
    {S S' : ℕ → List TowerStage} (hS' : ∀ p, towerAfter n (S' p) = b) :
    ∀ (L : ℕ) (h₀ : towerAfter n (S 0) = b) (hL : towerAfter n (S L) = b)
      (f : towerArrow k n (S 0) h₀ ⟶ towerArrow k n (S L) hL),
      IsMoveSequence (fun q => 2 * lev q) S L h₀ hL f →
      (∀ p ≤ L, ∀ h : towerAfter n (S p) = b,
        ∃ e : towerArrow k n (S p) h ⟶ towerArrow k n (S' p) (hS' p),
          IsShiftMove (2 * j) A e) →
      ∃ (e₀ : towerArrow k n (S 0) h₀ ⟶ towerArrow k n (S' 0) (hS' 0))
        (e : towerArrow k n (S L) hL ⟶ towerArrow k n (S' L) (hS' L))
        (f' : towerArrow k n (S' 0) (hS' 0) ⟶ towerArrow k n (S' L) (hS' L)),
        IsShiftMove (2 * j) A e₀ ∧ IsShiftMove (2 * j) A e ∧
          IsMoveSequence (fun q => 2 * lev q) S' L (hS' 0) (hS' L) f' ∧ f ≫ e = e₀ ≫ f'
  | 0, h₀, hL, f, hf, hex => by
    obtain ⟨e, he⟩ := hex 0 le_rfl h₀
    obtain rfl : f = 𝟙 _ := hf
    exact ⟨e, e, 𝟙 _, he, he, rfl, (Category.id_comp _).trans (Category.comp_id _).symm⟩
  | L + 1, h₀, hL, f, hf, hex => by
    obtain ⟨h, f₁, g, hf₁, hg, rfl⟩ := hf
    obtain ⟨e₀, e, f₁', he₀, he, hf₁', eq₁⟩ :=
      IsMoveSequence.exists_shifted hS' L h₀ h f₁ hf₁ fun p hp => hex p (by omega)
    obtain ⟨e', he'⟩ := hex (L + 1) le_rfl hL
    obtain ⟨g₂, hg₂, eq₂⟩ := he.exists_localMove he' hg
    refine ⟨e₀, e', f₁' ≫ g₂, he₀, he', ⟨hS' L, f₁', g₂, hf₁', hg₂, rfl⟩, ?_⟩
    exact (Category.assoc _ _ _).trans ((congrArg (f₁ ≫ ·) eq₂).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g₂) eq₁).trans (Category.assoc _ _ _))))

/-- **Cable towers whose shifts differ at two levels** with one sum have a move of a shift. -/
theorem exists_isShiftMove_levelTower {k : Type} [CommRing k] {r : ℕ} {u : List Bool}
    {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ} {a b j : ℕ}
    {q q' : ℕ → ℤ} {A : ℤ} (hj : j < ls.length) (hout : ∀ i, i ≠ j → i ≠ j + 1 → q i = q' i)
    (hlow : q j = q' j + A) (hhigh : q' (j + 1) = q (j + 1) + A) {S S' : List TowerStage}
    (eS : S = levelTower u ls base μ a q) (eS' : S' = levelTower u ls base μ a q')
    (hS : towerAfter u.length S = b) (hS' : towerAfter u.length S' = b) :
    ∃ e : towerArrow k u.length S hS ⟶ towerArrow k u.length S' hS',
      IsShiftMove (2 * j) A e := by
  subst eS eS'
  obtain ⟨pre, post, hlen, e₀, e₁⟩ := levelTower_surgery (u := u) (base := base) (μ := μ)
    (μ' := μ) (a := a) hj (fun _ _ _ => rfl) hout
  obtain ⟨e, he⟩ := exists_isShiftMove (k := k) (a := A) (hS := hS) (hS₂ := hS') (pre := pre)
    (post := post) (hₓ := junctionBalance ls base j) (hz := junctionBalance ls base (j + 1))
    (y := layerStage μ ls[j] j)
    (u := (junctionStage u ls base μ a q j).word)
    (v := (junctionStage u ls base μ a q (j + 1)).word)
    (qx := junctionBalance ls base j + q' j) (qx' := junctionBalance ls base j + q j)
    (qz := junctionBalance ls base (j + 1) + q (j + 1))
    (qz' := junctionBalance ls base (j + 1) + q' (j + 1))
    (by rw [hlow]; ring) (by rw [hhigh]; ring)
    (e₀.trans (by simp [junctionStage, TowerStage.word]))
    (e₁.trans (by simp [junctionStage, TowerStage.word]))
  exact ⟨e, hlen ▸ he⟩

variable {k : Type} [Field k]

/-- **Isomorphisms of a window of a change of straight words agree** up to a unit. -/
theorem IsWindowChange.eqUpToUnit_windowIso {r : ℕ} {u v : List Bool}
    {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) (hbase : base none = 1) {j t : ℕ} {σ : Segment r}
    {l : TangleLayer r} {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece} {q q' : ℕ → ℤ}
    (h : IsWindowChange u ls base (j, t) σ ν ν W W q q') (hl : ls[j]? = some l)
    (hq : q j + q (j + 1) = q' j + q' (j + 1))
    (hfree : ∀ p ∈ layerThrough l (configPieces u ls base ν W j)
      (configPieces u ls base ν W (j + 1)), IsCapsCups p.1 p.2)
    {b : ℕ} {S S' : List TowerStage}
    (eS : S = stateTower ls base ν (configPieces u ls base ν W) q)
    (eS' : S' = stateTower ls base ν (configPieces u ls base ν W) q')
    {hS : towerAfter u.length S = b} {hS' : towerAfter u.length S' = b}
    {f g : towerArrow k u.length S hS ⟶ towerArrow k u.length S' hS'}
    (hf : IsWindowIso (2 * j) 3 3 f) (hg : IsWindowIso (2 * j) 3 3 g) : EqUpToUnit k f g := by
  subst eS eS'
  obtain ⟨-, -, -, -, -, -, hb, hb'⟩ := h.exists_window hbase hl
  have free := (hasFreeHom_slide (k := k) hp h hl rfl hb hb' (WordMove.refl _ _) hq hfree).1
  have key : ∀ {φ : towerArrow k u.length
      (stateTower ls base ν (configPieces u ls base ν W) q) hS ⟶ towerArrow k u.length
      (stateTower ls base ν (configPieces u ls base ν W) q') hS'}, IsWindowIso (2 * j) 3 3 φ →
      ∃ G : towerArrow k _ (configBlock u ls base ν W q l j) hb ⟶
        towerArrow k _ (configBlock u ls base ν W q' l j) hb', G ≠ 0 ∧ IsLift (2 * j) G φ := by
    rintro φ ⟨m, c, B, B', hB, hB', G, lB, lB', hG, lf⟩
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 lB
    obtain ⟨x', y', z', rfl⟩ := List.length_eq_three.1 lB'
    obtain ⟨G', lG, -, hR⟩ := h.exists_isLift_block hl hbase rfl rfl rfl hb hb' lf
    obtain ⟨R, hR⟩ := hR ⟨inv G, IsIso.hom_inv_id G⟩
    exact ⟨G', HasFreeHom.ne_zero_of_retraction free hR, lG⟩
  obtain ⟨F, hF, lF⟩ := key hf
  obtain ⟨G, hG, lG⟩ := key hg
  exact lF.eqUpToUnit lG (free.eqUpToUnit hF hG)

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M M' : TangleMarking T} {c : Fin r}

/-- **Isomorphisms of the cables of a moved mark in the window of the step** are one up to
units. -/
theorem IsMarkTurn.eqUpToUnit_windowIso (h : IsMarkTurn M M' c) (t : Fin r → ℤ) (m : Fin r → ℕ)
    {hS : towerAfter u.length (M.colourTower t m) = v.length}
    {hS' : towerAfter u.length (M'.colourTower t m) = v.length}
    {f g : towerArrow k u.length (M.colourTower t m) hS ⟶
      towerArrow k u.length (M'.colourTower t m) hS'}
    (hf : IsWindowIso (2 * M.stepLevel c 0) 3 3 f) (hg : IsWindowIso (2 * M.stepLevel c 0) 3 3 g) :
    EqUpToUnit k f g := by
  obtain ⟨s, σ, l, hl, hσ, -, -, -, -, -, -⟩ := h.exists_segment
  obtain ⟨hout, hsum⟩ := h.levelShift_window fun i => -t i
  obtain ⟨eS, hW⟩ := M.colourTower_eq_state t m
  have hα : M.IsTurnOn m ⟨c, 0, 0, 0⟩ := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have hfree := M.isCapsCups_layerThrough hα hα hl fun t ht h1 => by
    rcases ht with rfl | rfl <;> simp at h1
  rw [show M.turnMultiplicity m ⟨c, 0, 0, 0⟩ ⟨c, 0, 0, 0⟩ = segmentBase T.layers m from
      funext fun s => by simp [turnMultiplicity, turnExtra],
    show M.turnWords ⟨c, 0, 0, 0⟩ ⟨c, 0, 0, 0⟩ = fun _ => [] from
      funext fun Q => by simp [turnWords, turnCap, turnCup]] at hfree
  exact IsWindowChange.eqUpToUnit_windowIso T.isPath rfl
    (σ := σ) (t := s) ⟨hW, hW, segmentAt_eq_some.2 ⟨l, hl, hσ⟩, fun _ _ _ => rfl,
      fun _ _ => rfl, hout⟩ hl hsum hfree eS (M'.colourTower_eq_state t m).1 hf hg

/-- The shift that moves through the layer of the step. -/
theorem IsMarkTurn.exists_shift_amount (h : IsMarkTurn M M' c) (z : ℤ) :
    ∃ A, ∀ f : Fin r → ℤ, f c = z →
      M.levelShift f (M.stepLevel c 0) = M'.levelShift f (M.stepLevel c 0) + A ∧
      M'.levelShift f (M.stepLevel c 0 + 1) = M.levelShift f (M.stepLevel c 0 + 1) + A := by
  refine ⟨(if (M.point c).1 = M.stepLevel c 0 then z else 0) -
    (if (M'.point c).1 = M.stepLevel c 0 then z else 0), fun f hf => ?_⟩
  have h₁ := h.levelShift_eq f (M.stepLevel c 0)
  have h₂ := (h.levelShift_window f).2
  rw [hf] at h₁
  constructor <;> linarith

/-- The towers of a birth or of a death of an annulus of another component have moves of the
shift of the moved mark. -/
theorem IsMarkTurn.exists_shiftMove_movie (h : IsMarkTurn M M' c) {i : Fin r} (hi : i ≠ c)
    {A : ℤ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} (a p : ℕ) (htc : t' c = t c)
    (hA : ∀ f : Fin r → ℤ, f c = -t c →
      M.levelShift f (M.stepLevel c 0) = M'.levelShift f (M.stepLevel c 0) + A ∧
      M'.levelShift f (M.stepLevel c 0 + 1) = M.levelShift f (M.stepLevel c 0 + 1) + A) :
    (∀ (hS : towerAfter u.length (M.birthTower t t' m m' i a p) = v.length)
        (hS' : towerAfter u.length (M'.birthTower t t' m m' i a p) = v.length),
      ∃ e : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS',
        IsShiftMove (2 * M.stepLevel c 0) A e) ∧
    ∀ (hS : towerAfter u.length (M.deathTower t t' m m' i a p) = v.length)
        (hS' : towerAfter u.length (M'.deathTower t t' m m' i a p) = v.length),
      ∃ e : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS',
        IsShiftMove (2 * M.stepLevel c 0) A e := by
  obtain ⟨-, -, l, hl, -⟩ := h.exists_segment
  have hj := (List.getElem?_eq_some_iff.1 hl).1
  have key : ∀ (f : Fin r → ℤ), f c = -t c → ∀ (base : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ)
      (a' : ℕ) {S S' : List TowerStage}, S = levelTower u T.layers base μ a' (M.levelShift f) →
      S' = levelTower u T.layers base μ a' (M'.levelShift f) →
      ∀ (hS : towerAfter u.length S = v.length) (hS' : towerAfter u.length S' = v.length),
      ∃ e : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS',
        IsShiftMove (2 * M.stepLevel c 0) A e :=
    fun f hf base μ a' S S' eS eS' hS hS' => exists_isShiftMove_levelTower hj
      (h.levelShift_window f).1 (hA f hf).1 (hA f hf).2 eS eS' hS hS'
  have hci : c ≠ i := hi.symm
  constructor <;> intro hS hS'
  · by_cases h0 : p = 0
    · exact key (fun l => -t l) rfl (cableBase m) (segmentBase T.layers m) 0
        (by simp [birthTower, h0, colourTower_eq]) (by simp [birthTower, h0, colourTower_eq]) hS hS'
    by_cases hL : (M.path i).length ≤ p
    · exact key (fun l => -t' l) (by simp [htc]) (cableBase m') (segmentBase T.layers m') 0
        (by simp [birthTower, h0, hL, colourTower_eq])
        (by simp [birthTower, h0, hL, colourTower_eq, h.path_other i hi]) hS hS'
    · exact key (fun l => -t l + if l = i then -1 else 0) (by simp [hci]) (cableBase m)
        (fun s => segmentBase T.layers m s + if s ∈ (M.path i).take p then 2 else 0) a
        (by simp [birthTower, h0, hL, turnbackTower_eq])
        (by simp [birthTower, h0, hL, turnbackTower_eq, h.path_other i hi]) hS hS'
  · by_cases h0 : p = 0
    · exact key (fun l => -t l) rfl (cableBase m) (segmentBase T.layers m) 0
        (by simp [deathTower, h0, colourTower_eq]) (by simp [deathTower, h0, colourTower_eq]) hS hS'
    by_cases hL : (M.path i).length ≤ p
    · exact key (fun l => -t' l) (by simp [htc]) (cableBase m') (segmentBase T.layers m') 0
        (by simp [deathTower, h0, hL, colourTower_eq])
        (by simp [deathTower, h0, hL, colourTower_eq, h.path_other i hi]) hS hS'
    · exact key (fun l => -t' l + if l = i then 1 else 0) (by simp [hci, htc]) (cableBase m')
        (fun s => segmentBase T.layers m' s +
          if s ∈ (M.path i).take ((M.path i).length - p) then 2 else 0) a
        (by simp [deathTower, h0, hL, turnbackTower_eq])
        (by simp [deathTower, h0, hL, turnbackTower_eq, h.path_other i hi]) hS hS'

/-- A square of movies whose ends are renamed. -/
theorem square_windowIso {k : Type} [Field k] {n b : ℕ} {X Y X' Y' A B A' B' : List TowerStage}
    {hX : towerAfter n X = b} {hY : towerAfter n Y = b} {hX' : towerAfter n X' = b}
    {hY' : towerAfter n Y' = b} {hA : towerAfter n A = b} {hB : towerAfter n B = b}
    {hA' : towerAfter n A' = b} {hB' : towerAfter n B' = b} (eA : X = A) (eB : B = Y)
    (eA' : X' = A') (eB' : B' = Y') {g : towerArrow k n A hA ⟶ towerArrow k n B hB}
    {g' : towerArrow k n A' hA' ⟶ towerArrow k n B' hB'}
    {e₀ : towerArrow k n A hA ⟶ towerArrow k n A' hA'}
    {e : towerArrow k n B hB ⟶ towerArrow k n B' hB'} (hsq : g ≫ e = e₀ ≫ g')
    {E₀ : towerArrow k n X hX ⟶ towerArrow k n X' hX'}
    {E : towerArrow k n Y hY ⟶ towerArrow k n Y' hY'}
    (h₀ : EqUpToUnit k E₀ (eqToHom (towerArrow_congr eA hX hA) ≫ e₀ ≫
      eqToHom (towerArrow_congr eA'.symm hA' hX')))
    (h₁ : EqUpToUnit k E (eqToHom (towerArrow_congr eB.symm hY hB) ≫ e ≫
      eqToHom (towerArrow_congr eB' hB' hY'))) :
    EqUpToUnit k ((eqToHom (towerArrow_congr eA hX hA) ≫ g ≫
        eqToHom (towerArrow_congr eB hB hY)) ≫ E)
      (E₀ ≫ eqToHom (towerArrow_congr eA' hX' hA') ≫ g' ≫
        eqToHom (towerArrow_congr eB' hB' hY')) := by
  subst eA eB eA' eB'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₀ h₁ ⊢
  exact (h₁.comp_left g).trans ((EqUpToUnit.of_eq hsq).trans (h₀.comp_right g').symm)

/-- **The annuli of a component away from the moved mark** correspond up to units. -/
theorem IsMarkTurn.exists_smul_away (h : IsMarkTurn M M' c) {i : Fin r} (hi : i ≠ c)
    {g : DottedTLGen} (hg : g ≠ .dot) {a b : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
    (ho : ∀ l, l ≠ i → t l = t' l ∧ m l = m' l)
    (E₀ : M.cableObj k t m ≅ M'.cableObj k t m) (E₁ : M.cableObj k t' m' ≅ M'.cableObj k t' m')
    (hE₀ : IsWindowIso (2 * M.stepLevel c 0) 3 3
      (E₀.hom : towerArrow k u.length (M.colourTower t m) (M.towerAfter_colourTower t m) ⟶
        towerArrow k u.length (M'.colourTower t m) (M'.towerAfter_colourTower t m)))
    (hE₁ : IsWindowIso (2 * M.stepLevel c 0) 3 3
      (E₁.hom : towerArrow k u.length (M.colourTower t' m') (M.towerAfter_colourTower t' m') ⟶
        towerArrow k u.length (M'.colourTower t' m') (M'.towerAfter_colourTower t' m')))
    {f : M.cableObj k t m ⟶ M.cableObj k t' m'} {f' : M'.cableObj k t m ⟶ M'.cableObj k t' m'}
    (hf : M.IsGenMap g i a t t' m m' f) (hf' : M'.IsGenMap g i a t t' m m' f') :
    ∃ x : kˣ, f ≫ E₁.hom = (x : k) • (E₀.hom ≫ f') := by
  obtain ⟨A, hA⟩ := h.exists_shift_amount (-t c)
  have htc : t' c = t c := ((ho c hi.symm).1).symm
  have hpath := h.path_other i hi
  suffices key : ∃ f'', M'.IsGenMap g i a t t' m m' f'' ∧
      EqUpToUnit k (f ≫ E₁.hom) (E₀.hom ≫ f'') by
    obtain ⟨f'', hf'', x, hx⟩ := key
    obtain ⟨y, -, rfl⟩ := M'.exists_unit_of_isGenMap g hn hm hd ho hf'' hf'
    exact ⟨x * y, by rw [hx, Linear.comp_smul, smul_smul, Units.val_mul]⟩
  rcases g with ⟨⟩ | _ | _
  · exact absurd rfl hg
  · obtain ⟨ha, htt, hmm, h₀, hL, φ, e₀, eL, ⟨hφ, -⟩, rfl⟩ := hf
    obtain ⟨d₀, d, φ', hd₀, hd₁, hφ', hsq⟩ := IsMoveSequence.exists_shifted
      (S' := M'.birthTower t t' m m' i a) (fun _ => M'.towerAfter_birthTower _ _ _ _ _ _ _)
      _ h₀ hL φ hφ fun p _ hp => (h.exists_shiftMove_movie hi a p htc hA).1 hp _
    have hlen := M.one_lt_length_path i
    have eA : M.colourTower t m = M.birthTower t t' m m' i a 0 := by simp [birthTower]
    have eB : M.birthTower t t' m m' i a (M.path i).length = M.colourTower t' m' := by
      rw [birthTower, if_neg (by omega), if_pos le_rfl]
    have eA' : M'.colourTower t m = M'.birthTower t t' m m' i a 0 := by simp [birthTower]
    have eB' : M'.birthTower t t' m m' i a (M.path i).length = M'.colourTower t' m' := by
      rw [birthTower, if_neg (by omega), if_pos (le_of_eq (by rw [hpath]))]
    have gen : ∀ (P : List (ℕ × ℕ)) (_ : P = M'.path i)
        (eB' : M'.birthTower t t' m m' i a P.length = M'.colourTower t' m')
        (φ' : towerObj k u.length (M'.birthTower t t' m m' i a 0)
            (M'.towerAfter_birthTower t t' m m' i a 0) ⟶
          towerObj k u.length (M'.birthTower t t' m m' i a P.length)
            (M'.towerAfter_birthTower t t' m m' i a P.length)),
        IsMoveSequence (fun q => junctionPosition ((P[q]?).getD (0, 0)).1)
            (M'.birthTower t t' m m' i a) P.length (M'.towerAfter_birthTower t t' m m' i a 0)
            (M'.towerAfter_birthTower t t' m m' i a P.length) φ' →
          M'.IsGenMap .cup i a t t' m m'
            (eqToHom (towerObj_congr (k := k) eA' (M'.towerAfter_colourTower t m)
                (M'.towerAfter_birthTower t t' m m' i a 0)) ≫ φ' ≫
              eqToHom (towerObj_congr (k := k) eB'
                (M'.towerAfter_birthTower t t' m m' i a P.length)
                (M'.towerAfter_colourTower t' m'))) := by
      rintro P rfl eB' φ' hφ'
      exact M'.isBirthMovie_of_moves i ha hmm htt
        ⟨_, _, φ', towerObj_congr eA' _ _, towerObj_congr eB' _ _, hφ', rfl⟩
    refine ⟨_, gen _ hpath.symm eB' φ' hφ', ?_⟩
    exact square_windowIso (k := k) eA eB eA' eB' hsq
      (h.eqUpToUnit_windowIso t m hE₀ (hd₀.isWindowIso.conj_eqToHom eA eA'.symm _ _))
      (h.eqUpToUnit_windowIso t' m' hE₁ (hd₁.isWindowIso.conj_eqToHom eB.symm eB' _ _))
  · obtain ⟨ha, htt, hmm, h₀, hL, φ, e₀, eL, ⟨hφ, -⟩, rfl⟩ := hf
    obtain ⟨d₀, d, φ', hd₀, hd₁, hφ', hsq⟩ := IsMoveSequence.exists_shifted
      (S' := M'.deathTower t t' m m' i a) (fun _ => M'.towerAfter_deathTower _ _ _ _ _ _ _)
      _ h₀ hL φ hφ fun p _ hp => (h.exists_shiftMove_movie hi a p htc hA).2 hp _
    have hlen := M.one_lt_length_path i
    have eA : M.colourTower t m = M.deathTower t t' m m' i a 0 := by simp [deathTower]
    have eB : M.deathTower t t' m m' i a (M.path i).length = M.colourTower t' m' := by
      rw [deathTower, if_neg (by omega), if_pos le_rfl]
    have eA' : M'.colourTower t m = M'.deathTower t t' m m' i a 0 := by simp [deathTower]
    have eB' : M'.deathTower t t' m m' i a (M.path i).length = M'.colourTower t' m' := by
      rw [deathTower, if_neg (by omega), if_pos (le_of_eq (by rw [hpath]))]
    have gen : ∀ (P : List (ℕ × ℕ)) (_ : P = M'.path i)
        (eB' : M'.deathTower t t' m m' i a P.length = M'.colourTower t' m')
        (φ' : towerObj k u.length (M'.deathTower t t' m m' i a 0)
            (M'.towerAfter_deathTower t t' m m' i a 0) ⟶
          towerObj k u.length (M'.deathTower t t' m m' i a P.length)
            (M'.towerAfter_deathTower t t' m m' i a P.length)),
        IsMoveSequence (fun q => junctionPosition ((P[(P.length - 1 - q)]?).getD (0, 0)).1)
            (M'.deathTower t t' m m' i a) P.length (M'.towerAfter_deathTower t t' m m' i a 0)
            (M'.towerAfter_deathTower t t' m m' i a P.length) φ' →
          M'.IsGenMap .cap i a t t' m m'
            (eqToHom (towerObj_congr (k := k) eA' (M'.towerAfter_colourTower t m)
                (M'.towerAfter_deathTower t t' m m' i a 0)) ≫ φ' ≫
              eqToHom (towerObj_congr (k := k) eB'
                (M'.towerAfter_deathTower t t' m m' i a P.length)
                (M'.towerAfter_colourTower t' m'))) := by
      rintro P rfl eB' φ' hφ'
      exact M'.isDeathMovie_of_moves i ha hmm htt
        ⟨_, _, φ', towerObj_congr eA' _ _, towerObj_congr eB' _ _, hφ', rfl⟩
    refine ⟨_, gen _ hpath.symm eB' φ' hφ', ?_⟩
    exact square_windowIso (k := k) eA eB eA' eB' hsq
      (h.eqUpToUnit_windowIso t m hE₀ (hd₀.isWindowIso.conj_eqToHom eA eA'.symm _ _))
      (h.eqUpToUnit_windowIso t' m' hE₁ (hd₁.isWindowIso.conj_eqToHom eB.symm eB' _ _))

end TangleMarking

end FoamCat

end
