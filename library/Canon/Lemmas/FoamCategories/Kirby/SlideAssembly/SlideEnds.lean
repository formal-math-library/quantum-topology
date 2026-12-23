/-
The ends of the levels between the two diagrams of a band slide.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TopEnds
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlideExistence

/-!
# The ends of the levels of a slide

At the shifts of the ladder the cut is one for the cables, whatever the shift of the component
slid over.  So for each tuple of the other components the straight level is the line of a satellite
functor of the first diagram, and the level of all caps that of one of the band sum at the pushed
marking where dots go to dots at the free parallels and annuli to rings.

## Main results

* `FoamCat.TangleMarking.exists_slideBottom`: **the bottom ends**.
* `FoamCat.TangleMarking.exists_slideCuts`: bottom cuts at all tuples, exact on dots.
* `FoamCat.TangleMarking.exists_slideTop`: **the top ends**.
* `FoamCat.BandFrame.exists_topCuts`: top cuts at all tuples, with the dots of the component
  slid over.
-/

open CategoryTheory BarNatan CategoryTheory.Limits Diagram.Layered

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

namespace FoamCat.TangleMarking

variable {k : Type} [Field k] {n : ℕ} {u v : List Bool}
  {T T' : FramedTangle (n + 1) u v} {i : Fin (n + 1)} {J : Option (Fin (n + 1))}
  {M : TangleMarking T} {M' : TangleMarking T'} {P₀ : ℕ}

variable (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a P₀)
  (hwidth : ∀ m : Fin (n + 1) → ℕ, (M.siteLevel m i)[M.besidePlace i P₀]? = some (cableBase m J))
  {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
  {e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m}
  {e' : ∀ t m, Φ'.obj (powerTuple k t m) ≅ M'.cableObj k t m}

/-- **The bottom ends**: cuts of the cables that are window isomorphisms at the mark and pass the
dots there carry the generators of the straight levels to the lines. -/
theorem exists_slideBottom (he : M.IsSatelliteAt Φ e)
    (θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
      ladderLevel (k := k) hsite hwidth t μ 0 x N)
    (hwin : ∀ t μ x N, IsWindowIso (2 * (M.point i).1) 1 3 (θ₀ t μ x N).hom)
    (hdot : ∀ t μ, ∀ {x y : ℤ} {N l : ℕ} (_ : l < N) (_ : x - y = 2)
      (f : M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ⟶
        M.colourArrow k (i.insertNth y t) (i.insertNth N μ)),
      IsPointDot (2 * (M.point i).1) (Sum.inl (M.siteOffset (i.insertNth N μ) i P₀ +
          M.parallelStrand i P₀ N (cableBase (i.insertNth 0 μ) J) 0 l)) f →
        f ≫ (θ₀ t μ y N).hom = (θ₀ t μ x N).hom ≫
          (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandDotAt (hwidth _) k
            (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) N 0 (0 - x)
            (0 - y) (M.parallelStrand i P₀ N (cableBase (i.insertNth 0 μ) J) 0 l))
    (t : Fin n → ℤ) (μ : Fin n → ℕ) {N N' : ℕ} {x y : ℤ} (g : DottedTLGen) {a b a' b' : ℕ}
    (ha : a' = bif M.isMirrored i P₀ then b else a) (hb : b' = bif M.isMirrored i P₀ then a else b)
    (hn : a + g.dom + b = N) (hm : a + g.cod + b = N') (hd : g.degree = x - y)
    (hn' : a' + g.dom + b' = N) (hm' : a' + g.cod + b' = N') :
    ∃ c : kˣ, (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map
        ((hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).levelGen (hwidth _) k
          (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0 0 g a b
          hn hm hd) ≫ (M.stageIso e i t μ (θ₀ t μ y N')).hom =
      (c : k) • ((M.stageIso e i t μ (θ₀ t μ x N)).hom ≫
        (indLine i Φ t μ).map (ShiftedDottedTL.gen g a' b' hn' hm' hd)) :=
  he.exists_levelZeroSquare _ (hwidth _) (isCutShift_insertNth t) (θ₀ t μ) (hwin t μ)
    (hdot t μ) g ha hb hn hm hd hn' hm'

/-- **Bottom cuts at all tuples of the other components**, from one family at each tuple: window
isomorphisms at the mark that pass exactly the dots there and those of the other marks. -/
theorem exists_slideCuts :
    ∃ θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
        ladderLevel (k := k) hsite hwidth t μ 0 x N,
      (∀ t μ x N, IsWindowIso (2 * (M.point i).1) 1 3 (θ₀ t μ x N).hom) ∧
      (∀ t μ, ∀ {x y : ℤ} {N l : ℕ} (_ : l < N) (_ : x - y = 2)
        (f : M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ⟶
          M.colourArrow k (i.insertNth y t) (i.insertNth N μ)),
        IsPointDot (2 * (M.point i).1) (Sum.inl (M.siteOffset (i.insertNth N μ) i P₀ +
            M.parallelStrand i P₀ N (cableBase (i.insertNth 0 μ) J) 0 l)) f →
          f ≫ (θ₀ t μ y N).hom = (θ₀ t μ x N).hom ≫
            (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandDotAt (hwidth _) k
              (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) N 0 (0 - x)
              (0 - y) (M.parallelStrand i P₀ N (cableBase (i.insertNth 0 μ) J) 0 l)) ∧
      ∀ (μ : Fin n → ℕ) (N : ℕ),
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
          ∀ (t : Fin n → ℤ) (x : ℤ), (θ₀ t μ x N).hom =
            eqToHom (by rw [Fin.update_insertNth]) ≫ Θ _ _ _ _ (isCutShift_insertNth t x) := by
  choose Θ hΘ hmid hoth using fun (μ : Fin n → ℕ) (N : ℕ) =>
    (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).exists_levelZeroFamily k (hwidth _) N
  have mk : ∀ (μ : Fin n → ℕ) (N : ℕ) (m₁ : Fin (n + 1) → ℕ)
      (e : m₁ = Function.update (i.insertNth 0 μ) i N) (t : Fin n → ℤ),
      ∃ ϑ : ∀ x, M.colourArrow k (i.insertNth x t) m₁ ≅
          ladderLevel (k := k) hsite hwidth t μ 0 x N,
        (∀ x, IsWindowIso (2 * (M.point i).1) 1 3 (ϑ x).hom) ∧
        (∀ {x y : ℤ} {l : ℕ} (_ : l < N) (_ : x - y = 2)
          (f : M.colourArrow k (i.insertNth x t) m₁ ⟶ M.colourArrow k (i.insertNth y t) m₁),
          IsPointDot (2 * (M.point i).1) (Sum.inl (M.siteOffset m₁ i P₀ +
              M.parallelStrand i P₀ N (cableBase (i.insertNth 0 μ) J) 0 l)) f →
            f ≫ (ϑ y).hom = (ϑ x).hom ≫
              (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandDotAt (hwidth _) k
                (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) N 0
                (0 - x) (0 - y) (M.parallelStrand i P₀ N (cableBase (i.insertNth 0 μ) J) 0 l)) ∧
        ∀ x, (ϑ x).hom = eqToHom (by rw [e]) ≫ Θ μ N _ _ _ _ (isCutShift_insertNth t x) := by
    rintro μ N _ rfl t
    refine ⟨fun x => @asIso _ _ _ _ (Θ μ N _ _ _ _ (isCutShift_insertNth t x))
      (hΘ μ N _ _ _ _ (isCutShift_insertNth t x)).1,
      fun x => (hΘ μ N _ _ _ _ (isCutShift_insertNth t x)).2,
      fun {x y l} hl hd f hf => hmid μ N _ _ (by omega) ?_ hf, fun x => by simp⟩
    have := (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).offset_add_le (hwidth _) N
    unfold parallelStrand
    split_ifs <;> omega
  choose ϑ hwin hdot heq using fun μ N => mk μ N _
    (Fin.update_insertNth (α := fun _ => ℕ) i 0 N μ).symm
  exact ⟨fun t μ x N => ϑ μ N t x, fun t μ x N => hwin μ N t x,
    fun t μ _ _ N _ hl hd f hf => hdot μ N t hl hd f hf,
    fun μ N => ⟨Θ μ N, fun t q q' g hs => (hΘ μ N t q q' g hs).1,
      fun hs hs' => hoth μ N hs hs', fun t x => heq μ N t x⟩⟩

/-- **The top ends**: identifications of the cables of the band sum with the levels of all caps
that take the dots at the mark to dots at the free parallels and annuli to rings carry the
generators of those levels to the lines. -/
theorem exists_slideTop (he : M'.IsSatelliteAt Φ' e')
    (θ₁ : ∀ t μ x N, M'.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
      ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
    (hdot : ∀ t μ, ∀ {x y : ℤ} {N l b : ℕ} (_ : l + 1 + b = N) (_ : x - y = 2)
      (f : M'.colourArrow k (i.insertNth x t) (i.insertNth N μ) ⟶
        M'.colourArrow k (i.insertNth y t) (i.insertNth N μ)),
      IsPointDot (2 * (M'.point i).1)
          (Sum.inl (M'.markedStrand (i.insertNth N μ) i (M.ringPlace i P₀ 0 l b))) f →
        EqUpToUnit k (f ≫ (θ₁ t μ y N).hom) ((θ₁ t μ x N).hom ≫
          (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandDotAt (hwidth _) k
            (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t))
            (N + cableBase (i.insertNth 0 μ) J) (cableBase (i.insertNth 0 μ) J) (0 - x) (0 - y)
            (M.parallelStrand i P₀ (N + cableBase (i.insertNth 0 μ) J)
              (cableBase (i.insertNth 0 μ) J) (cableBase (i.insertNth 0 μ) J) l)))
    (hbirth : ∀ t μ, ∀ {x : ℤ} {N N' a' : ℕ} (_ : a' ≤ N)
      (f : M'.colourArrow k (i.insertNth x t) (i.insertNth N μ) ⟶
        M'.colourArrow k (i.insertNth x t) (i.insertNth N' μ)),
      IsBirthMovie M' (i.insertNth x t) (i.insertNth x t) (i.insertNth N μ) (i.insertNth N' μ) i
          a' (M'.towerAfter_colourTower _ _) (M'.towerAfter_colourTower _ _) f →
        ∀ R, (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).IsLevelCup (hwidth _) k
            (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0
            (cableBase (i.insertNth 0 μ) J)
            (bif M.isMirrored i P₀ then a' else cableBase (i.insertNth 0 μ) J + a')
            (t := x) (n := N) (n' := N') R →
          EqUpToUnit k (f ≫ (θ₁ t μ x N').hom) ((θ₁ t μ x N).hom ≫ R))
    (hdeath : ∀ t μ, ∀ {x : ℤ} {N N' a' : ℕ} (_ : a' ≤ N)
      (f : M'.colourArrow k (i.insertNth x t) (i.insertNth N' μ) ⟶
        M'.colourArrow k (i.insertNth x t) (i.insertNth N μ)),
      IsDeathMovie M' (i.insertNth x t) (i.insertNth x t) (i.insertNth N' μ) (i.insertNth N μ) i
          a' (M'.towerAfter_colourTower _ _) (M'.towerAfter_colourTower _ _) f →
        ∀ R, (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).IsLevelCap (hwidth _) k
            (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0
            (cableBase (i.insertNth 0 μ) J)
            (bif M.isMirrored i P₀ then a' else cableBase (i.insertNth 0 μ) J + a')
            (t := x) (n := N) (n' := N') R →
          EqUpToUnit k (f ≫ (θ₁ t μ x N).hom) ((θ₁ t μ x N').hom ≫ R))
    (t : Fin n → ℤ) (μ : Fin n → ℕ) {N N' : ℕ} {x y : ℤ} (g : DottedTLGen) {a b a' b' : ℕ}
    (ha : a' = bif M.isMirrored i P₀ then b else a) (hb : b' = bif M.isMirrored i P₀ then a else b)
    (hn : a + g.dom + b = N) (hm : a + g.cod + b = N') (hd : g.degree = x - y)
    (hn' : a' + g.dom + b' = N) (hm' : a' + g.cod + b' = N') :
    ∃ c : kˣ, (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map
        ((hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).levelGen (hwidth _) k
          (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0
          (cableBase (i.insertNth 0 μ) J) g a b hn hm hd) ≫
          (M'.stageIso e' i t μ (θ₁ t μ y N')).hom =
      (c : k) • ((M'.stageIso e' i t μ (θ₁ t μ x N)).hom ≫
        (indLine i Φ' t μ).map (ShiftedDottedTL.gen g a' b' hn' hm' hd)) :=
  he.exists_levelTopLine _ (hwidth _) (θ₁ t μ) (hdot t μ) (hbirth t μ) (hdeath t μ)
    g ha hb hn hm hd hn' hm'

end FoamCat.TangleMarking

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

/-- **Top cuts at all tuples of the other components**, through which the dot of the component
slid over is the dot of its free parallel. -/
theorem exists_topCuts :
    ∃ θ₁ : ∀ t μ x N, (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t)
        (i.insertNth N μ) ≅ TangleMarking.ladderLevel (k := k) hsite hwidth t μ
          (cableBase (i.insertNth 0 μ) J) x N,
      (∀ t μ x N, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
        (i.insertNth x t) N (eqToHom (by rw [Fin.update_insertNth]) ≫ (θ₁ t μ x N).hom)) ∧
      ∀ t μ, ∀ {x y : ℤ} {N l b : ℕ} (_ : l + 1 + b = N) (_ : x - y = 2)
        (f : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) (i.insertNth N μ) ⟶
          (F.pushedMarking M hi hJ).colourArrow k (i.insertNth y t) (i.insertNth N μ)),
        IsPointDot (2 * ((F.pushedMarking M hi hJ).point i).1)
            (Sum.inl ((F.pushedMarking M hi hJ).markedStrand (i.insertNth N μ) i
              (M.ringPlace i (min posZ posW) 0 l b))) f →
          EqUpToUnit k (f ≫ (θ₁ t μ y N).hom) ((θ₁ t μ x N).hom ≫
            (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandDotAt (hwidth _) k
              (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t))
              (N + cableBase (i.insertNth 0 μ) J) (cableBase (i.insertNth 0 μ) J) (0 - x) (0 - y)
              (M.parallelStrand i (min posZ posW) (N + cableBase (i.insertNth 0 μ) J)
                (cableBase (i.insertNth 0 μ) J) (cableBase (i.insertNth 0 μ) J) l)) := by
  have mk : ∀ (t : Fin n → ℤ) (μ : Fin n → ℕ) (N : ℕ) (m₁ : Fin (n + 1) → ℕ)
      (e : m₁ = Function.update (i.insertNth 0 μ) i N),
      ∃ θ₁ : ∀ x, (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) m₁ ≅
          TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N,
        (∀ x, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
          (i.insertNth x t) N (eqToHom (by rw [e]) ≫ (θ₁ x).hom)) ∧
        ∀ {x y : ℤ} {l b : ℕ} (_ : l + 1 + b = N) (_ : x - y = 2)
          (f : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) m₁ ⟶
            (F.pushedMarking M hi hJ).colourArrow k (i.insertNth y t) m₁),
          IsPointDot (2 * ((F.pushedMarking M hi hJ).point i).1)
              (Sum.inl ((F.pushedMarking M hi hJ).markedStrand m₁ i
                (M.ringPlace i (min posZ posW) 0 l b))) f →
            f ≫ (θ₁ y).hom = (θ₁ x).hom ≫
              (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandDotAt (hwidth _) k
                (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t))
                (N + cableBase (i.insertNth 0 μ) J) (cableBase (i.insertNth 0 μ) J) (0 - x) (0 - y)
                (M.parallelStrand i (min posZ posW) (N + cableBase (i.insertNth 0 μ) J)
                  (cableBase (i.insertNth 0 μ) J) (cableBase (i.insertNth 0 μ) J) l) := by
    rintro t μ N _ rfl
    choose θ hiso hcut using fun x => F.exists_isTopCut M hi hJ
      (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _) (k := k) (i.insertNth x t) N
      (TangleMarking.isCutShift_insertNth (M := M) t x)
    refine ⟨fun x => @asIso _ _ _ _ (θ x) (hiso x), fun x => by simpa using hcut x,
      fun {x y l b} hl hd f hf => ?_⟩
    have := hiso x
    exact BandFrame.IsTopCut.comm_dot F M hi hJ (fun c hc => by
      obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hc
      simp) (by omega) hl (hcut x) (hcut y) hf
  choose θ₁ hcut hdot using fun t μ N => mk t μ N _
    (Fin.update_insertNth (α := fun _ => ℕ) i 0 N μ).symm
  exact ⟨fun t μ x N => θ₁ t μ N x, fun t μ x N => hcut t μ N x,
    fun t μ _ _ N _ _ hl hd f hf => ⟨1, by
      rw [Units.val_one, one_smul]; exact hdot t μ N hl hd f hf⟩⟩

end FoamCat.BandFrame

end
