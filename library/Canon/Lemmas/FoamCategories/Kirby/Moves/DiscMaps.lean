/-
Chain maps made of discs between planar stages.
-/
import Canon.FoamCategories.Kirby.Satellite
import Canon.Lemmas.FoamCategories.Kirby.Planar.PlanarArrows
import Canon.Lemmas.FoamCategories.Kirby.PlanarSmoothing
import Canon.Lemmas.FoamCategories.Kirby.WordSummands

/-!
# Maps made of discs

A stage without crossings has a complex with one summand, the smoothing of its word.  Between two
such complexes there is a chain map made of discs when their shifts differ by the degree of the
discs, and its class is not zero.

## Main results

* `FoamCat.summandData_stage`: the summand of a planar stage.
* `FoamCat.exists_isDiscMap`: a map made of discs exists.
* `FoamCat.IsDiscMap.map_ne_zero`: its class is not zero.
-/

open CategoryTheory BarNatan Bicategory
open TemperleyLiebB (Diagram)

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] [Nontrivial k]

/-- A smoothing of a diagram as a complex has that summand. -/
theorem summandData_single {a b : ℕ} (D : Diagram a b) (h q : ℤ) :
    summandData (TangleKom.single (k := k) (Smoothing.ofDiagram D) h q).1 = {(h, D, 0, q)} :=
  (summandData_oneSummand h _).trans (Set.singleton_eq_singleton_iff.2
    (Prod.ext rfl (Prod.ext (Smoothing.toDiagram_ofDiagram D) (Prod.ext (Fintype.card_fin 0) rfl))))

/-- A word without crossings has one summand, its smoothing. -/
theorem exists_summandData_word : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w → wordCrossings w = 0 →
    ∃ (D : Diagram n (wordAfter n w)) (l : ℕ), HasSmoothing k n w D l ∧
      summandData (a := n) (b := wordAfter n w) (wordComplex k n w).1 = {(0, D, l, 0)}
  | n, [], _, _ => ⟨Diagram.id n, 0, HasSmoothing.nil n, summandData_single _ _ _⟩
  | n, p :: w, hf, hc => by
    obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.1 hc
    obtain ⟨D, l, hD, e⟩ := exists_summandData_word hf.2 h₂
    obtain ⟨P, hP, eP⟩ : ∃ P : Diagram n (p.after n), HasSmoothing k n [p] P 0 ∧
        summandData (a := n) (b := p.after n) (pieceComplex k n p).1 = {(0, P, 0, 0)} := by
      rcases p with i | i | ⟨i, o⟩
      · have hi : i ≤ n := hf.1
        exact ⟨Diagram.cupAt i hi, HasSmoothing.cup hi,
          (congrArg (fun X : TangleKom k (n + (n + 2)) => summandData (a := n) (b := n + 2) X.1)
            (dif_pos hi)).trans (summandData_single _ _ _)⟩
      · have hi : i + 2 ≤ n := hf.1
        obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
        have hi' : i ≤ n := by omega
        exact ⟨Diagram.capAt i hi', HasSmoothing.cap hi',
          (congrArg (fun X : TangleKom k (n + 2 + n) => summandData (a := n + 2) (b := n) X.1)
            (pieceComplex_cap hi')).trans (summandData_single _ _ _)⟩
      · exact absurd h₁ one_ne_zero
    refine ⟨P.comp D, _, hP.append hD, ?_⟩
    refine (summandData_stackComplex (R := k) (a := n) (b := p.after n)
      (c := wordAfter (p.after n) w) (wordComplex k (p.after n) w).2
      (pieceComplex k n p).2).trans ?_
    rw [e, eP, Set.image2_singleton]
    exact Set.singleton_eq_singleton_iff.2 (Prod.ext (add_zero _) (Prod.ext rfl (Prod.ext
      (congrArg (· + P.loops D) ((Nat.add_zero l).trans (Nat.zero_add l).symm)) (add_zero _))))

/-- **The summand of a planar stage** is the smoothing of its word, with the shifts. -/
theorem summandData_stage {n b : ℕ} {w : List PlanarPiece} {D : Diagram n b} {l : ℕ}
    (hf : Fits n w) (hs : HasSmoothing k n w D l) (h q : ℤ) (hb : towerAfter n [(h, q, w)] = b) :
    summandData (castTop hb (towerComplex k n [(h, q, w)])).1 = {(h, D, l, q)} := by
  subst hb
  obtain ⟨D', l', hs', e⟩ := exists_summandData_word (k := k) hf hs.1
  obtain ⟨rfl, rfl⟩ := hs.unique hs'
  rcases w with _ | ⟨p, w⟩
  · obtain ⟨rfl, rfl⟩ := hs.unique (HasSmoothing.nil n)
    exact summandData_single _ h q
  · refine (summandData_shiftedComplex h q _).trans
      ((congrArg (Set.image _) e).trans (Set.image_singleton.trans ?_))
    exact Set.singleton_eq_singleton_iff.2 (Prod.ext (zero_add h) (Prod.ext rfl (Prod.ext rfl
      (zero_add q))))

section Disc

variable {a b : ℕ} {X Y : TangleKom k (a + b)} {h q q' : ℤ} {D D' : Diagram a b} {l l' : ℕ}

/-- The data of a summand of a complex with one. -/
theorem summand_eq (hX : summandData X.1 = {(h, D, l, q)}) {i : ℤ} (x : (X.1.X i).ι) :
    i = h ∧ ((X.1.X i).X x).smoothing.toDiagram = D ∧ ((X.1.X i).X x).smoothing.loopCount = l ∧
      ((X.1.X i).X x).shift = q := by
  have hm : ((i, ((X.1.X i).X x).smoothing.toDiagram, ((X.1.X i).X x).smoothing.loopCount,
      ((X.1.X i).X x).shift) : ℤ × Diagram a b × ℕ × ℤ) ∈ summandData X.1 :=
    ⟨⟨⟨i, not_isZero_of_summand x⟩, x⟩, rfl⟩
  rw [hX, Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hm
  exact hm

/-- **Discs between two smoothings** give a chain map, when they have the right degree. -/
theorem exists_isDiscMap (hX : summandData X.1 = {(h, D, l, q)})
    (hY : summandData Y.1 = {(h, D', l', q')}) (ha : IsApart (q - q') D l D' l') :
    ∃ f : X.1 ⟶ Y.1, IsDiscMap f := by
  have ht : ∀ i (x : (X.1.X i).ι) (y : (Y.1.X i).ι), IsTopPair ((X.1.X i).X x) ((Y.1.X i).X y) :=
    fun i x y => by
      obtain ⟨-, d₁, d₂, d₃⟩ := summand_eq hX x
      obtain ⟨-, e₁, e₂, e₃⟩ := summand_eq hY y
      rw [IsTopPair, d₃, e₃, ← (ha _ _ d₁ d₂ e₁ e₂).1]
      exact deg_bareDisks_eq_degree _ _
  refine ⟨⟨fun i x y => topMap _ _ (ht i x y), fun i j hij => ?_⟩, fun i x y => ?_⟩
  · funext x y
    have h₁ := (summand_eq hX x).1
    have h₂ := (summand_eq hY y).1
    simp only [ComplexShape.up_Rel] at hij
    omega
  · exact ⟨_, by
      rw [ofCobordism_toCobordism_bareDisks]
      exact DottedCobordism.isDisks_disks _ _ fun _ => Nat.zero_le 1,
      hom_topMap_ofCobordism (ht i x y)⟩

/-- **The class of discs between two smoothings is not zero.** -/
theorem IsDiscMap.map_ne_zero (hX : summandData X.1 = {(h, D, l, q)})
    (hY : summandData Y.1 = {(h, D', l', q')}) {f : X.1 ⟶ Y.1} (hf : IsDiscMap f) :
    toHtpy.map f ≠ 0 := by
  intro H
  have key : ∀ {Z : TangleKom k (a + b)} {D₀ : Diagram a b} {l₀ : ℕ} {q₀ : ℤ},
      summandData Z.1 = {(h, D₀, l₀, q₀)} → (∀ i, i ≠ h → Limits.IsZero (Z.1.X i)) ∧
        Nonempty (Z.1.X h).ι := fun {Z D₀ l₀ q₀} hZ => by
    refine ⟨fun i hi => ?_, ?_⟩
    · have : IsEmpty (Z.1.X i).ι := ⟨fun x => hi (summand_eq hZ x).1⟩
      exact isZero_mat_of_isEmpty _
    · obtain ⟨⟨⟨i, hp⟩, x⟩, -⟩ : ((h, D₀, l₀, q₀) : ℤ × Diagram a b × ℕ × ℤ) ∈ summandData Z.1 := by
        rw [hZ]
        rfl
      obtain rfl : i = h := (summand_eq hZ x).1
      exact ⟨x⟩
  obtain ⟨zX, ⟨x⟩⟩ := key hX
  obtain ⟨zY, ⟨y⟩⟩ := key hY
  have t := (HomotopyCategory.homotopyOfEq _ _ (H.trans (toHtpy.map_zero _ _).symm)).comm h
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel h (h + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (h - 1) h from sub_add_cancel h 1),
    (zX (h + 1) (by omega)).eq_of_tgt (X.1.d h (h + 1)) 0,
    (zY (h - 1) (by omega)).eq_of_src (Y.1.d (h - 1) h) 0, Limits.zero_comp, Limits.comp_zero,
    add_zero, zero_add] at t
  obtain ⟨C, hC, e⟩ := hf h x y
  obtain ⟨δ, hδ, h1, eC⟩ := (DottedCobordism.isDisks_iff _).1 hC
  refine one_ne_zero (α := k) (smul_homMk_disks_eq_zero δ hδ k h1 (r := 1) ?_)
  rw [one_smul, ← eC, ← e, t]
  rfl

end Disc

end FoamCat

end
