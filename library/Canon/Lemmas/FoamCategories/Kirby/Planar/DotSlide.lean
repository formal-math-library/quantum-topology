/-
A dot slides along a strand of a planar piece, with a sign at every crossing.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.CrossingDot
import Canon.Lemmas.FoamCategories.Kirby.Planar.ShiftedDot
import Canon.Lemmas.FoamCategories.Kirby.WordMoveSound

/-!
# Dots slide through planar pieces

Two boundary points of a complex carry equal dots up to a sign and homotopy when they are the ends
of one strand.  Along a straight strand, a cup or a cap nothing changes; along a strand through a
crossing the sign changes.

## Main definitions

* `FoamCat.DotSlides`: the dots at two boundary points agree up to a sign and homotopy.

## Main results

* `FoamCat.DotSlides.symm`: the sign is kept.
* `FoamCat.dotSlides_cross`, `FoamCat.dotSlides_cross'`: through a crossing the sign changes.
* `FoamCat.dotSlides_single`: along an arc of a smoothing it does not.
-/

open CategoryTheory Limits BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k] {n a b : ℕ}

/-- The dots at the boundary points `x` and `y` differ by the factor `s` up to homotopy, for all
shifts. -/
def DotSlides (X : TangleKom k n) (x y : Fin n) (s : ℤ) : Prop :=
  ∀ h q, toHtpy.map (movedDot X x h q) = s • toHtpy.map (movedDot X y h q)

variable {X : TangleKom k n} {x y z : Fin n} {s t : ℤ}

/-- A sign is its own inverse. -/
theorem DotSlides.symm (hd : DotSlides X x y s) (hs : s * s = 1) : DotSlides X y x s :=
  fun h q => by rw [hd h q, smul_smul, hs, one_smul]

/-- Two points joined in every summand carry the same dot. -/
theorem dotSlides_of_pair
    (hxy : ∀ (r : ℤ) (w : (X.1.X r).ι), ((X.1.X r).X w).smoothing.pair x = y) :
    DotSlides X x y 1 :=
  fun h q => by rw [movedDot_eq_of_pair X h q hxy, one_smul]

/-- **Along an arc of a smoothing a dot slides unchanged.** -/
theorem dotSlides_single (O : Smoothing n) (h₀ q₀ : ℤ) :
    DotSlides (TangleKom.single (k := k) O h₀ q₀) x (O.pair x) 1 :=
  dotSlides_of_pair fun _ _ => rfl

/-- The pairing of a smoothing of a given diagram, on numbered points. -/
theorem pair_boundaryEquiv {O : Smoothing (a + b)} {D : Diagram a b} (hD : O.toDiagram = D)
    (u : Fin a ⊕ Fin b) : O.pair (boundaryEquiv a b u) = boundaryEquiv a b (D.1 u) := by
  subst hD
  exact ((boundaryEquiv a b).apply_symm_apply _).symm

/-- The points of a diagram joined by it carry the same dot. -/
theorem dotSlides_ofDiagram (D : Diagram a b) (h₀ q₀ : ℤ) (u : Fin a ⊕ Fin b) :
    DotSlides (TangleKom.single (k := k) (Smoothing.ofDiagram D) h₀ q₀) (boundaryEquiv a b u)
      (boundaryEquiv a b (D.1 u)) 1 := by
  have h := dotSlides_single (k := k) (x := boundaryEquiv a b u) (Smoothing.ofDiagram D) h₀ q₀
  rwa [show (Smoothing.ofDiagram D).pair (boundaryEquiv a b u) = boundaryEquiv a b (D.1 u) from
    congrArg (fun v => boundaryEquiv a b (D.1 v)) ((boundaryEquiv a b).symm_apply_apply u)] at h

section Crossing

variable (k) (i : ℕ) (hi : i + 1 < n) (o : Bool)

/-- The two pairings of a crossing are vertical strands and the generator. -/
theorem pair_crossingObj (b' : Bool) (u : Fin n ⊕ Fin n) :
    (crossingObj k i hi (!o) b' (if b' then 1 else 0)).smoothing.pair (boundaryEquiv n n u) =
      boundaryEquiv n n (bif (!o) == b' then TemperleyLiebB.idPartner n u
        else TemperleyLiebB.cupCapPartner i hi u) := by
  refine (pair_boundaryEquiv (toDiagram_crossingObj i hi _ _ _) u).trans (congrArg _ ?_)
  unfold crossingDiagram
  cases (!o) == b' <;> rfl

variable {i} {hi}

/-- The smoothings of the bracket of a crossing. -/
theorem isZero_or_iso_cross (r : ℤ) :
    IsZero ((pieceComplex k n (PlanarPiece.cross i o)).1.X r) ∨ ∃ b' : Bool,
      Nonempty ((pieceComplex k n (PlanarPiece.cross i o)).1.X r ≅
        (Mat_.embedding (ShiftedDotted k (n + n))).obj
          (crossingObj k i hi (!o) b' (if b' then 1 else 0))) := by
  rw [pieceComplex_cross o hi]
  have hpq : (ComplexShape.up ℤ).Rel (0 : ℤ) 1 := by simp
  by_cases h₀ : r = 0
  · subst h₀
    exact Or.inr ⟨false, ⟨HomologicalComplex.doubleXIso₀ _ hpq⟩⟩
  by_cases h₁ : r = 1
  · subst h₁
    exact Or.inr ⟨true, ⟨HomologicalComplex.doubleXIso₁ _ hpq zero_ne_one⟩⟩
  exact Or.inl (HomologicalComplex.isZero_double_X _ hpq r h₀ h₁)

/-- **Two points joined in both smoothings of a crossing carry the same dot.** -/
theorem dotSlides_cross_of_eq {u v : Fin n ⊕ Fin n}
    (h₁ : TemperleyLiebB.idPartner n u = v)
    (h₂ : TemperleyLiebB.cupCapPartner i hi u = v) :
    DotSlides (pieceComplex k n (PlanarPiece.cross i o)) (boundaryEquiv n n u)
      (boundaryEquiv n n v) 1 := by
  intro h q
  refine (congrArg toHtpy.map (HomologicalComplex.hom_ext _ _ fun r => ?_)).trans
    (one_smul ℤ _).symm
  let F := matNatTrans (boundaryDot k (boundaryEquiv n n u) q)
  let G := matNatTrans (boundaryDot k (boundaryEquiv n n v) q)
  change F.app _ = G.app _
  rcases isZero_or_iso_cross k (i := i) (hi := hi) o (r - h) with hz | ⟨b', ⟨e⟩⟩
  · exact ((ShiftedDotted.shiftBy k (n + n) q).mapMat_.map_isZero hz).eq_of_src _ _
  have hp : F.app _ = G.app ((Mat_.embedding (ShiftedDotted k (n + n))).obj
      (crossingObj k i hi (!o) b' (if b' then 1 else 0))) :=
    matNatTrans_app_congr fun _ => boundaryDot_app_eq_of_pair q _
      ((pair_crossingObj k i hi o b' u).trans (congrArg _ (by
        cases (!o) == b' <;> [exact h₂; exact h₁])))
  exact (((ShiftedDotted.shiftBy k (n + n) (q + 2)).mapMat_.mapIso e).cancel_iso_hom_right
    _ _).1 ((F.naturality e.hom).symm.trans
    ((congrArg (_ ≫ ·) hp).trans (G.naturality e.hom)))

/-- Bottom strands away from a crossing run up unchanged. -/
theorem dotSlides_cross_away (hi : i + 1 < n) {j : Fin n} (h₀ : (j : ℕ) ≠ i)
    (h₁ : (j : ℕ) ≠ i + 1) :
    DotSlides (pieceComplex k n (PlanarPiece.cross i o)) (boundaryEquiv n n (Sum.inl j))
      (boundaryEquiv n n (Sum.inr j)) 1 :=
  dotSlides_cross_of_eq k o (hi := hi) rfl (by simp [TemperleyLiebB.cupCapPartner, h₀, h₁])

/-- Two points on one circle of the two smoothings, on different arcs in either, carry dots of
opposite signs. -/
theorem dotSlides_cross_neg {u v : Fin n ⊕ Fin n} (hvu : v ≠ u)
    (hI : TemperleyLiebB.idPartner n u ≠ v) (hC : TemperleyLiebB.cupCapPartner i hi u ≠ v)
    (hIC : TemperleyLiebB.idPartner n (TemperleyLiebB.cupCapPartner i hi u) = v)
    (hCI : TemperleyLiebB.cupCapPartner i hi (TemperleyLiebB.idPartner n u) = v)
    (hall : ∀ w, w ≠ u → w ≠ TemperleyLiebB.idPartner n u → w ≠ v →
      w ≠ TemperleyLiebB.idPartner n v →
      TemperleyLiebB.cupCapPartner i hi w = TemperleyLiebB.idPartner n w) :
    DotSlides (pieceComplex k n (PlanarPiece.cross i o)) (boundaryEquiv n n u)
      (boundaryEquiv n n v) (-1) := by
  rw [pieceComplex_cross o hi]
  let e := boundaryEquiv n n
  let A := crossingObj k i hi (!o) false 0
  let B := crossingObj k i hi (!o) true (0 + 1)
  have hA : ∀ w, A.smoothing.pair (e w) = e (bif (!o) == false then TemperleyLiebB.idPartner n w
      else TemperleyLiebB.cupCapPartner i hi w) := pair_crossingObj k i hi o false
  have hB : ∀ w, B.smoothing.pair (e w) = e (bif (!o) == true then TemperleyLiebB.idPartner n w
      else TemperleyLiebB.cupCapPartner i hi w) := pair_crossingObj k i hi o true
  have hn : 1 < n + n := by omega
  have hLA : IsEmpty A.smoothing.Loop :=
    Fintype.card_eq_zero_iff.1 (loopCount_crossingObj i hi _ _ _)
  have hLB : IsEmpty B.smoothing.Loop :=
    Fintype.card_eq_zero_iff.1 (loopCount_crossingObj i hi _ _ _)
  have hc : A.smoothing.SameCircle B.smoothing (e u) (e v) :=
    ⟨⟨1, hn⟩, Or.inl (by
      change B.smoothing.pair (A.smoothing.pair (e u)) = e v
      rw [hA, hB]
      cases o <;> simp [hIC, hCI])⟩
  have hc' : B.smoothing.SameCircle A.smoothing (e u) (e v) :=
    ⟨⟨1, hn⟩, Or.inl (by
      change A.smoothing.pair (B.smoothing.pair (e u)) = e v
      rw [hB, hA]
      cases o <;> simp [hIC, hCI])⟩
  have hne : B.smoothing.pair ≠ A.smoothing.pair := fun h => by
    have h' := congrFun h (A.smoothing.pair (e u))
    rw [A.smoothing.pair_pair, hA, hB] at h'
    have h'' := e.injective h'
    revert h''
    cases o <;> simp [hIC, hCI, hvu]
  have hd : (bareDisks B.smoothing A.smoothing).toCobordism.degree = -1 := by
    rw [degree_bareDisks_of_two_arcs (a := e u) (b := e v) hne fun w => ?_,
      Fintype.card_eq_zero, Fintype.card_eq_zero]
    · rfl
    obtain ⟨w, rfl⟩ := e.surjective w
    rw [hA, hB, hB, hB]
    simp only [Ne, e.apply_eq_iff_eq]
    intro a₁ a₂ a₃ a₄
    have hCu : TemperleyLiebB.cupCapPartner i hi u = TemperleyLiebB.idPartner n v := by
      rw [← hIC]; exact (Sum.swap_swap _).symm
    have hCv : TemperleyLiebB.cupCapPartner i hi v = TemperleyLiebB.idPartner n u := by
      rw [← hCI]; exact (TemperleyLiebB.Diagram.cupCap i hi).2.1 _
    cases o <;>
      simp only [Bool.not_false, Bool.not_true, beq_self_eq_true, beq_false, beq_true,
        cond_true, cond_false, hCu, hCv] at a₂ a₄ ⊢
    · rw [hall w a₁ a₂ a₃ a₄]
    · rw [hall w a₁ a₄ a₃ a₂]
  intro h q
  have H := nonempty_homotopy_movedDot_add (ShiftedDotted.isSaddleHom_crossingEdge i hi (!o) 0)
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 by simp) hLA hLB
    (by rw [shift_crossingObj, shift_crossingObj]) hc hc' hd (e.injective.ne hvu)
    (by rw [hA, e.injective.ne_iff]; cases o <;> simp [hI.symm, hC.symm])
    (by rw [hB, e.injective.ne_iff]; cases o <;> simp [hI.symm, hC.symm]) h q
  obtain ⟨H⟩ := H
  have := HomotopyCategory.eq_of_homotopy _ _ H
  rw [Functor.map_add, Functor.map_zero] at this
  rw [neg_one_smul]
  exact eq_neg_of_add_eq_zero_left this

/-- Outside a crossing the generator is vertical. -/
theorem cupCapPartner_eq_idPartner (hi : i + 1 < n) :
    ∀ w : Fin n ⊕ Fin n, w ≠ Sum.inl ⟨i, Nat.lt_of_succ_lt hi⟩ →
      w ≠ Sum.inr ⟨i, Nat.lt_of_succ_lt hi⟩ → w ≠ Sum.inl ⟨i + 1, hi⟩ →
      w ≠ Sum.inr ⟨i + 1, hi⟩ →
      TemperleyLiebB.cupCapPartner i hi w = TemperleyLiebB.idPartner n w := by
  rintro (j | j) h₁ h₂ h₃ h₄ <;>
    simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at h₁ h₂ h₃ h₄ <;>
    simp [TemperleyLiebB.cupCapPartner, TemperleyLiebB.idPartner, h₁, h₂, h₃, h₄]

/-- **Through a crossing the sign changes**: the strand from the bottom `i` to the top `i + 1`. -/
theorem dotSlides_cross (hi : i + 1 < n) :
    DotSlides (pieceComplex k n (PlanarPiece.cross i o))
      (boundaryEquiv n n (Sum.inl ⟨i, Nat.lt_of_succ_lt hi⟩))
      (boundaryEquiv n n (Sum.inr ⟨i + 1, hi⟩)) (-1) :=
  dotSlides_cross_neg k o (hi := hi) (by simp)
    (by simp [TemperleyLiebB.idPartner])
    (by simp [TemperleyLiebB.cupCapPartner])
    (by simp [TemperleyLiebB.idPartner, TemperleyLiebB.cupCapPartner])
    (by simp [TemperleyLiebB.idPartner, TemperleyLiebB.cupCapPartner])
    fun w h₁ h₂ h₃ h₄ => cupCapPartner_eq_idPartner hi w h₁ h₂ h₄ h₃

/-- **Through a crossing the sign changes**: the strand from the bottom `i + 1` to the top `i`. -/
theorem dotSlides_cross' (hi : i + 1 < n) :
    DotSlides (pieceComplex k n (PlanarPiece.cross i o))
      (boundaryEquiv n n (Sum.inl ⟨i + 1, hi⟩))
      (boundaryEquiv n n (Sum.inr ⟨i, Nat.lt_of_succ_lt hi⟩)) (-1) :=
  dotSlides_cross_neg k o (hi := hi) (by simp)
    (by simp [TemperleyLiebB.idPartner])
    (by simp [TemperleyLiebB.cupCapPartner])
    (by simp [TemperleyLiebB.idPartner, TemperleyLiebB.cupCapPartner])
    (by simp [TemperleyLiebB.idPartner, TemperleyLiebB.cupCapPartner])
    fun w h₁ h₂ h₃ h₄ => cupCapPartner_eq_idPartner hi w h₄ h₃ h₁ h₂

end Crossing

/-- **Along a strand of a cup piece a dot slides unchanged.** -/
theorem dotSlides_cup {i : ℕ} (hi : i ≤ n) (u : Fin n ⊕ Fin (n + 2)) :
    DotSlides (pieceComplex k n (PlanarPiece.cup i)) (boundaryEquiv n (n + 2) u)
      (boundaryEquiv n (n + 2) ((Diagram.cupAt i hi).1 u)) 1 := by
  rw [pieceComplex_cup hi]
  exact dotSlides_ofDiagram _ 0 0 u

/-- **Along a strand of a cap piece a dot slides unchanged.** -/
theorem dotSlides_cap {i : ℕ} (hi : i + 1 < n) (u : Fin n ⊕ Fin (n - 2)) :
    DotSlides (pieceComplex k n (PlanarPiece.cap i)) (boundaryEquiv n (n - 2) u)
      (boundaryEquiv n (n - 2) ((capDiagram n i hi).1 u)) 1 := by
  rw [show pieceComplex k n (PlanarPiece.cap i) =
    TangleKom.single (Smoothing.ofDiagram (capDiagram n i hi)) 0 0 from dif_pos hi]
  exact dotSlides_ofDiagram _ 0 0 u

end FoamCat

end
