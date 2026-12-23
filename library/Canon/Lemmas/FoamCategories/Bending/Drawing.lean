/-
Elements of a quiver Hecke algebra drawn as foams between thin ladders.
-/
import Canon.Lemmas.FoamCategories.Bending.RetractLift
import Canon.Lemmas.FoamCategories.Bending.ThinAction
import Canon.Lemmas.KacMoody.HalfHead
import Canon.Lemmas.KLR.Independence

/-!
# Elements drawn as foams

An element `r` of `R(ν)` is drawn from the word `y` by a foam `m` to the word `z` if `r` takes
the ladder of `y` by `m` to the ladder of `z` and to no other. Retracts of one ladder are
retracts of the sum of all.

* `FoamCat.IsDrawnAs`, with `FoamCat.IsDrawnAs.mul`, `FoamCat.IsDrawnAs.foamEq`.
* `FoamCat.draws_tau`, `FoamCat.draws_dot`: the generators.
* `FoamCat.intoWord`, `FoamCat.fromWord`: morphisms into and out of the ladder of one word.
* `FoamCat.isRetractAt_word`, `FoamCat.lifts_word`: retracts and lifts from equations of foams.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ}
  {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k} {ν : Multiset (Fin 2)} [Fintype (WordOf ν)]
  (a : ℤ × ℤ × ℤ) (hR : ThinRelationsHold k n L R Q)

/-- The element `r` takes the ladder of `y` by the foam `m` to that of `z` and to no other. -/
structure IsDrawnAs (y z : WordOf ν) (r : KLRAlgebra Q ν) (m : FoamCell k) : Prop where
  /-- The foam goes between the two ladders. -/
  mem : m ∈ foamCells k n (thinLabels L R a) (thinWord n L y.1 a) (thinWord n L z.1 a)
  /-- The entry. -/
  entry : (thinModel a hR ν).action r y z =
    WebsFrom.hom (x := thinObj k n L R a y) (y := thinObj k n L R a z) m mem
  /-- There is no other. -/
  others : ∀ w : WordOf ν, w ≠ z → (thinModel a hR ν).action r y w = 0

variable {a hR} {y z w : WordOf ν} {r r' : KLRAlgebra Q ν} {m m' : FoamCell k}

namespace IsDrawnAs

/-- Elements are drawn by equal foams. -/
theorem foamEq (h : IsDrawnAs a hR y z r m) (h' : IsDrawnAs a hR y z r' m')
    (e : r * wordIdem Q ν y.1 = r' * wordIdem Q ν y.1) :
    FoamEq k n (thinLabels L R a) (thinWord n L y.1 a) (thinWord n L z.1 a) m m' := by
  classical
  have key : ∀ s : KLRAlgebra Q ν,
      cornerArrow y z s = cornerArrow y z (s * wordIdem Q ν y.1) := fun s => by
    refine homKLR_injective y.2 z.2 ?_
    rw [homKLR_cornerArrow, homKLR_cornerArrow]
    simp only [mul_assoc, wordIdem_mul_self]
  refine (WebsFrom.hom_eq_hom_iff (x := thinObj k n L R a y) (y := thinObj k n L R a z)
    (hm := h.mem) (hm' := h'.mem)).1 ?_
  rw [← h.entry, ← h'.entry, HalfModel.action_apply, HalfModel.action_apply, key r, e, ← key]

/-- Composites. -/
theorem mul (h : IsDrawnAs a hR y z r m) (h' : IsDrawnAs a hR z w r' m') :
    IsDrawnAs a hR y w (r' * r) (m * m') := by
  classical
  have e : ∀ t, (thinModel a hR ν).action (r' * r) y t =
      (thinModel a hR ν).action r y z ≫ (thinModel a hR ν).action r' z t := fun t => by
    rw [map_mul, End.mul_def]
    let M := (thinModel a hR ν).total
    let f : M ⟶ M := (thinModel a hR ν).action r
    let g : M ⟶ M := (thinModel a hR ν).action r'
    refine (Mat_.comp_apply f g y t).trans ?_
    refine Finset.sum_eq_single z (fun s _ hs => ?_) fun hz => absurd (Finset.mem_univ z) hz
    change (thinModel a hR ν).action r y s ≫ _ = 0
    rw [h.others s hs]
    exact Limits.zero_comp
  refine ⟨mul_mem_cells h.mem h'.mem, ?_, fun t ht => ?_⟩
  · rw [e, h.entry, h'.entry]
    rfl
  · rw [e, h'.others t ht]
    exact Limits.comp_zero

/-- Multiples. -/
theorem smul (c : k) (h : IsDrawnAs a hR y z r m) : IsDrawnAs a hR y z (c • r) (c • m) := by
  refine ⟨Submodule.smul_mem _ c h.mem, ?_, fun t ht => ?_⟩
  · rw [HalfModel.action_apply, map_smul, map_smul, ← HalfModel.action_apply, h.entry]
    exact WebsFrom.smul_hom c h.mem
  · rw [HalfModel.action_apply, map_smul, map_smul, ← HalfModel.action_apply, h.others t ht,
      smul_zero]

/-- Only the corner from `y` matters. -/
theorem of_mul_idem (h : IsDrawnAs a hR y z (r * wordIdem Q ν y.1) m) : IsDrawnAs a hR y z r m := by
  have key : ∀ t, (thinModel a hR ν).action r y t =
      (thinModel a hR ν).action (r * wordIdem Q ν y.1) y t := fun t => by
    rw [HalfModel.action_apply, HalfModel.action_apply]
    refine congrArg _ (homKLR_injective y.2 t.2 ?_)
    rw [homKLR_cornerArrow, homKLR_cornerArrow]
    simp only [mul_assoc, wordIdem_mul_self]
  exact ⟨h.mem, (key z).trans h.entry, fun t ht => (key t).trans (h.others t ht)⟩

end IsDrawnAs

/-- An arrow draws its element. -/
theorem draws_arrow {D : PreCell k (Fin 2) (HalfGen (Fin 2))}
    (hD : D ∈ cells k (fun (_ : Fin 2) (a : Unit) => a) (fun _ => ()) HalfGen.dom HalfGen.cod ()
      y.1 z.1) :
    IsDrawnAs a hR y z (homKLR Q ν y.1 z.1 (Hom₂.mk _ D hD))
      (thinFoam n L R k a (a + wordShift y.1) D) :=
  ⟨thinFoam_mem hD rfl,
    ((thinModel a hR ν).action_homKLR _).trans (thinModel_map_mk a hR hD),
    fun _ hw => (thinModel a hR ν).action_homKLR_of_ne _ (.inr (Ne.symm hw))⟩

/-- The idempotent of a word is drawn by the empty diagram. -/
theorem draws_idem (y : WordOf ν) : IsDrawnAs a hR y y (wordIdem Q ν y.1) 1 := by
  have h := draws_arrow (a := a) (hR := hR) (y := y) (z := y)
    (one_mem_cells (k := k) (act := fun (_ : Fin 2) (a : Unit) => a) (reg := fun _ => ())
      (dom := HalfGen.dom) (cod := HalfGen.cod) () y.1)
  rwa [homKLR_mk, diagKLR_one, mul_one, map_one] at h

/-- The unit is drawn by the empty diagram. -/
theorem draws_one (y : WordOf ν) : IsDrawnAs a hR y y (1 : KLRAlgebra Q ν) 1 :=
  IsDrawnAs.of_mul_idem (by rw [one_mul]; exact draws_idem y)

/-- A crossing is drawn by its foam between two ladders that fit. -/
theorem draws_tau {u v : List (Fin 2)} {s t : Fin 2} (hy : y.1 = u ++ s :: t :: v)
    (hz : z.1 = u ++ t :: s :: v) {p : ℕ} (hp : p = u.length)
    (hd : WordFits n (s :: t :: v) a) (hc : WordFits n (t :: s :: v) a) :
    IsDrawnAs a hR y z (tau Q ν p)
      (whisk k (thinWord n L u (a + wordShift (s :: t :: v))) (thinWord n L v a)
        (thinGenFoam L R k (s, some t) (a + wordShift v))) := by
  classical
  obtain ⟨y, hy'⟩ := y
  obtain ⟨z, hz'⟩ := z
  dsimp only at hy hz
  subst hy hz hp
  have hlt : u.length < Multiset.card ν - 1 := length_lt_card_sub_one hy'
  refine IsDrawnAs.of_mul_idem ?_
  rw [tau_of_lt Q hlt, wordIdem_of_eq hy', crossSum_mul_idem,
    ← homKLR_mk_halfCross hy' ⟨u.length, hlt⟩ rfl]
  have h := draws_arrow (a := a) (hR := hR) (y := ⟨_, hy'⟩) (z := ⟨_, hz'⟩)
    (halfCross_mem_halfCells (k := k) u s t v)
  simp only [halfCross, thinFoam_ι] at h
  rw [if_pos ⟨hd, hc⟩, wordShift_append, ← add_assoc, add_right_comm,
    add_sub_cancel_right] at h
  exact h

/-- A dot is drawn by its foam on a ladder that fits. -/
theorem draws_dot {u v : List (Fin 2)} {s : Fin 2} (hy : y.1 = u ++ s :: v)
    {p : Fin (Multiset.card ν)} (hp : p.1 = u.length) {i : Seq ν}
    (hi : i = Seq.ofWord y.1 y.2) (hd : WordFits n (s :: v) a) :
    IsDrawnAs a hR y y (dot Q p i)
      (whisk k (thinWord n L u (a + wordShift (s :: v))) (thinWord n L v a)
        (thinGenFoam L R k (s, none) (a + wordShift v))) := by
  classical
  obtain ⟨y, hy'⟩ := y
  dsimp only at hy hi
  subst hy hi
  rw [← homKLR_mk_halfDot hy' p hp]
  have h := draws_arrow (a := a) (hR := hR) (y := ⟨_, hy'⟩) (z := ⟨_, hy'⟩)
    (halfDot_mem_halfCells (k := k) u s v)
  simp only [halfDot, thinFoam_ι] at h
  rw [if_pos ⟨hd, hd⟩, wordShift_append, ← add_assoc, add_right_comm,
    add_sub_cancel_right] at h
  exact h

section Words

variable (a hR)

/-- A morphism into the ladder of `y`, as one into the sum of all ladders. -/
def intoWord (y : WordOf ν) {W : WebsFrom k n (thinLabels L R a)}
    (v : W ⟶ thinObj k n L R a y) :
    (Mat_.embedding (WebsFrom k n (thinLabels L R a))).obj W ⟶ (thinModel a hR ν).total :=
  fun _ z => open Classical in
    if h : y = z then v ≫ eqToHom (congrArg (thinObj k n L R a) h) else 0

/-- A morphism out of the ladder of `y`, as one out of the sum of all ladders. -/
def fromWord (y : WordOf ν) {W : WebsFrom k n (thinLabels L R a)}
    (u : thinObj k n L R a y ⟶ W) :
    (thinModel a hR ν).total ⟶ (Mat_.embedding (WebsFrom k n (thinLabels L R a))).obj W :=
  fun z _ => open Classical in
    if h : z = y then eqToHom (congrArg (thinObj k n L R a) h) ≫ u else 0

variable {a hR} {W W' : WebsFrom k n (thinLabels L R a)}

/-- The entry at the word of an inclusion. -/
theorem intoWord_self (y : WordOf ν) (v : W ⟶ thinObj k n L R a y) (i) :
    intoWord a hR y v i y = v :=
  (dif_pos rfl).trans (Category.comp_id v)

/-- The other entries of an inclusion. -/
theorem intoWord_of_ne {y z : WordOf ν} (h : z ≠ y) (v : W ⟶ thinObj k n L R a y) (i) :
    intoWord a hR y v i z = 0 :=
  dif_neg (Ne.symm h)

/-- The entry at the word of a projection. -/
theorem fromWord_self (y : WordOf ν) (u : thinObj k n L R a y ⟶ W) (i) :
    fromWord a hR y u y i = u :=
  (dif_pos rfl).trans (Category.id_comp u)

/-- The other entries of a projection. -/
theorem fromWord_of_ne {y z : WordOf ν} (h : z ≠ y) (u : thinObj k n L R a y ⟶ W) (i) :
    fromWord a hR y u z i = 0 :=
  dif_neg h

/-- An inclusion followed by a drawn element. -/
theorem intoWord_comp_action (h : IsDrawnAs a hR y z r m) (v : W ⟶ thinObj k n L R a y) :
    intoWord a hR y v ≫ (thinModel a hR ν).action r =
      intoWord a hR z (v ≫ WebsFrom.hom m h.mem) := by
  classical
  funext i t
  refine (Mat_.comp_apply _ _ i t).trans ((Finset.sum_eq_single y (fun s _ hs => ?_)
    fun hy => absurd (Finset.mem_univ y) hy).trans ?_)
  · rw [intoWord_of_ne hs]
    exact Limits.zero_comp
  · rw [intoWord_self]
    by_cases ht : t = z
    · subst ht
      rw [intoWord_self, h.entry]
      rfl
    · rw [intoWord_of_ne ht, h.others t ht]
      exact Limits.comp_zero

/-- **A retract of one ladder** is a retract of the sum of all. -/
theorem isRetractAt_word {P : KLRAlgebra Q ν} (hP : IsDrawnAs a hR y y P m)
    (hP' : P * wordIdem Q ν y.1 = P) {u v : FoamCell k}
    (hu : u ∈ foamCells k n (thinLabels L R a) (thinWord n L y.1 a) W.word)
    (hv : v ∈ foamCells k n (thinLabels L R a) W.word (thinWord n L y.1 a))
    (hvu : FoamEq k n (thinLabels L R a) W.word W.word (v * u) 1)
    (huv : FoamEq k n (thinLabels L R a) (thinWord n L y.1 a) (thinWord n L y.1 a) (u * v) m) :
    IsRetractAt (thinModel a hR ν).action
      (intoWord a hR y (W := W) (WebsFrom.hom v hv))
      (fromWord a hR y (W := W) (WebsFrom.hom u hu)) P := by
  classical
  constructor
  · funext i j
    refine (Mat_.comp_apply _ _ i j).trans ((Finset.sum_eq_single y (fun s _ hs => ?_)
      fun hy => absurd (Finset.mem_univ y) hy).trans ?_)
    · rw [intoWord_of_ne hs]
      exact Limits.zero_comp
    · rw [intoWord_self, fromWord_self]
      refine ((WebsFrom.hom_comp_hom hv hu).trans
        ((WebsFrom.hom_eq_hom_iff (hm' := one_mem_cells _ _)).2 hvu)).trans ?_
      exact (Mat_.id_apply_self _ i).symm
  · funext s t
    refine (Mat_.comp_apply _ _ s t).trans (((Fintype.sum_subsingleton _ PUnit.unit)).trans ?_)
    by_cases hs : s = y
    · subst hs
      erw [fromWord_self]
      by_cases ht : t = s
      · subst ht
        erw [intoWord_self, hP.entry]
        exact WebsFrom.hom_eq_hom_iff.2 huv
      · erw [intoWord_of_ne ht, hP.others t ht]
        exact Limits.comp_zero
    · erw [fromWord_of_ne hs]
      refine Limits.zero_comp.trans ?_
      rw [HalfModel.action_apply]
      refine ((congrArg _ (homKLR_injective s.2 t.2 ?_)).trans (map_zero _)).symm
      rw [homKLR_cornerArrow, map_zero, ← hP', mul_assoc, mul_assoc,
        wordIdem_mul_wordIdem_of_ne fun e => hs (Subtype.ext e.symm), mul_zero, mul_zero]

/-- **A lift from an equation of foams.** -/
theorem lifts_word (h : IsDrawnAs a hR y z r m) {vA vB g : FoamCell k}
    (hA : vA ∈ foamCells k n (thinLabels L R a) W.word (thinWord n L y.1 a))
    (hB : vB ∈ foamCells k n (thinLabels L R a) W'.word (thinWord n L z.1 a))
    (hg : g ∈ foamCells k n (thinLabels L R a) W.word W'.word)
    (e : FoamEq k n (thinLabels L R a) W.word (thinWord n L z.1 a) (vA * m) (g * vB)) :
    Lifts (thinModel a hR ν).action (intoWord a hR y (W := W) (WebsFrom.hom vA hA))
      (intoWord a hR z (W := W') (WebsFrom.hom vB hB)) r
      ((Mat_.embedding (WebsFrom k n (thinLabels L R a))).map (WebsFrom.hom g hg)) := by
  classical
  rw [Lifts, intoWord_comp_action h]
  funext i t
  refine Eq.trans ?_ ((Mat_.comp_apply _ _ i t).trans (Finset.sum_eq_single PUnit.unit
    (fun b _ hb => absurd (Subsingleton.elim (α := PUnit) b _) hb)
    fun h => absurd (Finset.mem_univ _) h)).symm
  by_cases ht : t = z
  · subst ht
    erw [intoWord_self, intoWord_self]
    exact WebsFrom.hom_eq_hom_iff.2 e
  · erw [intoWord_of_ne ht, intoWord_of_ne ht]
    exact Limits.comp_zero.symm

end Words

end FoamCat
