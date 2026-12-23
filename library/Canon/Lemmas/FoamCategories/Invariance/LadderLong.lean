/-
The longest word of a ladder factors through the thick rung.
-/
import Canon.Lemmas.FoamCategories.Bending.ThickRung
import Canon.Lemmas.FoamCategories.Bending.WebCategory
import Canon.Lemmas.FoamCategories.Invariance.MergeProjector
import Canon.Lemmas.KLR.NilHeckePoints
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The longest word of a ladder

If the dots and crossings on a ladder of rungs of label `1` and on the ladders of its lower
rungs satisfy the relations of the nilHecke ring, then the longest word of the ladder factors
through merging into the thick rung.

* `FoamCat.WebsFrom.under`: writing a word on top, as a functor.
* `FoamCat.ladderDot`: the dot on a rung of a ladder.
* `FoamCat.exists_ladderLong_eq_merge_comp`: the factorisation.
-/

universe u

open CategoryTheory PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {o : Option (List ℕ)}

namespace WebsFrom

variable {x y : WebsFrom k n o}

/-- The classes of equal foams are equal. -/
theorem hom_congr {m m' : FoamCell k} {hm : m ∈ foamCells k n o x.word y.word}
    {hm' : m' ∈ foamCells k n o x.word y.word} (h : m = m') : hom m hm = hom m' hm' :=
  Hom₂.mk_congr h

/-- A power of the class of a foam is the class of the power. -/
theorem hom_pow {m : FoamCell k} (hm : m ∈ foamCells k n o x.word x.word) :
    ∀ j : ℕ, (End.of (hom m hm) ^ j : End x) = hom (m ^ j) (pow_mem_cells hm j)
  | 0 => by
    rw [pow_zero]
    exact hom_congr (pow_zero m).symm
  | j + 1 => by
    rw [pow_succ, hom_pow hm j, End.mul_def]
    exact hom_congr (pow_succ' m j).symm

/-- A sum of classes is the class of the sum. -/
theorem sum_hom {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → FoamCell k}
    (hf : ∀ i, f i ∈ foamCells k n o x.word y.word) :
    ∑ i ∈ s, hom (f i) (hf i) = hom (∑ i ∈ s, f i) (Submodule.sum_mem _ fun i _ => hf i) := by
  induction s using Finset.induction_on with
  | empty => exact rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]
    exact hom_congr (Finset.sum_insert ha).symm

variable (o) in
/-- Writing the word `u` on top of every word. -/
@[simps obj]
noncomputable def under (u : List WebStep) : WebsFrom k n o ⥤ WebsFrom k n o where
  obj x := ⟨u ++ x.word⟩
  map {x y} f := hom (PresentedBicategory.whisk k u [] (exists_hom f).choose)
    (whisk_mem u [] (exists_hom f).choose_spec.choose (wordAct_nil o) (by simp) (by simp))
  map_id x := hom_eq_hom_iff.2 <| by
    refine (FoamEq.whisk u [] (hom_eq_hom_iff.1 (exists_hom (𝟙 x)).choose_spec.choose_spec.symm)
      (wordAct_nil o) (by simp) (by simp)).trans (.of_eq (map_one _))
  map_comp {x y z} f g := hom_eq_hom_iff.2 <| by
    obtain ⟨a, ha, rfl⟩ := exists_hom f
    obtain ⟨b, hb, rfl⟩ := exists_hom g
    have e₁ := FoamEq.whisk u [] (hom_eq_hom_iff.1
      (exists_hom (hom a ha ≫ hom b hb)).choose_spec.choose_spec.symm)
      (wordAct_nil o) (X := u ++ x.word) (Y := u ++ z.word) (by simp) (by simp)
    have e₂ := FoamEq.whisk u [] (hom_eq_hom_iff.1 (exists_hom (hom a ha)).choose_spec.choose_spec)
      (wordAct_nil o) (X := u ++ x.word) (Y := u ++ y.word) (by simp) (by simp)
    have e₃ := FoamEq.whisk u [] (hom_eq_hom_iff.1 (exists_hom (hom b hb)).choose_spec.choose_spec)
      (wordAct_nil o) (X := u ++ y.word) (Y := u ++ z.word) (by simp) (by simp)
    exact e₁.trans ((FoamEq.of_eq (map_mul _ a b)).trans (e₂.mul
      (whisk_mem u [] ha (wordAct_nil o) (by simp) (by simp)) e₃
      (whisk_mem u [] hb (wordAct_nil o) (by simp) (by simp))))

/-- Writing a word on top of the class of a foam. -/
theorem under_map (u : List WebStep) {m : FoamCell k}
    (hm : m ∈ foamCells k n o x.word y.word) :
    (under o u).map (hom m hm) = hom (x := (under o u).obj x) (y := (under o u).obj y)
      (PresentedBicategory.whisk k u [] m)
      (whisk_mem u [] hm (wordAct_nil o) (by simp) (by simp)) :=
  hom_eq_hom_iff.2 <| FoamEq.whisk u [] (hom_eq_hom_iff.1
    (exists_hom (hom m hm)).choose_spec.choose_spec.symm) (wordAct_nil o) (by simp)
      (by simp)

instance (u : List WebStep) : (under (k := k) (n := n) o u).Additive where
  map_add {x y} {f g} := by
    obtain ⟨a, ha, rfl⟩ := exists_hom f
    obtain ⟨b, hb, rfl⟩ := exists_hom g
    change (under o u).map (hom (a + b) (add_mem ha hb)) = _
    rw [under_map, under_map, under_map]
    exact hom_congr (map_add _ a b)

end WebsFrom

variable (k) in
/-- The dot on the rung in the place `j` from the top of a ladder. -/
noncomputable def ladderDot (L : List ℕ) (A : ℕ) (R : List ℕ) : ℕ → ℕ → ℕ → FoamCell k
  | r + 1, f, 0 => topDot k L A R r f
  | r + 1, f, j + 1 => whisk k (eRung L (A + r) f 1) [] (ladderDot L A R r (1 + f) j)
  | 0, _, _ => 0

variable {L : List ℕ} {A : ℕ} {R : List ℕ}

/-- The dots on a ladder are foams. -/
theorem ladderDot_mem : ∀ {r f j : ℕ}, A + r ≤ n →
    ladderDot k L A R r f j ∈ foamCells k n (ladderLabels L A r f R) (ladder L A r f)
      (ladder L A r f)
  | r + 1, f, 0, hA => by rw [ladderDot]; exact topDot_mem (by omega)
  | r + 1, f, j + 1, hA => by
    rw [ladderDot, ladder]
    exact under_top_mem (ladderDot_mem (by omega))
  | 0, _, _, _ => by rw [ladderDot]; simp

variable (k L A R o) in
/-- The dots of a ladder in the ring of its endomorphisms. -/
noncomputable def ladderDotEnd (r f : ℕ) (hA : A + r ≤ n) (ho : o = ladderLabels L A r f R)
    (j : ℕ) : End (⟨ladder L A r f⟩ : WebsFrom k n o) :=
  WebsFrom.hom (ladderDot k L A R r f j) (ho ▸ ladderDot_mem hA)

variable (k L A R o) in
/-- The crossings of a ladder in the ring of its endomorphisms. -/
noncomputable def ladderCrossEnd (r f : ℕ) (hA : A + r ≤ n) (ho : o = ladderLabels L A r f R)
    (j : ℕ) : End (⟨ladder L A r f⟩ : WebsFrom k n o) :=
  WebsFrom.hom (ladderCross k L A R r f j) (ho ▸ ladderCross_mem hA)

variable {r f : ℕ}

/-- The lower rungs of a ladder carry the crossings that follow the topmost one. -/
theorem ladderCrossEnd_succ (hA : A + (r + 1) ≤ n) (ho : o = ladderLabels L A (r + 1) f R)
    (j : ℕ) :
    ladderCrossEnd k o L A R (r + 1) f hA ho (j + 1) =
      (WebsFrom.under o (eRung L (A + r) f 1)).map
        (ladderCrossEnd k o L A R r (1 + f) (by omega) (ho.trans (ladderLabels_succ r f)) j) := by
  rw [ladderCrossEnd, ladderCrossEnd, WebsFrom.under_map]
  exact WebsFrom.hom_congr (by rw [ladderCross])

/-- **The longest word of a ladder factors through merging.** -/
theorem exists_ladderLong_eq_merge_comp : ∀ {r f : ℕ} (hA : A + r ≤ n) (hf : r + f ≤ n)
    (ho : o = ladderLabels L A r f R),
    (∀ r' f' (h : A + r' ≤ n) (h' : o = ladderLabels L A r' f' R), r' + f' = r + f →
      KLRAlgebra.IsNilHecke (ladderDotEnd k o L A R r' f' h h')
        (ladderCrossEnd k o L A R r' f' h h') r') →
    ∃ S : (⟨eRung L A f r⟩ : WebsFrom k n o) ⟶ ⟨ladder L A r f⟩,
      (KLRAlgebra.nilLong (ladderCrossEnd k o L A R r f hA ho) r :
          End (⟨ladder L A r f⟩ : WebsFrom k n o)) =
        WebsFrom.hom (thickMerge k L A R r f) (ho ▸ thickMerge_mem hA hf) ≫ S
  | 0, f, hA, hf, ho, _ =>
    ⟨WebsFrom.hom 1 (by simpa [ladder, eRung_zero] using one_mem_cells o _),
      (WebsFrom.hom_congr (by simp [thickMerge]) : _)⟩
  | 1, f, hA, hf, ho, _ =>
    ⟨WebsFrom.hom 1 (by simpa [ladder] using one_mem_cells o _), by
      rw [show KLRAlgebra.nilLong (ladderCrossEnd k o L A R 1 f hA ho) 1 = 1 by
        simp [KLRAlgebra.nilLong, KLRAlgebra.nilCyc]]
      exact WebsFrom.hom_congr (by simp [thickMerge])⟩
  | r + 2, f, hA, hf, ho, hH => by
    have ho' : o = ladderLabels L A (r + 1) (1 + f) R := ho.trans (ladderLabels_succ _ f)
    obtain ⟨S', hS'⟩ := exists_ladderLong_eq_merge_comp (r := r + 1) (f := 1 + f) (by omega)
      (by omega) ho' fun r' f' h h' e => hH r' f' h h' (by omega)
    obtain ⟨Z, -, hZ, hsum⟩ := twoRungs_eq_sum (k := k) (n := n) (L := L) (A := A) (r := r + 1)
      (f := f) (R := R) (by omega) hf
    have hlab : ladderLabels L A (r + 2) f R =
        some (eraseZeros (L ++ [A, r + 1 + (1 + f)] ++ R)) := by rw [ladderLabels_succ]; rfl
    rw [← hlab, ← ho] at hZ hsum
    have hm : rungsMerge k L A (r + 1) 1 f R ∈ foamCells k n o
        (eRung L (A + (r + 1)) f 1 ++ eRung L A (1 + f) (r + 1)) (eRung L A f (r + 2)) := by
      rw [ho, show ladderLabels L A (r + 2) f R =
        some (eraseZeros (L ++ [A, r + 1 + 1 + f] ++ R)) from rfl]
      exact rungsMerge_mem (by omega) hf
    have hd : rungDot k L A (r + 1) f R ∈ foamCells k n o
        (eRung L (A + (r + 1)) f 1 ++ eRung L A (1 + f) (r + 1))
        (eRung L (A + (r + 1)) f 1 ++ eRung L A (1 + f) (r + 1)) := by
      rw [ho, hlab]
      exact rungDot_mem (by omega)
    let P : WebsFrom k n o := ⟨eRung L A f (r + 2)⟩
    let Q : WebsFrom k n o := ⟨eRung L (A + (r + 1)) f 1 ++ eRung L A (1 + f) (r + 1)⟩
    let T : WebsFrom k n o := ⟨ladder L A (r + 2) f⟩
    let F := WebsFrom.under (k := k) (n := n) o (eRung L (A + (r + 1)) f 1)
    let w : T ⟶ Q := F.map (WebsFrom.hom (thickMerge k L A R (r + 1) (1 + f))
      (ho' ▸ thickMerge_mem (by omega) (by omega)))
    let m : Q ⟶ P := WebsFrom.hom (rungsMerge k L A (r + 1) 1 f R) hm
    let d : End Q := WebsFrom.hom (rungDot k L A (r + 1) f R) hd
    refine exists_nilLong_eq_merge_comp (X := ladderDotEnd k o L A R (r + 2) f hA ho)
      (M := WebsFrom.hom (thickMerge k L A R (r + 2) f) (ho ▸ thickMerge_mem hA hf))
      (N := WebsFrom.hom (thickSplit k L A R (r + 2) f * ladderStair k L A R (r + 2) f)
        (ho ▸ mul_mem_cells (thickSplit_mem hA hf) (ladderStair_mem hA)))
      (hH _ f hA ho rfl) ?_ ?_ (w := w) (m := m) ?_ (d := d) ?_
      (Z := fun j => WebsFrom.hom (x := P) (y := Q) (Z j) (hZ j)) ?_ (y := F.map S') ?_
    · rw [WebsFrom.hom_comp_hom, WebsFrom.id_eq_hom, WebsFrom.hom_eq_hom_iff]
      subst ho
      exact thickSplit_mul_stair_mul_thickMerge hA hf
    · intro a _
      rw [ladderCrossEnd, WebsFrom.hom_comp_hom, WebsFrom.hom_eq_zero_iff]
      subst ho
      exact ladderCross_mul_thickMerge hA hf
    · simp only [w, m, F, WebsFrom.under_map]
      exact WebsFrom.hom_congr (by rw [thickMerge])
    · simp only [w, d, F, WebsFrom.under_map]
      refine WebsFrom.hom_eq_hom_iff.2 ?_
      have e := FoamEq.top_exchange (r := r + 1) (f := f)
        (p := dotFoam k L (A + (r + 1)) f R) (by rw [Nat.add_comm 1 f]; exact dotFoam_mem L _ f R)
        (thickMerge_mem (k := k) (n := n) (L := L) (A := A) (R := R) (r := r + 1) (f := 1 + f)
          (by omega) (by omega)) (wordAct_ladder (by omega))
      rw [← ho] at e
      simpa [ladder, ladderDot, topDot, rungDot_eq] using e
    · simp only [d, m, WebsFrom.hom_pow, WebsFrom.hom_comp_hom]
      rw [WebsFrom.sum_hom]
      refine WebsFrom.hom_eq_hom_iff.2 (hsum.trans (.of_eq ?_))
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _)
    · simp only [ladderCrossEnd_succ hA ho]
      refine Eq.trans ?_ ((congrArg (fun g => F.map g) hS').trans (F.map_comp _ _))
      exact (KLRAlgebra.map_nilLong ({ Functor.mapEnd _ F with
        map_zero' := F.map_zero _ _
        map_add' := fun _ _ => F.map_add } : End _ →+* End _) _ _).symm

end FoamCat
