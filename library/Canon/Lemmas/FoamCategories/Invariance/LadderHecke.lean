/-
The nilHecke relations on a ladder of rungs of one colour.
-/
import Canon.Lemmas.FoamCategories.Invariance.DiagramHom
import Canon.Lemmas.FoamCategories.Invariance.GlExtremal
import Canon.Lemmas.FoamCategories.Invariance.LadderLong
import Canon.Lemmas.FoamCategories.Rickard.BlockNilHecke

/-!
# The foams of a block of upward strands

At a weight from which a block of `r` letters `E_i` leads through bounded weights, the ladder of
the block is the ladder of `r` rungs, and the foams of its dots and crossings are the dots and
crossings of the rungs.

* `FoamCat.rungWord_replicate_of_cut`: the ladder of the block.
* `FoamCat.diagramFoam_blockDot`, `FoamCat.diagramFoam_blockCross`: its dots and crossings.
* `FoamCat.RespectsRelations.isNilHecke_ladder`: they satisfy the relations of the nilHecke ring.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ} {i : Fin (m - 1)} {L R : List ℕ} {A : ℕ}

/-- A block of letters `E_i` that stays between `0` and `n` at its node passes through bounded
weights, and its ladder is the ladder of as many rungs. -/
theorem rungWord_replicate_of_cut (hi : L.length = i) : ∀ {r f : ℕ} {lam : Fin m → ℤ},
    IsBounded n lam → labels lam = L ++ A :: (r + f) :: R → A + r ≤ n →
    WordBounded n (List.replicate r (1, i)) lam ∧
      IsBounded n (wordAct (act (glRoot m)) (List.replicate r (1, i)) lam) ∧
      labels (wordAct (act (glRoot m)) (List.replicate r (1, i)) lam) =
        L ++ (A + r) :: f :: R ∧
      rungWord n (List.replicate r (1, i)) lam = ladder L A r f
  | 0, f, lam, h, hd, _ => by simpa [Translation.Good, rungWord, ladder, h] using hd
  | r + 1, f, lam, h, hd, hA => by
    obtain ⟨hw, hb, hl, hr⟩ := rungWord_replicate_of_cut hi (r := r) (f := 1 + f) h
      (by rw [hd, Nat.add_assoc]) (by omega)
    obtain ⟨-, ha, hf, -⟩ := toNat_of_cut hi hl
    have hb' : IsBounded n (act (glRoot m) (1, i)
        (wordAct (act (glRoot m)) (List.replicate r (1, i)) lam)) := fun t => by
      have hr' : (rightUpright i : Fin m) = ⟨i + 1, by omega⟩ := rfl
      have e₁ := hb t
      have e₂ := hb (leftUpright i)
      have e₃ := hb (rightUpright i)
      rw [show ∀ μ : Fin m → ℤ, act (glRoot m) (1, i) μ t = μ t + signedRoot 1 i t from
        fun _ => rfl, signedRoot_apply]
      split_ifs with h₁ h₂
      · rw [show t = leftUpright i from Fin.ext h₁] at e₁ ⊢
        simp only [Units.val_one]
        omega
      · rw [show t = rightUpright i from Fin.ext h₂] at e₁ ⊢
        simp only [Units.val_one]
        omega
      · simpa using e₁
    obtain ⟨e, hl'⟩ := rungWord_of_cut hi (b := f) (by rw [hl, Nat.add_comm 1 f]) hb hb'
    rw [rungWord, rungWord, wordAct_nil, List.append_nil] at e
    refine ⟨⟨hw, hb'⟩, hb', ?_, ?_⟩
    · rw [List.replicate_succ, wordAct_cons, hl', Nat.add_assoc]
    · rw [List.replicate_succ, rungWord, hr, e, ladder]

/-- A layer with one more letter on the left. -/
theorem diagramFoam_gen_cons (l : Letter (Fin (m - 1))) (u v : List (Letter (Fin (m - 1))))
    (g : (Fin m → ℤ) → Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
    {lam : Fin m → ℤ} {x y : List (Letter (Fin (m - 1)))} (hlam : IsBounded n lam)
    (h : gen k (glRoot m) lam u g v ∈ glCells k lam x y) :
    diagramFoam n k lam (gen k (glRoot m) lam (l :: u) g v) =
      whisk k (rungWord n [l] (wordAct (act (glRoot m)) x lam)) []
        (diagramFoam n k lam (gen k (glRoot m) lam u g v)) := by
  have e : gen k (glRoot m) lam (l :: u) g v = whisk k [l] [] (gen k (glRoot m) lam u g v) := by
    simp [gen, whisk_ι]
  rw [e, diagramFoam_whisk (q := []) (x := x) (y := y) hlam h, List.append_nil]
  rfl

/-- The foam of a dot on a block. -/
theorem diagramFoam_blockDot (hi : L.length = i) : ∀ {r f j : ℕ} {lam : Fin m → ℤ},
    IsBounded n lam → labels lam = L ++ A :: (r + f) :: R → A + r ≤ n → j < r →
    diagramFoam n k lam (strandDot k (glRoot m) lam 1 i (List.replicate j (1, i))
      (List.replicate (r - 1 - j) (1, i))) = ladderDot k L A R r f j
  | r + 1, f, 0, lam, h, hd, hA, _ => by
    obtain ⟨hw, hb, hl, hr⟩ := rungWord_replicate_of_cut hi (r := r) (f := 1 + f) h
      (by rw [hd, Nat.add_assoc]) (by omega)
    obtain ⟨hw', -, -, -⟩ := rungWord_replicate_of_cut hi (r := r + 1) (f := f) h hd hA
    rw [List.replicate_succ] at hw'
    simp only [strandDot, if_true, gen, Nat.add_sub_cancel, Nat.sub_zero, List.replicate_zero,
      wordAct_cons]
    rw [diagramFoam_ι, if_pos ⟨by simpa [Gen.dot, Gen.dom] using hw',
      by simpa [Gen.dot, Gen.cod] using hw'⟩, hr, ladderDot, topDot]
    refine congrArg _ ?_
    exact dotImage_of_cut k hi (by rw [hl, Nat.add_comm 1 f])
  | r + 1, f, j + 1, lam, h, hd, hA, hj => by
    obtain ⟨hw, hb, hl, -⟩ := rungWord_replicate_of_cut hi (r := r) (f := 1 + f) h
      (by rw [hd, Nat.add_assoc]) (by omega)
    obtain ⟨hw', hb', -, -⟩ := rungWord_replicate_of_cut hi (r := r + 1) (f := f) h hd hA
    have ih := diagramFoam_blockDot hi (r := r) (f := 1 + f) (j := j) h
      (by rw [hd, Nat.add_assoc]) (by omega) (by omega)
    have hm := strandDot_block_mem (k := k) (α := glRoot m) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) lam 1 i ([] : List _) [] j (r - 1 - j)
    rw [show j + 1 + (r - 1 - j) = r by omega] at hm
    simp only [strandDot, if_true, List.nil_append, List.append_nil] at hm ih ⊢
    rw [List.replicate_succ, show r + 1 - 1 - (j + 1) = r - 1 - j by omega,
      diagramFoam_gen_cons _ _ _ _ h hm, ih, ladderDot]
    rw [(rungWord_of_cut hi (b := f) (by rw [hl, Nat.add_comm 1 f]) hb hb').1]

/-- The foam of a crossing on a block. -/
theorem diagramFoam_blockCross (hi : L.length = i) : ∀ {r f j : ℕ} {lam : Fin m → ℤ},
    IsBounded n lam → labels lam = L ++ A :: (r + f) :: R → A + r ≤ n → j + 1 < r →
    diagramFoam n k lam (strandCross k (glRoot m) lam 1 i (List.replicate j (1, i))
      (List.replicate (r - 2 - j) (1, i))) = ladderCross k L A R r f j
  | r + 2, f, 0, lam, h, hd, hA, _ => by
    obtain ⟨hw, hb, hl, hr⟩ := rungWord_replicate_of_cut hi (r := r) (f := 1 + (1 + f)) h
      (by rw [hd, show r + 2 + f = r + (1 + (1 + f)) by omega]) (by omega)
    obtain ⟨hw', -, -, -⟩ := rungWord_replicate_of_cut hi (r := r + 2) (f := f) h hd hA
    rw [List.replicate_succ, List.replicate_succ] at hw'
    simp only [strandCross, if_true, gen, Nat.add_sub_cancel, Nat.sub_zero, List.replicate_zero,
      wordAct_cons]
    rw [diagramFoam_ι, if_pos ⟨by simpa [Gen.cross, Gen.dom] using hw',
      by simpa [Gen.cross, Gen.cod] using hw'⟩, hr, ladderCross, topCross]
    refine congrArg _ ?_
    rw [← crossSameFoam_eq]
    exact crossFoam_same_of_cut k hi (by rw [hl, show 1 + (1 + f) = f + 2 by omega])
  | r + 1, f, j + 1, lam, h, hd, hA, hj => by
    obtain ⟨hw, hb, hl, -⟩ := rungWord_replicate_of_cut hi (r := r) (f := 1 + f) h
      (by rw [hd, Nat.add_assoc]) (by omega)
    obtain ⟨hw', hb', -, -⟩ := rungWord_replicate_of_cut hi (r := r + 1) (f := f) h hd hA
    have ih := diagramFoam_blockCross hi (r := r) (f := 1 + f) (j := j) h
      (by rw [hd, Nat.add_assoc]) (by omega) (by omega)
    have hm := strandCross_block_mem (k := k) (α := glRoot m) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) lam 1 i ([] : List _) [] j (r - 2 - j)
    rw [show j + 2 + (r - 2 - j) = r by omega] at hm
    simp only [strandCross, if_true, List.nil_append, List.append_nil] at hm ih ⊢
    rw [List.replicate_succ, show r + 1 - 2 - (j + 1) = r - 2 - j by omega,
      diagramFoam_gen_cons _ _ _ _ h hm, ih, ladderCross]
    rw [(rungWord_of_cut hi (b := f) (by rw [hl, Nat.add_comm 1 f]) hb hb').1]

/-- Relations of the nilHecke ring between classes of foams only depend on the word. -/
theorem isNilHecke_of_word_eq {o : Option (List ℕ)} {x y : WebsFrom k n o}
    (e : x.word = y.word) {r : ℕ} {X U : ℕ → End x} {X' U' : ℕ → End y} {p q : ℕ → FoamCell k}
    (hX : ∀ j, j < r → ∃ hp hp', X j = WebsFrom.hom (p j) hp ∧ X' j = WebsFrom.hom (p j) hp')
    (hU : ∀ j, j + 1 < r → ∃ hq hq', U j = WebsFrom.hom (q j) hq ∧ U' j = WebsFrom.hom (q j) hq')
    (h : KLRAlgebra.IsNilHecke X U r) : KLRAlgebra.IsNilHecke X' U' r := by
  obtain ⟨a⟩ := x
  obtain ⟨b⟩ := y
  obtain rfl : a = b := e
  refine KacMoody.isNilHecke_congr h (fun j hj => ?_) fun j hj => ?_
  · obtain ⟨_, _, e₁, e₂⟩ := hX j hj
    exact e₁.trans e₂.symm
  · obtain ⟨_, _, e₁, e₂⟩ := hU j hj
    exact e₁.trans e₂.symm

variable {lam : Fin m → ℤ} {r f : ℕ}

/-- The sequence under the ladder of a block. -/
theorem weightLabels_of_cut (h : IsBounded n lam) (hd : labels lam = L ++ A :: (r + f) :: R) :
    weightLabels n lam = ladderLabels L A r f R := by
  rw [weightLabels, if_pos h, hd, ladderLabels]
  simp

/-- **The dots and crossings of a ladder satisfy the relations of the nilHecke ring.** -/
theorem RespectsRelations.isNilHecke_ladder (hR : RespectsRelations k n m) (hi : L.length = i)
    (h : IsBounded n lam) (hd : labels lam = L ++ A :: (r + f) :: R) (hA : A + r ≤ n) :
    KLRAlgebra.IsNilHecke
      (ladderDotEnd k (weightLabels n lam) L A R r f hA (weightLabels_of_cut h hd))
      (ladderCrossEnd k (weightLabels n lam) L A R r f hA (weightLabels_of_cut h hd)) r := by
  obtain ⟨-, -, -, hr⟩ := rungWord_replicate_of_cut hi h hd hA
  let F : (PresentedBicategory.mk lam : GlPresented k m) ⟶
      PresentedBicategory.mk (wordAct (act (glRoot m)) (List.replicate r (1, i)) lam) :=
    homMk (List.replicate r (1, i)) rfl
  have hF : F.1 = [] ++ List.replicate r (1, i) ++ [] := by simp [F]
  have hN := isNilHecke_block (glQ k m) (fun _ _ _ => Set.subset_union_left) F 1 i [] [] r
    (glQ_self k i) hF
  refine isNilHecke_of_word_eq (x := glLadder (k := k) n F) (by exact hr)
    (p := ladderDot k L A R r f) (q := ladderCross k L A R r f) (fun j hj => ?_) (fun j hj => ?_)
    (isNilHecke_map hN (hR.endFoam F) (map_one _) (map_zero _) (map_add _) (map_mul _))
  · have hm := strandDot_mem_of_eq F 1 i [] [] r hF hj
    have e := diagramFoam_blockDot (k := k) hi h hd hA hj
    simp only [List.nil_append, List.append_nil] at hm
    refine ⟨e ▸ diagramFoam_mem hm, _, ?_, rfl⟩
    simp only [blockDot, List.nil_append, List.append_nil, hR.endFoam_toEnd hm]
    exact WebsFrom.hom_congr e
  · have hm := strandCross_mem_of_eq F 1 i [] [] r hF hj
    have e := diagramFoam_blockCross (k := k) hi h hd hA hj
    simp only [List.nil_append, List.append_nil] at hm
    refine ⟨e ▸ diagramFoam_mem hm, _, ?_, rfl⟩
    simp only [blockNilCross, blockCross, if_true, List.nil_append, List.append_nil,
      hR.endFoam_toEnd hm]
    exact WebsFrom.hom_congr e

end FoamCat
