/-
The map of a first Reidemeister move at a standard curl.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.CurlMove
import Canon.Lemmas.FoamCategories.Reidemeister.CurlPieceDiscs
import Canon.Lemmas.FoamCategories.Lasagna.SphereValue

/-!
# The first Reidemeister move at a standard curl

The pieces of a standard curl give the map of a first Reidemeister move for a curl of either sign:
a cup or cap beside the strip over the strand one way, the decorated one the other way.

* `FoamCat.StandardCurl.ofFn_dottedTerms`: the dotted pieces are the decorated plain one.
* `FoamCat.StandardCurl.hasFirstEntries_of_loopPieces`, `FoamCat.StandardCurl.hasFirstEntries`:
  **they are the entries of a first move.**
* `FoamCat.StandardCurl.exists_isReidemeisterMap_curl`: the maps exist.
-/

open GlFoam

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Rows of a triangle written one after the other. -/
theorem ofFn_rows {α : Type*} (n : ℕ) (f : ℕ → ℕ → α) : ∀ m,
    (List.ofFn fun j : Fin (∑ i : Fin m, (n - (i : ℕ))) =>
        f (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2) =
      (List.range m).flatMap fun i => (List.range (n - i)).map (f i)
  | 0 => by simp
  | m + 1 => by
    have e : ∑ i : Fin (m + 1), (n - (i : ℕ)) = ∑ i : Fin m, (n - (i : ℕ)) + (n - m) :=
      Fin.sum_univ_castSucc _
    rw [List.range_succ, List.flatMap_append, ← ofFn_rows n f m, List.ofFn_congr e,
      List.flatMap_singleton, show (List.range (n - m)).map (f m) = List.ofFn fun k : Fin (n - m) =>
        f m k from List.ext_getElem (by simp) (by simp), ← List.ofFn_fin_append]
    refine congrArg List.ofFn (funext fun j => Fin.addCases (fun j => ?_) (fun k => ?_) j)
    · obtain ⟨a, rfl⟩ := finSigmaFinEquiv.surjective j
      have h : finSigmaFinEquiv.symm (Fin.cast e.symm (Fin.castAdd _ (finSigmaFinEquiv a))) =
          (⟨a.1.castSucc, a.2⟩ : (i : Fin (m + 1)) × Fin (n - (i : ℕ))) := by
        rw [Equiv.symm_apply_eq]
        ext
        rw [Fin.val_cast, Fin.val_castAdd, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
        rfl
      rw [Fin.append_left, h, Equiv.symm_apply_apply]
      rfl
    · have h : finSigmaFinEquiv.symm (Fin.cast e.symm (Fin.natAdd _ k)) =
          (⟨Fin.last m, k⟩ : (i : Fin (m + 1)) × Fin (n - (i : ℕ))) := by
        rw [Equiv.symm_apply_eq]
        ext
        rw [Fin.val_cast, Fin.val_natAdd, finSigmaFinEquiv_apply]
        rfl
      rw [Fin.append_right, h]
      rfl

namespace StandardCurl

variable {N : ℕ}

/-- The dots of the piece of a loop, circle first. -/
theorem curlDots_eq (i j : ℕ) (z : ℝ) : curlDots i j z =
    List.replicate i ((centre, (1 / 2 : ℝ)), 1) ++ List.replicate j ((strandDot, z), 1) := by
  rw [curlDots, List.ofFn_fin_append, List.ofFn_const, List.ofFn_const]

/-- **The dotted pieces of a loop are its plain piece decorated.** -/
theorem ofFn_dottedTerms {T : SymPoly N ℤ → ℕ → ℕ → LocalTerm N} {z : ℝ}
    (hT : ∀ a i j, T a i j = ((a, (T 1 0 0).pieces, curlDots i j z) : LocalTerm N)) :
    List.ofFn (dottedTerms T) = decorated (fun i k => -GlFoam.CurlMaps.rootSym N (i + 1 + k))
      (T 1 0 0) (strandDot, z) (centre, 1 / 2) := by
  refine (ofFn_rows N (fun i k => T (-GlFoam.CurlMaps.rootSym N (i + 1 + k)) i k) N).trans ?_
  refine congrArg (List.flatMap · _) (funext fun i =>
    congrArg (List.map · _) (funext fun k => (hT _ _ _).trans ?_))
  rw [curlDots_eq]

/-- **The pieces of a loop are the entries of a first move**: a cup and a cap whose points are the
strip over the strand and a bowl, one of them plain and the other dotted. -/
theorem hasFirstEntries_of_loopPieces {S' : DrawnDiagram} (pos : Bool)
    (hsign : ∀ c : Fin S'.numCrossings, S'.IsPositive c ↔ pos = true)
    {cup cap : SymPoly N ℤ → ℕ → ℕ → LocalTerm N}
    (hcup : ∀ a i j, cup a i j = ((a, (cup 1 0 0).pieces, curlDots i j (3 / 4)) : LocalTerm N))
    (hcap : ∀ a i j, cap a i j = ((a, (cap 1 0 0).pieces, curlDots i j (1 / 4)) : LocalTerm N))
    (scup : (cup 1 0 0).support = strandLine ×ˢ Set.Icc (0 : ℝ) 1 ∪ bowl 1)
    (scap : (cap 1 0 0).support = strandLine ×ˢ Set.Icc (0 : ℝ) 1 ∪ bowl (-1))
    {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (htf : tf 0 0 = bif pos then List.ofFn (plainTerms cup) else List.ofFn (dottedTerms cup))
    (htg : tg 0 0 = bif pos then List.ofFn (dottedTerms cap) else List.ofFn (plainTerms cap))
    (hthick : ∀ s, s 0 ≠ 0 → tf 0 s = [] ∧ tg s 0 = []) :
    HasFirstEntries S' 0 tf tg := by
  have nodots : ∀ z, curlDots 0 0 z = [] := fun z => curlDots_eq 0 0 z
  have dcup := isSheetBeside_of_support (h := 0) (congrArg LocalTerm.coeff (hcup 1 0 0))
    ((congrArg LocalTerm.dots (hcup 1 0 0)).trans (nodots (3 / 4))) (one_mul 1) (by norm_num) scup
  have dcap := isSheetBeside_of_support (h := 1) (congrArg LocalTerm.coeff (hcap 1 0 0))
    ((congrArg LocalTerm.dots (hcap 1 0 0)).trans (nodots (1 / 4))) (σ := -1) (by norm_num)
    (by norm_num) scap
  have onStrand : ∀ z ∈ Set.Icc (0 : ℝ) 1, (strandDot, z) ∈ strandLine ×ˢ Set.Icc (0 : ℝ) 1 :=
    fun z hz => ⟨strandDot_mem_strandLine, hz⟩
  have onBowl : ∀ σ, (centre, (1 / 2 : ℝ)) ∈ bowl σ := fun σ =>
    .inr ⟨by simp [plate, loopGauge], rfl⟩
  have neck := Supplements.isNeckCutting_neg_rootSym N
  refine ⟨fun c _ => ?_, hthick⟩
  rw [hsign c, htf, htg]
  cases pos
  · refine ⟨fun h => absurd h (by simp), fun _ => ⟨⟨_, _, _, _, neck, dcup, _, onStrand (3 / 4) ?_,
      _, onBowl 1, ofFn_dottedTerms hcup⟩, _, _, _, dcap, by simp [plainTerms]⟩⟩
    norm_num
  · refine ⟨fun _ => ⟨⟨_, _, _, dcup, by simp [plainTerms]⟩, _, _, _, _, neck, dcap, _,
      onStrand (1 / 4) ?_, _, onBowl (-1), ofFn_dottedTerms hcap⟩, fun h => absurd rfl h⟩
    norm_num

/-- A standard strand and a standard curl differ by a first move. -/
theorem isFirstMove (pos : Bool) : IsFirstMove strand (curl pos) disc 0 :=
  ⟨isMoveShape_strand, isMoveShape_curl pos⟩

/-- **The pieces of a standard curl are the entries of a first move.** -/
theorem hasFirstEntries (N : ℕ) (pos : Bool) :
    HasFirstEntries (curl pos) 0 (forth N pos) (back N pos) :=
  hasFirstEntries_of_loopPieces pos (isPositive_curl pos) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (support_cupTerm pos) (support_capTerm pos) rfl rfl fun _ h => ⟨if_neg h, if_neg h⟩

/-- They give equivalences whatever lies outside. -/
theorem isTangleEquivalence (hN : 2 ≤ N) (pos : Bool) :
    IsTangleEquivalence strand (curl pos) disc 0 (forth N pos) (back N pos) :=
  fun _ _ _ hA hs hs' => exists_isHomotopyInverse hA hs hs' hN

/-- **The map of a first Reidemeister move exists at a standard curl of either sign.** -/
theorem exists_isReidemeisterMap_curl (hN : 2 ≤ N) (pos : Bool) :
    ∃ f : GradedChainMap N strand (curl pos) 0, IsReidemeisterMap disc f :=
  have ht := isTangleEquivalence hN pos
  have ⟨f, _, hf, _⟩ := ht _ _ 0 (agreeOutside pos) (sameInside_refl _ _ 0) (sameInside_refl _ _ 0)
  ⟨f, 0, _, _, agreeOutside pos, hf, ht, .inl ⟨isFirstMove pos, hasFirstEntries N pos⟩⟩

end StandardCurl

end FoamCat
