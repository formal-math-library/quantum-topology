/-
The terms of the Kontsevich integral of a closed string picture, cut at four levels.
-/
import Canon.Lemmas.Kontsevich.Closing.InsertFamily
import Canon.Lemmas.Kontsevich.Closing.SplitLevels
import Canon.Lemmas.Kontsevich.Invariance.ZigzagMixed
import Canon.Lemmas.Kontsevich.Link.WordTip

/-!
# The terms of a closed string picture

The picture of a closed string picture is cut at the levels `1`, `1/6`, `-1/6` and `-1`.  Above
the window only the first edges of the strings and the returning edges live, below it only the
last edges and the returning edges.  So in a word without isolated chord that has a nonzero
coefficient in these five slabs, a chord at a critical point of a string has its guard in the
window, and only the guarded words of the window enter the term.

* `Kontsevich.Closing.windowCoeff`: the coefficients of the guarded words of the window.
* `Kontsevich.Closing.capCoeff`, `Kontsevich.Closing.slabCoeff`, `Kontsevich.Closing.cupCoeff`:
  the coefficients above `1`, between two levels and below `-1`.
* `Kontsevich.Closing.aboveCoeff_insert_eq_zero`,
  `Kontsevich.Closing.betweenCoeff_insert_eq_zero` and their mirror images: words with a letter
  that does not live in a slab.
* `Kontsevich.Closing.term_insertFamily`: the term through the five slabs.
-/

open MeasureTheory Set KZAssociator ChordDiagram

noncomputable section

namespace Kontsevich

namespace Closing

open Invariance LinkInvariance Milnor Plat StrandChord.Plat StrandChord.ClosedPlat

variable {m : ℕ} {M : StringPicture m} {h : ℝ} {π : Equiv.Perm (Fin m)} {p : Fin m → ℂ} {B : ℝ}
  {F : DatumFamily m} {δ : ℝ → ℝ} {Λ : Set ℝ}

/-- An edge of the closed picture lives above the window: a first edge or a returning edge. -/
def IsUpper (M : StringPicture m) : Fin (M.c + m) → Prop :=
  Fin.addCases M.IsFirst fun _ => True

/-- An edge of the closed picture lives below the window: a last edge or a returning edge. -/
def IsLower (M : StringPicture m) : Fin (M.c + m) → Prop :=
  Fin.addCases (fun x => ¬ M.IsTip x) fun _ => True

open Classical in
/-- The coefficients of the guarded words of the window. -/
def windowCoeff (M : StringPicture m) (h : ℝ) (π : Equiv.Perm (Fin m)) (F : DatumFamily m)
    (δ : ℝ → ℝ) (u : ℝ) (v : List (Fin (M.c + m) × Fin (M.c + m))) : ℂ :=
  if (augment M h fun _ => 0).IsGuarded v.get then
    betweenCoeff ((insertFamily M h π F δ).pic u).toPicture (1 / 6) (-1 / 6) v
  else 0

/-- The coefficients of the words above the height `1`. -/
def capCoeff (M : StringPicture m) (h : ℝ) (π : Equiv.Perm (Fin m)) (F : DatumFamily m)
    (δ : ℝ → ℝ) (u : ℝ) : List (Fin (M.c + m) × Fin (M.c + m)) → ℂ :=
  aboveCoeff ((insertFamily M h π F δ).pic u).toPicture 1

/-- The coefficients of the words between two levels. -/
def slabCoeff (M : StringPicture m) (h : ℝ) (π : Equiv.Perm (Fin m)) (F : DatumFamily m)
    (δ : ℝ → ℝ) (u a b : ℝ) : List (Fin (M.c + m) × Fin (M.c + m)) → ℂ :=
  betweenCoeff ((insertFamily M h π F δ).pic u).toPicture a b

/-- The coefficients of the words below the height `-1`. -/
def cupCoeff (M : StringPicture m) (h : ℝ) (π : Equiv.Perm (Fin m)) (F : DatumFamily m)
    (δ : ℝ → ℝ) (u : ℝ) : List (Fin (M.c + m) × Fin (M.c + m)) → ℂ :=
  belowCoeff ((insertFamily M h π F δ).pic u).toPicture (-1)

/-- The term of a link picture through a series of words that agrees with its iterated integrals
on the words without isolated chord. -/
theorem term_eq_kappa_wordSeries {k : ℕ} (P : LinkPicture k)
    (ho : ∀ e i, e ∈ P.order i ↔ P.comp e = i) (hnd : ∀ i, (P.order i).Nodup)
    (co : List (Fin P.c × Fin P.c) → ℂ)
    (hco : ∀ l : List (Fin P.c × Fin P.c), (∀ q ∈ l, q.1 < q.2) →
      ¬ (LinkInvariance.wordDiagram P.up P.comp P.rank l.get).HasIsolatedChord →
        P.listIntegral l = co l) (d : ℕ) :
    P.term d = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d • LinkInvariance.kappa ℂ P
      (GradedCompletion.component (StrandChord.ChordAlgebra.degreePart ℂ (Fin P.c)) d
        (wordSeries (chordLetter P.c) co)) := by
  rw [component_wordSeries, LinkInvariance.kappa_sum_wordProd P ho hnd]
  unfold LinkPicture.term
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : ∀ j, (w j).1 < (w j).2
  swap
  · rw [if_neg hw, if_neg hw]
  rw [if_pos hw, if_pos hw]
  by_cases hD : (LinkInvariance.wordDiagram P.up P.comp P.rank w).HasIsolatedChord
  · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, smul_zero, smul_zero]
  refine congrArg (fun z => z • _) (congrArg (fun z => ((wordSign P.up w : ℤ) : ℂ) * z) ?_)
  rw [P.toPicture.wordIntegral_eq_listIntegral w]
  refine hco _ (List.forall_mem_ofFn_iff.2 hw) ?_
  rwa [LinkInvariance.wordDiagram_congr P.up P.comp P.rank List.length_ofFn
    fun i => List.get_ofFn w i]

variable (hM : M.IsMorseLike h p) (hh : 0 < h) (hF : IsCarrier F π p B δ Λ)
  (hB : ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B)

include hM hF in
/-- An edge that lives at a height above the window is a first or a returning edge. -/
theorem isUpper_of_alive {u : ℝ} (hu : u ∈ Λ) {e : Fin (M.c + m)} {t : ℝ} (ht : 1 / 6 ≤ t)
    (ha : ((insertFamily M h π F δ).pic u).Alive e t) : IsUpper M e := by
  induction e using Fin.addCases with
  | left x =>
    simp only [IsUpper, Fin.addCases_left]
    exact (side_of_alive hM hF hu ha).2.2.1 ht
  | right i => simp [IsUpper]

include hM hF in
/-- An edge that lives at a height below the window is a last or a returning edge. -/
theorem isLower_of_alive {u : ℝ} (hu : u ∈ Λ) {e : Fin (M.c + m)} {t : ℝ} (ht : t ≤ -1 / 6)
    (ha : ((insertFamily M h π F δ).pic u).Alive e t) : IsLower M e := by
  induction e using Fin.addCases with
  | left x =>
    simp only [IsLower, Fin.addCases_left]
    exact (side_of_alive hM hF hu ha).2.2.2 ht
  | right i => simp [IsLower]

/-- A word with a letter that lives at no height has iterated integral `0`. -/
theorem listIntegral_eq_zero_of_mem (P : Picture) {v : List (Fin P.c × Fin P.c)}
    {q : Fin P.c × Fin P.c} (hq : q ∈ v) (hne : ∀ t, ¬ (P.Alive q.1 t ∧ P.Alive q.2 t)) :
    P.listIntegral v = 0 := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hq
  exact P.wordIntegral_eq_zero_of_forall_not_alive v.get j (by rwa [hj])

include hM hF in
/-- A word with a nonzero integral above the upper level has first and returning edges only. -/
theorem aboveCoeff_insert_eq_zero {u : ℝ} (hu : u ∈ Λ) {a : ℝ} (ha : 1 / 6 ≤ a)
    {v : List (Fin (M.c + m) × Fin (M.c + m))}
    (hv : ¬ ∀ q ∈ v, IsUpper M q.1 ∧ IsUpper M q.2) :
    aboveCoeff ((insertFamily M h π F δ).pic u).toPicture a v = 0 := by
  push Not at hv
  obtain ⟨q, hq, hq'⟩ := hv
  refine listIntegral_eq_zero_of_mem _ hq fun t ht => ?_
  have h1 : 1 / 6 ≤ t := ha.trans ((le_max_right _ _).trans ht.1.1.le)
  exact hq' (isUpper_of_alive hM hF hu h1 ⟨(le_max_left _ _).trans_lt ht.1.1, ht.1.2⟩)
    (isUpper_of_alive hM hF hu h1 ⟨(le_max_left _ _).trans_lt ht.2.1, ht.2.2⟩)

include hM hF in
/-- A word with a nonzero integral in a slab above the window has first and returning edges
only. -/
theorem betweenCoeff_insert_eq_zero {u : ℝ} (hu : u ∈ Λ) {a b : ℝ} (hb : 1 / 6 ≤ b)
    {v : List (Fin (M.c + m) × Fin (M.c + m))}
    (hv : ¬ ∀ q ∈ v, IsUpper M q.1 ∧ IsUpper M q.2) :
    betweenCoeff ((insertFamily M h π F δ).pic u).toPicture a b v = 0 := by
  push Not at hv
  obtain ⟨q, hq, hq'⟩ := hv
  refine listIntegral_eq_zero_of_mem _ hq fun t ht => ?_
  obtain ⟨⟨h1, hb1, -⟩, ⟨h2, -, -⟩⟩ :=
    And.intro ((alive_clip_iff ((insertFamily M h π F δ).pic u).toPicture b a q.1 t).1 ht.1)
      ((alive_clip_iff ((insertFamily M h π F δ).pic u).toPicture b a q.2 t).1 ht.2)
  exact hq' (isUpper_of_alive hM hF hu (hb.trans hb1.le) h1)
    (isUpper_of_alive hM hF hu (hb.trans hb1.le) h2)

include hM hF in
/-- A word with a nonzero integral below the lower level has last and returning edges only. -/
theorem belowCoeff_insert_eq_zero {u : ℝ} (hu : u ∈ Λ) {b : ℝ} (hb : b ≤ -1 / 6)
    {v : List (Fin (M.c + m) × Fin (M.c + m))}
    (hv : ¬ ∀ q ∈ v, IsLower M q.1 ∧ IsLower M q.2) :
    belowCoeff ((insertFamily M h π F δ).pic u).toPicture b v = 0 := by
  push Not at hv
  obtain ⟨q, hq, hq'⟩ := hv
  refine listIntegral_eq_zero_of_mem _ hq fun t ht => ?_
  have h1 : t ≤ -1 / 6 := (ht.1.2.le.trans (min_le_right _ _)).trans hb
  exact hq' (isLower_of_alive hM hF hu h1 ⟨ht.1.1, ht.1.2.trans_le (min_le_left _ _)⟩)
    (isLower_of_alive hM hF hu h1 ⟨ht.2.1, ht.2.2.trans_le (min_le_left _ _)⟩)

include hM hF in
/-- A word with a nonzero integral in a slab below the window has last and returning edges
only. -/
theorem betweenCoeff_insert_eq_zero_below {u : ℝ} (hu : u ∈ Λ) {a b : ℝ} (ha : a ≤ -1 / 6)
    {v : List (Fin (M.c + m) × Fin (M.c + m))}
    (hv : ¬ ∀ q ∈ v, IsLower M q.1 ∧ IsLower M q.2) :
    betweenCoeff ((insertFamily M h π F δ).pic u).toPicture a b v = 0 := by
  push Not at hv
  obtain ⟨q, hq, hq'⟩ := hv
  refine listIntegral_eq_zero_of_mem _ hq fun t ht => ?_
  obtain ⟨⟨h1, -, hb1⟩, ⟨h2, -, -⟩⟩ :=
    And.intro ((alive_clip_iff ((insertFamily M h π F δ).pic u).toPicture b a q.1 t).1 ht.1)
      ((alive_clip_iff ((insertFamily M h π F δ).pic u).toPicture b a q.2 t).1 ht.2)
  exact hq' (isLower_of_alive hM hF hu (hb1.le.trans ha) h1)
    (isLower_of_alive hM hF hu (hb1.le.trans ha) h2)

include hM in
/-- The upper and the lower edges of a critical point of the strings lie in the window. -/
theorem not_isUpper_tip {x : Fin M.c} (hx : M.IsTip x) (hup : M.up x = true) :
    ¬ IsUpper M (Fin.castAdd m x) ∧ ¬ IsUpper M (Fin.castAdd m (M.next x)) := by
  simp only [IsUpper, Fin.addCases_left]
  exact ⟨hM.not_isFirst_of_up hup, hx.not_isFirst_next⟩

include hM in
/-- The two edges at a minimum of the strings do not live below the window. -/
theorem not_isLower_tip {x : Fin M.c} (hx : M.IsTip x) (hup : M.up x = false) :
    ¬ IsLower M (Fin.castAdd m x) ∧ ¬ IsLower M (Fin.castAdd m (M.next x)) := by
  simp only [IsLower, Fin.addCases_left, not_not]
  exact ⟨hx, hM.isTip_of_up (by rw [hM.up_next x hx, hup]; rfl)⟩

include hM in
/-- **The guards stay in the window.**  In a word without isolated chord whose beginning has
upper edges only and whose end has lower edges only, the middle is guarded. -/
theorem isGuarded_middle (u : ℝ) (v₁ v v₂ : List (Fin (M.c + m) × Fin (M.c + m)))
    (hlt : ∀ q ∈ v₁ ++ v ++ v₂, q.1 < q.2)
    (hD : ¬ (wordDiagram (insertFamily M h π F δ).up (insertFamily M h π F δ).comp
      (insertFamily M h π F δ).rank (v₁ ++ v ++ v₂).get).HasIsolatedChord)
    (h₁ : ∀ q ∈ v₁, IsUpper M q.1 ∧ IsUpper M q.2) (h₂ : ∀ q ∈ v₂, IsLower M q.1 ∧ IsLower M q.2) :
    (augment M h fun _ => 0).IsGuarded v.get := by
  refine isGuarded_augment fun x j hx hj => ?_
  obtain ⟨J₁, hJ₁v, hJ₁⟩ := exists_get_append_right v₁ v j
  obtain ⟨J, hJv, hJ⟩ := exists_get_append_left (v₁ ++ v) v₂ J₁
  rw [hJ₁, hj] at hJ
  have hsucc : ((insertFamily M h π F δ).pic u).succ (Fin.castAdd m x) =
      Fin.castAdd m (M.next x) := succ_insert_next (h := h) (π := π) (F := F) (δ := δ) hx
  obtain ⟨I, hI1, hI2, hI3⟩ := LinkInvariance.exists_guard_of_not_hasIsolatedChord
    (M := (insertFamily M h π F δ).pic u) (fun e i => mem_insertOrder)
    (nodup_insertOrder _) (v₁ ++ v ++ v₂).get (fun i => (hlt _ (List.get_mem _ i)).ne) hD
    (Fin.castAdd m x) J (by
      rw [hsucc]
      show insertUp M.up _ = !insertUp M.up _
      simpa [insertUp] using hM.up_next x hx)
    (Or.inl (hJ.trans (congrArg (Prod.mk (Fin.castAdd m x)) hsucc.symm)))
  rw [hsucc] at hI2 hI3
  have hup : ((insertFamily M h π F δ).pic u).up (Fin.castAdd m x) = M.up x := by
    show insertUp M.up _ = _
    simp [insertUp]
  rw [hup] at hI1
  rcases get_append_cases (v₁ ++ v) v₂ I with ⟨I₁, hIv, hI⟩ | ⟨i, hIv, hI⟩
  · rcases get_append_cases v₁ v I₁ with ⟨i, hiv, hi⟩ | ⟨i, hiv, hi⟩
    · exfalso
      cases hu : M.up x
      · rw [hu] at hI1
        simp only [Bool.false_eq_true, if_false, Fin.lt_def] at hI1
        omega
      · obtain ⟨hn1, hn2⟩ := not_isUpper_tip hM hx hu
        have hmem := h₁ _ (List.get_mem v₁ i)
        rw [hI, hi] at hI2
        rcases hI2 with e | e | e | e
        · exact hn1 (e ▸ hmem.1)
        · exact hn1 (e ▸ hmem.2)
        · exact hn2 (e ▸ hmem.1)
        · exact hn2 (e ▸ hmem.2)
    · refine ⟨i, ?_, ?_, fun hc => hI3 (Or.inl ?_)⟩
      · cases hu : M.up x <;> rw [hu] at hI1 <;>
          simp only [Bool.false_eq_true, if_false, if_true, Fin.lt_def] at hI1 ⊢ <;> omega
      · rwa [hI, hi] at hI2
      · rw [hI, hi]
        exact hc
  · exfalso
    cases hu : M.up x
    · obtain ⟨hn1, hn2⟩ := not_isLower_tip hM hx hu
      have hmem := h₂ _ (List.get_mem v₂ i)
      rw [hI] at hI2
      rcases hI2 with e | e | e | e
      · exact hn1 (e ▸ hmem.1)
      · exact hn1 (e ▸ hmem.2)
      · exact hn2 (e ▸ hmem.1)
      · exact hn2 (e ▸ hmem.2)
    · rw [hu] at hI1
      simp only [if_true, Fin.lt_def] at hI1
      have := J₁.2
      omega

include hM hh hF hB in
/-- **The term of a closed string picture through five slabs.** -/
theorem term_insertFamily {u : ℝ} (hu : u ∈ Λ) (d : ℕ) :
    ((insertFamily M h π F δ).pic u).term d = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d •
      LinkInvariance.kappa ℂ ((insertFamily M h π F δ).pic u) (GradedCompletion.component
        (StrandChord.ChordAlgebra.degreePart ℂ (Fin (M.c + m))) d
        (wordSeries (chordLetter (M.c + m)) (convCoeff (capCoeff M h π F δ u)
          (convCoeff (convCoeff (slabCoeff M h π F δ u 1 (1 / 6))
              (convCoeff (windowCoeff M h π F δ u) (slabCoeff M h π F δ u (-1 / 6) (-1))))
            (cupCoeff M h π F δ u))))) := by
  have hML : ((insertFamily M h π F δ).pic u).IsMorseLike :=
    (isMorseLikeOn_insertFamily hM hh hF hB).pic hu
  refine term_eq_kappa_wordSeries ((insertFamily M h π F δ).pic u) hML.mem_order hML.nodup_order
    (convCoeff (capCoeff M h π F δ u)
      (convCoeff (convCoeff (slabCoeff M h π F δ u 1 (1 / 6))
          (convCoeff (windowCoeff M h π F δ u) (slabCoeff M h π F δ u (-1 / 6) (-1))))
        (cupCoeff M h π F δ u))) ?_ d
  intro l hlt hDl
  have hint : IntegrableOn (((insertFamily M h π F δ).pic u).wordIntegrand l.get)
      {τ | StrictAnti τ} volume :=
    hML.integrableOn_wordIntegrand l.get (fun j => hlt _ (List.get_mem l j)) hDl
  have hsplit := listIntegral_eq_convCoeff_levels ((insertFamily M h π F δ).pic u).toPicture
    (a := 1) (a' := 1 / 6)
    (b' := -1 / 6) (b := -1) (by norm_num) (by norm_num) (by norm_num) l hint
  rw [hsplit]
  unfold convCoeff capCoeff slabCoeff cupCoeff
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hT : aboveCoeff ((insertFamily M h π F δ).pic u).toPicture 1 (l.take i) = 0
  · rw [hT, zero_mul, zero_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hbot : belowCoeff ((insertFamily M h π F δ).pic u).toPicture (-1) ((l.drop i).drop j) = 0
  · rw [hbot, mul_zero, mul_zero]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  set X := (l.drop i).take j with hX
  by_cases hS : betweenCoeff ((insertFamily M h π F δ).pic u).toPicture 1 (1 / 6) (X.take k) = 0
  · rw [hS, zero_mul, zero_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hS' : betweenCoeff ((insertFamily M h π F δ).pic u).toPicture (-1 / 6) (-1)
      ((X.drop k).drop n) = 0
  · rw [hS', mul_zero, mul_zero]
  congr 1
  refine (if_pos ?_).symm
  have h1 : ∀ q ∈ l.take i ++ X.take k, IsUpper M q.1 ∧ IsUpper M q.2 := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact not_not.1 fun hn => hT (aboveCoeff_insert_eq_zero hM hF hu (by norm_num)
        fun hall => hn (hall q hq))
    · exact not_not.1 fun hn => hS (betweenCoeff_insert_eq_zero hM hF hu le_rfl
        fun hall => hn (hall q hq))
  have h2 : ∀ q ∈ (X.drop k).drop n ++ (l.drop i).drop j, IsLower M q.1 ∧ IsLower M q.2 := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact not_not.1 fun hn => hS' (betweenCoeff_insert_eq_zero_below hM hF hu le_rfl
        fun hall => hn (hall q hq))
    · exact not_not.1 fun hn => hbot (belowCoeff_insert_eq_zero hM hF hu (by norm_num)
        fun hall => hn (hall q hq))
  have hcat : l.take i ++ X.take k ++ (X.drop k).take n ++ ((X.drop k).drop n ++
      (l.drop i).drop j) = l := by
    rw [List.append_assoc, ← List.append_assoc ((X.drop k).take n), List.take_append_drop,
      List.append_assoc, ← List.append_assoc (X.take k), List.take_append_drop, hX,
      List.take_append_drop, List.take_append_drop]
  have key : ∀ l' : List (Fin (M.c + m) × Fin (M.c + m)), l' = l →
      ¬ (wordDiagram ((insertFamily M h π F δ).pic u).up ((insertFamily M h π F δ).pic u).comp
        ((insertFamily M h π F δ).pic u).rank l'.get).HasIsolatedChord := fun l' h' => h' ▸ hDl
  exact isGuarded_middle (h := h) (π := π) (F := F) (δ := δ) hM u _ _ _
    (fun q hq => hlt q (hcat ▸ hq)) (key _ hcat) h1 h2

end Closing

end Kontsevich

end
