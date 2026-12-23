import Canon.Lemmas.ChordDiagram.Coproduct
import Canon.Lemmas.LMO.CodePartner
import Canon.Lemmas.LMO.Iota
import Canon.Lemmas.FurtherNotions.GraphCoproduct.ColouredForest
import Canon.Lemmas.FurtherNotions.GraphCoproduct.ForestVanishing

/-!
# The coproduct and the map of Le, Murakami and Ohtsuki

The map `ι_n` removes the circles of a chord diagram. Splitting the graphs that arise is dividing
the chords, up to graphs of high degree: the map `ι_{n₁ + n₂}` and the maps `ι_{n₁}` and `ι_{n₂}`
respect the coproducts of the chord diagrams and of the trivalent graphs of degrees at most `n₁`
and `n₂`. For the proof the chords are coloured, and the circles are cut out of the diagram as
combinations of open diagrams with coloured legs.

## Main results

* `FurtherNotions.GraphCoproduct.joinColours_prod_wordClass`: the formula for `ι_n` in terms of coloured
  legs.
* `FurtherNotions.GraphCoproduct.truncatedCoproduct_iota`: the map `ι_n` respects the coproducts.
-/

open scoped TensorProduct
open Jacobi Jacobi.Diagram Jacobi.TangleDiagram Jacobi.GaussianParts LMO ChordDiagram

noncomputable section

namespace FurtherNotions.GraphCoproduct

section Word

variable (R : Type*) [CommRing R] [Algebra ℚ R] {p : ℕ} (c : ℕ → Colour p)

/-- The element `T_m^n` on the letters of a word. -/
def wordClass (n : ℕ) (w : List ℕ) : TangleSpace R (colourKinds p) :=
  openClass R (fun i : Fin w.length => c (w.get i)) (forest R n (Fin w.length))

variable {R c} in
/-- The element on the letters of a subword is that on a set of places. -/
theorem wordClass_map_get (n : ℕ) {w : List ℕ} {l : List (Fin w.length)} (hl : l.Pairwise (· < ·))
    {S : Finset (Fin w.length)} (hS : ∀ i, i ∈ S ↔ i ∈ l) :
    wordClass R c n (l.map w.get) = forestClass R (fun i => c (w.get i)) n S := by
  have hlen : (l.map w.get).length = l.length := List.length_map _
  refine forestClass_eq n (fun i => l.get (i.cast hlen)) (fun i j h => ?_) (fun a => ?_) fun i => ?_
  · exact List.pairwise_iff_get.1 hl _ _ h
  · rw [hS, List.mem_iff_get]
    exact ⟨fun ⟨i, h⟩ => ⟨i.cast hlen.symm, h⟩, fun ⟨i, h⟩ => ⟨i.cast hlen, h⟩⟩
  · exact congrArg c (List.getElem_map _)

/-- The elements `T_m^n` of several words, side by side. -/
theorem openClass_forestCircles (n : ℕ) (ws : List (List ℕ)) :
    openClass R (fun q => c (letters ws q)) (iota.forestCircles R n (ws.map List.length)) =
      (ws.map (wordClass R c n)).prod := by
  induction ws with
  | nil => exact openClass_nil (L := Fin 0) _
  | cons w ws ih =>
    refine Eq.trans ?_ ((congrArg _ ih).trans List.prod_cons.symm)
    rw [wordClass, ← openClass_union]
    refine openClass_relabelLegs finSumFinEquiv _ _ (fun x => ?_) _
    exact (congrArg (fun y => c (Sum.elim _ _ y)) (Equiv.symm_apply_apply _ x)).trans
      (by rcases x with i | i <;> rfl)

/-- The elements `T_m^n` side by side have a leg on every component. -/
theorem forestCircles_mem_linkedPart (n : ℕ) (ms : List ℕ) :
    iota.forestCircles R n ms ∈ linkedPart R (Fin ms.sum) := by
  induction ms with
  | nil => exact cls_mem_linkedPart fun v => v.elim0
  | cons m ms ih =>
    exact relabelLegs_mem_linkedPart _ (union_mem_linkedPart (forest_mem_linkedPart n _) ih)

/-- The places with the same letter are at most as many as the occurrences of the letter. -/
theorem card_le_count_of_letters_eq {k : ℕ} {w : Fin k → List ℕ} {a : ℕ}
    {s : Finset (Fin ((List.ofFn w).map List.length).sum)}
    (hs : ∀ q ∈ s, letters (List.ofFn w) q = a) : s.card ≤ (flat w).count a := by
  have hlen : (flat w).length = ((List.ofFn w).map List.length).sum := List.length_flatten
  rw [← length_filter_getElem_eq_count hlen a]
  refine (Finset.card_le_card fun q hq => ?_).trans (List.toFinset_card_le _)
  rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨List.mem_finRange _, (letters_eq_getElem _ q).symm.trans (hs q hq)⟩

variable {R c} in
/-- **The formula for `ι_n` in terms of coloured legs.** -/
theorem joinColours_prod_wordClass (δ : R) (n : ℕ) {k : ℕ} {w : Fin k → List ℕ}
    (hw : ∀ a, (flat w).count a ≤ 2) (hc : Set.InjOn c {a | a ∈ flat w}) :
    joinColours δ (List.ofFn fun i => wordClass R c n (w i)).prod = iota.code R δ n w := by
  have hmem : ∀ q, letters (List.ofFn w) q ∈ flat w := fun q => by
    rw [letters_eq_getElem]
    exact List.getElem_mem _
  rw [show (List.ofFn fun i => wordClass R c n (w i)) = (List.ofFn w).map (wordClass R c n) by
      rw [List.map_ofFn]; rfl, ← openClass_forestCircles,
    joinColours_openClass δ _ (forestCircles_mem_linkedPart R n _), iota.code_eq_codeList, codeList,
    joinLegs_eq_pairGlue δ fun q q' => hc.eq_iff (hmem q) (hmem q')]
  intro q q' r hq hq' hr hr'
  by_contra h
  have h3 := (card_le_count_of_letters_eq (s := {q, q', r}) fun x hx => ?_).trans
    (hw (letters (List.ofFn w) q))
  · rw [Finset.card_eq_three.2 ⟨q, q', r, hq.symm, hr.symm, Ne.symm h, rfl⟩] at h3
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [rfl, hq', hr']

/-- The formula is zero unless every letter occurs twice. -/
theorem isCode_of_code_ne_zero {δ : R} {n k : ℕ} {w : Fin k → List ℕ}
    (hw : ∀ a, (flat w).count a ≤ 2) (h : iota.code R δ n w ≠ 0) : IsCode w := by
  refine isCode_iff_flat.2 fun a ha => (hw a).antisymm ?_
  have hp : ∀ q, partner (letters (List.ofFn w)) q ≠ q := by
    by_contra hp
    exact h (dif_neg hp)
  have hlen : (flat w).length = ((List.ofFn w).map List.length).sum := List.length_flatten
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hq := letters_eq_getElem (List.ofFn w) ⟨i, hlen ▸ hi⟩
  have h' := hp ⟨i, hlen ▸ hi⟩
  rw [partner_eq_partnerOn] at h'
  refine (Finset.card_pair h'.symm).symm.le.trans (card_le_count_of_letters_eq fun x hx => ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  exacts [hq, (partnerOn_spec h').1.trans hq]

end Word

section Vanish

variable (R : Type*) [CommRing R] [Algebra ℚ R] {p : ℕ}

/-- Gluing the legs of equal colours, in degrees at most `n`, when a circle counts `-2n`. -/
def truncatedJoin (n : ℕ) : TangleSpace R (colourKinds p) →ₗ[R] Space.Truncated R n :=
  (Space.Truncated.mk R n).toLinearMap ∘ₗ joinColours (-2 * (n : R))

variable {R} {α : Type} [LinearOrder α] [DecidableEq α] (col : α → Colour p)

/-- An element `T_m^a` among the factors leaves nothing in degrees at most `n`, for `n < a`. -/
theorem truncatedJoin_forestClass_mul {n a : ℕ} (h : n < a) (S : Finset α)
    (z : TangleSpace R (colourKinds p)) :
    truncatedJoin R n (forestClass R col a S * z) = 0 := by
  induction z using TangleSpace.induction_on with
  | h0 => rw [mul_zero, map_zero]
  | hof D =>
    rw [of_eq_openClass, forestClass, ← openClass_union, truncatedJoin, LinearMap.comp_apply,
      joinColours_openClass _ _ (union_mem_linkedPart (forest_mem_linkedPart a _)
        (cls_mem_linkedPart D.linked_leg)), joinLegs, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs
    · by_cases hm : ∀ l, m.1 l ≠ l
      · have : IsEmpty {l // m.1 l = l} := ⟨fun l => hm l.1 l.2⟩
        rw [glueAll_of_forall_ne R _ m.2 hm]
        exact mk_contract_union_forest_eq_zero R h m.1 m.2 _
      · rw [glueAll_of_not R _ m.2 hm, LinearMap.zero_apply, map_zero]
    · rw [LinearMap.zero_apply, map_zero]
  | hadd x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  | hsmul r x hx => rw [mul_smul_comm, map_smul, hx, smul_zero]

/-- **Splitting one circle.** Of the ways to divide the groups only that with `n₁` and `n₂` groups
is left. -/
theorem map_truncatedJoin_splitHom_mul (n₁ n₂ : ℕ) (S : Finset α)
    (s : colouredOpenAlgebra R p ⊗[R] colouredOpenAlgebra R p) :
    TensorProduct.map (truncatedJoin R n₁) (truncatedJoin R n₂)
        (splitHom R p (forestClass R col (n₁ + n₂) S) * s) =
      TensorProduct.map (truncatedJoin R n₁) (truncatedJoin R n₂)
        ((∑ U ∈ S.powerset, forestClass R col n₁ U ⊗ₜ forestClass R col n₂ (S \ U)) * s) := by
  induction s using TensorProduct.induction_on with
  | zero => rw [mul_zero, mul_zero]
  | add x y hx hy => rw [mul_add, mul_add, map_add, map_add, hx, hy]
  | tmul x y =>
    rw [splitHom_forestClass]
    simp only [Finset.sum_mul, map_sum, Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.map_tmul]
    refine Finset.sum_congr rfl fun U _ => Finset.sum_eq_single_of_mem (n₁, n₂)
      (Finset.mem_antidiagonal.2 rfl) fun a ha hne => ?_
    rw [Finset.mem_antidiagonal] at ha
    rcases lt_or_ge n₁ a.1 with h | h
    · rw [truncatedJoin_forestClass_mul col h, TensorProduct.zero_tmul]
    · have h' : n₂ < a.2 := by
        by_contra h'
        exact hne (Prod.ext (by omega) (by omega))
      rw [truncatedJoin_forestClass_mul col h', TensorProduct.tmul_zero]

omit [Algebra ℚ R] in
/-- The products of two coloured diagrams commute. -/
theorem tensor_mul_comm (s t : colouredOpenAlgebra R p ⊗[R] colouredOpenAlgebra R p) :
    s * t = t * s := by
  induction s using TensorProduct.induction_on with
  | zero => rw [zero_mul, mul_zero]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => rw [zero_mul, mul_zero]
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        colouredOpenAlgebra.mul_comm R p a, colouredOpenAlgebra.mul_comm R p b]

omit [Algebra ℚ R] in
/-- Factors that act alike may be exchanged in a product. -/
theorem map_prod_mul_eq {ι M : Type*} [AddCommGroup M] [Module R M]
    (T : colouredOpenAlgebra R p ⊗[R] colouredOpenAlgebra R p →ₗ[R] M)
    {x y : ι → colouredOpenAlgebra R p ⊗[R] colouredOpenAlgebra R p}
    (h : ∀ i s, T (x i * s) = T (y i * s)) (l : List ι)
    (s : colouredOpenAlgebra R p ⊗[R] colouredOpenAlgebra R p) :
    T ((l.map x).prod * s) = T ((l.map y).prod * s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, h,
      tensor_mul_comm, mul_assoc, ih, ← mul_assoc, tensor_mul_comm, mul_assoc]

omit [Algebra ℚ R] in
/-- Multiplying elementary tensors. -/
theorem prod_ofFn_tmul {k : ℕ} (x y : Fin k → colouredOpenAlgebra R p) :
    (List.ofFn fun i => x i ⊗ₜ[R] y i).prod = (List.ofFn x).prod ⊗ₜ (List.ofFn y).prod := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, ih, Algebra.TensorProduct.tmul_mul_tmul]

/-- **Splitting all circles** is dividing the points of each of them. -/
theorem map_truncatedJoin_splitHom_prod (n₁ n₂ : ℕ) {k : ℕ} {α : Fin k → Type}
    [∀ i, Fintype (α i)] [∀ i, LinearOrder (α i)] [∀ i, DecidableEq (α i)]
    (col : ∀ i, α i → Colour p) :
    TensorProduct.map (truncatedJoin R n₁) (truncatedJoin R n₂)
        (splitHom R p (List.ofFn fun i => forestClass R (col i) (n₁ + n₂) Finset.univ).prod) =
      ∑ r : ∀ i, Finset (α i),
        truncatedJoin R n₁ (List.ofFn fun i => forestClass R (col i) n₁ (r i)).prod ⊗ₜ
          truncatedJoin R n₂
            (List.ofFn fun i => forestClass R (col i) n₂ (Finset.univ \ r i)).prod := by
  have h := (MultilinearMap.mkPiAlgebraFin R k
    (colouredOpenAlgebra R p ⊗[R] colouredOpenAlgebra R p)).map_sum fun i (U : Finset (α i)) =>
      forestClass R (col i) n₁ U ⊗ₜ[R] forestClass R (col i) n₂ (Finset.univ \ U)
  rw [MultilinearMap.mkPiAlgebraFin_apply] at h
  rw [map_list_prod, List.ofFn_eq_map, List.map_map, Function.comp_def, ← mul_one (List.prod _),
    map_prod_mul_eq _ fun i s => map_truncatedJoin_splitHom_mul (col i) n₁ n₂ Finset.univ s,
    mul_one, ← List.ofFn_eq_map]
  simp only [Finset.powerset_univ]
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MultilinearMap.mkPiAlgebraFin_apply]
  exact (congrArg _ (prod_ofFn_tmul _ _)).trans (TensorProduct.map_tmul _ _ _ _)

end Vanish

section Code

variable {k : ℕ}

/-- The letters at some places of a family of words. -/
def subword (w : Fin k → List ℕ) (r : ∀ i, Finset (Fin (w i).length)) : Fin k → List ℕ :=
  fun i => ((List.finRange (w i).length).filter (· ∈ r i)).map (w i).get

/-- The letter at one of the places. -/
theorem get_mem_subword (w : Fin k → List ℕ) {r : ∀ i, Finset (Fin (w i).length)} {i : Fin k}
    {j : Fin (w i).length} (hj : j ∈ r i) : (w i).get j ∈ flat (subword w r) :=
  mem_flat.2 ⟨i, List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_finRange j, by simpa using hj⟩)⟩

/-- The letters at some places and those at the other places. -/
theorem count_subword_add (w : Fin k → List ℕ) (r : ∀ i, Finset (Fin (w i).length)) (a : ℕ) :
    (flat (subword w r)).count a + (flat (subword w fun i => Finset.univ \ r i)).count a =
      (flat w).count a := by
  rw [count_flat, count_flat, count_flat, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := ((List.filter_append_perm (· ∈ r i) (List.finRange (w i).length)).map
    (w i).get).count_eq a
  rw [List.map_append, List.count_append] at h
  refine Eq.trans ?_ (h.trans ?_)
  · simp [subword]
  · simp

/-- The places of the letters of a set. -/
def places (w : Fin k → List ℕ) (J : Finset ℕ) (i : Fin k) : Finset (Fin (w i).length) :=
  Finset.univ.filter fun j => (w i).get j ∈ J

/-- Keeping the places of a set of letters is keeping these letters. -/
theorem subword_places (w : Fin k → List ℕ) (J : Finset ℕ) :
    subword w (places w J) = restrict w J := by
  funext i
  conv_rhs => rw [ChordDiagram.restrict, ← List.map_get_finRange (w i), List.filter_map]
  exact congrArg _ (List.filter_congr fun j _ => by simp [places])

/-- Keeping the other places is keeping the other letters. -/
theorem subword_sdiff_places (w : Fin k → List ℕ) (J : Finset ℕ) :
    subword w (fun i => Finset.univ \ places w J i) = restrict w ((flat w).toFinset \ J) := by
  funext i
  conv_rhs => rw [ChordDiagram.restrict, ← List.map_get_finRange (w i), List.filter_map]
  refine congrArg _ (List.filter_congr fun j _ => ?_)
  have h : (w i)[(j : ℕ)] ∈ flat w := mem_flat.2 ⟨i, List.getElem_mem _⟩
  simp [places, h]

/-- The letters at some places are letters of the family. -/
theorem mem_flat_of_mem_subword {w : Fin k → List ℕ} {r : ∀ i, Finset (Fin (w i).length)} {a : ℕ}
    (ha : a ∈ flat (subword w r)) : a ∈ flat w :=
  List.count_pos_iff.1
    ((List.count_pos_iff.2 ha).trans_le (Nat.le.intro (count_subword_add w r a)))

/-- If some places of a Gauss code give a Gauss code, they are those of some letters. -/
theorem exists_places_eq_of_isCode {w : Fin k → List ℕ} (hw : IsCode w)
    {r : ∀ i, Finset (Fin (w i).length)} (hr : IsCode (subword w r)) :
    ∃ J ⊆ (flat w).toFinset, places w J = r := by
  refine ⟨(flat (subword w r)).toFinset, fun a ha => ?_, funext fun i => Finset.ext fun j => ?_⟩
  · exact List.mem_toFinset.2 (mem_flat_of_mem_subword (List.mem_toFinset.1 ha))
  rw [places, Finset.mem_filter, List.mem_toFinset]
  refine ⟨fun h => by_contra fun hj => ?_, fun hj => ⟨Finset.mem_univ _, get_mem_subword w hj⟩⟩
  have h1 := List.count_pos_iff.2 (get_mem_subword w (r := fun i => Finset.univ \ r i)
    (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩))
  have h2 := count_subword_add w r ((w i).get j)
  rw [isCode_iff_flat.1 hr _ h.2, isCode_iff_flat.1 hw _ (mem_flat_of_mem_subword h.2)] at h2
  omega

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- **The coproduct of the value on a Gauss code** is the sum over the ways to divide the chords,
in the degrees in which circles with too many groups vanish. -/
theorem truncatedCoproduct_code (n₁ n₂ : ℕ) {w : Fin k → List ℕ} (hw : IsCode w) :
    truncatedCoproduct R n₁ n₂ (Space.Truncated.mk R (n₁ + n₂)
        (iota.code R (-2 * ((n₁ + n₂ : ℕ) : R)) (n₁ + n₂) w)) =
      ∑ J ∈ (flat w).toFinset.powerset,
        Space.Truncated.mk R n₁ (iota.code R (-2 * (n₁ : R)) n₁ (restrict w J)) ⊗ₜ
          Space.Truncated.mk R n₂
            (iota.code R (-2 * (n₂ : R)) n₂ (restrict w ((flat w).toFinset \ J))) := by
  classical
  obtain ⟨p, c, hc⟩ : ∃ (p : ℕ) (c : ℕ → Colour p), Set.InjOn c {a | a ∈ flat w} := by
    refine ⟨(flat w).toFinset.sup id + 1, Fin.ofNat _, fun a ha b hb h => ?_⟩
    have hlt : ∀ a ∈ flat w, a < (flat w).toFinset.sup id + 1 := fun a ha =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (List.mem_toFinset.2 ha))
    have h' := congrArg Fin.val h
    rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (hlt a ha), Nat.mod_eq_of_lt (hlt b hb)]
      at h'
  have hle : ∀ (r : ∀ i, Finset (Fin (w i).length)) a, (flat (subword w r)).count a ≤ 2 := by
    intro r a
    refine (Nat.le.intro (count_subword_add w r a)).trans ?_
    by_cases ha : a ∈ flat w
    · exact (isCode_iff_flat.1 hw a ha).le
    · rw [List.count_eq_zero_of_not_mem ha]
      exact Nat.zero_le 2
  have hsub : ∀ (r : ∀ i, Finset (Fin (w i).length)), Set.InjOn c {a | a ∈ flat (subword w r)} :=
    fun r => hc.mono fun a => mem_flat_of_mem_subword
  let F : ∀ i, ℕ → Finset (Fin (w i).length) → TangleSpace R (colourKinds p) := fun i n U =>
    forestClass R (fun j => c ((w i).get j)) n U
  have h1 : ∀ δ n r, joinColours δ (List.ofFn fun i => F i n (r i)).prod =
      iota.code R δ n (subword w r) := fun δ n r => by
    rw [← joinColours_prod_wordClass δ n (hle r) (hsub r)]
    refine congrArg _ (congrArg List.prod (congrArg List.ofFn (funext fun i => ?_)))
    exact (wordClass_map_get n ((List.pairwise_lt_finRange _).filter _) (by simp)).symm
  have h2 : subword w (fun i => Finset.univ) = w := funext fun i => by simp [subword]
  have h3 : (-2 * ((n₁ + n₂ : ℕ) : R)) = -2 * (n₁ : R) + -2 * (n₂ : R) := by push_cast; ring
  rw [truncatedCoproduct_mk, show iota.code R (-2 * ((n₁ + n₂ : ℕ) : R)) (n₁ + n₂) w = _ from
    (congrArg _ h2).symm.trans (h1 _ _ _).symm, h3, coproduct_joinColours]
  refine (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) _).symm.trans ?_
  refine (map_truncatedJoin_splitHom_prod n₁ n₂ fun i j => c ((w i).get j)).trans
    (Finset.sum_of_injOn (places w) (fun J hJ J' hJ' h => ?_) (fun _ _ => Finset.mem_univ _)
      (fun r _ hr => ?_) fun J hJ => ?_).symm
  · suffices H : ∀ J J' : Finset ℕ, J ⊆ (flat w).toFinset → places w J = places w J' → J ⊆ J' from
      (H J J' (Finset.mem_powerset.1 hJ) h).antisymm (H J' J (Finset.mem_powerset.1 hJ') h.symm)
    intro J J' hJ h a ha
    obtain ⟨i, hi⟩ := mem_flat.1 (List.mem_toFinset.1 (hJ ha))
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hi
    have hj : j ∈ places w J i := Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
    rw [h] at hj
    exact (Finset.mem_filter.1 hj).2
  · by_cases hcode : IsCode (subword w r)
    · obtain ⟨J, hJ, h⟩ := exists_places_eq_of_isCode hw hcode
      exact absurd ⟨J, Finset.mem_coe.2 (Finset.mem_powerset.2 hJ), h⟩ hr
    · have h0 : iota.code R (-2 * (n₁ : R)) n₁ (subword w r) = 0 :=
        by_contra fun h => hcode (isCode_of_code_ne_zero R (hle r) h)
      rw [truncatedJoin, LinearMap.comp_apply, h1, h0, map_zero, TensorProduct.zero_tmul]
  · rw [← subword_places, ← subword_sdiff_places, ← h1, ← h1]
    rfl

/-- **The map `ι_n` respects the coproducts**: splitting the image of a combination of chord
diagrams is dividing the chords, in the degrees in which circles with too many groups vanish. -/
theorem truncatedCoproduct_iota (n₁ n₂ : ℕ) (x : ChordDiagram.Space R k) :
    truncatedCoproduct R n₁ n₂ (Space.Truncated.mk R (n₁ + n₂) (iota R (n₁ + n₂) k x)) =
      TensorProduct.map ((Space.Truncated.mk R n₁).toLinearMap ∘ₗ iota R n₁ k)
        ((Space.Truncated.mk R n₂).toLinearMap ∘ₗ iota R n₂ k) (comul R k x) := by
  refine LinearMap.congr_fun (f := (truncatedCoproduct R n₁ n₂).toLinearMap ∘ₗ
    (Space.Truncated.mk R (n₁ + n₂)).toLinearMap ∘ₗ iota R (n₁ + n₂) k)
    (g := TensorProduct.map ((Space.Truncated.mk R n₁).toLinearMap ∘ₗ iota R n₁ k)
      ((Space.Truncated.mk R n₂).toLinearMap ∘ₗ iota R n₂ k) ∘ₗ comul R k)
    (ChordDiagram.Space.hom_ext fun D => ?_) x
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  have h : ∀ n v (hv : IsCode v), iota R n k (ChordDiagram.Space.of R (OnCircles.mk v hv)) =
      iota.code R (-2 * (n : R)) n v := fun n v hv => iota_of_mk R _ n v hv
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, comul_of_mk R hw, map_sum,
    TensorProduct.map_tmul, h]
  exact truncatedCoproduct_code R n₁ n₂ hw

end Code

end FurtherNotions.GraphCoproduct

end
