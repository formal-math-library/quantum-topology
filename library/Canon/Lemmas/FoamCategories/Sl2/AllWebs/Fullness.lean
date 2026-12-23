/-
All foams between two sl2 ladders are combinations of foams between the ladders.
-/
import Canon.Lemmas.Bicategory.PresentedPathEnds
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Degrees
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.DrawnValues
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.LadderCells
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.LadderHeights
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.MovieCoefficients
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.WordClosures
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.OpenLadders

/-!
# Fullness of ladders

Ladders are among all webs, and there are foams between them that do not consist of foams between
ladders: circles can appear, and edges can leave the uprights. Up to the relations every
foam between two ladders is nevertheless an integral combination of foams between ladders. For it is
drawn between two closed webs that show the ladders, and there it acts on colourings like a
combination of finitely many foams between the ladders, with symmetric polynomials as coefficients
(`FoamCat.Sl2.exists_coefficients_of_composites`).

* `FoamCat.Sl2.exists_evaluation_eq_smul`: symmetric polynomials as foams.
* `FoamCat.Sl2.AllWebs.evaluation_ladderCell_rowPath`: the evaluation of foams between ladders.
* `FoamCat.Sl2.AllWebs.exists_generators`: finitely many foams between ladders generate all foams.
* `FoamCat.Sl2.AllWebs.exists_ladderCell`: **all foams between two ladders.**
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type} [Field K] {ℓ ℓ' : Labels m} {u v : List (Rung m)}

/-! ### Symmetric polynomials -/

/-- The parameter on a ladder is the square of a variable. -/
theorem evaluation_param {x : Bool → K} {s : List (Colouring m)} (hs : s.length = v.length + 1) :
    Colouring.evaluation x (foamCell (some ℓ) v .param []) (single s 1) =
      x false ^ 2 • single s 1 := by
  obtain ⟨s, R, rfl⟩ : ∃ t R, s = t ++ [R] := List.eq_nil_or_concat' s |>.resolve_left (by
    rintro rfl
    simp at hs)
  have hp : (Piece.param : Piece m _ _).IsFoam ℓ := ⟨rfl, rfl, trivial⟩
  have e : foamCell (some ℓ) v .param [] = FreeAlgebra.ι ℤ (v, ⟨(ℓ, ⟨_, _, .param⟩), hp⟩, []) :=
    dif_pos hp
  rw [e, Colouring.evaluation, pathOp_ι]
  refine (labelOp_single_of_eq (pre := s) (m := [R]) (post := []) _ _ (List.append_nil _).symm
    (by simpa using hs) rfl rfl).trans ?_
  simp [Colouring.pieceValue]

/-- Polynomials in a combination of foams from a ladder to itself are such combinations. -/
theorem mem_foamCells_of_mem_adjoin {x : Option (Labels m)} {c y : Cell m}
    (hc : c ∈ foamCells x v v) (hy : y ∈ Algebra.adjoin ℤ {c}) : y ∈ foamCells x v v := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy => exact Set.mem_singleton_iff.1 hy ▸ hc
  | algebraMap a => exact algebraMap_mem_cells _ _ a
  | add _ _ _ _ h h' => exact add_mem h h'
  | mul _ _ _ _ h h' => exact mul_mem_cells h h'

/-- **Symmetric polynomials** act on the coloured ladders by polynomials in the parameter. -/
theorem exists_evaluation_eq_smul {φ : MvPolynomial (Fin 2) ℤ →+* K} {θ : Polynomial ℤ →+* K}
    (hφθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (h0 : φ (X 0) = θ Polynomial.X)
    (v : List (Rung m)) (s : SymPoly 2 ℤ) : ∃ y ∈ Algebra.adjoin ℤ {foamCell (some ℓ) v .param []},
      ∀ w ∈ Finsupp.supported K K {s | IsPath Colouring.fits Colouring.rungMove (some ℓ) v s},
        Colouring.evaluation (dotVar φ) y w = φ s.1 • w := by
  obtain ⟨f, hf⟩ := exists_expand_eq s
  rw [hφθ, ← hf]
  clear hf s
  induction f using Polynomial.induction_on with
  | C a =>
    refine ⟨a • 1, Subalgebra.smul_mem _ (one_mem _) a, fun w _ => ?_⟩
    rw [evaluation_zsmul]
    simp [Colouring.evaluation]
  | add f g hf hg =>
    obtain ⟨y, hy, hf⟩ := hf
    obtain ⟨z, hz, hg⟩ := hg
    refine ⟨y + z, add_mem hy hz, fun w hw => ?_⟩
    simp only [Colouring.evaluation, map_add, LinearMap.add_apply, add_smul] at hf hg ⊢
    rw [hf w hw, hg w hw]
  | monomial k a ih =>
    obtain ⟨y, hy, h⟩ := ih
    refine ⟨y * foamCell (some ℓ) v .param [], mul_mem hy (Algebra.subset_adjoin rfl),
      fun w hw => ?_⟩
    have e : Colouring.evaluation (dotVar φ) (foamCell (some ℓ) v .param []) w =
        (θ Polynomial.X ^ 2) • w :=
      map_eq_of_mem_supported _ ((θ Polynomial.X ^ 2) • LinearMap.id) (fun t ht => by
        rw [evaluation_param ht.1.length_eq, dotVar, neg_sq, ← h0]
        rfl) hw
    rw [Colouring.evaluation] at h e ⊢
    rw [pathOp_mul, LinearMap.comp_apply, h w hw, map_smul, e, smul_smul]
    congr 1
    simp [pow_succ, mul_assoc]

/-- A combination of foams that multiplies the coloured ladders by a number does so with the entries
of a matrix. -/
theorem cellMatrix_mul_of_smul {φ : MvPolynomial (Fin 2) ℤ →+* K} (hφ : φ (X 0) ≠ φ (X 1)) {a : K}
    {p q : Rows m} {H₀ H : ℤ × ℤ →₀ ℤ} (hp : Shows ℓ p H₀) {c y : Cell m}
    (hc : c ∈ foamCells (some ℓ) p.reduceOption v)
    (hy : ∀ w ∈ Finsupp.supported K K {s | IsPath Colouring.fits Colouring.rungMove (some ℓ) v s},
      Colouring.evaluation (dotVar φ) y w = a • w) (b₀ : HeightFamily H₀ 2) (b : HeightFamily H 2) :
    cellMatrix φ p q H₀ H (c * y) b₀ b = a * cellMatrix φ p q H₀ H c b₀ b := by
  classical
  have e : Colouring.evaluation (dotVar φ) (c * y) (single (rowPath b₀.1 p 0) 1) = _ :=
    (DFunLike.congr_fun (pathOp_mul _ c y) _).trans (hy _ (pathOp_mem_paths Colouring.fits_step
      (Colouring.pieceValue_mem (dotVar_ne hφ)) hc
        (Finsupp.single_mem_supported K 1 (isPath_rowPath hp b₀))))
  rw [cellMatrix_apply, cellMatrix_apply, e, Finsupp.smul_apply, smul_eq_mul, mul_left_comm,
    mul_div_assoc, mul_ite, mul_zero]
  rfl

/-! ### The factors of the rungs -/

namespace AllWebs

variable {w w' : Rows m} {H : ℤ × ℤ →₀ ℤ} {δ : K}

/-- The heights at a level of a ladder are those of its colouring. -/
theorem apply_eq_pairOf (hH : Shows ℓ w H) {j : ℕ} (hj : j ≤ w.length)
    (left : ∀ i j : ℤ, i ≤ 0 → H (i, j) = 0) (b : HeightFamily H 2) (x : Fin 2) {i : ℕ}
    (hi : i ≤ m) : b.1 x (i, j) = pairOf (levelColouring m b.1 j) x i := by
  induction i with
  | zero => exact (family_eq_zero left b x le_rfl).trans (pairOf_of_nonpos _ _ le_rfl).symm
  | succ i ih =>
    have h₁ := apply_succ b.2 hH hj x ⟨i, hi⟩
    have h₂ := pairOf_succ (levelColouring m b.1 j) x ⟨i, hi⟩
    push_cast
    rw [h₁, h₂, ih (by omega)]
    cases levelColouring m b.1 j (finTwoEquiv x) ⟨i, hi⟩ <;> rfl

/-- The factor of a coloured rung. -/
theorem rungWeight_eq (hH : Shows ℓ w H) {j : ℕ} (hj : j ≤ w.length)
    (left : ∀ i j : ℤ, i ≤ 0 → H (i, j) = 0) (b : HeightFamily H 2) (r : Rung m) (L : Colouring m) :
    rungWeight δ r L (levelColouring m b.1 j) = (rungGauge δ b.1 j r)⁻¹ := by
  cases r with
  | double a => simp [rungWeight, rungGauge]
  | single a =>
    rw [rungWeight, stepFactor, rungGauge_single (c := pairOf (levelColouring m b.1 j) 1 (a.2 : ℕ))]
    have h := apply_eq_pairOf hH hj left b 1 (i := a.2 + 1) (by omega)
    push_cast at h
    rw [h, (pairOf_node _ _ _).1]
    rfl

/-- **The factor of a coloured ladder.** -/
theorem chainWeight_rungWeight (hH : Shows ℓ (w ++ w') H) (left : ∀ i j : ℤ, i ≤ 0 → H (i, j) = 0)
    (b : HeightFamily H 2) :
    chainWeight (rungWeight δ) w'.reduceOption (rowPath b.1 w' w.length) =
      (rowGauge δ b.1 w' w.length)⁻¹ := by
  induction w' generalizing w with
  | nil => simp [chainWeight, rowGauge]
  | cons r w' ih =>
    have hH' : Shows ℓ (w ++ [r] ++ w') H := by simpa using hH
    have h := ih hH'
    have e := rowPath_eq_cons hH' b
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add, Nat.cast_add,
      Nat.cast_one] at h e
    cases r with
    | none => exact h
    | some r =>
      have hr := rungWeight_eq (δ := δ) hH (j := w.length + 1) (by simp) left b r
        (levelColouring m b.1 w.length)
      push_cast at hr
      rw [rowPath, rowGauge, mul_inv, ← h, ← hr, e]
      rfl

/-- **The evaluation of a foam between ladders** as one between webs. -/
theorem evaluation_ladderCell_rowPath {φ : MvPolynomial (Fin 2) ℤ →+* RatFunc ℚ}
    (h₀ : φ (X 0) = oppositeVars 0) (h₁ : φ (X 1) = oppositeVars 1) {p q : Rows m}
    {G₀ G : ℤ × ℤ →₀ ℤ} (hp : Shows ℓ p G₀) (hq : Shows ℓ q G)
    (left : ∀ i j : ℤ, i ≤ 0 → G₀ (i, j) = 0 ∧ G (i, j) = 0) {c : Sl2.Cell m}
    (hc : c ∈ foamCells (some ℓ) p.reduceOption q.reduceOption) {b₀ : HeightFamily G₀ 2}
    {b : HeightFamily G 2} (hb : IsOutside m p.length b₀.1 b.1) :
    evaluation oppositeVars (ladderCell ℤ c) (single ((rowPath b₀.1 p 0).map pairOf) 1)
      ((rowPath b.1 q 0).map pairOf) = cellMatrix φ p q G₀ G c b₀ b := by
  have hd : dotVar φ = Colouring.genericVar := funext fun p => by
    cases p
    · exact congrArg Neg.neg h₀
    · exact (congrArg Neg.neg h₁).trans (neg_neg _)
  have hδ := oppositeVars_sub_ne_zero
  have e := DFunLike.congr_fun (evaluation_ladderCell hc (Finsupp.single_mem_supported _ 1
    (isPath_rowPath hp b₀))) ((rowPath b.1 q 0).map pairOf)
  have e₀ := chainWeight_rungWeight (w := []) (δ := oppositeVars 0 - oppositeVars 1) hp
    (fun i j h => (left i j h).1) b₀
  have e₁ := chainWeight_rungWeight (w := []) (δ := oppositeVars 0 - oppositeVars 1) hq
    (fun i j h => (left i j h).2) b
  simp only [List.length_nil, Nat.cast_zero] at e₀ e₁
  have g₀ := rowGauge_ne_zero hδ b₀.1 p 0
  have g₁ := rowGauge_ne_zero hδ b.1 q 0
  rw [pathTranslate_single, map_smul, Finsupp.smul_apply, pathTranslate_apply _ _ pairOf_injective,
    e₀, e₁, smul_eq_mul] at e
  rw [cellMatrix_apply, if_pos hb, hd, h₀, h₁]
  field_simp at e ⊢
  exact e

/-- The evaluation of foams keeps the ends of colourings. -/
theorem ends_of_evaluation_ne_zero {L : Type*} [Field L] {y : Fin 2 → L} {z : Option Level}
    {u v : List Row} {σ : Cell} (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z u v)
    {s t : List Pair} (hs : IsPath fits rowStep z u s) (ht : evaluation y σ (single s 1) t ≠ 0) :
    IsPath fits rowStep z v t ∧ t.head? = s.head? ∧ t.getLast? = s.getLast? :=
  (Finsupp.mem_supported L _).1 (pathOp_mem_ends (fun _ _ _ _ => fits_act) (value_gen_mem y) hσ
    (Finsupp.single_mem_supported L (1 : L) (show s ∈ {r | IsPath fits rowStep z u r ∧
      r.head? = s.head? ∧ r.getLast? = s.getLast?} from ⟨hs, rfl, rfl⟩)))
    (Finsupp.mem_support_iff.2 ht)

/-- **Finitely many foams** between two ladders generate all foams between them, up to the
relations. The coefficients are polynomials in the parameter. -/
theorem exists_generators {x : Option (Labels m)} (hu : wordAct Rung.act u x ≠ none)
    (huv : wordAct Rung.act v x = wordAct Rung.act u x) :
    ∃ (n : ℕ) (e : Fin n → Sl2.Cell m), (∀ i, e i ∈ foamCells x u v) ∧
      cells ℤ Row.act Gen.reg Gen.dom Gen.cod (x.map labelLevel) (u.map rungRow) (v.map rungRow) ≤
        Submodule.map (ladderCell ℤ).toLinearMap (Submodule.span ℤ {c | ∃ i,
          ∃ y ∈ Algebra.adjoin ℤ {Sl2.foamCell x v .param []}, c = e i * y}) ⊔
            ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) (x.map labelLevel)
              (u.map rungRow) (v.map rungRow) := by
  rcases x with _ | ℓ
  · exact (hu (wordAct_none u)).elim
  obtain ⟨ℓ', hu⟩ := Option.ne_none_iff_exists'.1 hu
  have hv := huv.trans hu
  let θ : Polynomial ℤ →+* RatFunc ℚ :=
    (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  let φ : MvPolynomial (Fin 2) ℤ →+* RatFunc ℚ :=
    θ.comp (MvPolynomial.aeval ![Polynomial.X, -Polynomial.X]).toRingHom
  have hθ : θ Polynomial.X = RatFunc.X := by simp [θ]
  have h₀ : φ (X 0) = RatFunc.X := by simp [φ, hθ]
  have h₁ : φ (X 1) = -RatFunc.X := by simp [φ, hθ]
  have hX := transcendental_of_injective (θ := θ) ((RatFunc.algebraMap_injective ℚ).comp
    (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int))
  rw [hθ, ← h₀] at hX
  have hφ : φ (X 0) ≠ φ (X 1) := fun h => oppositeVars_sub_ne_zero
    (sub_eq_zero.2 (h₀.symm.trans (h.trans h₁)))
  have hx : φ (X 0) + φ (X 1) = 0 := by rw [h₀, h₁, add_neg_cancel]
  obtain ⟨n, e, he, H⟩ := exists_coefficients_of_composites hu hv
  refine ⟨n, e, he, Submodule.span_le.2 ?_⟩
  rintro _ ⟨D, hD, rfl⟩
  have hσ : (D.map (FreeAlgebra.ι ℤ)).prod ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod
      (some (labelLevel ℓ)) (u.map rungRow) (v.map rungRow) := Submodule.subset_span ⟨D, hD, rfl⟩
  obtain ⟨N₁, hN₁⟩ := (isDrawn_diagram hD).2
  obtain ⟨N₂, hN₂⟩ := exists_moveHom_draw_single hφ hx (isFinite_labelLevel ℓ) hσ
  generalize (D.map (FreeAlgebra.ι ℤ)).prod = σ at *
  let N := N₁ + N₂ + m + u.length + v.length + 1
  have hp (u : List (Rung m)) (K : ℕ) : (u.map some ++ List.replicate K none).reduceOption = u := by
    simp [List.reduceOption]
  obtain ⟨G₀, G, B, hG, left, right, hB, hF⟩ := H _ _ (N + 1) (N + 1) (hp u v.length)
    (hp v u.length) (by simp [add_comm])
  have right₀ := fun i j h h' h₁ h₂ => (right i j h h' h₁ (by simpa using h₂)).1
  have right₁ : ∀ i j : ℤ, m ≤ i → i ≤ m + (N + 1 : ℕ) → -((N + 1 : ℕ) : ℤ) ≤ j →
      j ≤ v.length + u.length + (N + 1 : ℕ) → G (i, j) = G (m, 0) := fun i j h h' h₁ h₂ =>
    (right i j h h' h₁ (by simpa [add_comm (v.length : ℤ)] using h₂)).2
  have left₀ : ∀ i j : ℤ, i ≤ 0 → G₀ (i, j) = 0 := fun i j h => (left i j h).1
  have hlow : ∀ z ∈ box N, G₀ z = height (labelLevel ℓ) (u.map rungRow) z := fun z hz =>
    eq_height_of_mem_box hG.shows left₀ right₀ (by simpa using hG.isStraight) N.le_succ N.le_succ hz
  have hup := eq_add_height hG (add_comm ..) (left 0 0 le_rfl).1
  obtain ⟨f, hf⟩ := hN₁ N (by omega) G₀ G 0 (fun p hp => by rw [hlow p hp, zero_add]) hup
  obtain ⟨r, hr⟩ := hF (θ := θ) (φ := φ) (fun _ => rfl) hx hX (R := box N) (fun z hz => by
    rw [mem_box] at hz
    push_cast
    omega) hf
  choose y hy hy' using fun i => exists_evaluation_eq_smul (φ := φ) (θ := θ) (ℓ := ℓ)
    (fun _ => rfl) (h₀.trans hθ.symm) v (r i)
  have hparam : Sl2.foamCell (some ℓ) v .param [] ∈ foamCells (some ℓ) v v :=
    foamCell_mem_of_eq (by simp) (by simp)
  have hc : ∑ i, e i * y i ∈ foamCells (some ℓ) u v :=
    sum_mem fun i _ => mul_mem_cells (he i) (mem_foamCells_of_mem_adjoin hparam (hy i))
  suffices h : ladderCell ℤ (∑ i, e i * y i) - σ ∈
      ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) (some (labelLevel ℓ))
        (u.map rungRow) (v.map rungRow) from
    Submodule.mem_sup.2 ⟨_, ⟨∑ i, e i * y i, sum_mem fun i _ =>
      Submodule.subset_span ⟨i, y i, hy i, rfl⟩, rfl⟩, _, neg_mem h, by simp⟩
  have hc' : ladderCell ℤ (∑ i, e i * y i) ∈ _ := ladderCell_mem_cells hc
  refine (mem_ideal_iff_evaluation (sub_mem hc' hσ)).2 fun s hs => ?_
  obtain ⟨s, hs', rfl⟩ := (isPath_map_rungRow hu).1 hs
  rw [evaluation, map_sub, LinearMap.sub_apply, sub_eq_zero, ← evaluation, ← evaluation]
  ext t
  by_cases ht : IsPath fits rowStep (some (labelLevel ℓ)) (v.map rungRow) t ∧
    t.head? = (s.map pairOf).head? ∧ t.getLast? = (s.map pairOf).getLast?
  swap
  · rw [of_not_not fun h => ht (ends_of_evaluation_ne_zero hc' hs h),
      of_not_not fun h => ht (ends_of_evaluation_ne_zero hσ hs h)]
  obtain ⟨ht, h₂, h₃⟩ := ht
  obtain ⟨t, ht', rfl⟩ := (isPath_map_rungRow hv).1 ht
  have hinj := Option.map_injective pairOf_injective (α := Colouring m)
  rw [List.head?_map, List.head?_map] at h₂
  rw [List.getLast?_map, List.getLast?_map] at h₃
  obtain ⟨b₀, hb₀, b, rfl, rfl, hb⟩ := hB s t hs' ht' (hinj h₂) (hinj h₃)
  rw [evaluation_ladderCell_rowPath h₀ h₁ hG.shows hG.showsTop left (by rwa [hp, hp]) hb,
    map_rowPath_eq_pairs hG.shows left₀ right₀ (n := N) (by omega) (by omega) N.le_succ,
    map_rowPath_eq_pairs hG.showsTop (fun i j h => (left i j h).2) right₁ (n := N) (by omega)
      (by omega) N.le_succ]
  have hout : ∀ x, ∀ p : ℤ × ℤ, N ≤ |p.1| ∨ N ≤ |p.2| → b.1 x p = b₀.1 x p :=
    fun x p hp => hb x _ _ (by
      simp only [List.length_append, List.length_map, List.length_replicate]
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hp
      omega)
  have e₀ := hN₂ N (by omega) G₀ G hlow hup b₀ b
    (fun x => family_eq_zero left₀ b₀ x (by omega)) hout
  simp only [List.length_map] at e₀
  have hv : (fun x => φ (X x)) = oppositeVars := by
    funext x
    fin_cases x
    exacts [h₀, h₁]
  rw [← hv, ← e₀, hr b₀ hb₀ b hb, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact cellMatrix_mul_of_smul hφ hG.shows (by rw [hp]; exact he i) (hy' i) b₀ b

/-- **All foams between two ladders** are combinations of foams between ladders, up to the
relations. -/
theorem exists_ladderCell {x : Option (Labels m)} (hu : wordAct Rung.act u x ≠ none)
    (huv : wordAct Rung.act v x = wordAct Rung.act u x) {c' : Cell}
    (hc' : c' ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (x.map labelLevel) (u.map rungRow)
      (v.map rungRow)) : ∃ c ∈ foamCells x u v, ladderCell ℤ c - c' ∈
        ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) (x.map labelLevel)
          (u.map rungRow) (v.map rungRow) := by
  obtain ⟨n, e, he, H⟩ := exists_generators hu huv
  obtain ⟨_, ⟨c, hc, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (H hc')
  refine ⟨c, Submodule.span_le.2 ?_ hc, by simpa using neg_mem hz⟩
  rintro _ ⟨i, y, hy, rfl⟩
  exact mul_mem_cells (he i) (mem_foamCells_of_mem_adjoin
    (foamCell_mem_of_eq (by simp) (by simp)) hy)

end AllWebs

end FoamCat.Sl2
