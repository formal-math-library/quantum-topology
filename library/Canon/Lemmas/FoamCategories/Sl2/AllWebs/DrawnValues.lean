/-
The values of the surfaces of foams between all sl2 webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.MoveValues
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.SeenColourings
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.StretchValues

/-!
# The values of the surfaces of foams

A combination of foams between two webs is drawn in every closed web in which the lower web is seen
in a large square, with nothing on its left. The operator of the surfaces acts on the colourings
that are seen there as the evaluation of the foams does.

* `FoamCat.Sl2.AllWebs.actsBy_draw`: **the values.**
* `FoamCat.Sl2.AllWebs.exists_moveHom_draw_single`: the entries of the matrices.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open FreeAlgebra (ι)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {n : ℕ} {q : ℤ × ℤ} {ε : ℤ}
  {S : Finset (Fin 2)} {b : Fin 2 → ℤ × ℤ →₀ ℤ} {h : Level} {u v : List Row}

/-! ### Elementary foams -/

/-- The pair in a square is seen in the closed web. -/
theorem isSeen_squarePair (n : ℕ) (b : Fin 2 → ℤ × ℤ →₀ ℤ) : IsSeen n (squarePair (n + 1) b) b :=
  ⟨0, Even.zero, fun x q hq => by rw [squarePair, nearest_of_mem_box hq]; simp⟩

/-- A raised pair in a square. -/
theorem squarePair_raisePair (hq : q ∈ box n) :
    squarePair (n + 1) (raisePair q ε S b) = raiseAt (squarePair (n + 1) b) q ε S := by
  funext x p
  have : nearest (n + 1) p = q ↔ p = q := by
    rw [mem_box] at hq
    simp only [nearest, Prod.ext_iff, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]
    omega
  simp only [squarePair, raisePair, raiseAt, Finsupp.add_apply, Finsupp.single_apply,
    eq_comm (a := q), this]
  by_cases h : p = q <;> simp [h]

/-- What is seen of a raised pair. -/
theorem seen_raisePair (hq : q ∈ box n) {k : ℕ} {o : Fin 2 → ℤ × ℤ →₀ ℤ} {f : List Pair → K} :
    seen (n + 1) k o f (raisePair q ε S b) =
      seen (n + 1) k o (fun _ => f (pairs (raiseAt (squarePair (n + 1) b) q ε S) 0 (k + 1))) b := by
  have : ∀ x, ∀ p : ℤ × ℤ, ((n + 1 : ℕ) : ℤ) ≤ |p.1| ∨ ((n + 1 : ℕ) : ℤ) ≤ |p.2| →
      raisePair q ε S b x p = b x p := fun x p hp => by
    rw [raisePair, Finsupp.add_apply, Finsupp.single_eq_of_ne, add_zero]
    rintro rfl
    obtain ⟨h₁, h₂⟩ := hq
    push_cast at hp
    omega
  simp only [seen, squarePair_raisePair hq]
  congr 1
  exact propext (forall_congr' fun x => forall_congr' fun p => imp_congr_right fun hp => by
    rw [this x p hp])

/-- The level below the rows `u` of a web. -/
theorem wordAct_eq_height (hv : (wordAct Row.act v (some h)).isSome) (u : List Row) :
    wordAct Row.act v (some h) = some fun i => height h (u ++ v) (i, u.length) := by
  obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.1 hv
  rw [hh', (eq_height_of_wordAct hh').1]
  exact congrArg some (funext fun i => by simpa using (height_append (u := u) i 0).symm)

/-- **Membranes** act on what is seen in a square as on the colourings of the web. -/
theorem actsBy_membrane (hφ : φ (X 0) ≠ φ (X 1)) (hh : IsFinite h) {r' r : Row} {i c : ℤ}
    (hv : (wordAct Row.act v (some h)).isSome) (hc : c.natAbs = 1 ∨ c.natAbs = 2) :
    ActsBy φ h (u ++ [r', r] ++ v) (u ++ [r' - single i c, r + single i c] ++ v)
      (ι _ (.membrane (i, u.length + 1) c))
      (evaluation (fun x => φ (X x)) (foamCell (some h) u (.membrane r' r i c) v)) := by
  classical
  obtain ⟨N, hN⟩ := hh.exists_height_nearest (u ++ [r', r] ++ v)
  refine ⟨max N (i.natAbs + u.length + 2), fun n hn H₀ H h₀ hH o ho w f hw b => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hq : (i, (u.length : ℤ) + 1) ∈ box n := mem_box.2 (by dsimp only; omega)
  have hcol : Colours (height h (u ++ [r', r] ++ v)) (squarePair (n + 1) b.1) :=
    colours_squarePair h₀ (hN _ (by omega)).1 b
  obtain rfl : H = H₀ + single (i, (u.length : ℤ) + 1) c := Finsupp.ext fun p => by
    rw [hH, height_membrane, Finsupp.add_apply, Finsupp.single_apply]
    simp only [eq_comm (a := p)]
    ring
  have ev := evaluation_membrane (fun x => φ (X x)) (a := 0) (u := u) (v := v) (z := some h)
    (i := i) (r' := r') (r := r) hcol (hasRows_height ..)
    (by simpa using wordAct_eq_height hv (u ++ [r', r])) hc (q := (i, (u.length : ℤ) + 1)) (by simp)
    (n := (u ++ [r', r] ++ v).length + 1) (by simp; ring)
  have hseen := isSeen_squarePair n b.1
  rw [moveHom_ι]
  simp only [moveOp, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  have key : ∀ S : Finset (Fin 2), S.card = c.natAbs ∧
      IsTame (i, (u.length : ℤ) + 1) (raisePair (i, (u.length : ℤ) + 1) c.sign S b.1) →
        w (raisePair (i, (u.length : ℤ) + 1) c.sign S b.1) =
          seen (n + 1) (u ++ [r', r] ++ v).length o (fun _ => f (pairs (raiseAt
            (squarePair (n + 1) b.1) (i, (u.length : ℤ) + 1) c.sign S) 0
              ((u ++ [r', r] ++ v).length + 1))) b.1 := fun S hS => by
    rw [hw ⟨_, (isHeightFamily_raisePair_iff (by omega) b S).2 hS⟩, seen_raisePair hq]
    simp
  rw [Finset.sum_congr rfl fun S hS => congrArg _ (key S (Finset.mem_filter.1 hS).2)]
  by_cases ho : ∀ x, ∀ p : ℤ × ℤ, ((n + 1 : ℕ) : ℤ) ≤ |p.1| ∨ ((n + 1 : ℕ) : ℤ) ≤ |p.2| →
      b.1 x p = o x p
  · simp only [seen, if_pos ho]
    rw [ev, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [apply_ite (Finsupp.linearCombination K f), Finsupp.linearCombination_single, map_zero,
      hseen.specialValue_stepWeight hφ hq, smul_eq_mul]
    exact if_congr (and_congr_right fun _ => hseen.raise.isTame_iff hq) rfl rfl
  · simp only [seen, if_neg ho, mul_zero, Finset.sum_const_zero]

variable {w : List Row} {F : FreeAlgebra (SymPoly 2 ℤ) Move} {E : Module.End K (List Pair →₀ K)}

/-- Combinations of foams that multiply every colouring by a number. -/
theorem actsBy_of_smul (hh : IsFinite h) (m : (Fin 2 → ℤ × ℤ → ℤ) → K)
    (hF : ∃ N, ∀ n ≥ N, ∀ v b, moveHom φ F v b = m (squarePair n b) * v b)
    (hE : ∀ b, Colours (height h w) b →
      E (single (pairs b 0 (w.length + 1)) 1) = m b • single (pairs b 0 (w.length + 1)) 1) :
    ActsBy φ h w w F E := by
  obtain ⟨N, hN⟩ := hh.exists_height_nearest w
  obtain ⟨N', hF⟩ := hF
  refine ⟨max N N', fun n hn H₀ H h₀ hH o ho v f hv b => ?_⟩
  obtain rfl : H = H₀ := Finsupp.ext fun p => by simp [hH]
  rw [hF n (by omega), hv]
  simp only [seen, hE _ (colours_squarePair h₀ (hN n (by omega)).1 b), map_smul,
    Finsupp.linearCombination_single, smul_eq_mul, one_mul, mul_ite, mul_zero]

/-- Dots multiply a colouring by the variables of the pigments on their edge. -/
theorem actsBy_dot (hh : IsFinite h) (s : Segment) (hE : ∀ b, Colours (height h w) b →
    E (single (pairs b 0 (w.length + 1)) 1) =
      (-∑ x, if b x (leftBrick s) = b x (rightBrick s) then 0 else φ (X x)) •
        single (pairs b 0 (w.length + 1)) 1) : ActsBy φ h w w (-ι _ (.dot s)) E := by
  have hbox : ∃ N : ℕ, ∀ n ≥ N, leftBrick s ∈ box n ∧ rightBrick s ∈ box n := by
    obtain ⟨⟨i, j⟩, k⟩ := s
    refine ⟨i.natAbs + j.natAbs + 1, fun n hn => ?_⟩
    simp only [mem_box]
    fin_cases k <;> simp [leftBrick, rightBrick] <;> omega
  obtain ⟨N, hN⟩ := hbox
  refine actsBy_of_smul hh _ ⟨N, fun n hn v b => ?_⟩ hE
  obtain ⟨hl, hr⟩ := hN n hn
  simp only [map_neg, moveHom_ι, LinearMap.neg_apply, Pi.neg_apply, moveOp_dot_apply, neg_mul,
    squarePair, nearest_of_mem_box hl, nearest_of_mem_box hr, jump, sub_eq_zero]

/-- A placed elementary foam. -/
theorem ι_eq_foamCell {l : Layer Row Gen} {x : Option Level}
    (hreg : l.2.1.reg = wordAct Row.act l.2.2 x) :
    ι ℤ l = foamCell x l.1 l.2.1.1.2.2.2 l.2.2 := by
  rw [foamCell, ← hreg, Gen.reg]
  dsimp only
  rw [dif_pos l.2.1.2]
  rfl

/-- **The surface of an elementary foam** acts on what is seen in a square as the foam does. -/
theorem actsBy_layer (hφ : φ (X 0) ≠ φ (X 1)) (hx : φ (X 0) + φ (X 1) = 0) (hh : IsFinite h)
    {l : Layer Row Gen} (hreg : l.2.1.reg = wordAct Row.act l.2.2 (some h)) :
    ActsBy φ h (l.1 ++ l.2.1.dom ++ l.2.2) (l.1 ++ l.2.1.cod ++ l.2.2) (draw (ι ℤ l))
      (evaluation (fun x => φ (X x)) (ι ℤ l)) := by
  rw [draw, FreeAlgebra.lift_ι_apply, ι_eq_foamCell hreg]
  obtain ⟨u, ⟨⟨h', s, t, P⟩, hP⟩, v⟩ := l
  simp only [Gen.dom, Gen.cod, Gen.reg] at hreg ⊢
  have hv : (wordAct Row.act v (some h)).isSome := by rw [← hreg]; rfl
  cases P with
  | sphere =>
    refine actsBy_of_smul hh (fun _ => φ (X 0) ^ 2) ⟨0, fun n _ v b => ?_⟩ fun b _ => ?_
    · have h₁ : φ (X 1) = -φ (X 0) := by linear_combination hx
      simp only [Piece.draw, Algebra.algebraMap_eq_smul_one, moveHom_smul, map_one, sphereValue,
        map_add, map_mul, map_pow, h₁, LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    · have e : pairs b 0 ((u ++ [] ++ v).length + 1) = pairs b 0 u.length ++
          [fun p i => b p (i, u.length)] ++ pairs b (u.length + 1) v.length := by
        rw [List.append_nil, List.length_append, add_right_comm, pairs_add, pairs_add]
        push_cast
        rw [zero_add, zero_add]
        rfl
      rw [e, evaluation_foamCell _ hreg.symm hP (length_pairs ..) (length_pairs ..),
        Finsupp.smul_single, smul_eq_mul, mul_one]
      exact embed_single ..
  | dot i =>
    refine actsBy_dot hh ((i, u.length), 1) fun b hb => ?_
    have := evaluation_dot (x := fun x => φ (X x)) hx hb (u := u) (v := v) (i := i) (a := 0)
      (z := some h) (j := u.length) (by simp) (by simpa using wordAct_eq_height hv u)
      (n := (u ++ [] ++ v).length + 1) (by simp; ring)
    rw [this]
    simp [leftBrick, rightBrick, eq_comm]
  | rowDot r i t =>
    refine actsBy_dot hh _ fun b hb => ?_
    have := evaluation_rowDot (x := fun x => φ (X x)) hx hb (u := u) (v := v) (i := i) (r := r)
      (a := 0) (z := some h) (j := u.length) (hasRows_height ..) (by simp)
      (by simpa using wordAct_eq_height hv (u ++ [r])) t (n := (u ++ [r] ++ v).length + 1)
      (by simp; ring)
    rw [this]
    refine congrArg (-· • _) (Finset.sum_congr rfl fun x _ => ?_)
    cases t <;> simp [leftBrick, rightBrick, eq_comm]
  | stretch =>
    rw [List.append_nil, List.append_assoc]
    exact (actsBy_stretch hφ hh hv _).1
  | shrink =>
    rw [List.append_nil, List.append_assoc]
    exact (actsBy_stretch hφ hh hv _).2
  | membrane r' r i c => exact actsBy_membrane hφ hh hv hP.2.2

/-! ### Combinations of diagrams -/

variable {F' : FreeAlgebra (SymPoly 2 ℤ) Move} {E' : Module.End K (List Pair →₀ K)}

/-- Composites. -/
theorem ActsBy.mul (huv : u.sum = v.sum) (h₁ : ActsBy φ h u v F E) (h₂ : ActsBy φ h v w F' E') :
    ActsBy φ h u w (F * F') (E' ∘ₗ E) := by
  obtain ⟨M, hM⟩ := exists_height_eq (h := h) huv
  obtain ⟨N, hN⟩ := h₁
  obtain ⟨N', hN'⟩ := h₂
  refine ⟨max N N', fun n hn H₀ H h₀ hH => ?_⟩
  obtain ⟨H₁, hH₁⟩ := exists_replaced H₀ hM
  exact (hN n (le_of_max_le_left hn) H₀ H₁ h₀ hH₁).mul (hN' n (le_of_max_le_right hn) H₁ H
    (fun p hp => by rw [hH₁, h₀ p hp]; ring) fun p => by rw [hH₁, hH]; ring)

/-- Sums. -/
theorem ActsBy.add (h₁ : ActsBy φ h u v F E) (h₂ : ActsBy φ h u v F' E') :
    ActsBy φ h u v (F + F') (E + E') := by
  obtain ⟨N, hN⟩ := h₁
  obtain ⟨N', hN'⟩ := h₂
  exact ⟨max N N', fun n hn H₀ H h₀ hH => (hN n (le_of_max_le_left hn) H₀ H h₀ hH).add
    (hN' n (le_of_max_le_right hn) H₀ H h₀ hH)⟩

/-- Multiples. -/
theorem ActsBy.zsmul (h₁ : ActsBy φ h u v F E) (c : ℤ) : ActsBy φ h u v (c • F) (c • E) := by
  obtain ⟨N, hN⟩ := h₁
  exact ⟨N, fun n hn H₀ H h₀ hH => (hN n hn H₀ H h₀ hH).zsmul c⟩

/-- The surface of a diagram of elementary foams. -/
theorem actsBy_diagram (hφ : φ (X 0) ≠ φ (X 1)) (hx : φ (X 0) + φ (X 1) = 0) (hh : IsFinite h)
    {D : List (Layer Row Gen)} (hD : IsDiag Row.act Gen.reg Gen.dom Gen.cod (some h) u v D) :
    ActsBy φ h u v (draw (D.map (ι ℤ)).prod)
      (evaluation (fun x => φ (X x)) (D.map (ι ℤ)).prod) := by
  induction D generalizing u with
  | nil =>
    obtain rfl := isDiag_nil_iff.1 hD
    refine ⟨0, fun n _ H₀ H _ hH => ?_⟩
    obtain rfl : H = H₀ := Finsupp.ext fun p => by simp [hH]
    simpa [evaluation] using Acts.one
  | cons l D ih =>
    obtain ⟨hreg, -, rfl, hD'⟩ := isDiag_cons_iff.1 hD
    rw [List.map_cons, List.prod_cons, map_mul, evaluation_mul]
    exact (actsBy_layer hφ hx hh hreg).mul
      (by simp only [List.sum_append, Gen.dom, Gen.cod, l.2.1.1.2.2.2.sum_eq]) (ih hD')

/-- **The surfaces of a combination of foams** act on the colourings that are seen in closed webs as
the foams do. -/
theorem actsBy_draw (hφ : φ (X 0) ≠ φ (X 1)) (hx : φ (X 0) + φ (X 1) = 0) (hh : IsFinite h)
    {σ : Cell} (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v) :
    ActsBy φ h u v (draw σ) (evaluation (fun x => φ (X x)) σ) := by
  induction hσ using Submodule.span_induction with
  | mem σ h =>
    obtain ⟨D, hD, rfl⟩ := h
    exact actsBy_diagram hφ hx hh hD
  | zero =>
    refine ⟨0, fun n _ H₀ H _ _ => ?_⟩
    simpa [evaluation] using Acts.zero
  | add σ τ _ _ h₁ h₂ =>
    rw [map_add, evaluation_add]
    exact h₁.add h₂
  | smul a σ _ h₁ =>
    rw [map_smul, evaluation, map_smul]
    exact h₁.zsmul a

/-- A coefficient as a linear map. -/
theorem linearCombination_single_apply (t : List Pair) :
    Finsupp.linearCombination K (fun s => single s (1 : K) t) = Finsupp.lapply t := by
  ext s
  simp

/-- **The entries** of the operator of the surfaces are the coefficients of the evaluation, at
colourings of closed webs that are equal outside a large square. -/
theorem exists_moveHom_draw_single (hφ : φ (X 0) ≠ φ (X 1)) (hx : φ (X 0) + φ (X 1) = 0)
    (hh : IsFinite h) {σ : Cell}
    (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H₀ H : ℤ × ℤ →₀ ℤ, (∀ p ∈ box n, H₀ p = height h u p) →
      (∀ p, H p = H₀ p + (height h v p - height h u p)) →
        ∀ (b₀ : HeightFamily H₀ 2) (b : HeightFamily H 2), (∀ x, b₀.1 x (-(n : ℤ), -(n : ℤ)) = 0) →
          (∀ x, ∀ p : ℤ × ℤ, n ≤ |p.1| ∨ n ≤ |p.2| → b.1 x p = b₀.1 x p) →
            moveHom φ (draw σ) (Pi.single b.1 1) b₀.1 = evaluation (fun x => φ (X x)) σ
              (single (pairs (squarePair n b₀.1) 0 (u.length + 1)) 1)
                (pairs (squarePair n b.1) 0 (v.length + 1)) := by
  classical
  obtain ⟨N, hN⟩ := actsBy_draw hφ hx hh hσ
  obtain ⟨N', hN'⟩ := hh.exists_height_nearest v
  refine ⟨max N N', fun n hn H₀ H h₀ hH b₀ b hb₀ hb => ?_⟩
  have key := hN n (le_of_max_le_left hn) H₀ H h₀ hH b₀.1 hb₀ (Pi.single b.1 1)
    (fun s => single s 1 (pairs (squarePair n b.1) 0 (v.length + 1))) (fun a => ?_) b₀
  · rw [key, seen, if_pos fun _ _ _ => rfl, linearCombination_single_apply]
    rfl
  · by_cases hab : a = b
    · subst hab
      rw [seen, if_pos hb, Pi.single_eq_same, Finsupp.single_eq_same]
    · rw [seen, Pi.single_eq_of_ne fun h => hab (Subtype.ext h)]
      split_ifs with ha
      · rw [Finsupp.single_eq_of_ne]
        exact fun h => hab (eq_of_pairs_eq (fun p hp => by rw [hH, h₀ p hp]; ring)
          (hN' n (le_of_max_le_right hn)).1 (fun x p hp => (ha x p hp).trans (hb x p hp).symm)
            h.symm)
      · rfl

end FoamCat.Sl2.AllWebs
