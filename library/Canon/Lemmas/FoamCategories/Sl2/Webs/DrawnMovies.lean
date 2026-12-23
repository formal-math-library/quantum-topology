/-
The surfaces of composites of sl2 foams as movies of webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Action
import Canon.Lemmas.FoamCategories.Sl2.Webs.LadderMatrices
import Canon.Lemmas.FoamCategories.Sl2.Webs.MembraneDegrees

/-!
# The surfaces of composites as movies

A composite of elementary foams between ladders is drawn in brick webs by membranes and dots.  So up
to a symmetric polynomial its matrix is that of a movie, and the degrees agree.

* `FoamCat.Sl2.IsMembrane.exists_stepMatrix`: a membrane between two rows of a ladder has the matrix
  of a combination of foams.
* `FoamCat.Sl2.HasMovie`: the matrix of a combination of foams is a multiple of that of a movie.
* `FoamCat.Sl2.Draws.hasMovie`: this holds for composites.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ : Labels m}
  {w w' p q : Rows m} {H₀ H H' H'' : ℤ × ℤ →₀ ℤ} {c c' : Cell m}

/-- The coefficient of a coloured ladder in the combination given by a function. -/
theorem pathVector_apply (hH : Shows ℓ w H) (u : HeightFamily H 2 → RatFunInt 2)
    {o : Fin 2 → ℤ × ℤ →₀ ℤ} {b : HeightFamily H 2} (hb : IsOutside m w.length o b.1) :
    pathVector φ u w o (rowPath b.1 w 0) =
      specialValue φ (u b) * rowGauge (φ (X 0) - φ (X 1)) b.1 w 0 := by
  classical
  rw [pathVector, Finsupp.finsetSum_apply, Finset.sum_eq_single b]
  · rw [if_pos hb, Finsupp.single_eq_same]
  · intro a _ hab
    split_ifs with ha
    · exact Finsupp.single_eq_of_ne fun h => hab (eq_of_rowPath_eq hH (hb.symm.trans ha) h.symm)
    · rfl
  · exact fun h => absurd (Finset.mem_univ b) h

/-- A matrix that acts between two rows like an operator is the matrix of a combination of foams
that does so. -/
theorem IsLocalStep.map_eq (hφ : φ (X 0) ≠ φ (X 1))
    {f : List (Colouring m) → (List (Colouring m) →₀ K)}
    {W : Matrix (HeightFamily H 2) (HeightFamily H' 2) (RatFunInt 2)}
    (h : IsLocalStep φ w p q f W) (hp : p.length = 2) (hq : q.length = 2)
    (hH : Shows ℓ (w ++ p ++ w') H) (hH' : Shows ℓ (w ++ q ++ w') H')
    (hc : ∀ pre t post, pre.length = w.reduceOption.length → post.length = w'.reduceOption.length →
      Colouring.evaluation (dotVar φ) c (single (pre ++ t ++ post) 1) = embed K pre post (f t)) :
    W.map (specialValue φ) = cellMatrix φ (w ++ p ++ w') (w ++ q ++ w') H H' c := by
  classical
  have h0 : specialValue φ (0 : RatFunInt 2) = 0 := by simpa using specialValue_algebraMap φ 0
  have h1 : specialValue φ (1 : RatFunInt 2) = 1 := by simpa using specialValue_algebraMap φ 1
  have hlen : (w ++ q ++ w').length = (w ++ p ++ w').length := by simp [hp, hq]
  ext b a
  rw [Matrix.map_apply, cellMatrix_apply]
  split_ifs with hout
  · have e := DFunLike.congr_fun (h.pathVector_eq hp hq hH hH' (u := Pi.single b 1) (fun x => by
      rcases eq_or_ne x b with rfl | hx
      · rw [Pi.single_eq_same]
        exact one_mem _
      · rw [Pi.single_eq_of_ne hx]
        exact zero_mem _) hc b.1) (rowPath a.1 (w ++ q ++ w') 0)
    rw [Matrix.single_one_vecMul, pathVector_apply hH' _ (hlen ▸ hout)] at e
    have e₁ : pathVector φ (Pi.single b 1) (w ++ p ++ w') b.1 =
        rowGauge (φ (X 0) - φ (X 1)) b.1 (w ++ p ++ w') 0 •
          single (rowPath b.1 (w ++ p ++ w') 0) 1 := by
      rw [pathVector, Finset.sum_eq_single b]
      · rw [if_pos (show IsOutside m _ b.1 b.1 from fun _ _ _ _ => rfl), Pi.single_eq_same, h1,
          one_mul, Finsupp.smul_single_one]
      · intro x _ hx
        rw [Pi.single_eq_of_ne hx, h0, zero_mul, Finsupp.single_zero, ite_self]
      · exact fun h => absurd (Finset.mem_univ b) h
    rw [e₁, map_smul, Finsupp.smul_apply, smul_eq_mul] at e
    rw [eq_div_iff (rowGauge_ne_zero (sub_ne_zero.2 hφ) _ _ _)]
    exact e
  · by_contra hne
    refine hout fun x i j hij => h.eq_off b a (fun e => hne (by rw [e, h0])) x i j
      fun h' => hij ⟨h'.1, h'.2.1, by omega, ?_⟩
    simp [hp]
    omega

/-- The matrix of weights of a foam is unique. -/
theorem _root_.GlFoam.Brick.HasWeights.unique {S : FoamBetween (web H) (web H')}
    {W W' : Matrix (HeightFamily H 2) (HeightFamily H' 2) (RatFunInt 2)} (h : HasWeights S W)
    (h' : HasWeights S W') : W = W' := by
  obtain ⟨g, hg⟩ := exists_gauge 2
  ext b a
  have e := (hg.colourMatrix_eq h b a).symm.trans (hg.colourMatrix_eq h' b a)
  exact mul_left_cancel₀ (hg.ne_zero b) ((div_left_inj' (hg.ne_zero a)).1 e)

/-- The matrix of a membrane between two rows is the one of a combination of foams. -/
theorem IsMembrane.exists_stepMatrix (hφ : φ (X 0) ≠ φ (X 1)) {S : FoamBetween (web H) (web H')}
    (hS : IsMembrane S) {x₁ x₂ y₁ y₂ : Option (Rung m)} {r : Rung m} {σ : ℤ}
    (hH : Shows ℓ (w ++ [x₁, x₂] ++ w') H) (hH' : Shows ℓ (w ++ [y₁, y₂] ++ w') H')
    (h : (wordAct Rung.act (y₂ :: w').reduceOption (some ℓ) =
        r.act (wordAct Rung.act (x₂ :: w').reduceOption (some ℓ)) ∧ σ = r.step.1) ∨
      (wordAct Rung.act (x₂ :: w').reduceOption (some ℓ) =
        r.act (wordAct Rung.act (y₂ :: w').reduceOption (some ℓ)) ∧ σ = -r.step.1))
    {f : List (Colouring m) → (List (Colouring m) →₀ K)}
    (hs : ∃ W, HasWeights S W ∧ IsLocalStep φ w [x₁, x₂] [y₁, y₂] f W)
    (hc : ∀ pre t post, pre.length = w.reduceOption.length → post.length = w'.reduceOption.length →
      Colouring.evaluation (dotVar φ) c (single (pre ++ t ++ post) 1) = embed K pre post (f t)) :
    H' = H + single (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (σ * r.label) ∧
      stepMatrix φ (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) σ H H' =
        cellMatrix φ (w ++ [x₁, x₂] ++ w') (w ++ [y₁, y₂] ++ w') H H' c := by
  obtain ⟨hd, W, hW, hW'⟩ := hS.exists_weights hH hH' h
  obtain ⟨W₀, hW₀, hs⟩ := hs
  obtain rfl := hW₀.unique hW
  refine ⟨hd, (hs.map_eq hφ rfl rfl hH hH' hc).symm ▸ ?_⟩
  ext b a
  rw [Matrix.map_apply, hW', stepMatrix, apply_ite (specialValue φ),
    show specialValue φ (0 : RatFunInt 2) = 0 by simpa using specialValue_algebraMap φ 0]

/-- The bricks of a drawn ladder with `L` rows. -/
def ladderBricks (m L : ℕ) : Set (ℤ × ℤ) := {z | 0 ≤ z.1 ∧ z.1 ≤ m ∧ 0 ≤ z.2 ∧ z.2 ≤ L}

/-- A brick between two rows of a ladder belongs to it. -/
theorem mem_ladderBricks {L k : ℕ} (a : Fin (m - 1)) (hk : k + 1 ≤ L) :
    (((a : ℕ) : ℤ) + 1, (k : ℤ) + 1) ∈ ladderBricks m L := by
  have := a.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> omega

/-- The combination `c` of elementary foams of degree `d` between the ladders `u` and `v`, drawn in
the webs of `H₀` and `H`, is `n` times a movie. -/
structure HasMovie (φ : MvPolynomial (Fin 2) ℤ →+* K) (ℓ : Labels m) (u v : Rows m)
    (H₀ H : ℤ × ℤ →₀ ℤ) (c : Cell m) (d : ℤ) (n : SymPoly 2 ℤ) : Prop where
  /-- The lower web shows the lower ladder. -/
  shows : Shows ℓ u H₀
  /-- The upper web shows the upper ladder. -/
  showsTop : Shows ℓ v H
  /-- The ladders have equally many rows. -/
  length_eq : v.length = u.length
  /-- The webs agree outside. -/
  agree : AgreeOutside m u.length H₀ H
  /-- The combination goes from the lower ladder to the upper one. -/
  mem : c ∈ foamCells (some ℓ) u.reduceOption v.reduceOption
  /-- Its matrix is a multiple of that of a movie. -/
  exists_movie : ∃ (M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K) (e : ℤ) (k : ℕ),
    IsMovie φ (ladderBricks m u.length) M e ∧ n.1.IsHomogeneous k ∧ e + 2 * k = d ∧
      φ n.1 • M = cellMatrix φ u v H₀ H c

/-- One more elementary foam. -/
theorem HasMovie.step (hφ : φ (X 0) ≠ φ (X 1)) {u v v' : Rows m} {d d' : ℤ} {n n' : SymPoly 2 ℤ}
    (h : HasMovie φ ℓ u v H₀ H c d n) (hv' : Shows ℓ v' H') (hl : v'.length = v.length)
    (ha : AgreeOutside m v.length H H')
    (hc' : c' ∈ foamCells (some ℓ) v.reduceOption v'.reduceOption) {y : K} {f : ℤ} {j : ℕ}
    {S : Matrix (HeightFamily H 2) (HeightFamily H' 2) K} (hS : y • S = cellMatrix φ v v' H H' c')
    (hm : ∀ (M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K) e,
      IsMovie φ (ladderBricks m v.length) M e → IsMovie φ (ladderBricks m v.length) (M * S) (e + f))
    (hn : ∀ k, n.1.IsHomogeneous k → n'.1.IsHomogeneous (k + j)) (hn' : φ n'.1 = φ n.1 * y)
    (hd : d' = d + (f + 2 * j)) : HasMovie φ ℓ u v' H₀ H' (c * c') d' n' := by
  obtain ⟨M, e, k, hM, hk, he, hMc⟩ := h.exists_movie
  refine ⟨h.shows, hv', hl.trans h.length_eq, fun i j hij => ?_, mul_mem_cells h.mem hc', M * S,
    e + f, k + j, h.length_eq ▸ hm M e (h.length_eq ▸ hM), hn k hk, by push_cast; omega, ?_⟩
  · rw [← h.agree i j hij]
    exact ha i j (h.length_eq ▸ hij)
  · rw [← cellMatrix_mul hφ h.shows h.showsTop h.length_eq h.agree h.mem, ← hMc, ← hS,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hn']

/-- The value of an elementary foam with words around it. -/
theorem evaluation_layer (g : Gen m) {u v : List (Rung m)} {pre t post : List (Colouring m)}
    (hpre : pre.length = u.length) (hpost : post.length = v.length) :
    Colouring.evaluation (dotVar φ) (FreeAlgebra.ι ℤ (u, g, v)) (single (pre ++ t ++ post) 1) =
      embed K pre post (Colouring.pieceValue (dotVar φ) g.1.2.2.2 t) := by
  rw [Colouring.evaluation, pathOp_ι]
  exact labelOp_single_context (fun g : Gen m => Colouring.pieceValue (dotVar φ) g.1.2.2.2) g hpre
    hpost

/-- A rung that moves to the next row continues a movie. -/
theorem IsMovie.slide {R : Set (ℤ × ℤ)} {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
    {e σ : ℤ} (hM : IsMovie φ R M e) {b : ℤ × ℤ} (hb : b ∈ R) (hσ : σ = 1 ∨ σ = -1) {r : Rung m}
    (hH : H' = H + single b (σ * r.label)) (h0 : ∀ a, r = .single a → thinDegree H b = 0) :
    IsMovie φ R (M * stepMatrix φ b σ H H') e := by
  cases r with
  | single a =>
    have h := hM.thin hb hσ (by simpa [Rung.label] using hH)
    rwa [h0 a rfl, add_zero] at h
  | double a => exact hM.thick hb hσ (by simpa [Rung.label] using hH)

/-- A rung that moves to the next row. -/
theorem HasMovie.slide (hφ : φ (X 0) ≠ φ (X 1)) {u : Rows m} {d : ℤ} {n : SymPoly 2 ℤ}
    {x₁ x₂ y₁ y₂ : Option (Rung m)} {r : Rung m}
    (h : HasMovie φ ℓ u (w ++ [x₁, x₂] ++ w') H₀ H c d n)
    (hr : (x₁ = none ∧ x₂ = some r) ∧ y₁ = some r ∧ y₂ = none ∨
      (x₁ = some r ∧ x₂ = none) ∧ y₁ = none ∧ y₂ = some r)
    {S : FoamBetween (web H) (web H')} (hS : IsMembrane S)
    (h' : Shows ℓ (w ++ [y₁, y₂] ++ w') H') :
    HasMovie φ ℓ u (w ++ [y₁, y₂] ++ w') H₀ H' c d n := by
  obtain ⟨σ, hσ, hH, hW⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      H' = H + single (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (σ * r.label) ∧
        stepMatrix φ (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) σ H H' =
          cellMatrix φ (w ++ [x₁, x₂] ++ w') (w ++ [y₁, y₂] ++ w') H H' 1 := by
    have hsign := (Int.units_eq_one_or r.step.1).imp (congrArg Units.val) (congrArg Units.val)
    simp only [Units.val_one, Units.val_neg] at hsign
    rcases hr with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨-r.step.1, by omega, hS.exists_stepMatrix hφ h.showsTop h' (Or.inr ⟨rfl, rfl⟩)
        (exists_localStep_up hφ r hS h.showsTop h') fun _ _ _ _ _ => by simp [Colouring.evaluation]⟩
    · exact ⟨r.step.1, by omega, hS.exists_stepMatrix hφ h.showsTop h' (Or.inl ⟨rfl, rfl⟩)
        (exists_localStep_down hφ r hS h.showsTop h') fun _ _ _ _ _ => by
          simp [Colouring.evaluation]⟩
  have hl : (w ++ [y₁, y₂] ++ w').length = (w ++ [x₁, x₂] ++ w').length := by simp
  have hw : w.length + 1 < (w ++ [x₁, x₂] ++ w').length := by simp
  have hred : (w ++ [y₁, y₂] ++ w').reduceOption = (w ++ [x₁, x₂] ++ w').reduceOption := by
    rcases hr with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;>
      simp [List.reduceOption_append]
  have key := h.step hφ h' hl (fun i j hij => by
      rw [hH]
      exact agreeOutside_single H r.step hw _ i j hij) (c' := 1) (y := 1) (f := 0) (j := 0)
    (n' := n) (d' := d) (hred ▸ one_mem_cells _ _) ((one_smul _ _).trans hW)
    (fun M e hM => by
      rw [add_zero]
      refine hM.slide (mem_ladderBricks _ hw.le) hσ hH ?_
      rintro a rfl
      exact thinDegree_slide h.showsTop (hr.imp And.left And.left)) (fun _ => id)
    (mul_one _).symm (by simp)
  rwa [mul_one] at key

/-- An elementary foam with words around it goes between the ladders of its rows. -/
theorem layer_mem {a b : Rows m} (g : Gen m)
    (hr : g.reg = wordAct Rung.act w'.reduceOption (some ℓ))
    (ha : a.reduceOption = g.dom) (hb : b.reduceOption = g.cod) :
    FreeAlgebra.ι ℤ (w.reduceOption, g, w'.reduceOption) ∈
      foamCells (some ℓ) (w ++ a ++ w').reduceOption (w ++ b ++ w').reduceOption :=
  Submodule.subset_span ⟨[(w.reduceOption, g, w'.reduceOption)], isDiag_cons_iff.2 ⟨hr, g.2.2.1,
    by simp only [List.reduceOption_append, ha],
    by simp only [List.reduceOption_append, hb]; rfl⟩, by simp⟩

/-- The sign of a step. -/
theorem sign_eq (r : Step m) :
    ((r.1 : ℤ) = 1 ∨ (r.1 : ℤ) = -1) ∧ (-(r.1 : ℤ) = 1 ∨ -(r.1 : ℤ) = -1) := by
  rcases Int.units_eq_one_or r.1 with h | h <;> simp [h]

/-- The rung at which an elementary foam changes the labels between two rows. -/
theorem IsTwoRow.exists_rung {lo hi : List (Rung m)} {P : Piece m lo hi} (h : IsTwoRow P p q) :
    ∃ (x₁ x₂ y₁ y₂ : Option (Rung m)) (r : Step m) (σ : ℤ), p = [x₁, x₂] ∧ q = [y₁, y₂] ∧
      (σ = 1 ∨ σ = -1) ∧ (∀ ρ ∈ lo ++ hi, ρ.step.2 = r.2) ∧ ∀ (w' : Rows m) (ℓ : Labels m),
        (wordAct Rung.act (y₂ :: w').reduceOption (some ℓ) =
          (Rung.single r).act (wordAct Rung.act (x₂ :: w').reduceOption (some ℓ)) ∧ σ = r.1) ∨
        (wordAct Rung.act (x₂ :: w').reduceOption (some ℓ) =
          (Rung.single r).act (wordAct Rung.act (y₂ :: w').reduceOption (some ℓ)) ∧ σ = -r.1) := by
  cases h with
  | create a => exact ⟨_, _, _, _, a.reverse, a.reverse.1, rfl, rfl, (sign_eq _).1,
      by simp [Rung.step, Step.reverse], fun _ _ => Or.inl ⟨rfl, rfl⟩⟩
  | annihilate a => exact ⟨_, _, _, _, a.reverse, -a.reverse.1, rfl, rfl, (sign_eq _).2,
      by simp [Rung.step, Step.reverse], fun _ _ => Or.inr ⟨rfl, rfl⟩⟩
  | split a => exact ⟨_, _, _, _, a, a.1, rfl, rfl, (sign_eq _).1,
      by simp [Rung.step], fun _ _ => Or.inl ⟨rfl, rfl⟩⟩
  | merge a => exact ⟨_, _, _, _, a, -a.1, rfl, rfl, (sign_eq _).2,
      by simp [Rung.step], fun _ _ => Or.inr ⟨rfl, rfl⟩⟩

/-- An elementary foam that changes the labels between two rows. -/
theorem HasMovie.move (hφ : φ (X 0) ≠ φ (X 1)) {u : Rows m} {d : ℤ} {n : SymPoly 2 ℤ}
    (h : HasMovie φ ℓ u (w ++ p ++ w') H₀ H c d n) (g : Gen m) (hg : IsTwoRow g.1.2.2.2 p q)
    (hr : g.reg = wordAct Rung.act w'.reduceOption (some ℓ))
    {S : FoamBetween (web H) (web H')} (hS : IsMembrane S) (h' : Shows ℓ (w ++ q ++ w') H') :
    HasMovie φ ℓ u (w ++ q ++ w') H₀ H'
      (c * FreeAlgebra.ι ℤ (w.reduceOption, g, w'.reduceOption)) (d + g.degree)
        (g.1.2.2.2.surfaceSign • n) := by
  obtain ⟨x₁, x₂, y₁, y₂, r, σ, rfl, rfl, hσ, hnode, hact⟩ := hg.exists_rung
  set s := g.1.2.2.2.surfaceSign with hs
  have hss : s * s = 1 := by
    rw [hs]
    obtain ⟨⟨-, -, -, P⟩, -⟩ := g
    cases P <;> rfl
  obtain ⟨hH, hW⟩ := hS.exists_stepMatrix hφ h.showsTop h' (hact w' ℓ)
    (exists_localStep_move hφ hg hS h.showsTop h')
    (c := s • FreeAlgebra.ι ℤ (w.reduceOption, g, w'.reduceOption)) fun pre t post hpre hpost => by
      rw [evaluation_zsmul, evaluation_layer g hpre hpost, map_zsmul, Int.cast_smul_eq_zsmul]
  rw [map_zsmul] at hW
  have hl : (w ++ [y₁, y₂] ++ w').length = (w ++ [x₁, x₂] ++ w').length := by simp
  have hw : w.length + 1 < (w ++ [x₁, x₂] ++ w').length := by simp
  refine h.step hφ h' hl (fun i j hij => by
      rw [hH]
      exact agreeOutside_single H r hw _ i j hij) (layer_mem g hr hg.reduceOption_eq.1
        hg.reduceOption_eq.2) (y := (s : K)) (f := g.degree) (j := 0)
    (S := stepMatrix φ (((r.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) σ H H')
    (((congrArg _ hW).trans (Int.cast_smul_eq_zsmul _ _ _)).trans (by
      rw [smul_smul, hss, one_smul])) (fun M e hM => ?_) (fun k hk => ?_) ?_ (by simp)
  · have := hM.thin (mem_ladderBricks r.2 hw.le) hσ (by simpa [Rung.label, Rung.step] using hH)
    rwa [hg.thinDegree_eq h.showsTop g.2 hr.symm hnode] at this
  · exact (MvPolynomial.mem_homogeneousSubmodule _ _).1
      (Submodule.smul_mem (MvPolynomial.homogeneousSubmodule _ _ _) s hk)
  · exact (map_zsmul φ s n.1).trans ((zsmul_eq_mul _ _).trans (mul_comm _ _))

/-- The matrix of weights of a membrane labelled `1`. -/
theorem IsMembrane.map_eq_stepMatrix (hφ : φ (X 0) ≠ φ (X 1)) {S : FoamBetween (web H) (web H')}
    (hS : IsMembrane S) {b : ℤ × ℤ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hH : H' = H + single b σ)
    {W : Matrix (HeightFamily H 2) (HeightFamily H' 2) (RatFunInt 2)} (hW : HasWeights S W) :
    W.map (specialValue φ) = stepMatrix φ b σ H H' ∧ ∀ x y, W x y ∈ specialisable φ := by
  obtain ⟨b', e, k, W₀, he, hk, hH', hW₀, hw⟩ := hS.exists_matrix
  obtain rfl := hW.unique hW₀
  have h := add_left_cancel (hH'.symm.trans hH)
  have hek : e * k ≠ 0 := mul_ne_zero (by omega) (by omega)
  obtain ⟨rfl, h⟩ := (Finsupp.single_eq_single_iff _ _ _ _).1 h |>.resolve_right fun h => hek h.1
  obtain rfl : e = σ := by rcases he with rfl | rfl <;> omega
  refine ⟨?_, fun x y => ?_⟩
  · ext x y
    rw [Matrix.map_apply, hw, stepMatrix, apply_ite (specialValue φ),
      show specialValue φ (0 : RatFunInt 2) = 0 by simpa using specialValue_algebraMap φ 0]
  · rw [hw]
    split_ifs
    · exact (isSpecialUnit_signedPower (injective_of_ne hφ) _ _).1
    · exact zero_mem _

/-- An exchange of two rungs. -/
theorem HasMovie.exchange (hφ : φ (X 0) ≠ φ (X 1)) {u : Rows m} {d : ℤ} {n : SymPoly 2 ℤ}
    {a b : Step m}
    (h : HasMovie φ ℓ u (w ++ [some (.single a), some (.single b)] ++ w') H₀ H c d n) (g : Gen m)
    (hg : g.1.2 = ⟨_, _, .exchange a b⟩)
    (hr : g.reg = wordAct Rung.act w'.reduceOption (some ℓ))
    {S : FoamBetween (web H) (web H')} {S' : FoamBetween (web H') (web H'')} (hS : IsMembrane S)
    (hS' : IsMembrane S') (hb : ∀ i ≤ m, H' ((i : ℕ), w.length + 1) = H' (i, w.length + 2))
    (h' : Shows ℓ (w ++ [some (.single b), some (.single a)] ++ w') H'') :
    HasMovie φ ℓ u (w ++ [some (.single b), some (.single a)] ++ w') H₀ H''
      (c * FreeAlgebra.ι ℤ (w.reduceOption, g, w'.reduceOption)) (d + g.degree) n := by
  obtain ⟨⟨ℓ', P⟩, hP⟩ := g
  obtain rfl : P = ⟨_, _, .exchange a b⟩ := hg
  have hab : a.2 ≠ b.2 := hP.2.2
  obtain ⟨W, W', hW, hW', hs⟩ := exists_localStep_exchange hφ hab hS hS' h.showsTop hb h'
  obtain ⟨p₁, e₁, k₁, -, -, -, hd₁, -⟩ := hS.exists_matrix
  obtain ⟨p₂, e₂, k₂, -, -, -, hd₂, -⟩ := hS'.exists_matrix
  obtain ⟨⟨rfl, h₁⟩, rfl, h₂⟩ := exchange_bricks hab h.showsTop hb h' hd₁ hd₂
  rw [h₁] at hd₁
  rw [h₂] at hd₂
  obtain ⟨m₁, s₁⟩ := hS.map_eq_stepMatrix hφ (sign_eq b).2 hd₁ hW
  obtain ⟨m₂, s₂⟩ := hS'.map_eq_stepMatrix hφ (sign_eq a).1 hd₂ hW'
  have hmul : (W * W').map (specialValue φ) = W.map (specialValue φ) * W'.map (specialValue φ) := by
    ext x y
    rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply,
      specialValue_sum fun z _ => mul_mem (s₁ x z) (s₂ z y)]
    exact Finset.sum_congr rfl fun z _ => specialValue_mul (s₁ x z) (s₂ z y)
  have hl : (w ++ [some (Rung.single b), some (.single a)] ++ w').length =
    (w ++ [some (Rung.single a), some (.single b)] ++ w').length := by simp
  have hw : w.length + 1 < (w ++ [some (Rung.single a), some (.single b)] ++ w').length := by simp
  refine h.step hφ h' hl (fun i j hij => ?_) (layer_mem _ hr rfl rfl) (y := 1)
    (f := (Piece.exchange a b).degree ℓ') (j := 0) ((one_smul _ _).trans
      ((hmul.symm.trans (hs.map_eq hφ rfl rfl h.showsTop h' fun pre t post => evaluation_layer _))))
    (fun M e hM => ?_) (fun _ => id) (mul_one _).symm (by simp; rfl)
  · rw [hd₂, hd₁]
    exact (agreeOutside_single _ a hw _ i j hij).trans (agreeOutside_single H b hw _ i j hij)
  · rw [m₁, m₂, ← Matrix.mul_assoc, ← thinDegree_exchange hab h.showsTop h' hd₁ hd₂ ℓ', ← add_assoc]
    exact (hM.thin (mem_ladderBricks b.2 hw.le) (sign_eq b).2 hd₁).thin (mem_ladderBricks a.2 hw.le)
      (sign_eq a).1 hd₂

/-- The matrix of an elementary foam that multiplies every coloured ladder by a number. -/
theorem cellMatrix_eq_diagonal (hφ : φ (X 0) ≠ φ (X 1)) (hH : Shows ℓ (w ++ p ++ w') H) (g : Gen m)
    {r : HeightFamily H 2 → K}
    (h : ∀ b : HeightFamily H 2,
      Colouring.pieceValue (dotVar φ) g.1.2.2.2 (rowPath b.1 p w.length) =
        single (rowPath b.1 p w.length) (r b)) :
    cellMatrix φ (w ++ p ++ w') (w ++ p ++ w') H H
      (FreeAlgebra.ι ℤ (w.reduceOption, g, w'.reduceOption)) = Matrix.diagonal r := by
  classical
  have hv : ∀ b : HeightFamily H 2, Colouring.evaluation (dotVar φ)
      (FreeAlgebra.ι ℤ (w.reduceOption, g, w'.reduceOption))
        (single (rowPath b.1 (w ++ p ++ w') 0) 1) =
          single (rowPath b.1 (w ++ p ++ w') 0) (r b) := fun b => by
    rw [rowPath_context hH b, evaluation_layer g (by simp [length_rowPath])
      (by simp [length_rowPath]), h b]
    simp
  ext b b'
  rw [cellMatrix_apply, hv]
  by_cases e : b = b'
  · subst e
    rw [if_pos (show IsOutside m _ b.1 b.1 from fun _ _ _ _ => rfl), Matrix.diagonal_apply_eq,
      Finsupp.single_eq_same, mul_div_cancel_left₀ _ (rowGauge_ne_zero (sub_ne_zero.2 hφ) _ _ _)]
  · rw [Matrix.diagonal_apply_ne _ e]
    split_ifs with h'
    · rw [Finsupp.single_eq_of_ne fun e' => e (eq_of_rowPath_eq hH h' e').symm, mul_zero, zero_div]
    · rfl

/-- The value of a dot on a segment with one pigment. -/
theorem sum_jump_eq {b : HeightFamily H 2} {e : Fin (web H).numEdges} {p : Bool}
    (he : familyColouring H b.1 e = {finTwoEquiv.symm p}) :
    (∑ x : Fin 2, if jump (b.1 x) (segmentOf H e) = 0 then 0 else φ (X x)) = -dotVar φ p := by
  have h : ∀ x, jump (b.1 x) (segmentOf H e) ≠ 0 ↔ x = finTwoEquiv.symm p := fun x =>
    mem_familyColouring.symm.trans (he ▸ Finset.mem_singleton)
  rw [dotVar, neg_neg, Finset.sum_eq_single (finTwoEquiv.symm p)]
  · exact if_neg ((h _).2 rfl)
  · exact fun x _ hx => if_pos (not_not.1 fun e => hx ((h x).1 e))
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A dot on a segment of the ladder that has one pigment. -/
theorem HasMovie.dot (hφ : φ (X 0) ≠ φ (X 1)) {u : Rows m} {d : ℤ} {n : SymPoly 2 ℤ}
    (h : HasMovie φ ℓ u (w ++ p ++ w') H₀ H c d n) (g : Gen m)
    (hr : g.reg = wordAct Rung.act w'.reduceOption (some ℓ))
    (hg : p.reduceOption = g.dom ∧ p.reduceOption = g.cod ∧ g.degree = 2)
    {e : Fin (web H).numEdges}
    (he : leftBrick (segmentOf H e) ∈ ladderBricks m (w ++ p ++ w').length ∧
      rightBrick (segmentOf H e) ∈ ladderBricks m (w ++ p ++ w').length)
    {x : HeightFamily H 2 → Bool}
    (hx : ∀ b : HeightFamily H 2, familyColouring H b.1 e = {finTwoEquiv.symm (x b)})
    (hv : ∀ b : HeightFamily H 2,
      Colouring.pieceValue (dotVar φ) g.1.2.2.2 (rowPath b.1 p w.length) =
        single (rowPath b.1 p w.length) (dotVar φ (x b))) :
    HasMovie φ ℓ u (w ++ p ++ w') H₀ H
      (c * FreeAlgebra.ι ℤ (w.reduceOption, g, w'.reduceOption)) (d + g.degree) (-n) := by
  refine h.step hφ h.showsTop rfl (fun _ _ _ => rfl) (layer_mem g hr hg.1 hg.2.1) (y := -1) (f := 2)
    (j := 0) (S := dotMatrix φ (segmentOf H e) H) ?_ (fun M e hM => hM.dot he.1 he.2)
      (fun k hk => hk.neg) ?_ (by rw [hg.2.2]; simp)
  · rw [cellMatrix_eq_diagonal hφ h.showsTop g hv, dotMatrix, ← Matrix.diagonal_smul]
    congr 1
    funext b
    rw [Pi.smul_apply, sum_jump_eq (hx b), smul_eq_mul]
    ring
  · exact (map_neg φ n.1).trans (mul_neg_one _).symm

/-- **The surfaces of composites are movies.** -/
theorem Draws.hasMovie (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0) {u v : Rows m}
    {d : List (Layer (Rung m) (Gen m))} {n : SymPoly 2 ℤ} {T : Continuation H₀ H}
    (h : Draws ℓ u v d n T) :
    HasMovie φ ℓ u v H₀ H (d.map (FreeAlgebra.ι ℤ)).prod (d.map fun l => l.2.1.degree).sum n := by
  induction h with
  | refl h =>
    refine ⟨h, h, rfl, fun _ _ _ => rfl, one_mem_cells _ _, 1, 0, 0, .one,
      MvPolynomial.isHomogeneous_one _ _, by simp, ?_⟩
    rw [List.map_nil, List.prod_nil, cellMatrix_one hφ h]
    exact (congrArg (· • _) (map_one φ)).trans (one_smul _ _)
  | up r _ hS h' ih => exact ih.slide hφ (Or.inl ⟨⟨rfl, rfl⟩, rfl, rfl⟩) hS h'
  | down r _ hS h' ih => exact ih.slide hφ (Or.inr ⟨⟨rfl, rfl⟩, rfl, rfl⟩) hS h'
  | move g hg hr _ hS h' ih => simpa using ih.move hφ g hg hr hS h'
  | exchange g hg hr _ hS hS' hb h' ih => simpa using ih.exchange hφ g hg hr hS hS' hb h'
  | @dot w w' d n j H T g hg hr h e he ih =>
    have hw : (w.length : ℤ) ≤ (w ++ [] ++ w').length := by simp
    have hj := j.2
    have key := HasMovie.dot (p := []) hφ (by simpa using ih) g hr ?_ (e := e) ?_
      (x := fun b => levelColouring m b.1 w.length true j) ?_ ?_
    · simpa using key
    · obtain ⟨⟨ℓ', P⟩, hP⟩ := g
      obtain rfl : P = ⟨_, _, .dot j⟩ := hg
      exact ⟨rfl, rfl, rfl⟩
    · rw [he]
      simp only [ladderBricks, leftBrick, rightBrick, Set.mem_ofPred_eq]
      omega
    · obtain ⟨⟨ℓ', P⟩, hP⟩ := g
      obtain rfl : P = ⟨_, _, .dot j⟩ := hg
      exact fun b => familyColouring_upright b.2 h.shows hr.symm hP.2.2 he
    · obtain ⟨⟨ℓ', P⟩, hP⟩ := g
      obtain rfl : P = ⟨_, _, .dot j⟩ := hg
      exact fun b => by simp [rowPath, Colouring.pieceValue]
  | @rungDot w w' d n a H T g hg hr h e he ih =>
    choose x hx hL he' using fun b : HeightFamily H 2 => familyColouring_rung b.2 h.shows he
    have hw : (w.length : ℤ) + 1 ≤ (w ++ [some (Rung.single a)] ++ w').length := by simp
    have ha := a.2.2
    have key := HasMovie.dot (p := [some (.single a)]) hφ (by simpa using ih) g hr ?_ (e := e) ?_
      he' ?_
    · simpa using key
    · obtain ⟨⟨ℓ', P⟩, hP⟩ := g
      obtain rfl : P = ⟨_, _, .rungDot a⟩ := hg
      exact ⟨rfl, rfl, rfl⟩
    · rw [he]
      simp only [ladderBricks, leftBrick, rightBrick, Set.mem_ofPred_eq]
      omega
    · obtain ⟨⟨ℓ', P⟩, hP⟩ := g
      obtain rfl : P = ⟨_, _, .rungDot a⟩ := hg
      exact fun b => (Colouring.sum_eq_single_pigment (x b) fun q hq => if_neg fun e => hq
          (Colouring.move_inj_pigment (hx b) ((hL b).symm.trans e)).symm).trans (if_pos (hL b))
  | @param w w' d n H T g hg hr h ih =>
    have key := ih.step hφ h.shows rfl (fun _ _ _ => rfl)
      (c' := FreeAlgebra.ι ℤ (w.reduceOption, g, w'.reduceOption)) ?_ (y := dotVar φ false ^ 2)
      (f := 0) (j := 2) (S := 1) (n' := sphereValue * n)
      (d' := (d.map fun l => l.2.1.degree).sum + g.degree) ?_
      (fun M e hM => by rwa [Matrix.mul_one, add_zero]) (fun k hk => ?_) ?_ ?_
    · simpa using key
    · obtain ⟨⟨ℓ', P⟩, hP⟩ := g
      obtain rfl : P = ⟨_, _, .param⟩ := hg
      simpa using layer_mem (ℓ := ℓ) (w := w) (w' := w') (a := []) (b := []) _ hr rfl rfl
    · have := cellMatrix_eq_diagonal (p := []) (w := w) (w' := w') hφ (by simpa using h.shows) g
        (r := fun _ => dotVar φ false ^ 2) ?_
      · simpa [Matrix.smul_one_eq_diagonal] using this.symm
      · obtain ⟨⟨ℓ', P⟩, hP⟩ := g
        obtain rfl : P = ⟨_, _, .param⟩ := hg
        exact fun b => by simp [Colouring.pieceValue]
    · exact add_comm 2 k ▸ (((MvPolynomial.isHomogeneous_X_pow 0 2).add
        ((MvPolynomial.isHomogeneous_X _ 0).mul (MvPolynomial.isHomogeneous_X _ 1))).add
          (MvPolynomial.isHomogeneous_X_pow 1 2)).mul hk
    · rw [show (sphereValue * n : SymPoly 2 ℤ).1 = sphereValue.1 * n.1 from rfl, sphereValue,
        dotVar, map_mul, map_add, map_add, map_mul, map_pow, map_pow,
        eq_neg_of_add_eq_zero_right h0, show finTwoEquiv.symm false = 0 from rfl]
      ring
    · obtain ⟨⟨ℓ', P⟩, hP⟩ := g
      obtain rfl : P = ⟨_, _, .param⟩ := hg
      rfl

end FoamCat.Sl2
