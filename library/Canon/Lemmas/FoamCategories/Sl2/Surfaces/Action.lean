/-
The surfaces of composites of sl2 foams act on coloured ladders like the foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Model
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.ExchangeStep
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Slides

/-!
# The surfaces of composites on coloured ladders

The surface of a composite of elementary foams continues foams into a web that shows a ladder.  In
terms of coloured ladders this is the evaluation of the composite, for any two opposite variables.

* `FoamCat.Sl2.Draws.foamVector_eq`: the surface acts like the composite.
-/

open PresentedBicategory GlFoam GlFoam.Brick FoamBetween
open Finsupp (single)
open MvPolynomial (X)
open scoped Matrix

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ : Labels m}
  {H₀ H H' : ℤ × ℤ →₀ ℤ}

section Dots

variable {w w' : Rows m} {b : Fin 2 → ℤ × ℤ →₀ ℤ}

/-- The pigments on a segment are those whose height changes. -/
theorem mem_familyColouring {N : ℕ} {b : Fin N → ℤ × ℤ →₀ ℤ} {i : Fin N}
    {e : Fin (web H).numEdges} : i ∈ familyColouring H b e ↔ jump (b i) (segmentOf H e) ≠ 0 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

/-- The pigment on an upright with the label `1`. -/
theorem familyColouring_upright (hb : IsHeightFamily H b) (hH : Shows ℓ (w ++ w') H) {ℓ' : Labels m}
    (hw' : wordAct Rung.act w'.reduceOption (some ℓ) = some ℓ') {j : Fin m} (hj : ℓ' j = 1)
    {e : Fin (web H).numEdges} (he : segmentOf H e = ((((j : ℕ) : ℤ) + 1, (w.length : ℤ)), 1)) :
    familyColouring H b e = {finTwoEquiv.symm (levelColouring m b w.length true j)} := by
  obtain ⟨ℓ'', h, hs⟩ := hH.succ (j := w.length) (by simp)
  rw [List.drop_left, hw'] at h
  obtain rfl := Option.some_injective _ h
  have h₀ := apply_succ hb hH (j := w.length) (by simp) 0 j
  have h₁ := apply_succ hb hH (j := w.length) (by simp) 1 j
  have hsum : ∀ q, b 0 q + b 1 q = H q := fun q => by
    rw [← hb.1, Fin.sum_univ_two, Finsupp.add_apply]
  have hs := hs j
  rw [hj, ← hsum, ← hsum, h₀, h₁] at hs
  have hne : levelColouring m b w.length false j ≠ levelColouring m b w.length true j := fun h => by
    change _ + _ + (_ + (if levelColouring m b w.length true j then (1 : ℤ) else 0)) = _ at hs
    change _ + (if levelColouring m b w.length false j then (1 : ℤ) else 0) + _ = _ at hs
    rw [h, Fin.val_one] at hs
    split_ifs at hs <;> omega
  have key : ∀ (R : Bool → Bool) (i : Fin 2), R false ≠ R true →
      (R (finTwoEquiv i) = true ↔ i = finTwoEquiv.symm (R true)) := by decide
  refine Finset.ext fun i => (mem_familyColouring.trans ?_).trans Finset.mem_singleton.symm
  rw [← key (fun p => levelColouring m b w.length p j) i hne]
  have hi := apply_succ hb hH (j := w.length) (by simp) i j
  simp only [he, jump, leftBrick, rightBrick, add_sub_cancel_right]
  rw [hi]
  split_ifs with h <;> simp [h]

/-- The pigment on a rung with the label `1` is the one that moves along it. -/
theorem familyColouring_rung (hb : IsHeightFamily H b) {a : Step m}
    (hH : Shows ℓ (w ++ some (.single a) :: w') H) {e : Fin (web H).numEdges}
    (he : segmentOf H e = ((((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1), 0)) :
    ∃ p, Colouring.CanMove a p (levelColouring m b ((w.length : ℤ) + 1)) ∧
      levelColouring m b w.length =
        Colouring.move a p (levelColouring m b ((w.length : ℤ) + 1)) ∧
      familyColouring H b e = {finTwoEquiv.symm p} := by
  obtain ⟨p, hp, hL⟩ := rungMove_levelColouring hb hH
  refine ⟨p, hp, hL, ?_⟩
  obtain ⟨c, hc, hsum, h⟩ := exists_apply_row_some hb hH
  have hmove : ∀ x, c x = 1 → x = finTwoEquiv.symm p := fun x hx => by
    obtain ⟨⟨-, h₁⟩, h₂⟩ := (levelColouring_row_some hb hH (h x)).2 hx
    by_contra hne
    have h₃ := congrFun h₂ a.target
    rw [hL, Colouring.move_of_ne fun e => hne (by simp [← e])] at h₃
    exact absurd (h₁.symm.trans (h₃.trans Colouring.move_target)) (by decide)
  have hiff : ∀ x, c x = 1 ↔ x = finTwoEquiv.symm p := fun x => ⟨hmove x, fun hx => by
    obtain ⟨y, hy⟩ : ∃ y, c y = 1 := by
      rcases hc 0 with h0 | h0
      · exact ⟨1, by simp only [Rung.label] at hsum; omega⟩
      · exact ⟨0, h0⟩
    rw [hx, ← hmove y hy, hy]⟩
  refine Finset.ext fun i => (mem_familyColouring.trans ?_).trans Finset.mem_singleton.symm
  have hi := h i ((a.2 : ℕ) + 1) (by omega)
  rw [if_pos (show (a.2 : ℕ) + 1 = (Rung.single a).step.2 + 1 from rfl)] at hi
  push_cast at hi
  rw [← hiff, he]
  simp only [jump, leftBrick, rightBrick, add_sub_cancel_right]
  rw [hi]
  have hne : (a.1 : ℤ) ≠ 0 := a.1.ne_zero
  rcases hc i with h0 | h0 <;> simp [h0, Rung.step, hne]

end Dots

variable {g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2}

/-- The combination of coloured ladders of a foam into a web that shows the rows `w`, for the
heights `o` outside the ladder. -/
def foamVector (φ : MvPolynomial (Fin 2) ℤ →+* K)
    (g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2) (F : FoamBetween PlaneWeb.empty (web H))
    (w : Rows m) (o : Fin 2 → ℤ × ℤ →₀ ℤ) : List (Colouring m) →₀ K :=
  pathVector φ (fun b => colourVector 2 F (familyColouring H b.1) * g H b) w o

/-- The surface of a step between two rows of a ladder. -/
theorem IsLocalStep.foamVector_eq (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g) {w w' p q : Rows m}
    {f : List (Colouring m) → (List (Colouring m) →₀ K)}
    {W : Matrix (HeightFamily H 2) (HeightFamily H' 2) (RatFunInt 2)}
    (h : IsLocalStep φ w p q f W) (hp : p.length = 2) (hq : q.length = 2)
    (hH : Shows ℓ (w ++ p ++ w') H) (hH' : Shows ℓ (w ++ q ++ w') H')
    {T : (List (Colouring m) →₀ K) →ₗ[K] (List (Colouring m) →₀ K)}
    (hT : ∀ pre t post, pre.length = w.reduceOption.length → post.length = w'.reduceOption.length →
      T (single (pre ++ t ++ post) 1) = embed K pre post (f t))
    {F : FoamBetween PlaneWeb.empty (web H)} {F' : FoamBetween PlaneWeb.empty (web H')}
    (hF : (fun a => colourVector 2 F' (familyColouring H' a.1) * g H' a) =
      (fun b => colourVector 2 F (familyColouring H b.1) * g H b) ᵥ* W)
    (o : Fin 2 → ℤ × ℤ →₀ ℤ) :
    foamVector φ g F' (w ++ q ++ w') o = T (foamVector φ g F (w ++ p ++ w') o) := by
  have hφ' := injective_of_ne hφ
  rw [foamVector, hF]
  exact h.pathVector_eq hp hq hH hH' (fun b => mul_mem (colourVector_mem_specialisable hφ' F _)
    (hg.isSpecialUnit hφ' b).1) hT o

/-- A dot on a segment with one pigment. -/
theorem dotVar_mul_specialValue (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (F : FoamBetween PlaneWeb.empty (web H)) {e : Fin (web H).numEdges} {b : HeightFamily H 2}
    {p : Bool} (he : familyColouring H b.1 e = {finTwoEquiv.symm p}) :
    dotVar φ p * specialValue φ (colourVector 2 F (familyColouring H b.1) * g H b) =
      -1 * specialValue φ (colourVector 2 (F.withTopDot e) (familyColouring H b.1) * g H b) := by
  have hφ' := injective_of_ne hφ
  have h := colourVector_withTopDot F e (familyColouring H b.1)
  rw [he, Finset.sum_singleton] at h
  have key : ∀ v ∈ specialisable φ, dotVar φ p * specialValue φ (v * g H b) =
      -1 * specialValue φ (v * algebraMap _ _ (X (finTwoEquiv.symm p)) * g H b) := fun v hv => by
    rw [mul_right_comm, specialValue_mul (mul_mem hv (hg.isSpecialUnit hφ' b).1)
      (algebraMap_mem_specialisable φ _), specialValue_algebraMap, dotVar]
    ring
  rw [h]
  exact key _ (colourVector_mem_specialisable hφ' F _)

/-- **The surfaces of composites.**  In terms of coloured ladders the surface of a composite of
elementary foams acts like the evaluation of the composite. -/
theorem Draws.foamVector_eq (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0) (hg : IsGauge g)
    {u v : Rows m} {d : List (Layer (Rung m) (Gen m))} {n : SymPoly 2 ℤ} {T : Continuation H₀ H}
    (h : Draws ℓ u v d n T) (A : FoamBetween PlaneWeb.empty (web H₀)) (o : Fin 2 → ℤ × ℤ →₀ ℤ) :
    φ n.1 • foamVector φ g (T _ A) v o =
      Colouring.evaluation (dotVar φ) (d.map (FreeAlgebra.ι ℤ)).prod (foamVector φ g A u o) := by
  have layer : ∀ (d : List (Layer (Rung m) (Gen m))) (l : Layer (Rung m) (Gen m)) x,
      Colouring.evaluation (dotVar φ) ((d ++ [l]).map (FreeAlgebra.ι ℤ)).prod x =
        labelOp (fun g : Gen m => Colouring.pieceValue (dotVar φ) g.1.2.2.2) l.1.length l.2.2.length
          l.2.1 (Colouring.evaluation (dotVar φ) (d.map (FreeAlgebra.ι ℤ)).prod x) :=
      fun d l x => by
    rw [List.map_append, List.prod_append, Colouring.evaluation, pathOp_mul, LinearMap.comp_apply,
      List.map_singleton, List.prod_singleton, pathOp_ι]
    rfl
  have hlen : ∀ {lo hi : List (Rung m)} {P : Piece m lo hi} {p q : Rows m}, IsTwoRow P p q →
      p.length = 2 ∧ q.length = 2 := fun h => by cases h <;> exact ⟨rfl, rfl⟩
  induction h with
  | refl _ => simp [Colouring.evaluation]
  | @up w w' d n H H' T S r h hS h' ih =>
    obtain ⟨W, hW, hs⟩ := exists_localStep_up hφ r hS h.shows h'
    rw [← ih, hs.foamVector_eq hφ hg rfl rfl h.shows h' (T := LinearMap.id)
      (fun _ _ _ _ _ => by simp) (hg.colourVector_stack (T _ A) hW) o]
    rfl
  | @down w w' d n H H' T S r h hS h' ih =>
    obtain ⟨W, hW, hs⟩ := exists_localStep_down hφ r hS h.shows h'
    rw [← ih, hs.foamVector_eq hφ hg rfl rfl h.shows h' (T := LinearMap.id)
      (fun _ _ _ _ _ => by simp) (hg.colourVector_stack (T _ A) hW) o]
    rfl
  | @move w w' d n p q H H' T S x hx hr h hS h' ih =>
    obtain ⟨W, hW, hs⟩ := exists_localStep_move hφ hx hS h.shows h'
    have hsign : x.1.2.2.2.surfaceSign * x.1.2.2.2.surfaceSign = 1 := by
      obtain ⟨⟨-, -, -, P⟩, -⟩ := x
      cases P <;> rfl
    rw [layer, ← ih, map_smul, hs.foamVector_eq hφ hg (hlen hx).1 (hlen hx).2 h.shows h'
      (T := x.1.2.2.2.surfaceSign •
        labelOp (fun g : Gen m => Colouring.pieceValue (dotVar φ) g.1.2.2.2) _ _ x)
      (fun _ _ _ h₁ h₂ => by
        rw [LinearMap.smul_apply, map_zsmul, labelOp_single_context
          (fun g : Gen m => Colouring.pieceValue (dotVar φ) g.1.2.2.2) x h₁ h₂])
      (hg.colourVector_stack (T _ A) hW) o]
    have e : φ (x.1.2.2.2.surfaceSign • n : SymPoly 2 ℤ).1 = x.1.2.2.2.surfaceSign • φ n.1 :=
      map_zsmul φ _ n.1
    rw [e, smul_assoc, LinearMap.smul_apply, smul_comm (φ n.1), smul_smul, hsign, one_smul]
  | @exchange w w' d n a b H H' H'' T S S' x hx hr h hS hS' hb h' ih =>
    have hab : a.2 ≠ b.2 := by
      have := x.2.2.2
      rw [hx] at this
      exact this
    obtain ⟨W, W', hW, hW', hs⟩ := exists_localStep_exchange hφ hab hS hS' h.shows hb h'
    rw [layer, ← ih, map_smul, hs.foamVector_eq hφ hg rfl rfl h.shows h'
      (fun _ _ _ h₁ h₂ => by
        rw [labelOp_single_context (fun g : Gen m => Colouring.pieceValue (dotVar φ) g.1.2.2.2) x h₁
          h₂, hx])
      (by rw [hg.colourVector_stack _ hW', hg.colourVector_stack _ hW, Matrix.vecMul_vecMul]) o]
  | @dot w w' d n j H T x hx hr h e he ih =>
    obtain ⟨⟨ℓ', P⟩, hP⟩ := x
    obtain rfl : P = ⟨_, _, .dot j⟩ := hx
    rw [layer, ← ih, map_smul, foamVector, foamVector,
      map_pathVector (r := fun b => dotVar φ (levelColouring m b.1 w.length true j)) (fun b => ?_)
        (u' := fun b => colourVector 2 ((T _ A).withTopDot e) (familyColouring H b.1) * g H b)
        (c := -1) (fun b => ?_) o]
    · simp
    · have hc := rowPath_context (p := []) (w := w) (w' := w') (by simpa using h.shows) b
      rw [List.append_nil] at hc
      rw [hc, labelOp_single_context _ _ (by simp [length_rowPath]) (by simp [length_rowPath])]
      simp [rowPath, Colouring.pieceValue]
    · exact dotVar_mul_specialValue hφ hg _ (familyColouring_upright b.2 h.shows hr.symm hP.2.2 he)
  | @rungDot w w' d n a H T x hx hr h e he ih =>
    obtain ⟨⟨ℓ', P⟩, hP⟩ := x
    obtain rfl : P = ⟨_, _, .rungDot a⟩ := hx
    choose p hp hL he' using fun b : HeightFamily H 2 => familyColouring_rung b.2 h.shows he
    rw [layer, ← ih, map_smul, foamVector, foamVector, map_pathVector (r := fun b => dotVar φ (p b))
      (fun b => ?_) (u' := fun b => colourVector 2 ((T _ A).withTopDot e) (familyColouring H b.1) *
        g H b) (c := -1) (fun b => dotVar_mul_specialValue hφ hg _ (he' b)) o]
    · simp
    · have hc := rowPath_context (p := [some (.single a)]) (w := w) (w' := w')
        (by simpa using h.shows) b
      rw [List.append_assoc, List.singleton_append] at hc
      have hv : Colouring.pieceValue (dotVar φ) (.rungDot a)
          (rowPath b.1 [some (.single a)] w.length) =
            single (rowPath b.1 [some (.single a)] w.length) (dotVar φ (p b)) :=
        (Colouring.sum_eq_single_pigment (p b) fun q hq => if_neg fun e => hq
          (Colouring.move_inj_pigment (hp b) ((hL b).symm.trans e)).symm).trans (if_pos (hL b))
      rw [hc, labelOp_single_context _ _ (by simp [length_rowPath]) (by simp [length_rowPath])]
      simp [hv]
  | @param w w' d n H T x hx hr h ih =>
    obtain ⟨⟨ℓ', P⟩, hP⟩ := x
    obtain rfl : P = ⟨_, _, .param⟩ := hx
    rw [layer, ← ih, map_smul, foamVector, map_pathVector (r := fun _ => dotVar φ false ^ 2)
      (fun b => ?_) (c := dotVar φ false ^ 2) (fun _ => rfl) o]
    · have hs : φ (sphereValue * n : SymPoly 2 ℤ).1 = φ n.1 * dotVar φ false ^ 2 := by
        rw [show (sphereValue * n : SymPoly 2 ℤ).1 = sphereValue.1 * n.1 from rfl, sphereValue,
          dotVar, map_mul, map_add, map_add, map_mul, map_pow, map_pow,
          eq_neg_of_add_eq_zero_right h0, show finTwoEquiv.symm false = 0 from rfl]
        ring
      rw [hs, smul_smul]
    · have hc := rowPath_context (p := []) (w := w) (w' := w') (by simpa using h.shows) b
      rw [List.append_nil] at hc
      rw [hc, labelOp_single_context _ _ (by simp [length_rowPath]) (by simp [length_rowPath])]
      simp [Colouring.pieceValue]

end FoamCat.Sl2
