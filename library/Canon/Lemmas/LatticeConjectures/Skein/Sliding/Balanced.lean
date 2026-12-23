/-
A function of layered expressions which is linear in each block sums the two loops alike.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Sliding.Layers
import Canon.Lemmas.LatticeConjectures.Skein.Sliding.LoopPassing
import Canon.Lemmas.RibbonDiagram.Eval

/-!
# Layer-linear functions of passages

A function of the expressions between two copies of a row is layer-linear if, on passages, it is
linear in the evaluation of each of four blocks: the two lower middle layers, the two upper ones,
and either column of lanes. The coupons of a passage whose lanes are at rest then give a balanced
family of bilinear maps, to which the passing of a strand through the Kirby loop applies.

## Main definitions

* `LatticeConjectures.Skein.IsLayerLinear`: linearity in the four blocks of a passage.

## Main results

* `LatticeConjectures.Skein.IsLayerLinear.map_couponPassage_move`: morphisms of the lanes move
  from the lower coupon to the upper one.
* `LatticeConjectures.Skein.IsLayerLinear.sum_smul_passage_left_eq_right`: the weighted loops on
  the left and on the right of a line have the same value under a layer-linear function.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type w} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {N : Type*} [AddCommGroup N] [Module k N]

variable (k) in
/-- **A layer-linear function** of the expressions from a row `P` to itself: on passages, it
satisfies every linear relation between the evaluations of one of the four blocks. -/
structure IsLayerLinear (θ : 𝟭 C ≅ 𝟭 C) (P : FreeMonoidalCategory (C × Bool))
    (F : RibbonDiagramB C P P → N) : Prop where
  /-- The second and the third layer. -/
  low : ∀ {n : ℕ} (c : Fin n → k) (L R : Fin n → FreeMonoidalCategory (C × Bool))
    {L' L'' R' R'' : FreeMonoidalCategory (C × Bool)}
    (bot : ∀ m, RibbonDiagramB C P (gapRow (L m) (R m))) (l : ∀ m, RibbonDiagramB C (L m) L')
    (r : ∀ m, RibbonDiagramB C (R m) R') (l' : RibbonDiagramB C L' L'')
    (r' : RibbonDiagramB C R' R'') (top : RibbonDiagramB C (gapRow L'' R'') P),
    ∑ m, c m • RibbonDiagramB.eval θ ((bot m).comp (lanes (l m) (r m))) = 0 →
      ∑ m, c m • F (passage (bot m) (l m) (r m) l' r' top) = 0
  /-- The sixth and the seventh layer. -/
  high : ∀ {n : ℕ} (c : Fin n → k) (L'' R'' : Fin n → FreeMonoidalCategory (C × Bool))
    {L L' R R' : FreeMonoidalCategory (C × Bool)} (bot : RibbonDiagramB C P (gapRow L R))
    (l : RibbonDiagramB C L L') (r : RibbonDiagramB C R R')
    (l' : ∀ m, RibbonDiagramB C L' (L'' m)) (r' : ∀ m, RibbonDiagramB C R' (R'' m))
    (top : ∀ m, RibbonDiagramB C (gapRow (L'' m) (R'' m)) P),
    ∑ m, c m • RibbonDiagramB.eval θ ((lanes (l' m) (r' m)).comp (top m)) = 0 →
      ∑ m, c m • F (passage bot l r (l' m) (r' m) (top m)) = 0
  /-- The column of the first lane. -/
  left : ∀ {n : ℕ} (c : Fin n → k) (L' : Fin n → FreeMonoidalCategory (C × Bool))
    {L L'' R R' R'' : FreeMonoidalCategory (C × Bool)} (bot : RibbonDiagramB C P (gapRow L R))
    (l : ∀ m, RibbonDiagramB C L (L' m)) (r : RibbonDiagramB C R R')
    (l' : ∀ m, RibbonDiagramB C (L' m) L'') (r' : RibbonDiagramB C R' R'')
    (top : RibbonDiagramB C (gapRow L'' R'') P),
    ∑ m, c m • RibbonDiagramB.eval θ (column (l m) (l' m)) = 0 →
      ∑ m, c m • F (passage bot (l m) r (l' m) r' top) = 0
  /-- The column of the second lane. -/
  right : ∀ {n : ℕ} (c : Fin n → k) (R' : Fin n → FreeMonoidalCategory (C × Bool))
    {L L' L'' R R'' : FreeMonoidalCategory (C × Bool)} (bot : RibbonDiagramB C P (gapRow L R))
    (l : RibbonDiagramB C L L') (r : ∀ m, RibbonDiagramB C R (R' m))
    (l' : RibbonDiagramB C L' L'') (r' : ∀ m, RibbonDiagramB C (R' m) R'')
    (top : RibbonDiagramB C (gapRow L'' R'') P),
    ∑ m, c m • RibbonDiagramB.eval θ (column (r m) (r' m)) = 0 →
      ∑ m, c m • F (passage bot l (r m) l' (r' m) top) = 0

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [Linear k C] [Preadditive C] in
/-- The combination with the coefficients `1`, `-1` of two equal vectors vanishes. -/
theorem sum_two_eq_zero {V : Type*} [AddCommGroup V] [Module k V] {f : Fin 2 → V} (h : f 0 = f 1) :
    ∑ m, ![(1 : k), -1] m • f m = 0 := by
  simp [Fin.sum_univ_two, h]

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [Linear k C] [Preadditive C] in
/-- Two vectors whose combination with the coefficients `1`, `-1` vanishes are equal. -/
theorem eq_of_sum_two {f : Fin 2 → N} (h : ∑ m, ![(1 : k), -1] m • f m = 0) : f 0 = f 1 := by
  simpa [Fin.sum_univ_two, add_neg_eq_zero] using h

variable {P L L' R R' : FreeMonoidalCategory (C × Bool)}

/-- A morphism into two rows, read into the row with a gap between them. -/
def wideIn (ex : RibbonDiagramB.obj P ⟶ RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R) :
    RibbonDiagramB.obj P ⟶ RibbonDiagramB.obj (gapRow L R) :=
  ex ≫ ((ρ_ _).inv ⊗ₘ (λ_ _).inv)

/-- A morphism out of two rows, read out of the row with a gap between them. -/
def wideOut (co : RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj P) :
    RibbonDiagramB.obj (gapRow L R) ⟶ RibbonDiagramB.obj P :=
  ((ρ_ _).hom ⊗ₘ (λ_ _).hom) ≫ co

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The evaluation of two lanes. -/
theorem eval_lanes (l : RibbonDiagramB C L L') (r : RibbonDiagramB C R R') :
    RibbonDiagramB.eval θ (lanes l r) = ((RibbonDiagramB.eval θ l ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ
      (𝟙 (𝟙_ C) ⊗ₘ RibbonDiagramB.eval θ r)) :=
  rfl

omit [RightRigidCategory C] [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- Morphisms on two factors move through two unit objects between them. -/
theorem unitorsInv_comp_tensorHom {Z A B A' B' : C} (e : Z ⟶ A ⊗ B) (g : A ⟶ A') (h : B ⟶ B') :
    (e ≫ ((ρ_ A).inv ⊗ₘ (λ_ B).inv)) ≫ ((g ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ h)) =
      (e ≫ (g ⊗ₘ h)) ≫ ((ρ_ A').inv ⊗ₘ (λ_ B').inv) := by
  rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp

omit [RightRigidCategory C] [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- Morphisms on two factors move out of two unit objects between them. -/
theorem tensorHom_comp_unitors {Z A B A' B' : C} (e : A' ⊗ B' ⟶ Z) (g : A ⟶ A') (h : B ⟶ B') :
    ((g ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ h)) ≫ ((ρ_ A').hom ⊗ₘ (λ_ B').hom) ≫ e =
      ((ρ_ A).hom ⊗ₘ (λ_ B).hom) ≫ (g ⊗ₘ h) ≫ e := by
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Lanes after a morphism into a row with a gap. -/
theorem wideIn_comp_eval_lanes
    (ex : RibbonDiagramB.obj P ⟶ RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R)
    (l : RibbonDiagramB C L L') (r : RibbonDiagramB C R R') :
    wideIn ex ≫ RibbonDiagramB.eval θ (lanes l r) =
      wideIn (ex ≫ (RibbonDiagramB.eval θ l ⊗ₘ RibbonDiagramB.eval θ r)) :=
  unitorsInv_comp_tensorHom ..

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Lanes before a morphism out of a row with a gap. -/
theorem eval_lanes_comp_wideOut
    (co : RibbonDiagramB.obj L' ⊗ RibbonDiagramB.obj R' ⟶ RibbonDiagramB.obj P)
    (l : RibbonDiagramB C L L') (r : RibbonDiagramB C R R') :
    RibbonDiagramB.eval θ (lanes l r) ≫ wideOut co =
      wideOut ((RibbonDiagramB.eval θ l ⊗ₘ RibbonDiagramB.eval θ r) ≫ co) :=
  tensorHom_comp_unitors ..

omit [BraidedCategory C] [MonoidalPreadditive C] in
/-- Reading into the row with a gap is linear. -/
theorem wideIn_add_smul (a : k)
    (ex ex' : RibbonDiagramB.obj P ⟶ RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R) :
    wideIn (a • ex + ex') = a • wideIn ex + wideIn ex' := by
  exact (Preadditive.add_comp ..).trans (congrArg (· + _) (Linear.smul_comp ..))

omit [BraidedCategory C] [MonoidalPreadditive C] in
/-- Reading out of the row with a gap is linear. -/
theorem wideOut_add_smul (a : k)
    (co co' : RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj P) :
    wideOut (a • co + co') = a • wideOut co + wideOut co' := by
  exact (Preadditive.comp_add ..).trans (congrArg (· + _) (Linear.comp_smul ..))

/-- The passage through two lanes at rest between two coupons. -/
def couponPassage (ex : RibbonDiagramB.obj P ⟶ RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R)
    (co : RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj P) :
    RibbonDiagramB C P P :=
  passage (.coupon _ _ (wideIn ex)) (.id L) (.id R) (.id L) (.id R) (.coupon _ _ (wideOut co))

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The evaluation of two lanes at rest after a coupon. -/
theorem eval_coupon_comp_lanes_id (ex : RibbonDiagramB.obj P ⟶ RibbonDiagramB.obj (gapRow L R)) :
    RibbonDiagramB.eval θ ((RibbonDiagramB.coupon _ _ ex).comp (lanes (.id L) (.id R))) = ex := by
  rw [RibbonDiagramB.eval_comp, eval_lanes]
  simp only [RibbonDiagramB.eval_coupon, RibbonDiagramB.eval_id, id_tensorHom_id]
  exact Category.comp_id _

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The evaluation of a coupon after two lanes at rest. -/
theorem eval_lanes_id_comp_coupon (co : RibbonDiagramB.obj (gapRow L R) ⟶ RibbonDiagramB.obj P) :
    RibbonDiagramB.eval θ ((lanes (.id L) (.id R)).comp (.coupon _ _ co)) = co := by
  rw [RibbonDiagramB.eval_comp, eval_lanes]
  simp only [RibbonDiagramB.eval_coupon, RibbonDiagramB.eval_id, id_tensorHom_id]
  exact Category.id_comp _

namespace IsLayerLinear

variable {F : RibbonDiagramB C P P → N}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- An expression in the lower block may be replaced by one of the same evaluation. -/
theorem map_low_congr (hF : IsLayerLinear k θ P F) {L₁ L₂ R₁ R₂ L'' R'' : FreeMonoidalCategory
      (C × Bool)} {bot₁ : RibbonDiagramB C P (gapRow L₁ R₁)}
    {bot₂ : RibbonDiagramB C P (gapRow L₂ R₂)} {l₁ : RibbonDiagramB C L₁ L'}
    {l₂ : RibbonDiagramB C L₂ L'} {r₁ : RibbonDiagramB C R₁ R'} {r₂ : RibbonDiagramB C R₂ R'}
    {l' : RibbonDiagramB C L' L''} {r' : RibbonDiagramB C R' R''}
    {top : RibbonDiagramB C (gapRow L'' R'') P}
    (h : RibbonDiagramB.eval θ (bot₁.comp (lanes l₁ r₁)) =
      RibbonDiagramB.eval θ (bot₂.comp (lanes l₂ r₂))) :
    F (passage bot₁ l₁ r₁ l' r' top) = F (passage bot₂ l₂ r₂ l' r' top) := by
  have key := hF.low (n := 2) ![1, -1] ![L₁, L₂] ![R₁, R₂]
    (fun | 0 => bot₁ | 1 => bot₂) (fun | 0 => l₁ | 1 => l₂)
    (fun | 0 => r₁ | 1 => r₂) l' r' top
    (sum_two_eq_zero h)
  exact eq_of_sum_two key

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- An expression in the upper block may be replaced by one of the same evaluation. -/
theorem map_high_congr (hF : IsLayerLinear k θ P F) {L₁ L₂ R₁ R₂ L'' R'' : FreeMonoidalCategory
      (C × Bool)} {top₁ : RibbonDiagramB C (gapRow L₁ R₁) P}
    {top₂ : RibbonDiagramB C (gapRow L₂ R₂) P} {l₁ : RibbonDiagramB C L' L₁}
    {l₂ : RibbonDiagramB C L' L₂} {r₁ : RibbonDiagramB C R' R₁} {r₂ : RibbonDiagramB C R' R₂}
    {l : RibbonDiagramB C L'' L'} {r : RibbonDiagramB C R'' R'}
    {bot : RibbonDiagramB C P (gapRow L'' R'')}
    (h : RibbonDiagramB.eval θ ((lanes l₁ r₁).comp top₁) =
      RibbonDiagramB.eval θ ((lanes l₂ r₂).comp top₂)) :
    F (passage bot l r l₁ r₁ top₁) = F (passage bot l r l₂ r₂ top₂) := by
  have key := hF.high (n := 2) ![1, -1] ![L₁, L₂] ![R₁, R₂] bot l r
    (fun | 0 => l₁ | 1 => l₂) (fun | 0 => r₁ | 1 => r₂)
    (fun | 0 => top₁ | 1 => top₂)
    (sum_two_eq_zero h)
  exact eq_of_sum_two key

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Tensor products of morphisms move from the lower coupon to the upper one. -/
theorem map_couponPassage_move (hF : IsLayerLinear k θ P F)
    (g₁ : RibbonDiagramB.obj L ⟶ RibbonDiagramB.obj L')
    (g₂ : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj R')
    (ex : RibbonDiagramB.obj P ⟶ RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R)
    (co : RibbonDiagramB.obj L' ⊗ RibbonDiagramB.obj R' ⟶ RibbonDiagramB.obj P) :
    F (couponPassage (ex ≫ (g₁ ⊗ₘ g₂)) co) = F (couponPassage ex ((g₁ ⊗ₘ g₂) ≫ co)) := by
  let c₁ : RibbonDiagramB C L L' := .coupon _ _ g₁
  let c₂ : RibbonDiagramB C R R' := .coupon _ _ g₂
  have h₁ : F (couponPassage (ex ≫ (g₁ ⊗ₘ g₂)) co) =
      F (passage (.coupon _ _ (wideIn ex)) c₁ c₂ (.id L') (.id R') (.coupon _ _ (wideOut co))) :=
    hF.map_low_congr (by simp [wideIn_comp_eval_lanes, c₁, c₂])
  have h₂ := hF.left (n := 2) ![1, -1] ![L', L] (R' := R') (RibbonDiagramB.coupon _ _ (wideIn ex))
    (fun | 0 => c₁ | 1 => (.id L)) c₂
    (fun | 0 => (.id L') | 1 => c₁) (.id R') (.coupon _ _ (wideOut co))
    (sum_two_eq_zero (by simp [column, c₁]))
  have h₃ := hF.right (n := 2) ![1, -1] ![R', R] (RibbonDiagramB.coupon _ _ (wideIn ex))
    (RibbonDiagramB.id L) (fun | 0 => c₂ | 1 => (.id R)) c₁
    (fun | 0 => (.id R') | 1 => c₂) (.coupon _ _ (wideOut co))
    (sum_two_eq_zero (by simp [column, c₂]))
  refine (h₁.trans ((eq_of_sum_two h₂).trans (eq_of_sum_two h₃))).trans ?_
  exact hF.map_high_congr (by simp [eval_lanes_comp_wideOut, c₁, c₂])

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The value on coupon passages is linear in the lower coupon. -/
theorem map_couponPassage_add_smul (hF : IsLayerLinear k θ P F) (a : k)
    (ex ex' : RibbonDiagramB.obj P ⟶ RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R)
    (co : RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj P) :
    F (couponPassage (a • ex + ex') co) =
      a • F (couponPassage ex co) + F (couponPassage ex' co) := by
  have key := hF.low (n := 3) ![1, -a, -1] (fun _ => L) (fun _ => R)
    (fun m => .coupon _ _ (wideIn (![a • ex + ex', ex, ex'] m))) (fun _ => .id L) (fun _ => .id R)
    (.id L) (.id R) (.coupon _ _ (wideOut co))
    (by
      simp only [Fin.sum_univ_three, eval_coupon_comp_lanes_id, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        wideIn_add_smul]
      module)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at key
  simp only [couponPassage]
  linear_combination (norm := module) key

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The value on coupon passages is linear in the upper coupon. -/
theorem map_couponPassage_add_smul' (hF : IsLayerLinear k θ P F) (a : k)
    (ex : RibbonDiagramB.obj P ⟶ RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R)
    (co co' : RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj P) :
    F (couponPassage ex (a • co + co')) =
      a • F (couponPassage ex co) + F (couponPassage ex co') := by
  have key := hF.high (n := 3) ![1, -a, -1] (fun _ => L) (fun _ => R)
    (.coupon _ _ (wideIn ex)) (.id L) (.id R) (fun _ => .id L) (fun _ => .id R)
    (fun m => .coupon _ _ (wideOut (![a • co + co', co, co'] m)))
    (by
      simp only [Fin.sum_univ_three, eval_lanes_id_comp_coupon, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        wideOut_add_smul]
      module)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at key
  simp only [couponPassage]
  linear_combination (norm := module) key

/-- The bilinear map of the coupon passages through two rows. -/
def pairing (hF : IsLayerLinear k θ P F) (L R : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.obj P ⟶ RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R) →ₗ[k]
      (RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj P) →ₗ[k] N :=
  LinearMap.mk₂ k (fun ex co => F (couponPassage ex co))
    (fun ex ex' co => by simpa using hF.map_couponPassage_add_smul 1 ex ex' co)
    (fun a ex co => by
      have h0 : F (couponPassage (0 : RibbonDiagramB.obj P ⟶ _) co) = 0 := by
        simpa using hF.map_couponPassage_add_smul 1 0 0 co
      simpa [h0] using hF.map_couponPassage_add_smul a ex 0 co)
    (fun ex co co' => by simpa using hF.map_couponPassage_add_smul' 1 ex co co')
    (fun a ex co => by
      have h0 : F (couponPassage ex (0 : _ ⟶ RibbonDiagramB.obj P)) = 0 := by
        simpa using hF.map_couponPassage_add_smul' 1 ex 0 0
      simpa [h0] using hF.map_couponPassage_add_smul' a ex co 0)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A passage with lanes at rest has the value of the coupons of its two ends. -/
theorem map_passage_id (hF : IsLayerLinear k θ P F) {bot : RibbonDiagramB C P (gapRow L R)}
    {top : RibbonDiagramB C (gapRow L R) P}
    {ex : RibbonDiagramB.obj P ⟶ RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R}
    {co : RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj P}
    (hb : RibbonDiagramB.eval θ bot = wideIn ex) (ht : RibbonDiagramB.eval θ top = wideOut co) :
    F (passage bot (.id L) (.id R) (.id L) (.id R) top) = F (couponPassage ex co) :=
  (hF.map_low_congr (bot₂ := .coupon _ _ (wideIn ex)) (l₂ := .id L) (r₂ := .id R)
    (by simp [hb])).trans (hF.map_high_congr (by simp [ht]))

section Loop

variable {K : Type w} [Field K] [IsAlgClosed K] [Linear K C] [MonoidalLinear K C]
  {N' : Type*} [AddCommGroup N'] [Module K N'] {G : RibbonDiagramB C P P → N'}

/-- **A line passes through the Kirby loop in a layer-linear function.** Take, for each simple
class, a passage whose lanes are at rest and whose ends evaluate to the coevaluation and to the
twisted evaluation of the class, with the line in the lane on the right, and another one with the
line in the lane on the left. The two sums weighted by dimensions have the same value. -/
theorem sum_smul_passage_left_eq_right (hG : IsLayerLinear K θ P G) (hC : IsPremodular K θ)
    [Fintype (SimpleClass C)]
    (botL : ∀ i : SimpleClass C,
      RibbonDiagramB C P (gapRow (.of (i.out, true)) (.tensor (.of (i.out, false)) P)))
    (topL : ∀ i : SimpleClass C,
      RibbonDiagramB C (gapRow (.of (i.out, true)) (.tensor (.of (i.out, false)) P)) P)
    (botR : ∀ i : SimpleClass C,
      RibbonDiagramB C P (gapRow (.tensor P (.of (i.out, true))) (.of (i.out, false))))
    (topR : ∀ i : SimpleClass C,
      RibbonDiagramB C (gapRow (.tensor P (.of (i.out, true))) (.of (i.out, false))) P)
    (hbL : ∀ i, RibbonDiagramB.eval θ (botL i) = wideIn
      (L := .of (i.out, true)) (R := .tensor (.of (i.out, false)) P) ((λ_ _).inv ≫
      η_ i.out ((i.out)ᘁ : C) ▷ RibbonDiagramB.obj P ≫
        (α_ i.out ((i.out)ᘁ : C) (RibbonDiagramB.obj P)).hom))
    (htL : ∀ i, RibbonDiagramB.eval θ (topL i) = wideOut
      (L := .of (i.out, true)) (R := .tensor (.of (i.out, false)) P) (
      (α_ i.out ((i.out)ᘁ : C) (RibbonDiagramB.obj P)).inv ≫
        (θ.hom.app i.out ▷ ((i.out)ᘁ : C) ≫ (β_ i.out ((i.out)ᘁ : C)).hom ≫
          ε_ i.out ((i.out)ᘁ : C)) ▷ RibbonDiagramB.obj P ≫ (λ_ _).hom))
    (hbR : ∀ i, RibbonDiagramB.eval θ (botR i) = wideIn
      (L := .tensor P (.of (i.out, true))) (R := .of (i.out, false)) ((ρ_ _).inv ≫
      RibbonDiagramB.obj P ◁ η_ i.out ((i.out)ᘁ : C) ≫
        (α_ (RibbonDiagramB.obj P) i.out ((i.out)ᘁ : C)).inv))
    (htR : ∀ i, RibbonDiagramB.eval θ (topR i) = wideOut
      (L := .tensor P (.of (i.out, true))) (R := .of (i.out, false)) (
      (α_ (RibbonDiagramB.obj P) i.out ((i.out)ᘁ : C)).hom ≫ RibbonDiagramB.obj P ◁
        (θ.hom.app i.out ▷ ((i.out)ᘁ : C) ≫ (β_ i.out ((i.out)ᘁ : C)).hom ≫
          ε_ i.out ((i.out)ᘁ : C)) ≫ (ρ_ _).hom)) :
    ∑ i : SimpleClass C, ribbonScalarDim K θ i.out •
        G (passage (botL i) (.id _) (.id _) (.id _) (.id _) (topL i)) =
      ∑ i : SimpleClass C, ribbonScalarDim K θ i.out •
        G (passage (botR i) (.id _) (.id _) (.id _) (.id _) (topR i)) := by
  have key := sum_smul_loop_left_eq_right hC (RibbonDiagramB.obj P)
    (fun Y₁ Y₂ => hG.pairing (.of (Y₁, true)) (.of (Y₂, true)))
    (fun {Y₁ Y₂ Y₁' Y₂'} g₁ g₂ ex co => hG.map_couponPassage_move (L := .of (Y₁', true))
      (L' := .of (Y₁, true)) (R := .of (Y₂', true)) (R' := .of (Y₂, true)) g₁ g₂ ex co)
  have change : ∀ {L R : FreeMonoidalCategory (C × Bool)}
      (ex : RibbonDiagramB.obj P ⟶ RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R)
      (co : RibbonDiagramB.obj L ⊗ RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj P),
      G (couponPassage ex co) = hG.pairing (.of (RibbonDiagramB.obj L, true))
        (.of (RibbonDiagramB.obj R, true)) ex co := fun {L R} ex co => by
    have h := hG.map_couponPassage_move (L' := L) (R' := R)
      (L := .of (RibbonDiagramB.obj L, true)) (R := .of (RibbonDiagramB.obj R, true))
      (𝟙 _) (𝟙 _) ex co
    refine (congrArg (fun e => G (couponPassage e co)) ?_).trans
      (h.trans (congrArg (fun e => G (couponPassage (L := .of (RibbonDiagramB.obj L, true))
        (R := .of (RibbonDiagramB.obj R, true)) ex e)) ?_))
    · exact ((congrArg (ex ≫ ·) (id_tensorHom_id _ _)).trans (Category.comp_id ex)).symm
    · exact (congrArg (· ≫ co) (id_tensorHom_id _ _)).trans (Category.id_comp co)
  refine (Finset.sum_congr rfl fun i _ => congrArg _ ?_).trans
    (key.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_))
  · exact (hG.map_passage_id (hbL i) (htL i)).trans (change _ _)
  · exact ((hG.map_passage_id (hbR i) (htR i)).trans (change _ _)).symm

end Loop

end IsLayerLinear

end LatticeConjectures.Skein
