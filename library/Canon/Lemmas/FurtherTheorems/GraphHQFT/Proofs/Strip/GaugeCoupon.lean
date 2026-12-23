/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CouponCone
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.LocalDress

/-!
# The cone on the triangles in front of a coupon, for dresses
-/

open CategoryTheory MonoidalCategory TensorCat HQFT.StateSum Function
open Functor.LaxMonoidal Functor.OplaxMonoidal
open _root_.FurtherTheorems.GraphHQFT (coneSum)

universe w w' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {D : Type u'}
  [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C}
  [F.Monoidal] {n : Bool → ℕ} {β : Type*}

omit [RightRigidCategory D] [PivotalCategoryB D] in
theorem couponWeight_congr {m n : ℕ} {A : Fin m → D} {B : Fin n → D} {f : tensorObj A ⟶ tensorObj B}
    {i i' : Fin (m + 1) → C} {j j' : Fin (n + 1) → C} (hi : ∀ l, i l = i' l) (hj : ∀ l, j l = j' l)
    {x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ}
    {x' : ∀ l, i' l.castSucc ⟶ F.obj (A l) ⊗ i' l.succ}
    {y : ∀ l, F.obj (B l) ⊗ j l.succ ⟶ j l.castSucc}
    {y' : ∀ l, F.obj (B l) ⊗ j' l.succ ⟶ j' l.castSucc}
    (hx : ∀ l, x l ≫ _ ◁ eqToHom (hi l.succ) = eqToHom (hi l.castSucc) ≫ x' l)
    (hy : ∀ l, y l ≫ eqToHom (hj l.castSucc) = _ ◁ eqToHom (hj l.succ) ≫ y' l) :
    couponWeight k F f i j x y = couponWeight k F f i' j' x' y' := by
  obtain rfl : i = i' := funext hi
  obtain rfl : j = j' := funext hj
  obtain rfl : x = x' := funext fun l => by simpa using hx l
  obtain rfl : y = y' := funext fun l => by simpa using hy l
  rfl

omit [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
theorem baseObjects_eq {line : ∀ top, Fin (n top + 1) → β} (h₀ : line true 0 = line false 0)
    (hn : 0 < n false + n true) {ob : Port n → Bool → Bool → Fin 3 → C} {L : β → C}
    (hL : ∀ p o, ob p true o 1 = L (besidePort line p o)) (top : Bool) (l : Fin (n top + 1)) :
    baseObjects ob top l = L (line top l) := by
  refine l.cases ?_ fun i => ?_
  · have h₁ : L (line top 0) = L (line false 0) := by
      cases top
      exacts [rfl, congrArg L h₀]
    rw [h₁]
    change (if h : 0 < n false then ob ⟨false, ⟨0, h⟩⟩ true true 1
      else if h : 0 < n true then ob ⟨true, ⟨0, h⟩⟩ true false 1 else 𝟙_ C) = _
    split_ifs with h h'
    · exact hL _ _
    · exact (hL _ _).trans (congrArg L h₀)
    · omega
  · refine (hL ⟨top, i⟩ top).trans (congrArg L ?_)
    cases top <;> rfl

/-- **The factor of a coupon** for objects on lines around it. -/
theorem CouponColours.weight_eq {e : Port n → Bool} (a : CouponColours F e)
    {line : ∀ top, Fin (n top + 1) → β} (h₀ : line true 0 = line false 0)
    (hn : 0 < n false + n true) {ρ : Port n → Bool → Bool} {ob : Port n → Bool → Bool → Fin 3 → C}
    {L : β → C} (hL : ∀ p o, ob p true o 1 = L (besidePort line p o)) (h : IsTight ob)
    {s : Port n → Bool → Bool → ℕ} {m : Port n → ℕ} : a.weight k ρ h s m =
      couponValue k F line a.hom L fun p => eqToHom (hL p true).symm ≫
        a.vector k ρ ob s m p ≫ _ ◁ eqToHom (hL p false) := by
  refine couponWeight_congr (baseObjects_eq h₀ hn hL false) (baseObjects_eq h₀ hn hL true)
    (fun l => ?_) fun l => ?_
  · have key : ∀ {X X' Z P Y Y' : C} (h₁ : X = X') (h₂ : Y = Y') (h₃ : X = Z) (h₄ : Z = X')
        (v : X' ⟶ P ⊗ Y), (eqToHom h₁ ≫ v) ≫ P ◁ eqToHom h₂ =
          eqToHom h₃ ≫ eqToHom h₄ ≫ v ≫ P ◁ eqToHom h₂ := by
      rintro X _ _ P Y _ rfl rfl rfl _ v
      simp
    exact key _ _ _ _ _
  · have key : ∀ {U : D} {e : Bool} {X X' Y Y' Z : C} (h₁ : Y = Z) (h₂ : Z = Y') (h₃ : X' = X)
        (h₄ : X = X') (h₅ : Y = Y') (v : X ⟶ F.obj (signed (e != false) U) ⊗ Y),
          (asOutput F U e v ≫ eqToHom h₁) ≫ eqToHom h₂ =
            _ ◁ eqToHom h₄ ≫ asOutput F U e (eqToHom h₃ ≫ v ≫ _ ◁ eqToHom h₅) := by
      rintro U e X _ Y _ _ rfl rfl rfl _ _ v
      simp
    exact key _ _ _ _ _ _

omit [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
theorem isTight_of_line {line : ∀ top, Fin (n top + 1) → β} (h₀ : line true 0 = line false 0)
    (hn : 0 < n false + n true) {ob : Port n → Bool → Bool → Fin 3 → C} {L : β → C}
    (hL : ∀ p o, ob p true o 1 = L (besidePort line p o)) : IsTight ob :=
  ⟨fun i => (baseObjects_eq h₀ hn hL false _).trans (hL ⟨false, i⟩ true).symm,
    fun i => (baseObjects_eq h₀ hn hL true _).trans (hL ⟨true, i⟩ false).symm⟩

/-- The vector of a strand if the diagonals rise on both sides. -/
theorem StrandColours.vector_rises {e : Bool} (a : StrandColours F e) {ρ : Bool → Bool}
    (hρ : ∀ o, ρ o = true) (ob : Bool → Bool → Fin 3 → C) (s : Bool → Bool → ℕ) (m : ℕ) :
    a.vector k ρ ob s m = passBetween (vec k (ob true true 1) (ob true true 0 ⊗ ob false true 1)
      (s true true)) (passBack k (ob false true 2) (fromMiddle k F a.mid m (ob false true 0)
        (ob false false 0) e) (ob false true 1) (ob false false 1) (s false))
          (a.pass (ob true true 0)) (covec k (ob true false 1) (ob true true 0 ⊗ ob false false 1)
            (s true false)) := by
  obtain rfl : ρ = fun _ => true := funext hρ
  exact strand_true _ _ _ _ fun near o => s near o

/-- The labels at the triangles on the sides `o` of a strand, next to the coupon and far from it. -/
def sideLabels {Λ : Type*} (x₀ : Λ) (x₁ y f₀ f₂ : Bool → Λ) (near o : Bool) : Fin 3 → Λ :=
  bif near then ![x₀, x₁ o, y o] else ![f₀ o, y o, f₂ o]

variable {G : Type w'} [Group G] {γ : Grading G C} (R : Reps k γ)

/-- **The cone on the triangles in front of a coupon** does not change its factor. -/
theorem CouponColours.coneSum_weight (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hB : ∀ a b c i, R.B a b c i = vec k (R.obj b) (R.obj a ⊗ R.obj c) i)
    (hB' : ∀ a b c i, R.B' a b c i = covec k (R.obj b) (R.obj a ⊗ R.obj c) i)
    {line : ∀ top, Fin (n top + 1) → Port n} (h₀ : line true 0 = line false 0)
    (h₁ : line false (Fin.last _) = line true (Fin.last _)) (hs : ∀ p, besidePort line p false = p)
    (hn : 0 < n false + n true) {e : Port n → Bool} (a : CouponColours F e) {near' : Port n → D}
    (pass' : ∀ p (A : C), A ⊗ F.obj (signed (e p != false) (a.strand p).mid) ⟶
      F.obj (signed (e p != false) (near' p)) ⊗ A)
    {hom' : tensorObj (fun i => signed (e ⟨false, i⟩ != false) (near' ⟨false, i⟩)) ⟶
      tensorObj fun i => signed (e ⟨true, i⟩ != true) (near' ⟨true, i⟩)} {g : G}
    (t : ∀ j ∈ R.labelsOfDegree g, CouponCrossing F (R.obj j) a.hom hom')
    {x₀ x₁ : Port n → R.Label} (y : Port n × Bool → R.Label) (f₀ f₂ : Port n → Bool → R.Label)
    (hpass : ∀ j (hj : j ∈ R.labelsOfDegree g) p, ∀ j' ∈ R.labelsOfDegree (j.1 * (x₀ p).1), ∀ i,
      pass' p (R.obj j') ≫ _ ◁ R.B j j' (x₀ p) i = R.B j j' (x₀ p) i ▷ _ ≫ (α_ _ _ _).hom ≫
        R.obj j ◁ (a.strand p).pass (R.obj (x₀ p)) ≫ (α_ _ _ _).inv ≫
          (t j hj).cross p false ▷ R.obj (x₀ p) ≫ (α_ _ _ _).hom)
    {ρ : Port n → Bool → Bool} (hρ : ∀ p o, ρ p o = true) (s : Port n × Bool → ℕ)
    (u : Port n → Bool → ℕ) (m : Port n → ℕ)
    (h' : ∀ μ ν : Port n → R.Label, IsTight fun p near o i => R.obj (sideLabels (μ p)
      (fun o => ν (besidePort line p o)) (fun o => y (p, o)) (f₀ p) (f₂ p) near o i))
    (h : IsTight fun p near o i => R.obj (sideLabels (x₀ p)
      (fun o => x₁ (besidePort line p o)) (fun o => y (p, o)) (f₀ p) (f₂ p) near o i)) :
    coneSum R 2 true Prod.snd Prod.fst (fun i => besidePort line i.1 i.2) g y x₀ x₁ s (fun μ ν r =>
        (⟨fun p => ⟨(a.strand p).mid, near' p, pass' p⟩, hom'⟩ : CouponColours F e).weight k ρ
          (h' μ ν) (fun p near o => bif near then r (p, o) else u p o) m) =
      a.weight k ρ h (fun p near o => bif near then s (p, o) else u p o) m := by
  let Y (p : Port n) := passBack k (R.obj (f₂ p true)) (fromMiddle k F (a.strand p).mid (m p)
    (R.obj (f₀ p true)) (R.obj (f₀ p false)) (e p)) (R.obj (y (p, true))) (R.obj (y (p, false)))
      (u p)
  have key : ∀ (b : CouponColours F e) (x₀ x₁ : Port n → R.Label) (s : Port n × Bool → ℕ)
      (h : IsTight fun p near o i => R.obj (sideLabels (x₀ p)
        (fun o => x₁ (besidePort line p o)) (fun o => y (p, o)) (f₀ p) (f₂ p) near o i)),
      b.weight k ρ h (fun p near o => bif near then s (p, o) else u p o) m =
        couponValue k F line b.hom (fun c => R.obj (x₁ c)) fun p => passBetween
          (R.B (x₀ p) (x₁ (besidePort line p true)) (y (p, true)) (s (p, true)))
          (passBack k (R.obj (f₂ p true)) (fromMiddle k F (b.strand p).mid (m p)
            (R.obj (f₀ p true)) (R.obj (f₀ p false)) (e p)) (R.obj (y (p, true)))
              (R.obj (y (p, false))) (u p))
          ((b.strand p).pass (R.obj (x₀ p)))
          (R.B' (x₀ p) (x₁ (besidePort line p false)) (y (p, false)) (s (p, false))) := by
    intro b x₀ x₁ s h
    have h₂ : ∀ {X P Y : C} (v : X ⟶ P ⊗ Y), eqToHom rfl ≫ v ≫ P ◁ eqToHom rfl = v := fun v => by
      simp
    have h₃ : ∀ p, (b.strand p).vector k (ρ p) (fun near o i => R.obj (sideLabels (x₀ p)
        (fun o => x₁ (besidePort line p o)) (fun o => y (p, o)) (f₀ p) (f₂ p) near o i))
          (fun near o => bif near then s (p, o) else u p o) (m p) = passBetween
          (R.B (x₀ p) (x₁ (besidePort line p true)) (y (p, true)) (s (p, true)))
          (passBack k (R.obj (f₂ p true)) (fromMiddle k F (b.strand p).mid (m p)
            (R.obj (f₀ p true)) (R.obj (f₀ p false)) (e p)) (R.obj (y (p, true)))
              (R.obj (y (p, false))) (u p))
          ((b.strand p).pass (R.obj (x₀ p)))
          (R.B' (x₀ p) (x₁ (besidePort line p false)) (y (p, false)) (s (p, false))) := fun p => by
      refine ((b.strand p).vector_rises (hρ p) _ _ _).trans ?_
      rw [hB, hB']
      rfl
    refine (b.weight_eq h₀ hn (L := fun c => R.obj (x₁ c)) (fun _ _ => rfl) h).trans ?_
    exact congrArg (couponValue (U := fun p => (b.strand p).near) k F line b.hom
      fun c => R.obj (x₁ c)) (funext fun p => (h₂ _).trans (h₃ p))
  simp only [key]
  exact coneSum_couponValue R hγ hc h₀ h₁ hs hn Y _ (fun p j => pass' p (R.obj j)) t hpass

end FurtherTheory.GraphHQFT

end
