/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Behind
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CouponFront
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeCoupon

/-!
# The cone on the triangles behind a coupon

The triangles behind a coupon have a common vertex.  The sum over a cone on them brings a new face
behind the coupon and all of its strands, and the weight of the coupon stays the same.

## Main results

* `FurtherTheory.GraphHQFT.coneSum_behind_coupon`
-/

open CategoryTheory MonoidalCategory TensorCat HQFT.StateSum
open _root_.FurtherTheorems.GraphHQFT (coneSum coneSum_multilinear_snd isLower spokeDegree spokeRank
  cornerRank)

universe w w' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal] {n : Bool → ℕ}

/-- **The weight of a coupon in front of a face** `J`, for the vectors of its strands. -/
theorem couponValue_inFront {β : Type*} {line : ∀ top, Fin (n top + 1) → β}
    (h₀ : line true 0 = line false 0) (h₁ : line false (Fin.last _) = line true (Fin.last _))
    (J : C) {o : Port n → Bool} {U : Port n → D}
    (f : tensorObj (fun l => signed (o ⟨false, l⟩ != false) (U ⟨false, l⟩)) ⟶
      tensorObj fun l => signed (o ⟨true, l⟩ != true) (U ⟨true, l⟩)) {L : β → C}
    (x : ∀ p, L (besidePort line p true) ⟶
      F.obj (signed (o p != false) (U p)) ⊗ L (besidePort line p false)) :
    couponValue k F line f (fun b => L b ⊗ J) (fun p => inFront J (x p)) =
      StateSum.sphericalTrace k J (𝟙 J) * couponValue k F line f L x :=
  (congrArg (couponWeight k F f _ _ _) (funext fun l =>
    asOutput_inFront J F _ _ (x ⟨true, l⟩))).trans
      (couponWeight_inFront F J f (congrArg L h₀) (congrArg L h₁) _ _)

/-- **The cone on the triangles behind a coupon** does not change its weight. -/
theorem coneSum_behind_coupon (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {line : ∀ top, Fin (n top + 1) → Port n} (h₀ : line true 0 = line false 0)
    (h₁ : line false (Fin.last _) = line true (Fin.last _)) (hs : ∀ p, besidePort line p false = p)
    (hn : 0 < n false + n true) {o : Port n → Bool} {U : Port n → D}
    (f : tensorObj (fun l => signed (o ⟨false, l⟩ != false) (U ⟨false, l⟩)) ⟶
      tensorObj fun l => signed (o ⟨true, l⟩ != true) (U ⟨true, l⟩)) {g : G}
    {x₀ x₁ : Port n → R.Label} {y : Port n × Bool → R.Label} {s : Port n × Bool → ℕ}
    (Y : ∀ p, R.obj (y (p, true)) ⟶ F.obj (signed (o p != false) (U p)) ⊗ R.obj (y (p, false))) :
    coneSum R 0 false (fun i => !i.2) (fun i => besidePort line i.1 i.2) Prod.fst g y x₀ x₁ s
        (fun μ ν r => couponValue k F line f (fun b => R.obj (μ b)) fun p => frontOf
          (R.B (y (p, true)) (μ (besidePort line p true)) (ν p) (r (p, true))) (Y p)
          (R.B' (y (p, false)) (μ (besidePort line p false)) (ν p) (r (p, false)))) =
      couponValue k F line f (fun b => R.obj (x₀ b)) fun p => frontOf
        (R.B (y (p, true)) (x₀ (besidePort line p true)) (x₁ p) (s (p, true))) (Y p)
        (R.B' (y (p, false)) (x₀ (besidePort line p false)) (x₁ p) (s (p, false))) := by
  let x (p : Port n) : R.obj (x₀ (besidePort line p true)) ⟶ F.obj (signed (o p != false) (U p)) ⊗
      R.obj (x₀ (besidePort line p false)) :=
    frontOf (R.B (y (p, true)) (x₀ (besidePort line p true)) (x₁ p) (s (p, true))) (Y p)
      (R.B' (y (p, false)) (x₀ (besidePort line p false)) (x₁ p) (s (p, false)))
  choose Θ hΘ using fun μ : Port n → R.Label =>
    exists_couponValue (k := k) F line f fun b => R.obj (μ b)
  simp only [← hΘ]
  rw [coneSum_multilinear_snd R 0 false (fun i => besidePort line i.1 i.2) g y x₀ x₁ s Θ
    fun μ p j a b => frontOf (R.B (y (p, true)) (μ (besidePort line p true)) j a) (Y p)
      (R.B' (y (p, false)) (μ (besidePort line p false)) j b)]
  simp only [show isLower 0 = (true, true) from rfl, spokeDegree, spokeRank, cornerRank]
  have h₂ : ∑ e ∈ R.labelsOfDegree g, R.weight e * (R.weight e *
      couponValue k F line f (fun b => R.obj (x₀ b)) x) = PivotalCategoryB.categoryDim k (R.S 1) *
        couponValue k F line f (fun b => R.obj (x₀ b)) x := by
    rw [← R.sum_weight_sq hγ g, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  refine (congrArg _ ((Finset.sum_congr rfl fun e he => congrArg (R.weight e * ·)
    (?_ : _ = R.weight e * couponValue k F line f (fun b => R.obj (x₀ b)) x)).trans h₂)).trans
      ((inv_mul_cancel_left₀ hc _).trans (hΘ _ _).symm)
  refine (Finset.sum_congr rfl fun μ _ => congrArg _ (Finset.sum_congr rfl fun t _ =>
    congrArg (Θ μ) (funext fun p => sum_behind_coupon R (Y p)))).trans ?_
  refine (Finset.sum_congr rfl fun μ _ => congrArg _
    (Finset.sum_congr rfl fun t _ => hΘ μ _)).trans ?_
  let : DecidableEq (Port n) := fun a b => Classical.propDecidable (a = b)
  refine Eq.trans ?_ ((sum_lines hs h₀ h₁ hn (f := f) R.weight _
    (fun b j => Finset.range (R.rank (x₀ b) j e)) (fun b j => R.B (x₀ b) j e)
      (fun b j => R.B' (x₀ b) j e) (fun b => R.sum_smul_sum_comp (x₀ b) e)
        fun p => inFront (R.obj e) (x p)).trans (couponValue_inFront F h₀ h₁ (R.obj e) f
          (L := fun b => R.obj (x₀ b)) x))
  refine Finset.sum_congr rfl fun μ _ => congrArg _ (Finset.sum_congr rfl fun t _ =>
    congrArg (couponValue k F line f _) (funext fun p => congrArg (_ ≫ ·) ?_))
  exact (Category.assoc _ _ _).symm

/-- The labels at the triangles on the sides `o` of a strand, next to the coupon and far from it, if
the diagonals fall. -/
def fallingLabels {Λ : Type*} (x₁ : Λ) (x₀ y f₀ f₂ : Bool → Λ) (near o : Bool) : Fin 3 → Λ :=
  bif near then ![y o, x₀ o, x₁] else ![f₀ o, y o, f₂ o]

variable {F}

/-- The vector of a strand if the diagonals fall on both sides. -/
theorem StrandColours.vector_falls {e : Bool} (a : StrandColours F e) {ρ : Bool → Bool}
    (hρ : ∀ o, ρ o = false) (ob : Bool → Bool → Fin 3 → C) (s : Bool → Bool → ℕ) (m : ℕ) :
    a.vector k ρ ob s m = frontOf (vec k (ob true true 1) (ob false true 1 ⊗ ob true true 2)
      (s true true)) (passFront k (fromMiddle k F a.mid m (ob false true 2) (ob false false 2) e)
        (ob false true 1) (ob false false 1) (s false) (a.pass (ob false true 0)))
          (covec k (ob true false 1) (ob false false 1 ⊗ ob true true 2) (s true false)) := by
  obtain rfl : ρ = fun _ => false := funext hρ
  exact strand_false _ _ _ _ fun near o => s near o

/-- **The cone on the triangles behind a coupon** does not change its factor. -/
theorem CouponColours.coneSum_weight_behind (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hB : ∀ a b c i, R.B a b c i = vec k (R.obj b) (R.obj a ⊗ R.obj c) i)
    (hB' : ∀ a b c i, R.B' a b c i = covec k (R.obj b) (R.obj a ⊗ R.obj c) i)
    {line : ∀ top, Fin (n top + 1) → Port n} (h₀ : line true 0 = line false 0)
    (h₁ : line false (Fin.last _) = line true (Fin.last _)) (hs : ∀ p, besidePort line p false = p)
    (hn : 0 < n false + n true) {e : Port n → Bool} (a : CouponColours F e) {g : G}
    {x₀ x₁ : Port n → R.Label} (y : Port n × Bool → R.Label) (f₀ f₂ : Port n → Bool → R.Label)
    {ρ : Port n → Bool → Bool} (hρ : ∀ p o, ρ p o = false) (s : Port n × Bool → ℕ)
    (u : Port n → Bool → ℕ) (m : Port n → ℕ)
    (h : ∀ μ ν : Port n → R.Label, IsTight fun p near o i => R.obj (fallingLabels (ν p)
      (fun o => μ (besidePort line p o)) (fun o => y (p, o)) (f₀ p) (f₂ p) near o i)) :
    coneSum R 0 false (fun i => !i.2) (fun i => besidePort line i.1 i.2) Prod.fst g y x₀ x₁ s
        (fun μ ν r => a.weight k ρ (h μ ν) (fun p near o => bif near then r (p, o) else u p o) m) =
      a.weight k ρ (h x₀ x₁) (fun p near o => bif near then s (p, o) else u p o) m := by
  have key : ∀ (x₀ x₁ : Port n → R.Label) (s : Port n × Bool → ℕ),
      a.weight k ρ (h x₀ x₁) (fun p near o => bif near then s (p, o) else u p o) m =
        couponValue k F line a.hom (fun c => R.obj (x₀ c)) fun p => frontOf
          (R.B (y (p, true)) (x₀ (besidePort line p true)) (x₁ p) (s (p, true)))
          (passFront k (fromMiddle k F (a.strand p).mid (m p) (R.obj (f₂ p true))
            (R.obj (f₂ p false)) (e p)) (R.obj (y (p, true))) (R.obj (y (p, false))) (u p)
              ((a.strand p).pass (R.obj (f₀ p true))))
          (R.B' (y (p, false)) (x₀ (besidePort line p false)) (x₁ p) (s (p, false))) := by
    intro x₀ x₁ s
    have h₂ : ∀ {X P Y : C} (v : X ⟶ P ⊗ Y), eqToHom rfl ≫ v ≫ P ◁ eqToHom rfl = v := fun v => by
      simp
    refine (a.weight_eq h₀ hn (L := fun c => R.obj (x₀ c)) (fun _ _ => rfl) (h x₀ x₁)).trans ?_
    refine congrArg (couponValue (U := fun p => (a.strand p).near) k F line a.hom
      fun c => R.obj (x₀ c)) (funext fun p => (h₂ _).trans
        (((a.strand p).vector_falls (hρ p) _ _ _).trans ?_))
    rw [hB, hB']
    rfl
  simp only [key]
  exact coneSum_behind_coupon R F hγ hc h₀ h₁ hs hn _ _

end FurtherTheory.GraphHQFT

end
