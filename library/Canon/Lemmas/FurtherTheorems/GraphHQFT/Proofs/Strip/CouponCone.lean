/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Complete
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Multilinear
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CouponValue
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Strand

/-!
# The cone on the triangles at a coupon

The triangles in front of a coupon have a common vertex.  The sum over a cone on them brings a new
face in front of the coupon and of all its strands, and the weight of the coupon stays the same.

## Main results

* `FurtherTheory.GraphHQFT.coneSum_couponValue`
-/

open CategoryTheory MonoidalCategory TensorCat HQFT.StateSum
open Functor.LaxMonoidal Functor.OplaxMonoidal
open _root_.FurtherTheorems.GraphHQFT (coneSum coneWeight coneSum_multilinear isLower spokeDegree
  spokeRank cornerRank)

universe w w' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

/-- **The sum over the label in front of a strand** and over the states of the triangles there. -/
theorem sum_front {U U' V : C} {e x dL dR L L' M M' : R.Label} {t' u' sL sR : ℕ}
    (Y : R.obj dL ⟶ V ⊗ R.obj dR) (κ : R.obj x ⊗ V ⟶ U ⊗ R.obj x)
    (κ' : ∀ j, R.obj j ⊗ V ⟶ U' ⊗ R.obj j) (θ : R.obj e ⊗ U ⟶ U' ⊗ R.obj e)
    (hκ : ∀ j ∈ R.labelsOfDegree (e.1 * x.1), ∀ t, κ' j ≫ U' ◁ R.B e j x t = R.B e j x t ▷ V ≫
      (α_ _ _ _).hom ≫ R.obj e ◁ κ ≫ (α_ _ _ _).inv ≫ θ ▷ R.obj x ≫ (α_ _ _ _).hom) :
    ∑ j ∈ R.labelsOfDegree (e.1 * x.1), R.weight j • ∑ t ∈ Finset.range (R.rank e j x),
      ∑ p ∈ Finset.range (R.rank j L' dL), ∑ q ∈ Finset.range (R.rank j M' dR),
        (coneWeight R.gp 2 true e dL x L j L' t t' sL p *
          coneWeight R.gn 2 true e dR x M j M' t u' sR q) •
            passBetween (R.B j L' dL p) Y (κ' j) (R.B' j M' dR q) =
      R.B e L' L t' ≫ crossed θ (passBetween (R.B x L dL sL) Y κ (R.B' x M dR sR)) ≫
        _ ◁ R.B' e M' M u' := by
  have h := R.sum_smul_sum_comp e x
  simp only [Finset.sum_range] at h
  have key := sum_passBetween (k := k) (_root_.StateSum.sphericalTrace k)
    (R.labelsOfDegree (e.1 * x.1)) (S := R.obj) (fun j (i : Fin (R.rank e j x)) => R.B e j x i)
    (fun j i => R.B' e j x i) h
    (fun j (i : Fin (R.rank j L' dL)) => R.B j L' dL i) (fun j i => R.B' j L' dL i)
    (fun j _ => R.isDualPair j L' dL)
    (fun j (i : Fin (R.rank j M' dR)) => R.B j M' dR i) (fun j i => R.B' j M' dR i)
    (fun j _ => R.isDualPair j M' dR) κ' κ θ (fun j hj i => hκ j hj i) (R.B e L' L t')
    (R.B x L dL sL) Y (R.B' x M dR sR) (R.B' e M' M u')
  simp only [Finset.sum_range]
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · simp only [passBetween, crossed, Category.assoc]
    rfl

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal] {n : Bool → ℕ}

/-- **The way of a coupon and its strands behind the face** `J`: the strands pass in both
directions, and the colours change to `U'` and `f'`. -/
structure CouponCrossing (J : C) {e : Port n → Bool} {U U' : Port n → D}
    (f : tensorObj (fun l => signed (e ⟨false, l⟩ != false) (U ⟨false, l⟩)) ⟶
      tensorObj fun l => signed (e ⟨true, l⟩ != true) (U ⟨true, l⟩))
    (f' : tensorObj (fun l => signed (e ⟨false, l⟩ != false) (U' ⟨false, l⟩)) ⟶
      tensorObj fun l => signed (e ⟨true, l⟩ != true) (U' ⟨true, l⟩)) where
  /-- The way of a strand. -/
  cross (p : Port n) (o : Bool) :
    J ⊗ F.obj (signed (e p != o) (U p)) ⟶ F.obj (signed (e p != o) (U' p)) ⊗ J
  cap_comm (p : Port n) : (α_ _ _ _).hom ≫ J ◁ (μ F _ _ ≫ F.map (cap (U p) (e p)) ≫ η F) ≫
    (ρ_ J).hom = cross p true ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ cross p false ≫ (α_ _ _ _).inv ≫
      (μ F _ _ ≫ F.map (cap (U' p) (e p)) ≫ η F) ▷ J ≫ (λ_ J).hom
  hom_comm : J ◁ F.map f ≫ crossRow F (fun l => cross ⟨true, l⟩ true) =
    crossRow F (fun l => cross ⟨false, l⟩ false) ≫ F.map f' ▷ J

variable {F}

/-- The weight of a coupon behind a face, for the vectors of its strands. -/
theorem CouponCrossing.couponValue_crossed {β : Type*} {line : ∀ top, Fin (n top + 1) → β}
    (h₀ : line true 0 = line false 0) (h₁ : line false (Fin.last _) = line true (Fin.last _))
    {J : C} {e : Port n → Bool} {U U' : Port n → D}
    {f : tensorObj (fun l => signed (e ⟨false, l⟩ != false) (U ⟨false, l⟩)) ⟶
      tensorObj fun l => signed (e ⟨true, l⟩ != true) (U ⟨true, l⟩)}
    {f' : tensorObj (fun l => signed (e ⟨false, l⟩ != false) (U' ⟨false, l⟩)) ⟶
      tensorObj fun l => signed (e ⟨true, l⟩ != true) (U' ⟨true, l⟩)}
    (t : CouponCrossing F J f f') {L : β → C} (x : ∀ p, L (besidePort line p true) ⟶
      F.obj (signed (e p != false) (U p)) ⊗ L (besidePort line p false)) :
    couponValue k F line f' (fun b => J ⊗ L b) (fun p => crossed (t.cross p false) (x p)) =
      _root_.StateSum.sphericalTrace k J (𝟙 J) * couponValue k F line f L x :=
  couponWeight_crossed F t.hom_comm (congrArg L h₀) (congrArg L h₁) _
    fun l => asOutput_crossed F (t.cap_comm ⟨true, l⟩) (x ⟨true, l⟩)

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] in
theorem sum_comp_whiskerLeft {X Y Z : C} (x : X ⟶ Y ⊗ Z) {ι κ : Type*} {s : Finset ι} {c : ι → k}
    {t : ι → Finset κ} {y : ι → κ → (Z ⟶ Z)} (h : ∑ a ∈ s, c a • ∑ i ∈ t a, y a i = 𝟙 Z) :
    ∑ a ∈ s, c a • ∑ i ∈ t a, x ≫ Y ◁ y a i = x := by
  simpa only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum,
    Linear.comp_smul, MonoidalCategory.whiskerLeft_id, Category.comp_id] using
      congrArg (fun z => x ≫ Y ◁ z) h

/-- **The sum over the labels of the lines around a coupon** and over the states of the triangles
there. -/
theorem sum_lines [DecidableEq (Port n)] {line : ∀ top, Fin (n top + 1) → Port n}
    (hs : ∀ p, besidePort line p false = p)
    (h₀ : line true 0 = line false 0) (h₁ : line false (Fin.last _) = line true (Fin.last _))
    (hn : 0 < n false + n true) {o : Port n → Bool} {U : Port n → D}
    {f : tensorObj (fun l => signed (o ⟨false, l⟩ != false) (U ⟨false, l⟩)) ⟶
      tensorObj fun l => signed (o ⟨true, l⟩ != true) (U ⟨true, l⟩)} {J : Type*} {S : J → C}
    (w : J → k) (T : Port n → Finset J) (N : Port n → J → Finset ℕ) {L : Port n → C}
    (b : ∀ q j, ℕ → (S j ⟶ L q)) (c : ∀ q j, ℕ → (L q ⟶ S j))
    (h : ∀ q, ∑ j ∈ T q, w j • ∑ i ∈ N q j, c q j i ≫ b q j i = 𝟙 (L q))
    (x : ∀ p, L (besidePort line p true) ⟶
      F.obj (signed (o p != false) (U p)) ⊗ L (besidePort line p false)) :
    ∑ ν ∈ Fintype.piFinset T, (∏ q, w (ν q)) * ∑ u ∈ Fintype.piFinset fun q => N q (ν q),
      couponValue k F line f (fun q => S (ν q)) (fun p =>
        b _ (ν (besidePort line p true)) (u (besidePort line p true)) ≫ x p ≫
          _ ◁ c _ (ν (besidePort line p false)) (u (besidePort line p false))) =
      couponValue k F line f L x := by
  obtain ⟨Θ, hΘ⟩ := exists_couponValue (k := k) F line f L
  have h₂ : ∀ (ν : Port n → J) (u : Port n → ℕ), couponValue k F line f (fun q => S (ν q))
      (fun p => b _ (ν (besidePort line p true)) (u (besidePort line p true)) ≫ x p ≫
        _ ◁ c _ (ν (besidePort line p false)) (u (besidePort line p false))) =
      Θ fun p => x p ≫ _ ◁ (c _ (ν p) (u p) ≫ b _ (ν p) (u p)) := fun ν u => by
    refine (couponValue_dinatural F line f h₀ h₁ hn (fun q => b q (ν q) (u q))
      (fun q => c q (ν q) (u q)) x).trans ((hΘ _).symm.trans (congrArg Θ (funext fun p => ?_)))
    exact congrArg (fun q => x p ≫ _ ◁ (c _ (ν q) (u q) ≫ b _ (ν q) (u q))) (hs p)
  have h₃ : ∀ ν : Port n → J, ∑ u ∈ Fintype.piFinset fun q => N q (ν q),
      Θ (fun p => x p ≫ _ ◁ (c _ (ν p) (u p) ≫ b _ (ν p) (u p))) =
        Θ fun p => ∑ i ∈ N p (ν p), x p ≫ _ ◁ (c _ (ν p) i ≫ b _ (ν p) i) := fun ν =>
    (Θ.map_sum_finset (fun p i => x p ≫ _ ◁ (c _ (ν p) i ≫ b _ (ν p) i)) fun p => N p (ν p)).symm
  simp only [h₂, h₃]
  rw [Θ.sum_piFinset_smul T (fun _ => w) fun p a => ∑ i ∈ N p a, x p ≫ _ ◁ (c _ a i ≫ b _ a i),
    ← hΘ]
  refine congrArg Θ (funext fun p => ?_)
  refine (congrArg (fun q => ∑ a ∈ T q, w a • ∑ i ∈ N q a, x p ≫ _ ◁ (c _ a i ≫ b _ a i))
    (hs p).symm).trans ?_
  exact sum_comp_whiskerLeft (x p) (h _)

/-- **The cone on the triangles at a coupon** does not change its weight. -/
theorem coneSum_couponValue (hγ : γ.IsGFusion k) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {line : ∀ top, Fin (n top + 1) → Port n} (h₀ : line true 0 = line false 0)
    (h₁ : line false (Fin.last _) = line true (Fin.last _)) (hs : ∀ p, besidePort line p false = p)
    (hn : 0 < n false + n true) {o : Port n → Bool} {U U' : Port n → D} {V : Port n → C}
    {f : tensorObj (fun l => signed (o ⟨false, l⟩ != false) (U ⟨false, l⟩)) ⟶
      tensorObj fun l => signed (o ⟨true, l⟩ != true) (U ⟨true, l⟩)}
    {f' : tensorObj (fun l => signed (o ⟨false, l⟩ != false) (U' ⟨false, l⟩)) ⟶
      tensorObj fun l => signed (o ⟨true, l⟩ != true) (U' ⟨true, l⟩)} {g : G}
    {x₀ x₁ : Port n → R.Label} {y : Port n × Bool → R.Label} {s : Port n × Bool → ℕ}
    (Y : ∀ p, R.obj (y (p, true)) ⟶ V p ⊗ R.obj (y (p, false)))
    (κ : ∀ p, R.obj (x₀ p) ⊗ V p ⟶ F.obj (signed (o p != false) (U p)) ⊗ R.obj (x₀ p))
    (κ' : ∀ p (j : R.Label), R.obj j ⊗ V p ⟶ F.obj (signed (o p != false) (U' p)) ⊗ R.obj j)
    (t : ∀ e ∈ R.labelsOfDegree g, CouponCrossing F (R.obj e) f f')
    (hκ : ∀ e (he : e ∈ R.labelsOfDegree g) p, ∀ j ∈ R.labelsOfDegree (e.1 * (x₀ p).1), ∀ i,
      κ' p j ≫ _ ◁ R.B e j (x₀ p) i = R.B e j (x₀ p) i ▷ V p ≫ (α_ _ _ _).hom ≫ R.obj e ◁ κ p ≫
        (α_ _ _ _).inv ≫ (t e he).cross p false ▷ R.obj (x₀ p) ≫ (α_ _ _ _).hom) :
    coneSum R 2 true Prod.snd Prod.fst (fun i => besidePort line i.1 i.2) g y x₀ x₁ s (fun μ ν r =>
        couponValue k F line f' (fun b => R.obj (ν b)) fun p => passBetween
          (R.B (μ p) (ν (besidePort line p true)) (y (p, true)) (r (p, true))) (Y p) (κ' p (μ p))
          (R.B' (μ p) (ν (besidePort line p false)) (y (p, false)) (r (p, false)))) =
      couponValue k F line f (fun b => R.obj (x₁ b)) fun p => passBetween
        (R.B (x₀ p) (x₁ (besidePort line p true)) (y (p, true)) (s (p, true))) (Y p) (κ p)
        (R.B' (x₀ p) (x₁ (besidePort line p false)) (y (p, false)) (s (p, false))) := by
  let x (p : Port n) : R.obj (x₁ (besidePort line p true)) ⟶ F.obj (signed (o p != false) (U p)) ⊗
      R.obj (x₁ (besidePort line p false)) :=
    passBetween (R.B (x₀ p) (x₁ (besidePort line p true)) (y (p, true)) (s (p, true))) (Y p) (κ p)
      (R.B' (x₀ p) (x₁ (besidePort line p false)) (y (p, false)) (s (p, false)))
  choose Θ hΘ using fun ν : Port n → R.Label =>
    exists_couponValue (k := k) F line f' fun b => R.obj (ν b)
  simp only [← hΘ]
  rw [coneSum_multilinear R 2 true (fun i => besidePort line i.1 i.2) g y x₀ x₁ s Θ
    fun ν p j a b => passBetween (R.B j (ν (besidePort line p true)) (y (p, true)) a) (Y p) (κ' p j)
      (R.B' j (ν (besidePort line p false)) (y (p, false)) b)]
  simp only [show isLower 2 = (false, false) from rfl, spokeDegree, spokeRank, cornerRank]
  have h₂ : ∑ e ∈ R.labelsOfDegree g, R.weight e * (R.weight e *
      couponValue k F line f (fun b => R.obj (x₁ b)) x) = PivotalCategoryB.categoryDim k (R.S 1) *
        couponValue k F line f (fun b => R.obj (x₁ b)) x := by
    rw [← R.sum_weight_sq hγ g, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  refine (congrArg _ ((Finset.sum_congr rfl fun e he => congrArg (R.weight e * ·)
    (?_ : _ = R.weight e * couponValue k F line f (fun b => R.obj (x₁ b)) x)).trans h₂)).trans
      (inv_mul_cancel_left₀ hc _)
  refine (Finset.sum_congr rfl fun ν _ => congrArg _ (Finset.sum_congr rfl fun u _ =>
    congrArg (Θ ν) (funext fun p => sum_front R (Y p) (κ p) (κ' p) ((t e he).cross p false)
      (hκ e he p)))).trans ?_
  refine (Finset.sum_congr rfl fun ν _ => congrArg _
    (Finset.sum_congr rfl fun u _ => hΘ ν _)).trans ?_
  let : DecidableEq (Port n) := fun a b => Classical.propDecidable (a = b)
  exact (sum_lines hs h₀ h₁ hn R.weight _ (fun b j => Finset.range (R.rank e j (x₁ b)))
    (fun b j => R.B e j (x₁ b)) (fun b j => R.B' e j (x₁ b)) (fun b => R.sum_smul_sum_comp e (x₁ b))
      fun p => crossed ((t e he).cross p false) (x p)).trans
        ((t e he).couponValue_crossed h₀ h₁ (L := fun b => R.obj (x₁ b)) x)

end FurtherTheory.GraphHQFT

end
