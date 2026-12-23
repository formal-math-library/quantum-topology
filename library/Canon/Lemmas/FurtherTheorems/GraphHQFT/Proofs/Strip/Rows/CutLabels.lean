/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.HalfStrand

/-!
# The weight of a graph with a triangle cut in halves

A triangle of a row is cut to the middle of the side in front of the strip or behind it, on both
sides of the strip.  The weight of the graph is the sum of its weights with the halves.

## Main definitions

* `FurtherTheory.GraphHQFT.Halves`: the labels and states of the halves.

## Main results

* `FurtherTheory.GraphHQFT.rowStrand_cut`: the vector of a strand with the halves.
* `FurtherTheory.GraphHQFT.labelWeight_cut`: the weight of a graph with the halves.
-/

open Function CategoryTheory MonoidalCategory TensorCat TensorNetwork DefectTQFT HQFT.StateSum
open FurtherTheorems.GraphHQFT.Region (halfLabel halfWeight)
open FurtherTheorems.GraphHQFT (cutSide)

universe w w' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

/-- The labels of the halves of a side and of the cuts of both triangles, the state of the side and
the states of the halves of the triangles. -/
abbrev Halves : Type w' :=
  Σ _ : (R.Label × R.Label) × R.Label × R.Label, ℕ × (Bool × Bool → ℕ)

variable {R}

namespace Halves

/-- The labels of the halves of the side. -/
def half (p : (R.Label × R.Label) × R.Label × R.Label) (upper : Bool) : R.Label :=
  bif upper then p.1.2 else p.1.1

/-- The labels of the cuts. -/
def cut (p : (R.Label × R.Label) × R.Label × R.Label) (o : Bool) : R.Label :=
  bif o then p.2.2 else p.2.1

variable (front : Bool) (L : Bool → Fin 3 → R.Label) (s : Bool → ℕ) (g₀ g₁ : G)

/-- All labels and states. -/
def all : Finset (Halves R) :=
  ((R.labelsOfDegree g₀ ×ˢ R.labelsOfDegree g₁) ×ˢ
    R.labelsOfDegree (bif front then g₀ * (L false 2).1 else (L false 0).1 * g₁) ×ˢ
      R.labelsOfDegree (bif front then g₀ * (L true 2).1 else (L true 0).1 * g₁)).sigma fun p =>
    Finset.range (R.rank p.1.2 (L true (cutSide front)) p.1.1) ×ˢ
      Fintype.piFinset fun a : Bool × Bool =>
        let L' := halfLabel front (L a.1) (half p) (cut p a.1) a.2
        Finset.range (R.rank (L' 0) (L' 1) (L' 2))

/-- The weights of the tetrahedra between a triangle and its halves on both sides of a strip. -/
def weight (i : Halves R) : k :=
  (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ *
    (R.weight i.1.1.1 * R.weight i.1.1.2 * R.weight i.1.2.1 * R.weight i.1.2.2) *
      ∏ o, halfWeight R front (o != front) (L o) (half i.1) (cut i.1 o) (s o) i.2.1
        fun upper => i.2.2 (o, upper)

theorem sum_all {E : Type*} [AddCommGroup E] [Module k E]
    (K : (R.Label × R.Label) × R.Label × R.Label → (Bool × Bool → ℕ) → E) :
    ∑ i ∈ all front L g₀ g₁, weight front L s i • K i.1 i.2.2 =
      (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ •
        ∑ u₀ ∈ R.labelsOfDegree g₀, ∑ u₁ ∈ R.labelsOfDegree g₁,
        ∑ z₀ ∈ R.labelsOfDegree (bif front then g₀ * (L false 2).1 else (L false 0).1 * g₁),
        ∑ z₁ ∈ R.labelsOfDegree (bif front then g₀ * (L true 2).1 else (L true 0).1 * g₁),
        let u : Bool → R.Label := fun b => bif b then u₁ else u₀
        let z : Bool → R.Label := fun o => bif o then z₁ else z₀
        let L' : Bool → Bool → Fin 3 → R.Label := fun o => halfLabel front (L o) u (z o)
        (R.weight u₀ * R.weight u₁ * R.weight z₀ * R.weight z₁) •
          ∑ t ∈ Finset.range (R.rank u₁ (L true (cutSide front)) u₀),
          ∑ n ∈ Fintype.piFinset fun a : Bool × Bool =>
              Finset.range (R.rank (L' a.1 a.2 0) (L' a.1 a.2 1) (L' a.1 a.2 2)),
            (∏ o, halfWeight R front (o != front) (L o) u (z o) (s o) t fun upper => n (o, upper)) •
              K ((u₀, u₁), z₀, z₁) n := by
  rw [all, Finset.sum_sigma, Finset.sum_product, Finset.sum_product, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u₀ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [Finset.sum_product, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z₀ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [Finset.sum_product, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  exact (smul_smul _ _ _).symm

end Halves

variable {U V : C} (y : ∀ L R : C, L ⟶ V ⊗ R) (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A)
  (hR : IsStandardReps R) (hγ : γ.IsGFusion k)
  (hd : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (front : Bool) (L : Bool → Fin 3 → R.Label)
  (s : Bool → ℕ) (ts : List (Step C)) (A B : C) {g₀ g₁ : G}

include hR hγ hd

/-- **A triangle at the beginning of a row is cut in halves.** -/
theorem rowStrand_cut {P : C → Prop}
    (hκ : ∀ {A A' : C}, P A → P A' → ∀ a : A ⟶ A', a ▷ V ≫ κ A' = κ A ≫ U ◁ a)
    (hL : L false (cutSide front) = L true (cutSide front))
    (hg : (L true (cutSide front)).1 = g₁ * g₀)
    (hP : front → P (objFrontOf ts (A ⊗ R.obj (L true 0))))
    (hP' : front → ∀ u₀ ∈ R.labelsOfDegree g₀, ∀ u₁ ∈ R.labelsOfDegree g₁,
      P (objFrontOf ts ((A ⊗ R.obj u₁) ⊗ R.obj u₀))) :
    rowStrand k y κ (labelStep R front L s :: ts) A (R.obj (L true 1)) (R.obj (L false 1)) B =
      ∑ i ∈ Halves.all front L g₀ g₁, Halves.weight front L s i • rowStrand k y κ
        (halfStep R front L (Halves.half i.1) (Halves.cut i.1) i.2.2 front ::
          halfStep R front L (Halves.half i.1) (Halves.cut i.1) i.2.2 (!front) :: ts) A
            (R.obj (L true 1)) (R.obj (L false 1)) B := by
  obtain ⟨Θ, h₁, h₂⟩ := exists_cut y κ hR front L s ts A B hκ hL hP hP'
  rw [Halves.sum_all front L s g₀ g₁ fun p n => rowStrand k y κ
    (halfStep R front L (Halves.half p) (Halves.cut p) n front ::
      halfStep R front L (Halves.half p) (Halves.cut p) n (!front) :: ts) A _ _ B]
  have h₃ := sum_sum_vec_comp_covec hR (L true (cutSide front)) hγ hg
  refine Eq.trans ?_ (congrArg _ (Finset.sum_congr rfl fun u₀ hu₀ => Finset.sum_congr rfl
    fun u₁ hu₁ => h₂ u₀ hu₀ u₁ hu₁).symm)
  simp only [← map_sum, ← map_smul]
  rw [h₃, smul_smul, inv_mul_cancel₀ hd, one_smul, h₁]

omit hR hγ hd in
theorem exists_component_frontOf (Y : List (Step R.Label)) : ∃ q, ∀ {A : C} {d : G},
    γ.component d A → γ.component (d * q) (objFrontOf (Y.map (Step.map R.obj)) A) := by
  induction Y with
  | nil => exact ⟨1, fun {A d} h => (mul_one d).symm ▸ h⟩
  | cons t Y ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨_ | _, ob, n⟩ := t
    · exact ⟨q, fun h => hq h⟩
    · refine ⟨(ob true 0).1 * q, fun {A d} h => ?_⟩
      rw [← mul_assoc]
      exact hq (γ.tensor_mem h (R.isLabelFamily.mem _))

variable {D : Type*} [Category* D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal] {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}
  {U : Γ.Leg → D} {V : Fin Γ.arcs → D}
  {κ : ∀ (l : Γ.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
    F.obj (signed (l.tip.2 != false) (U l)) ⊗ A}
  (f : ∀ c : Fin Γ.coupons,
    tensorObj (fun i => signed (((Γ.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
      tensorObj fun i => signed (((Γ.legs c true).get i).2 != true) (U ⟨c, true, i⟩))

open scoped Classical in
/-- **A triangle of a row is cut in halves.** -/
theorem labelWeight_cut (hE : Surjective fun l : Γ.Leg => l.tip.1)
    (hκ : ∀ l (g : G) (A B : C) (a : A ⟶ B), γ.component g A → γ.component g B →
      a ▷ _ ≫ κ l B = κ l A ≫ _ ◁ a) (r : Γ.Leg → List (Step R.Label)) (h : Γ.Leg)
    (X Y : List (Step R.Label)) (hL : L true (cutSide front) = L false (cutSide front))
    (hg : (L true (cutSide front)).1 = g₁ * g₀) (hX : ∀ t ∈ X.getLast?, ∀ o, t.exit o = L o 1) :
    labelWeight R F U V κ f (update r h (X ++ ⟨front, L, s⟩ :: Y)) =
      (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ *
      ∑ u₀ ∈ R.labelsOfDegree g₀, ∑ u₁ ∈ R.labelsOfDegree g₁,
      ∑ z₀ ∈ R.labelsOfDegree (bif front then g₀ * (L false 2).1 else (L false 0).1 * g₁),
      ∑ z₁ ∈ R.labelsOfDegree (bif front then g₀ * (L true 2).1 else (L true 0).1 * g₁),
      let u : Bool → R.Label := fun b => bif b then u₁ else u₀
      let z : Bool → R.Label := fun o => bif o then z₁ else z₀
      let L' : Bool → Bool → Fin 3 → R.Label := fun o => halfLabel front (L o) u (z o)
      R.weight u₀ * R.weight u₁ * R.weight z₀ * R.weight z₁ *
        ∑ t ∈ Finset.range (R.rank u₁ (L true (cutSide front)) u₀),
        ∑ n ∈ Fintype.piFinset fun a : Bool × Bool =>
            Finset.range (R.rank (L' a.1 a.2 0) (L' a.1 a.2 1) (L' a.1 a.2 2)),
          (∏ o, halfWeight R front (o != front) (L o) u (z o) (s o) t fun upper => n (o, upper)) *
            labelWeight R F U V κ f
              (update r h (X ++ ⟨front, fun o => L' o front, fun o => n (o, front)⟩ ::
                ⟨front, fun o => L' o !front, fun o => n (o, !front)⟩ :: Y)) := by
  obtain ⟨q, hq⟩ := exists_component_frontOf (γ := γ) Y
  refine (labelWeight_append F U V κ f hE (S := Halves.all front L g₀ g₁)
    (c := Halves.weight front L s) (ts' := fun i => ⟨front, fun o => halfLabel front (L o)
      (Halves.half i.1) (Halves.cut i.1 o) front, fun o => i.2.2 (o, front)⟩ :: ⟨front, fun o =>
        halfLabel front (L o) (Halves.half i.1) (Halves.cut i.1 o) !front,
          fun o => i.2.2 (o, !front)⟩ :: Y)
    (L := fun o => L o 1) hX rfl (fun i _ => by cases front <;> rfl) fun m d A B hA => ?_).trans
      (Halves.sum_all front L s g₀ g₁ fun p n => labelWeight R F U V κ f (update r h (X ++
        ⟨front, fun o => halfLabel front (L o) (Halves.half p) (Halves.cut p o) front,
          fun o => n (o, front)⟩ :: ⟨front, fun o => halfLabel front (L o) (Halves.half p)
            (Halves.cut p o) !front, fun o => n (o, !front)⟩ :: Y)))
  refine rowStrand_cut _ (κ h) hR hγ hd front L s _ A B (P := γ.component (d * (g₁ * g₀) * q))
    (fun h₁ h₂ a => hκ h _ _ _ a h₁ h₂) hL.symm hg (fun hf => ?_) fun _ u₀ h₀ u₁ h₁ => ?_
  · subst hf
    exact hg ▸ hq (γ.tensor_mem hA (R.isLabelFamily.mem (L true 0)))
  · have h := hq (γ.tensor_mem (γ.tensor_mem hA (R.isLabelFamily.mem u₁))
      (R.isLabelFamily.mem u₀))
    rwa [R.mem_labelsOfDegree.1 h₀, R.mem_labelsOfDegree.1 h₁, mul_assoc d] at h

end FurtherTheory.GraphHQFT

end
