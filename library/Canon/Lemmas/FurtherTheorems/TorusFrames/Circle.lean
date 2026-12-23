/-
Frames over a torus and their slices at a point of a circle.
-/
import Canon.Lemmas.Bordism.Torus.BaseSlice
import Canon.Lemmas.FurtherTheorems.TorusFrames.Turn

/-!
# Slices of families of frames

The slice of a family of frames at the point `1` of a circle is a structure on the other circles
times a plane.  Its circle round the origin of the plane is the torus with the slice turned once
along the circle.  So the value at the family is invertible when the one at the turned slice is.

## Main definitions

* `FurtherTheorems.TorusFrames.splitCoords`: the coordinates of one circle apart from the others.
* `FurtherTheorems.TorusFrames.Framing.splitStr`: the structure of the frames in these coordinates.

## Main results

* `FurtherTheorems.TorusFrames.Framing.circleInvertible_sliceStr_iff`: the circle of the slice.
* `FurtherTheorems.TorusFrames.Framing.isInvertible_of_turned`: the turned slice decides.
-/

noncomputable section

open Bundle Set Function CategoryTheory HigherCat HigherCat.TwoFold HigherBord HigherBord.Torus
open FurtherTheorems.TorusCircles
open scoped ContDiff

namespace FurtherTheorems.TorusFrames

section Coordinates

variable {κ : Type} [DecidableEq κ] (j : κ)

/-- The coordinates of the circles other than `j` and of the circle `j`. -/
abbrev SplitSpace : Type :=
  (o : Option {i // i ≠ j}) → Fin (sphereDims (fun _ : {i // i ≠ j} => 1) 1 o + 1) → ℝ

/-- The coordinates with those of the circle `j` apart. -/
def splitCoords : (κ → Fin 2 → ℝ) ≃ₗ[ℝ] SplitSpace j :=
  LinearEquiv.ofBijective
    { toFun := fun z o => match o with
        | none => z j
        | some i => z i
      map_add' := fun z u => by
        funext o
        cases o <;> rfl
      map_smul' := fun c z => by
        funext o
        cases o <;> rfl } <| by
    refine ⟨fun z u h => funext fun i => ?_, fun x =>
      ⟨fun i => if h : i = j then x none else x (some ⟨i, h⟩), funext fun o => ?_⟩⟩
    · by_cases hi : i = j
      · subst hi
        exact congrFun h none
      · exact congrFun h (some ⟨i, hi⟩)
    · rcases o with _ | ⟨i, hi⟩
      exacts [dif_pos rfl, dif_neg hi]

variable {j}

theorem splitCoords_mem_iff {z : κ → Fin 2 → ℝ} :
    splitCoords j z ∈ sphereProd (sphereDims (fun _ : {i // i ≠ j} => 1) 1) ↔
      z ∈ sphereProd fun _ => 1 := by
  refine ⟨fun hz i => ?_, fun hz o => ?_⟩
  · by_cases hi : i = j
    · subst hi
      exact hz none
    · exact hz (some ⟨i, hi⟩)
  · rcases o with _ | i
    exacts [hz j, hz i]

end Coordinates

variable {κ : Type} [Fintype κ] [DecidableEq κ] {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] {n : ℕ}

theorem eq_sum_add_two (hn : n = Fintype.card κ + 1) (j : κ) :
    n = ∑ _i : {i // i ≠ j}, 1 + 2 := by
  have h := Fintype.card_congr (Equiv.optionSubtypeNe j)
  rw [Fintype.card_option] at h
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

/-- The coordinates of the circles put together, with that of the line. -/
def joinLine (j : κ) : LineSpace (sphereDims (fun _ : {i // i ≠ j} => 1) 1) ≃L[ℝ] CircleLine κ :=
  (splitCoords j).symm.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

/-- The structure of the frames with the coordinates of the circle `j` apart. -/
def Framing.splitStr (ℓ : Framing F E (κ → Circle) (Speeds κ)) (hn : n = Fintype.card κ + 1)
    (j : κ) : StructuredSubset F E n (LineSpace (sphereDims (fun _ : {i // i ≠ j} => 1) 1)) :=
  have hM : ∀ {v : LineSpace (sphereDims (fun _ : {i // i ≠ j} => 1) 1)},
      v ∈ sphereProd (sphereDims (fun _ : {i // i ≠ j} => 1) 1) ×ˢ (univ : Set ℝ) →
        joinLine j v ∈ sphereProd (fun _ : κ => 1) ×ˢ (univ : Set ℝ) := fun {v} hv =>
    ⟨(splitCoords_mem_iff (j := j)).1 (((splitCoords j).apply_symm_apply v.1).symm ▸ hv.1),
      mem_univ _⟩
  (ℓ.str hn).comap (isSubmanifold_sphereDims_line (eq_sum_add_two hn j)) (g := joinLine j)
    (L := fun _ => joinLine j) (fun v hv => hM hv)
    (fun v hv u hu => by
      have h := fderiv_mem_tangentSpace_of_mapsTo
        (isSubmanifold_sphereDims_line (eq_sum_add_two hn j)) hv
          (joinLine j).differentiableAt (fun v hv => hM hv) hu
      rwa [ContinuousLinearEquiv.fderiv] at h)
    (fun v hv u hu h => (joinLine j).map_eq_zero_iff.1 h)
    (joinLine j).continuous.continuousOn continuousOn_const

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj} {hn : n = Fintype.card κ + 1} {j : κ}

/-- Structures with the coordinates of the circle `j` apart. -/
theorem Framing.axisInvertible_iff (hC : IsSymmetricMonoidalComplete C)
    {ℓ : Framing F E (κ → Circle) (Speeds κ)}
    {N : StructuredSubset F E n (LineSpace (sphereDims (fun _ : {i // i ≠ j} => 1) 1))}
    (hN : N.carrier = sphereProd (sphereDims (fun _ : {i // i ≠ j} => 1) 1) ×ˢ univ)
    (h : ∀ v u hv hu (hv' : joinLine j v ∈ (ℓ.str hn).carrier) hu',
      N.total ⟨v, hv⟩ ⟨u, hu⟩ = (ℓ.str hn).total ⟨joinLine j v, hv'⟩ ⟨joinLine j u, hu'⟩) :
    AxisInvertible Z N ↔ ℓ.IsInvertible Z hn := by
  let e := (splitCoords j).symm.toContinuousLinearEquiv
  refine axisInvertible_iff_of_diffeomorph hC hN rfl (g := e) (h := e.symm) e.contDiff
    e.symm.contDiff (fun v hv => (splitCoords_mem_iff (j := j)).1
      (((splitCoords j).apply_symm_apply v).symm ▸ hv)) (fun v hv => splitCoords_mem_iff.2 hv)
    (fun v _ => e.symm_apply_apply v) (fun v _ => e.apply_symm_apply v) one_ne_zero
    fun v u hv hu hv' hu' => ?_
  have hd₀ : ((e v.1, 1 * v.2) : CircleLine κ) = joinLine j v := Prod.ext rfl (one_mul _)
  have hd : ((fderiv ℝ e v.1 u.1, 1 * u.2) : CircleLine κ) = joinLine j u :=
    Prod.ext (by rw [e.fderiv]; rfl) (one_mul _)
  exact ((ℓ.str hn).total_congr hd₀ hd).trans
    (h v u hv hu (by rwa [hd₀] at hv') (by rwa [hd₀, hd] at hu')).symm

/-- The circle of the slice is the structure of the turned frames. -/
theorem Framing.circleInvertible_sliceStr_iff (hC : IsSymmetricMonoidalComplete C)
    {ℓ : Framing F E (κ → Circle) (Speeds κ)} {hn' : n = ∑ _i : {i // i ≠ j}, 1 + 2}
    {θ : Fin 2 → ℝ} (hθ : θ = ![1, 0]) {hθ₁ : sumSq θ = 1} :
    CircleInvertible Z hn' (sliceStr hn' (ℓ.splitStr hn j) rfl hθ₁) rfl ↔
      (ℓ.turned j).IsInvertible Z hn := by
  subst hθ
  refine Framing.axisInvertible_iff hC rfl fun ⟨v, t⟩ ⟨u, r⟩ hv hu hv' hu' => ?_
  obtain ⟨z, rfl⟩ := (splitCoords j).surjective v
  obtain ⟨y, rfl⟩ := (splitCoords j).surjective u
  have hz : z ∈ sphereProd fun _ : κ => 1 := splitCoords_mem_iff.1 hv.1
  have hs : z j 0 ^ 2 + z j 1 ^ 2 = 1 := (Fin.sum_univ_two _).symm.trans (hz j)
  have ho : z j 0 * y j 0 + z j 1 * y j 1 = 0 := (Fin.sum_univ_two _).symm.trans
    ((mem_tangentSpace_sphereProd (z := (splitCoords j z, t)) hv.1).1 hu none)
  have hx : ∀ (x : κ → Fin 2 → ℝ) (c : Fin 2 → ℝ) (p : SplitSpace j), p none = c →
      (∀ i, p (some i) = x i) → (splitCoords j).symm p = update x j c := fun x c p h₀ h₁ => by
    refine (splitCoords j).symm_apply_eq.2 (funext fun o => ?_)
    rcases o with _ | i
    · exact h₀.trans (update_self j c x).symm
    · exact (h₁ i).trans (show x i = update x j c i by rw [update_of_ne i.2])
  have hd : ∀ w : Fin 2 → ℝ, w ⬝ᵥ ![1, 0] = w 0 := fun w => (Fin.sum_univ_two _).trans (by simp)
  have e₁ : joinLine j (slicePoint ![1, 0] (restPart (splitCoords j z)), 0) =
      (update z j ![1, 0], 0) := Prod.ext (hx z _ _ rfl fun _ => rfl) rfl
  have e₂ : joinLine j (splitCoords j z, t) = (z, t) :=
    Prod.ext ((splitCoords j).symm_apply_apply z) rfl
  have e₃ : joinLine j (splitCoords j y, r) = (y, r) :=
    Prod.ext ((splitCoords j).symm_apply_apply y) rfl
  have e₄ : joinLine j (sliceMap ![1, 0] (ringMap 1 1 (loopPart (splitCoords j z))
      (splitCoords j y, r))) = (update y j ![0, y j 1 + r * z j 1], y j 0 + r * z j 0) := by
    rw [ringMap_apply, one_smul, one_mul, sliceMap_apply, hd]
    refine Prod.ext (hx y _ _ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) fun _ => rfl) rfl
    · simp [slicePoint]
    · simp [slicePoint]
      rfl
  have key : ∀ (k : Framing F E (κ → Circle) (Speeds κ)) (a b : CircleLine κ)
      (ha : a ∈ (k.str hn).carrier) (hb : b ∈ tangentSpace (k.str hn).carrier a)
      (a' b' : CircleLine κ) (ha' : a'.1 ∈ sphereProd fun _ : κ => 1), a = a' → b = b' →
        (k.str hn).total ⟨a, ha⟩ ⟨b, hb⟩ = k.total (toCircles ha') (lieSpeed a' b') := by
    rintro k a b ha hb _ _ _ rfl rfl
    rfl
  have hz' : update z j ![1, 0] ∈ sphereProd fun _ : κ => 1 := fun i => by
    by_cases hi : i = j
    · subst hi
      simp [Fin.sum_univ_two]
    · simpa [hi] using hz i
  refine (key ℓ _ _ _ _ _ _ hz' e₁ e₄).trans
    (Eq.trans ?_ (key (ℓ.turned j) _ _ hv' hu' _ _ hz e₂ e₃).symm)
  rw [total_turned]
  congr 1
  · funext i
    by_cases hi : i = j
    · subst hi
      rw [update_self]
      exact Circle.ext (Complex.ext (by simp [toCircles]) (by simp [toCircles]))
    · rw [update_of_ne hi]
      exact Circle.ext (Complex.ext (by simp [toCircles, hi]) (by simp [toCircles, hi]))
  · rw [turn_apply]
    refine Prod.ext (funext fun i => ?_) ?_
    · by_cases hi : i = j
      · subst hi
        simp [lieSpeed, toCircles]
        linear_combination (-(y i 1)) * hs + z i 1 * ho
      · simp [lieSpeed, toCircles, hi]
    · simp [lieSpeed, toCircles]
      linear_combination (-(y j 0)) * hs + z j 0 * ho

/-- **The value at the slice turned once along a circle** decides, if there is another circle. -/
theorem Framing.isInvertible_of_turned (hC : IsSymmetricMonoidalComplete C) {i : κ}
    (hij : i ≠ j) {ℓ : Framing F E (κ → Circle) (Speeds κ)}
    (h : (ℓ.turned j).IsInvertible Z hn) : ℓ.IsInvertible Z hn := by
  have hs : sumSq ![(1 : ℝ), 0] = 1 := by simp [sumSq, Fin.sum_univ_two]
  exact (Framing.axisInvertible_iff hC rfl fun _ _ _ _ _ _ => rfl).1
    (axisInvertible_of_slice hC ⟨⟨i, hij⟩, rfl⟩ rfl
      ((Framing.circleInvertible_sliceStr_iff hC (hn' := eq_sum_add_two hn j) rfl
        (hθ₁ := hs)).2 h))

end FurtherTheorems.TorusFrames
