/-
The coordinates of the trinion of SL₃ satisfy the quadrics.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Model
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PairGenerators
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The quadrics hold on the trinion

The point of the plane satisfies the quadrics, so do its translates, and permuted legs give again
translates.  An equation between polynomials in the coordinates that holds at these points holds
in the functions on the trinion, and so in every algebra with a map from them.

## Main definitions

* `SlThree.Triple.map`: the image of a triple.
* `SlThree.Triple.ofCoord`: the triple of the values of the coordinates.

## Main results

* `SlThree.relations_ofCoord`: the quadrics hold for every map from the functions on the trinion,
  the legs in the orders that are cyclic.
* `SlThree.symmRelations_ofCoord`: they hold with each leg in the place of the slices.
-/

noncomputable section

open MvPolynomial Function Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

namespace Triple

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The image of a triple. -/
def map (f : A →+* B) (x : Triple A) : Triple B where
  moment r := (x.moment r).map f
  tensor i j k := f (x.tensor i j k)
  cotensor i j k := f (x.cotensor i j k)

/-- A slice of an image. -/
theorem slice_map (f : A →+* B) (Q : Fin 3 → Fin 3 → Fin 3 → A) (α : Fin 3 → A) :
    slice (fun i j k ↦ f (Q i j k)) (f ∘ α) = (slice Q α).map f := by
  ext i j
  simp [slice, dotProduct, map_sum]

/-- The cross product of images. -/
theorem comp_crossProduct (f : A →+* B) (u w : Fin 3 → A) :
    f ∘ (u ⨯₃ w) = (f ∘ u) ⨯₃ (f ∘ w) := by
  funext i
  fin_cases i <;> simp [cross_apply]

/-- The vector at which a slice is taken, in an image. -/
theorem comp_mulVec (f : A →+* B) (M : Matrix (Fin 3) (Fin 3) A) (u : Fin 3 → A) :
    f ∘ (M *ᵥ u) = M.map f *ᵥ (f ∘ u) :=
  funext fun i ↦ f.map_mulVec M u i

/-- The transposed adjugate of an image. -/
theorem map_adjugate_transpose (f : A →+* B) (M : Matrix (Fin 3) (Fin 3) A) :
    (M.map f).adjugateᵀ = M.adjugateᵀ.map f := by
  rw [show (M.map f).adjugate = M.adjugate.map f from (f.map_adjugate M).symm, transpose_map]

variable {x : Triple A} (f : A →+* B)

/-- The two sides of the equation of the product of a slice and a coslice in an image. -/
theorem slice_mul_coslice_map (α v : Fin 3 → A) :
    ((2 : B) • (slice (x.map f).tensor (f ∘ α) * (slice (x.map f).cotensor (f ∘ v))ᵀ) =
      ((2 : A) • (slice x.tensor α * (slice x.cotensor v)ᵀ)).map f) ∧
    (((f ∘ α) ⬝ᵥ (f ∘ v)) * ((x.map f).moment 0 * (x.map f).moment 0).trace) •
        (1 : Matrix (Fin 3) (Fin 3) B) -
      (2 : B) • (((f ∘ α) ⬝ᵥ (f ∘ v)) • ((x.map f).moment 0 * (x.map f).moment 0) +
        ((f ∘ α) ⬝ᵥ (x.map f).moment 2 *ᵥ (f ∘ v)) • (x.map f).moment 0 +
        ((f ∘ α) ⬝ᵥ (x.map f).moment 2 *ᵥ (x.map f).moment 2 *ᵥ (f ∘ v)) •
          (1 : Matrix (Fin 3) (Fin 3) B)) =
    (((α ⬝ᵥ v) * (x.moment 0 * x.moment 0).trace) • (1 : Matrix (Fin 3) (Fin 3) A) -
      (2 : A) • ((α ⬝ᵥ v) • (x.moment 0 * x.moment 0) + (α ⬝ᵥ x.moment 2 *ᵥ v) • x.moment 0 +
        (α ⬝ᵥ x.moment 2 *ᵥ x.moment 2 *ᵥ v) • (1 : Matrix (Fin 3) (Fin 3) A))).map f := by
  simp only [Triple.map, slice_map, ← comp_mulVec, ← Matrix.map_mul, ← AddMonoidHom.map_trace,
    ← f.map_dotProduct, ← transpose_map]
  constructor
  · ext i j
    simp [map_ofNat, Matrix.mul_apply]
  · ext i j
    simp [one_apply, map_ofNat, apply_ite f, Matrix.mul_apply]

/-- The quadrics pass to images under surjections. -/
theorem Relations.map (hx : x.Relations) (hf : Surjective f) : (x.map f).Relations := by
  have hl : ∀ u : Fin 3 → B, ∃ a : Fin 3 → A, f ∘ a = u := fun u ↦ hf.comp_left u
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun α ↦ ?_, fun α ↦ ?_, fun v ↦ ?_, fun v ↦ ?_,
    fun α ↦ ?_, fun v ↦ ?_, fun α v ↦ ?_⟩
  · simp [Triple.map, ← AddMonoidHom.map_trace, hx.trace_moment]
  · simp [Triple.map, ← Matrix.map_mul, ← AddMonoidHom.map_trace, hx.trace_sq_moment r]
  · simp only [Triple.map, ← RingHom.mapMatrix_apply, ← f.map_det, hx.det_moment r]
  all_goals
    first | obtain ⟨α, rfl⟩ := hl α | obtain ⟨v, rfl⟩ := hl v
  · simp only [Triple.map, slice_map, ← transpose_map, ← comp_mulVec, ← Matrix.map_mul,
      hx.moment_mul_slice]
  · simp only [Triple.map, slice_map, ← transpose_map, ← comp_mulVec, ← Matrix.map_mul,
      hx.slice_mul_moment]
  · simp only [Triple.map, slice_map, ← transpose_map, ← comp_mulVec, ← Matrix.map_mul,
      hx.moment_mul_coslice]
  · simp only [Triple.map, slice_map, ← comp_mulVec, ← Matrix.map_mul, hx.coslice_mul_moment]
  · simp only [Triple.map, slice_map, map_adjugate_transpose, ← transpose_map, ← comp_mulVec,
      ← comp_crossProduct, hx.adjugate_slice]
  · simp only [Triple.map, slice_map, map_adjugate_transpose, ← comp_mulVec,
      ← comp_crossProduct, hx.adjugate_coslice]
  · obtain ⟨v, rfl⟩ := hl v
    rw [(slice_mul_coslice_map f α v).1, (slice_mul_coslice_map f α v).2, hx.slice_mul_coslice]

/-- The quadrics hold as soon as they hold in a separating family of images. -/
theorem Relations.of_separated {ι : Type*} {C : ι → Type*} [∀ i, CommRing (C i)]
    (f : ∀ i, A →+* C i) (hf : ∀ a, (∀ i, f i a = 0) → a = 0)
    (h : ∀ i, (x.map (f i)).Relations) : x.Relations := by
  have ext : ∀ {M N : Matrix (Fin 3) (Fin 3) A}, (∀ i, M.map (f i) = N.map (f i)) → M = N :=
    fun {M N} hMN ↦ Matrix.ext fun a b ↦ sub_eq_zero.1 (hf _ fun i ↦ by
      rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (hMN i) a) b)
  have ext' : ∀ {a b : A}, (∀ i, f i a = f i b) → a = b :=
    fun hab ↦ sub_eq_zero.1 (hf _ fun i ↦ by rw [map_sub, sub_eq_zero, hab])
  refine ⟨fun r ↦ ext' fun i ↦ ?_, fun r ↦ ext' fun i ↦ ?_, fun r ↦ ext' fun i ↦ ?_,
    fun α ↦ ext fun i ↦ ?_, fun α ↦ ext fun i ↦ ?_, fun v ↦ ext fun i ↦ ?_,
    fun v ↦ ext fun i ↦ ?_, fun α ↦ ext fun i ↦ ?_, fun v ↦ ext fun i ↦ ?_,
    fun α v ↦ ext fun i ↦ ?_⟩
  · rw [AddMonoidHom.map_trace, map_zero]
    exact (h i).trace_moment r
  · rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, Matrix.map_mul, Matrix.map_mul]
    exact (h i).trace_sq_moment r
  · rw [(f i).map_det, (f i).map_det]
    exact (h i).det_moment r
  · simpa only [Triple.map, slice_map, ← transpose_map, ← comp_mulVec, ← Matrix.map_mul] using
      (h i).moment_mul_slice (f i ∘ α)
  · simpa only [Triple.map, slice_map, ← transpose_map, ← comp_mulVec, ← Matrix.map_mul] using
      (h i).slice_mul_moment (f i ∘ α)
  · simpa only [Triple.map, slice_map, ← transpose_map, ← comp_mulVec, ← Matrix.map_mul] using
      (h i).moment_mul_coslice (f i ∘ v)
  · simpa only [Triple.map, slice_map, ← comp_mulVec, ← Matrix.map_mul] using
      (h i).coslice_mul_moment (f i ∘ v)
  · simpa only [Triple.map, slice_map, map_adjugate_transpose, ← transpose_map, ← comp_mulVec,
      ← comp_crossProduct] using (h i).adjugate_slice (f i ∘ α)
  · simpa only [Triple.map, slice_map, map_adjugate_transpose, ← comp_mulVec,
      ← comp_crossProduct] using (h i).adjugate_coslice (f i ∘ v)
  · have := (h i).slice_mul_coslice (f i ∘ α) (f i ∘ v)
    rwa [(slice_mul_coslice_map (f i) α v).1, (slice_mul_coslice_map (f i) α v).2] at this

/-- The triple of the values of the coordinates. -/
def ofCoord (x : Var → A) : Triple A where
  moment r := .of fun i j ↦ x (.moment r i j)
  tensor i j k := x (.tensor ![i, j, k])
  cotensor i j k := x (.cotensor ![i, j, k])

/-- The triple of mapped values. -/
theorem map_ofCoord (f : A →+* B) (x : Var → A) : (ofCoord x).map f = ofCoord (f ∘ x) := by
  ext <;> rfl

/-- Moving the first leg last commutes with maps. -/
theorem map_rotLast (f : A →+* B) (x : Triple A) : x.rotLast.map f = (x.map f).rotLast := by
  ext r <;> first | rfl | fin_cases r <;> rfl

/-- Exchanging the last legs commutes with maps. -/
theorem map_swapLast (f : A →+* B) (x : Triple A) : x.swapLast.map f = (x.map f).swapLast := by
  ext r <;> first | rfl | fin_cases r <;> rfl

end Triple

open Triple

/-- The point of the plane with eigenvalues `s`, as a triple. -/
def planeTriple (s : Fin 3 → ℂ) : Triple ℂ where
  moment _ := diagonal s
  tensor i j k := if i = j ∧ j = k then s (i + 1) - s i else 0
  cotensor i j k := if i = j ∧ j = k then s i - s (i + 2) else 0

/-- A translate of a point of the plane is its image under the action. -/
theorem ofCoord_orbitPoint (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ) :
    ofCoord (orbitPoint g s) = (planeTriple s).act fun r ↦ (g r).1 := by
  refine Triple.ext (funext fun r ↦ ?_) ?_ ?_
  · ext i j
    simp [ofCoord, planeTriple, act, orbitPoint, diagonal, SpecialLinearGroup.coe_inv,
      Matrix.mul_apply, mul_assoc]
  all_goals
    ext i j k
    simp [ofCoord, planeTriple, act, orbitPoint, slice, SpecialLinearGroup.coe_inv,
      Matrix.mul_apply, dotProduct, Fin.sum_univ_three, Fin.prod_univ_three]
    ring

/-- The point of the plane satisfies the quadrics. -/
theorem relations_planeTriple (s : Fin 3 → ℂ) (hs : ∑ m, s m = 0) :
    (planeTriple s).Relations := by
  rw [Fin.sum_univ_three] at hs
  obtain ⟨a, b, rfl⟩ : ∃ a b, s = ![a, b, -(a + b)] := by
    refine ⟨s 0, s 1, funext fun m ↦ ?_⟩
    fin_cases m <;> simp
    linear_combination hs
  refine ⟨fun r ↦ ?_, fun r ↦ rfl, fun r ↦ rfl, fun α ↦ ?_, fun α ↦ ?_, fun v ↦ ?_, fun v ↦ ?_,
    fun α ↦ ?_, fun v ↦ ?_, fun α v ↦ ?_⟩
  · simp [planeTriple, Fin.sum_univ_three]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planeTriple, slice, Matrix.mul_apply, mulVec, dotProduct, cross_apply,
        adjugate_fin_three, Fin.sum_univ_three] <;>
      ring

/-- Translates of points of the plane satisfy the quadrics. -/
theorem relations_orbitPoint (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ)
    (hs : ∑ m, s m = 0) : (ofCoord (orbitPoint g s)).Relations := by
  rw [ofCoord_orbitPoint]
  exact (relations_planeTriple s hs).act fun r ↦ (g r).2

/-- Moving the first leg last gives a translate. -/
theorem rotLast_orbitPoint (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ) :
    (ofCoord (orbitPoint g s)).rotLast = ofCoord (orbitPoint (g ∘ ![1, 2, 0]) s) := by
  refine Triple.ext (funext fun r ↦ ?_) ?_ ?_
  · fin_cases r <;> ext i j <;> simp [ofCoord, rotLast, orbitPoint]
  all_goals
    ext i j k
    simp [ofCoord, rotLast, orbitPoint, Fin.prod_univ_three]
    exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Exchanging the last legs gives a translate. -/
theorem swapLast_orbitPoint (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ) :
    (ofCoord (orbitPoint g s)).swapLast = ofCoord (orbitPoint (g ∘ ![0, 2, 1]) s) := by
  refine Triple.ext (funext fun r ↦ ?_) ?_ ?_
  · fin_cases r <;> ext i j <;> simp [ofCoord, swapLast, orbitPoint]
  all_goals
    ext i j k
    simp [ofCoord, swapLast, orbitPoint, Fin.prod_univ_three]
    exact Finset.sum_congr rfl fun m _ ↦ by ring

variable {B : Type} [CommRing B] [Algebra ℂ B] (φ : PantsFunctions →ₐ[ℂ] B)

/-- An operation on triples that commutes with maps and keeps the quadrics at the translates of
the plane keeps them for every map from the functions on the trinion. -/
theorem relations_op (op : ∀ {T : Type} [CommRing T], Triple T → Triple T)
    (hop : ∀ {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (x : Triple T),
      (op x).map f = op (x.map f))
    (h : ∀ g s, ∑ m, s m = 0 → (op (ofCoord (orbitPoint g s))).Relations) :
    (op (ofCoord (φ ∘ coord))).Relations := by
  let Ψ : MvPolynomial B PantsFunctions →+* B := eval₂Hom φ.toRingHom id
  have hΨ : Ψ ∘ (C ∘ coord) = φ ∘ coord := funext fun x ↦ eval₂_C φ.toRingHom id _
  have key : (op (ofCoord (C ∘ coord : Var → MvPolynomial B PantsFunctions))).Relations := by
    refine Relations.of_separated
      (ι := (Fin 3 → SpecialLinearGroup (Fin 3) ℂ) × {s : Fin 3 → ℂ // ∑ m, s m = 0} × (B → ℂ))
      (fun i ↦ eval₂Hom (orbitEval i.1 i.2.1.1 i.2.1.2).toRingHom i.2.2) (fun p hp ↦ ?_) fun i ↦ ?_
    · refine MvPolynomial.ext _ _ fun m ↦ ?_
      rw [coeff_zero]
      refine eq_zero_of_orbitEval fun g s hs ↦ ?_
      have : MvPolynomial.map (orbitEval g s hs).toRingHom p = 0 := MvPolynomial.funext fun a ↦ by
        rw [eval_map, map_zero]
        exact hp (g, ⟨s, hs⟩, a)
      simpa [coeff_map] using congrArg (coeff m) this
    · rw [hop, map_ofCoord]
      refine (congrArg (fun x ↦ (op (ofCoord x)).Relations) (funext fun x ↦ ?_)).mpr
        (h i.1 i.2.1.1 i.2.1.2)
      exact (eval₂_C _ _ _).trans (orbitEval_coord _ _ _ x)
  have := key.map Ψ fun b ↦ ⟨X b, eval₂_X φ.toRingHom id b⟩
  rwa [hop, map_ofCoord, hΨ] at this

/-- The quadrics hold on the trinion, with the legs in each cyclic order. -/
theorem relations_ofCoord :
    (ofCoord (φ ∘ coord)).Relations ∧ (ofCoord (φ ∘ coord)).rotLast.Relations ∧
      (ofCoord (φ ∘ coord)).rotLast.rotLast.Relations :=
  ⟨relations_op φ (fun x ↦ x) (fun _ _ ↦ rfl) relations_orbitPoint,
    relations_op φ Triple.rotLast map_rotLast fun g s hs ↦ by
      rw [rotLast_orbitPoint]; exact relations_orbitPoint _ s hs,
    relations_op φ (fun x ↦ x.rotLast.rotLast) (fun f x ↦ by rw [map_rotLast, map_rotLast])
      fun g s hs ↦ by
        rw [rotLast_orbitPoint, rotLast_orbitPoint]; exact relations_orbitPoint _ s hs⟩

/-- The quadrics hold on the trinion, each leg in the place of the slices. -/
theorem symmRelations_ofCoord : (ofCoord (φ ∘ coord)).SymmRelations :=
  ⟨(relations_ofCoord φ).1, relations_op φ Triple.swapLast map_swapLast fun g s hs ↦ by
    rw [swapLast_orbitPoint]; exact relations_orbitPoint _ s hs, (relations_ofCoord φ).2.1⟩

end GarsideBaxter.MooreTachikawa.SlThree
