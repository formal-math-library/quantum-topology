/-
The regular functions on a nodal Riemann surface.
-/
import Canon.Lemmas.GromovWitten.PointSurface.Basic
import Canon.Lemmas.GromovWitten.PointSurface.Orders
import Canon.Lemmas.FurtherNotions.StableMap.LineGluing

/-!
# The regular functions on a nodal Riemann surface

A meromorphic function with zeros at the nodes, not constant on any component, and its inverse cut a
nodal Riemann surface into two parts.  The regular functions on the parts are glued to a curve over
the projective line.

## Main definitions

* `GromovWitten.regularFunctions N U`: the regular functions on a part `U` of the normalisation.
* `GromovWitten.LineCoordinate N`: a function with zeros at the nodes, and its inverse.
* `GromovWitten.LineCoordinate.gluing`: the gluing data of the curve.
-/

open Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open scoped Manifold

noncomputable section

namespace GromovWitten

/-- A function of positive order at a point is holomorphic there if it vanishes at the point. -/
theorem mdifferentiableAt_of_order_pos {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {f : S → ℂ} {x : S} (h : 0 < RiemannSurface.order f x) (h0 : f x = 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x :=
  mdifferentiableAt_of_comp_symm (AnalyticAt.of_meromorphicOrderAt_pos h
    (by rw [comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x), h0])).differentiableAt

variable {n : ℕ} (N : NodalCurve n)

/-- The *regular functions* on a part `U` of a nodal Riemann surface: they come from a meromorphic
function on the normalisation that is holomorphic on `U`, and have the same value on the two
branches of the nodes in `U`. -/
def regularFunctions (U : Set N.carrier) : Subalgebra ℂ (U → ℂ) where
  carrier := {F | (∃ G : N.carrier → ℂ, RiemannSurface.MeromorphicOn G univ ∧
    ∀ x : U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x ∧ G x = F x) ∧
      ∀ x y : U, s(x.1, y.1) ∈ N.nodePairs → F x = F y}
  mul_mem' := by
    rintro F F' ⟨⟨G, hG, h⟩, hn⟩ ⟨⟨G', hG', h'⟩, hn'⟩
    exact ⟨⟨G * G', fun x hx => (hG x hx).mul (hG' x hx), fun x =>
      ⟨(h x).1.mul (h' x).1, congrArg₂ (· * ·) (h x).2 (h' x).2⟩⟩,
      fun x y hxy => congrArg₂ (· * ·) (hn x y hxy) (hn' x y hxy)⟩
  add_mem' := by
    rintro F F' ⟨⟨G, hG, h⟩, hn⟩ ⟨⟨G', hG', h'⟩, hn'⟩
    exact ⟨⟨G + G', fun x hx => (hG x hx).add (hG' x hx), fun x =>
      ⟨(h x).1.add (h' x).1, congrArg₂ (· + ·) (h x).2 (h' x).2⟩⟩,
      fun x y hxy => congrArg₂ (· + ·) (hn x y hxy) (hn' x y hxy)⟩
  algebraMap_mem' c := ⟨⟨fun _ => c, fun _ _ => MeromorphicAt.const c _, fun _ =>
    ⟨mdifferentiableAt_const, rfl⟩⟩, fun _ _ _ => rfl⟩

variable {N}

/-- The restriction of regular functions to a smaller part. -/
def restrictRegular {U V : Set N.carrier} (h : U ⊆ V) :
    regularFunctions N V →ₐ[ℂ] regularFunctions N U where
  toFun F := ⟨fun x => F.1 ⟨x, h x.2⟩, F.2.1.imp fun _ hG => ⟨hG.1, fun x => hG.2 ⟨x, h x.2⟩⟩,
    fun x y => F.2.2 ⟨x, h x.2⟩ ⟨y, h y.2⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The value of a regular function at a point. -/
def evalRegular {U : Set N.carrier} (x : U) : regularFunctions N U →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) x).comp (regularFunctions N U).val

/-- **Where a regular function does not vanish the regular functions are the fractions with a power
of it for denominator.** -/
theorem isLocalization_restrictRegular {U V : Set N.carrier} (h : U ⊆ V) (f : regularFunctions N V)
    (hf : ∀ x : V, x.1 ∈ U ↔ f.1 x ≠ 0) :
    letI := (restrictRegular h).toAlgebra
    IsLocalization.Away f (regularFunctions N U) := by
  let := (restrictRegular h).toAlgebra
  obtain ⟨f, ⟨f', hf', hd⟩, hn⟩ := f
  have hU (x : V) : x.1 ∈ U ↔ f x ≠ 0 := hf x
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, fun {F F'} e => ?_⟩
  · -- the function is invertible where it does not vanish
    rintro ⟨_, k, rfl⟩
    refine (map_pow (restrictRegular h) _ k).symm ▸ IsUnit.pow k ?_
    refine .of_mul_eq_one ⟨fun x => (f ⟨x, h x.2⟩)⁻¹, ⟨f'⁻¹, fun x _ => (hf' x trivial).inv,
      fun x => ⟨(hd ⟨x, h x.2⟩).1.inv ?_, congrArg (·⁻¹) (hd ⟨x, h x.2⟩).2⟩⟩,
      fun x y hxy => congrArg (·⁻¹) (hn _ _ hxy)⟩ (Subtype.ext (funext fun x => ?_))
    · rw [(hd ⟨x, h x.2⟩).2]
      exact (hU ⟨x, h x.2⟩).1 x.2
    · exact mul_inv_cancel₀ ((hU ⟨x, h x.2⟩).1 x.2)
  · -- a power of it removes the poles
    rintro ⟨F, ⟨G, hG, hGd⟩, hGn⟩
    obtain ⟨k, hk⟩ := hf'.exists_order_pow_mul_pos hG
    have hm : RiemannSurface.MeromorphicOn (f' ^ k * G) univ := fun x _ =>
      ((hf' x trivial).pow k).mul (hG x trivial)
    refine ⟨(⟨fun x => f x * (f x ^ k * G x), ⟨f' * (f' ^ k * G), fun x _ =>
      (hf' x trivial).mul (hm x trivial), fun x => ⟨?_, ?_⟩⟩, fun x y hxy => ?_⟩, ⟨_, k + 1, rfl⟩),
      Subtype.ext (funext fun x => ?_)⟩
    · by_cases hx : x.1 ∈ U
      · exact (hd x).1.mul (((hd x).1.pow _).mul (hGd ⟨x, hx⟩).1)
      · have h0 : f' x = 0 := (hd x).2.trans (not_not.1 (mt (hU x).2 hx))
        have h1 := (hf'.order_pos_iff (hd x).1).2 h0
        refine mdifferentiableAt_of_order_pos ((h1.trans_le (le_add_of_nonneg_right
          (hk x h1).le)).trans_eq (meromorphicOrderAt_mul (hf' x trivial) (hm x trivial)).symm)
          (by simp [h0])
    · simp [(hd x).2]
    · have hxy' := hn x y hxy
      by_cases hx : x.1 ∈ U
      · have hy : y.1 ∈ U := (hU y).2 (hxy' ▸ (hU x).1 hx)
        have := hGn ⟨x, hx⟩ ⟨y, hy⟩ hxy
        rw [← (hGd ⟨x, hx⟩).2, ← (hGd ⟨y, hy⟩).2] at this
        exact congrArg₂ (fun a b => a * (a ^ k * b)) hxy' this
      · have h0 := not_not.1 (mt (hU x).2 hx)
        simp [← hxy', h0]
    · change F x * f ⟨x, h x.2⟩ ^ (k + 1) = _
      rw [← (hGd x).2, mul_comm, pow_succ', mul_assoc]
      rfl
  · refine ⟨⟨_, 1, pow_one _⟩, Subtype.ext (funext fun x => ?_)⟩
    by_cases hx : x.1 ∈ U
    · exact congrArg (f x * ·) (congrFun (congrArg Subtype.val e) ⟨x, hx⟩)
    · have h0 := not_not.1 (mt (hU x).2 hx)
      change f x * _ = f x * _
      rw [h0, zero_mul, zero_mul]

/-- The points of a node are branches. -/
theorem mem_branchSet_of_mem_nodePairs {x y : N.carrier} (h : s(x, y) ∈ N.nodePairs) :
    x ∈ N.branchSet ∧ y ∈ N.branchSet := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hk
  exacts [⟨⟨(k, false), rfl⟩, ⟨(k, true), rfl⟩⟩, ⟨⟨(k, true), rfl⟩, ⟨(k, false), rfl⟩⟩]

variable (N) in
/-- A meromorphic function on a nodal Riemann surface with zeros at the nodes, and its inverse.
Both have poles on each component. -/
structure LineCoordinate where
  /-- The function and its inverse. -/
  coord : Fin 2 → N.carrier → ℂ
  meromorphicOn (i) : RiemannSurface.MeromorphicOn (coord i) univ
  mdifferentiableAt {i x} (h : 0 ≤ RiemannSurface.order (coord i) x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (coord i) x
  order_add (x) : RiemannSurface.order (coord 0) x + RiemannSurface.order (coord 1) x = 0
  mul_eq_one {x} (h : ∀ i, 0 ≤ RiemannSurface.order (coord i) x) : coord 0 x * coord 1 x = 1
  order_pos {x} (hx : x ∈ N.branchSet) : 0 < RiemannSurface.order (coord 0) x
  exists_order_neg (i x) : ∃ y ∈ connectedComponent x, RiemannSurface.order (coord i) y < 0

namespace LineCoordinate

variable (c : LineCoordinate N)

/-- The part of the normalisation where a coordinate is finite. -/
def part (i : Fin 2) : Set N.carrier := {x | 0 ≤ RiemannSurface.order (c.coord i) x}

/-- The zeros of a coordinate are the points out of the other part. -/
theorem order_pos_iff {i : Fin 2} {x : N.carrier} :
    0 < RiemannSurface.order (c.coord i) x ↔ x ∉ c.part (i + 1) := by
  have key {a b : WithTop ℤ} (h : a + b = 0) : 0 < a ↔ ¬ 0 ≤ b := by
    cases a with
    | top => simp at h
    | coe a =>
      cases b with
      | top => simp at h
      | coe b =>
        norm_cast at h ⊢
        omega
  refine key ?_
  fin_cases i
  exacts [c.order_add x, (add_comm _ _).trans (c.order_add x)]

/-- The two parts meet where a coordinate does not vanish. -/
theorem mem_iInter_part_iff {i : Fin 2} {x : N.carrier} (hx : x ∈ c.part i) :
    x ∈ ⋂ j, c.part j ↔ c.coord i x ≠ 0 := by
  refine ⟨fun h h0 => ?_, fun h => mem_iInter.2 fun j => ?_⟩
  · have h1 := c.mul_eq_one fun j => (mem_iInter.1 h j : x ∈ c.part j)
    fin_cases i
    exacts [zero_ne_one ((mul_eq_zero_of_left h0 _).symm.trans h1),
      zero_ne_one ((mul_eq_zero_of_right _ h0).symm.trans h1)]
  · obtain rfl | rfl : j = i ∨ j = i + 1 := by fin_cases i <;> fin_cases j <;> simp
    exacts [hx, by_contra fun hj => h (apply_eq_zero_of_order_pos (c.mdifferentiableAt hx)
      (c.order_pos_iff.2 hj))]

/-- The coordinate is regular on its part: it vanishes at the nodes or has a pole there. -/
theorem coord_mem (i : Fin 2) :
    (fun x : c.part i => c.coord i x) ∈ regularFunctions N (c.part i) := by
  refine ⟨⟨c.coord i, c.meromorphicOn i, fun x => ⟨c.mdifferentiableAt x.2, rfl⟩⟩, fun x y h => ?_⟩
  have h0 (z : c.part i) (hz : z.1 ∈ N.branchSet) : c.coord i z = 0 := by
    have h1 := c.order_pos hz
    fin_cases i
    · exact apply_eq_zero_of_order_pos (c.mdifferentiableAt z.2) h1
    · exact absurd z.2 (c.order_pos_iff.1 h1)
  obtain ⟨hx, hy⟩ := mem_branchSet_of_mem_nodePairs h
  exact (h0 x hx).trans (h0 y hy).symm

/-- The gluing data of the curve of a nodal Riemann surface. -/
def gluing : LineGluing ℂ where
  A i := regularFunctions N (c.part i)
  L := regularFunctions N (⋂ i, c.part i)
  res i := restrictRegular (iInter_subset _ i)
  coord i := ⟨fun x => c.coord i x, c.coord_mem i⟩
  isLocalization _ := isLocalization_restrictRegular _ _ fun x => c.mem_iInter_part_iff x.2
  mul_eq_one := Subtype.ext <| funext fun x =>
    c.mul_eq_one (x := x.1) (mem_iInter.1 x.2 : ∀ i, x.1 ∈ c.part i)

end LineCoordinate

end GromovWitten
