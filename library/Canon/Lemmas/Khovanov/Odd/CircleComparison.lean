/-
The exterior algebras of the circles and the point spaces: merges, splits and their signs.
-/
import Canon.Lemmas.Khovanov.Odd.PointSpace
import Canon.Lemmas.Khovanov.CubeDegree
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Odd merges and splits of circles in the point model

A choice `r` of one point on every circle of `f : X → A` sends the exterior algebra of the
circles onto the point space of `f`, by `circleEmbed R f r`.  If `coarse` merges the circles of
`fine` through `p` and `q`, multiplication by the difference of `p` and `q` corresponds, up to
one unit, to the map of exterior algebras that `g` induces on the circles, and that unit also
relates the split map `η ↦ (fine p - fine q) ∧ lift η` to the inclusion of point spaces.

## Main results

* `KhovanovOdd.circleEmbed`, `KhovanovOdd.range_circleEmbed`: the circles in the points.
* `KhovanovOdd.exists_merge_unit`, `KhovanovOdd.circleEmbed_merge`: the unit of an edge.
* `KhovanovOdd.circleEmbed_split`: the split map in the point model.
-/

namespace ExteriorAlgebra

open CliffordAlgebra (contractLeft)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A contraction lowers the degree by one. -/
theorem contractLeft_mem_exteriorPower (φ : Module.Dual R M) :
    ∀ {k : ℕ} {ω : ExteriorAlgebra R M}, ω ∈ ⋀[R]^(k + 1) M →
      contractLeft φ ω ∈ ⋀[R]^k M := by
  intro k
  induction k with
  | zero =>
    intro ω hω
    rw [exteriorPower, zero_add, pow_one] at hω
    obtain ⟨v, rfl⟩ := hω
    rw [exteriorPower, pow_zero, Submodule.one_eq_range]
    exact ⟨φ v, (CliffordAlgebra.contractLeft_ι (d := φ) _ v).symm⟩
  | succ k ih =>
    intro ω hω
    rw [exteriorPower, pow_succ'] at hω
    induction hω using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨v, rfl⟩ := ha
      rw [contractLeft_ι_mul']
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ hb) ?_
      rw [exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul ⟨v, rfl⟩ (ih hb)
    | add a _ b _ ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb

/-- As many contractions as the degree leave a scalar. -/
theorem foldl_contractLeft_mem_range :
    ∀ {l : List (M × Module.Dual R M)} {ω : ExteriorAlgebra R M}, ω ∈ ⋀[R]^l.length M →
      ∃ c : R, l.foldl (fun ω p => contractLeft p.2 ω) ω = algebraMap R _ c
  | [], ω, hω => by
    rw [List.length_nil, exteriorPower, pow_zero, Submodule.one_eq_range] at hω
    obtain ⟨c, rfl⟩ := hω
    exact ⟨c, rfl⟩
  | p :: l, ω, hω => by
    rw [List.foldl_cons]
    exact foldl_contractLeft_mem_range (contractLeft_mem_exteriorPower p.2 hω)

/-- The product of a list of vectors has their number as degree. -/
theorem wedgeList_mem_exteriorPower (l : List M) :
    wedgeList (R := R) l ∈ ⋀[R]^l.length M := by
  induction l with
  | nil =>
    rw [List.length_nil, exteriorPower, pow_zero, wedgeList_nil]
    exact Submodule.one_le.1 le_rfl
  | cons v l ih =>
    rw [List.length_cons, exteriorPower, pow_succ', wedgeList_cons]
    exact Submodule.mul_mem_mul ⟨v, rfl⟩ ih

end ExteriorAlgebra

namespace KhovanovOdd

open ExteriorAlgebra KhovanovB KhovanovB.CubeCommutes
open CliffordAlgebra (contractLeft)

variable {R : Type*} [CommRing R] {X A B : Type*} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A]

variable (R) in
/-- **The circles in the points**: an element of the exterior algebra on the circles goes to the
product of the differences of the points off the chosen ones times its image on the chosen
points. -/
noncomputable def circleEmbed (f : X → A) (r : A → X) :
    ExteriorAlgebra R (A → R) →ₗ[R] ExteriorAlgebra R (X → R) :=
  LinearMap.mulLeft R (pointCollapse R r f 1) ∘ₗ (map (pushPoints R r)).toLinearMap

omit [DecidableEq A] in
/-- A point on every circle is a choice of points for a change of points. -/
theorem card_extra_points {f : X → A} {r : A → X} (hr : ∀ a, f (r a) = a) :
    (Finset.univ.filter fun x => ∀ a, r a ≠ x).card + Fintype.card A = Fintype.card X := by
  have h : (Finset.univ.filter fun x => ∀ a, r a ≠ x) = (Finset.univ.image r)ᶜ := by
    ext x
    simp
  have e : (Finset.univ.image r).card = Fintype.card A := by
    rw [Finset.card_image_of_injective _ (Function.LeftInverse.injective hr), Finset.card_univ]
  rw [h, ← e, add_comm]
  exact Finset.card_add_card_compl _

omit [DecidableEq A] in
/-- The image of `1` is the product of the differences. -/
theorem circleEmbed_one (f : X → A) (r : A → X) :
    circleEmbed R f r 1 = pointCollapse R r f 1 := by
  simp [circleEmbed]

omit [DecidableEq A] in
/-- The circles in the points are the change of points after as many grade involutions as there
are extra points. -/
theorem circleEmbed_eq_pointCollapse (f : X → A) (r : A → X) (ξ : ExteriorAlgebra R (A → R)) :
    circleEmbed R f r ξ = pointCollapse R r f
      ((⇑CliffordAlgebra.involute)^[(Finset.univ.filter fun x => ∀ a, r a ≠ x).card] ξ) := by
  have hfix : ∀ m : ℕ,
      (⇑(CliffordAlgebra.involute (Q := (0 : QuadraticForm R (A → R)))))^[m] 1 = 1 :=
    fun m => Function.iterate_fixed (map_one _) m
  have hlen : ((extraDiffs R r f).map Prod.fst).length =
      (Finset.univ.filter fun x => ∀ a, r a ≠ x).card := by simp [extraDiffs]
  have hinv : ∀ (m : ℕ) (x : ExteriorAlgebra R (A → R)),
      (⇑CliffordAlgebra.involute)^[m] ((⇑CliffordAlgebra.involute)^[m] x) = x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        CliffordAlgebra.involute_involutive, ih]
  rw [circleEmbed, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    pointCollapse, collapse_eq_wedgeList_mul, collapse_eq_wedgeList_mul, hlen, hfix, map_one,
    mul_one, hinv]

/-- The circles in the points are injective. -/
theorem circleEmbed_injective {f : X → A} {r : A → X} (hr : ∀ a, f (r a) = a) :
    Function.Injective (circleEmbed R f r) := fun ξ η h => by
  rw [circleEmbed_eq_pointCollapse, circleEmbed_eq_pointCollapse] at h
  exact CliffordAlgebra.involute_involutive.injective.iterate _ (pointCollapse_injective hr h)

/-- **The point space is the exterior algebra of the circles.** -/
theorem range_circleEmbed {f : X → A} {r : A → X} (hr : ∀ a, f (r a) = a) :
    LinearMap.range (circleEmbed R f r) = pointSpace R f := by
  rw [← map_pointCollapse_top hr]
  ext ω
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨_, trivial, (circleEmbed_eq_pointCollapse f r ξ).symm⟩
  · rintro ⟨η, -, rfl⟩
    obtain ⟨ξ, rfl⟩ := CliffordAlgebra.involute_involutive.surjective.iterate
      (Finset.univ.filter fun x => ∀ a, r a ≠ x).card η
    exact ⟨ξ, circleEmbed_eq_pointCollapse f r ξ⟩

/-- Behind the image of `1` an element may be replaced by its projection to the circles. -/
theorem pointCollapse_one_mul {f : X → A} {r : A → X} (hr : ∀ a, f (r a) = a)
    (η : ExteriorAlgebra R (X → R)) :
    pointCollapse R r f 1 * η = circleEmbed R f r (map (pushPoints R f) η) := by
  rw [circleEmbed, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    pointCollapse, collapse_apply, map_one, one_mul]
  exact (collapses_extraDiffs hr).wedgeList_mul_eq η

omit [DecidableEq A] in
/-- The image of `1` has as degree the number of points less the number of circles. -/
theorem pointCollapse_one_mem (f : X → A) (r : A → X) :
    pointCollapse R r f 1 ∈
      ⋀[R]^(Finset.univ.filter fun x => ∀ a, r a ≠ x).card (X → R) := by
  rw [pointCollapse, collapse_apply, map_one, one_mul]
  simpa [extraDiffs] using
    wedgeList_mem_exteriorPower (R := R) ((extraDiffs R r f).map Prod.fst)

/-- An element of the point space in the lowest degree is a multiple of the image of `1`. -/
theorem exists_eq_smul_pointCollapse_one {f : X → A} {r : A → X} (hr : ∀ a, f (r a) = a)
    {ω : ExteriorAlgebra R (X → R)} (hω : ω ∈ pointSpace R f)
    (hdeg : ω ∈ ⋀[R]^(Finset.univ.filter fun x => ∀ a, r a ≠ x).card (X → R)) :
    ∃ c : R, ω = c • pointCollapse R r f 1 := by
  rw [← range_circleEmbed hr] at hω
  obtain ⟨η, rfl⟩ := hω
  have H := collapses_extraDiffs (R := R) hr
  obtain ⟨c, hc⟩ := foldl_contractLeft_mem_range (l := extraDiffs R r f)
    (ω := circleEmbed R f r η) (by simpa [extraDiffs] using hdeg)
  rw [circleEmbed, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    pointCollapse, collapse_apply, map_one, one_mul,
    foldl_contractLeft_collapse H.dual_self H.dual_range H.dual_later] at hc
  refine ⟨c, ?_⟩
  have hη : η = c • 1 := by
    rw [← (leftInverse_map_iff.2 H.left_inverse) η, hc, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  rw [hη, map_smul, circleEmbed_one]

/-- Multiples of the image of `1` determine the factor. -/
theorem smul_pointCollapse_one_inj {f : X → A} {r : A → X} (hr : ∀ a, f (r a) = a) {c d : R}
    (h : c • pointCollapse R r f 1 = d • pointCollapse R r f 1) : c = d := by
  rw [← map_smul, ← map_smul] at h
  have := congrArg algebraMapInv (pointCollapse_injective hr h)
  simpa using this

section Edge

variable [Fintype B] [DecidableEq B] {fine : X → A} {coarse : X → B} {p q : X}

omit [Fintype X] [DecidableEq X] [DecidableEq A] [DecidableEq B] in
/-- A merge of two circles leaves one circle fewer. -/
theorem card_circles_of_refines (h : Refines fine coarse p q) (hf : Function.Surjective fine)
    (hc : Function.Surjective coarse) : Fintype.card A = Fintype.card B + 1 := by
  have := CubeDegree.Refines.sum_label h hf hc (fun _ => (1 : ℤ)) (fun _ => 1) fun _ _ _ => rfl
  simp at this
  omega

/-- The image of `1` under a merge determines the merge: if the difference of `p` and `q` times
the image of `1` is `c` times the image of `1`, then it carries the circles in the points to `c`
times the map induced on the circles. -/
theorem circleEmbed_merge {r : A → X} {r' : B → X} (hr' : ∀ b, coarse (r' b) = b) {c : R}
    (hc : ι R (pointDiff R p q) * pointCollapse R r fine 1 = c • pointCollapse R r' coarse 1)
    (ξ : ExteriorAlgebra R (A → R)) :
    ι R (pointDiff R p q) * circleEmbed R fine r ξ =
      c • circleEmbed R coarse r' (map (pushPoints R (coarse ∘ r)) ξ) := by
  rw [circleEmbed, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    ← mul_assoc, hc, smul_mul_assoc, pointCollapse_one_mul hr', ← AlgHom.comp_apply,
    map_comp_map]
  congr 4
  refine LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_
  simp

/-- **The unit of an edge.**  If `coarse` merges the circles of `fine` through `p` and `q`,
multiplication by the difference of `p` and `q` is, in the exterior algebras of the circles, one
unit times the algebra map induced by the map `g` of the circles. -/
theorem exists_merge_unit (h : Refines fine coarse p q) {r : A → X} (hr : ∀ a, fine (r a) = a)
    {r' : B → X} (hr' : ∀ b, coarse (r' b) = b) :
    ∃ c : Rˣ, ι R (pointDiff R p q) * pointCollapse R r fine 1 =
        (c : R) • pointCollapse R r' coarse 1 ∧
      ∀ ξ, ι R (pointDiff R p q) * circleEmbed R fine r ξ =
        (c : R) • circleEmbed R coarse r' (map (pushPoints R (coarse ∘ r)) ξ) := by
  have hmem : pointCollapse R r fine 1 ∈ pointSpace R fine := by
    rw [← map_pointCollapse_top hr]
    exact ⟨1, trivial, rfl⟩
  have hcard : (Finset.univ.filter fun x => ∀ b, r' b ≠ x).card =
      (Finset.univ.filter fun x => ∀ a, r a ≠ x).card + 1 := by
    have h1 := card_extra_points hr
    have h2 := card_extra_points hr'
    have h3 := card_circles_of_refines h (fun a => ⟨r a, hr a⟩) (fun b => ⟨r' b, hr' b⟩)
    omega
  obtain ⟨c, hc⟩ := exists_eq_smul_pointCollapse_one hr' (Refines.ι_mul_mem h hmem) (by
    rw [hcard, exteriorPower, pow_succ']
    exact Submodule.mul_mem_mul ⟨_, rfl⟩ (pointCollapse_one_mem fine r))
  have hall : ∀ ξ, ι R (pointDiff R p q) * circleEmbed R fine r ξ =
      c • circleEmbed R coarse r' (map (pushPoints R (coarse ∘ r)) ξ) :=
    circleEmbed_merge hr' hc
  have honto : circleEmbed R coarse r' 1 ∈
      (pointSpace R fine).map (LinearMap.mulLeft R (ι R (pointDiff R p q))) := by
    rw [← Refines.pointSpace_eq_map h, ← range_circleEmbed hr']
    exact ⟨1, rfl⟩
  obtain ⟨ω, hω, e⟩ := honto
  rw [← range_circleEmbed hr] at hω
  obtain ⟨ξ, rfl⟩ := hω
  rw [LinearMap.mulLeft_apply, hall, ← map_smul] at e
  have e1 := congrArg algebraMapInv (circleEmbed_injective hr' e)
  rw [map_smul, smul_eq_mul, map_one] at e1
  exact ⟨⟨c, algebraMapInv (map (pushPoints R (coarse ∘ r)) ξ), e1, by rw [mul_comm]; exact e1⟩,
    hc, hall⟩

/-- A difference of points passes the circles in the points with the parity of the number of
extra points. -/
theorem ι_pointDiff_mul_circleEmbed {r : A → X} (hr : ∀ a, fine (r a) = a)
    (x y : X) (ξ : ExteriorAlgebra R (A → R)) :
    ι R (pointDiff R x y) * circleEmbed R fine r ξ =
      (-1 : R) ^ (Finset.univ.filter fun x => ∀ a, r a ≠ x).card •
        circleEmbed R fine r (ι R (pointDiff R (fine x) (fine y)) * ξ) := by
  have hlen : ((extraDiffs R r fine).map Prod.fst).length =
      (Finset.univ.filter fun x => ∀ a, r a ≠ x).card := by simp [extraDiffs]
  have hW : pointCollapse R r fine 1 = wedgeList ((extraDiffs R r fine).map Prod.fst) := by
    rw [pointCollapse, collapse_apply, map_one, one_mul]
  rw [circleEmbed, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, hW, ← mul_assoc,
    ι_mul_wedgeList, hlen, smul_mul_assoc, mul_assoc,
    (collapses_extraDiffs hr).wedgeList_mul_eq, map_mul, map_apply_ι, pushPoints_pointDiff,
    leftInverse_map_iff.2 (collapses_extraDiffs (R := R) hr).left_inverse ξ]

omit [Fintype B] [DecidableEq B] in
/-- **The split map in the point model.**  The product of the difference of the two new circles
with a lift is, up to the unit of the edge and the parity of the number of extra points, the
element itself. -/
theorem circleEmbed_split [Fintype B] [DecidableEq B] {r : A → X} (hr : ∀ a, fine (r a) = a)
    {r' : B → X} {c : R}
    (hc : ∀ ξ, ι R (pointDiff R p q) * circleEmbed R fine r ξ =
      c • circleEmbed R coarse r' (map (pushPoints R (coarse ∘ r)) ξ))
    (ξ : ExteriorAlgebra R (A → R)) :
    circleEmbed R fine r (ι R (pointDiff R (fine p) (fine q)) * ξ) =
      ((-1 : R) ^ (Finset.univ.filter fun x => ∀ a, r a ≠ x).card * c) •
        circleEmbed R coarse r' (map (pushPoints R (coarse ∘ r)) ξ) := by
  rw [mul_smul, ← hc, ι_pointDiff_mul_circleEmbed hr, smul_smul, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_smul]

end Edge

end KhovanovOdd
