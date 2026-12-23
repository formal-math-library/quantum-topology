/-
The cube of resolutions of odd Khovanov homology in the point model.
-/
import Canon.Lemmas.Khovanov.Odd.PointSpace
import Canon.Lemmas.Khovanov.PlanarCube
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# The cube of point spaces

A cube of circles is given by a finite set `X` of points, the circle map of every state and two
marked points at every crossing, each edge merging or splitting.  In the point model the space of
a state is `KhovanovOdd.pointSpace` and the map of an edge, `KhovanovOdd.pointEdge`, is the
inclusion if the edge splits and multiplication by the difference of the marked points if it
merges.  Both are homogeneous, so that they keep the quantum pieces `KhovanovOdd.pointPiece`.

## Main definitions and results

* `KhovanovOdd.IsPointCube`.
* `KhovanovOdd.pointEdge`, `KhovanovOdd.IsPointCube.pointEdge_mem`.
* `KhovanovOdd.pointPiece`, `KhovanovOdd.IsPointCube.pointEdge_mem_pointPiece`.
* `KhovanovOdd.pointCollapse_mem_exteriorPower_iff`, `KhovanovOdd.map_pointCollapse_pointPiece`,
  `KhovanovOdd.pointEdge_pointCollapse`: the change of points respects pieces and edges.
-/

namespace KhovanovOdd

open ExteriorAlgebra KhovanovB
open CliffordAlgebra (contractLeft)

variable {R : Type*} [CommRing R] {ι' X : Type*} [Fintype X] [DecidableEq X] [DecidableEq ι']
  {Circ : (ι' → Bool) → Type*} [∀ s, DecidableEq (Circ s)] {circ : ∀ s, X → Circ s}
  {p q : ι' → X}

/-- Every edge of the cube of circles merges two circles or splits one, at the marked points of
its crossing. -/
def IsPointCube (circ : ∀ s, X → Circ s) (p q : ι' → X) : Prop :=
  ∀ s c, s c = false →
    CubeCommutes.MergeOrSplit (circ s) (circ (Function.update s c true)) (p c) (q c)

variable (R) in
/-- The map of the edge that changes the crossing `c` in the state `s`: the identity if the edge
splits, and multiplication by the difference of the marked points if it merges. -/
def pointEdge (circ : ∀ s, X → Circ s) (p q : ι' → X) (s : ι' → Bool) (c : ι') :
    ExteriorAlgebra R (X → R) →ₗ[R] ExteriorAlgebra R (X → R) :=
  if circ s (p c) = circ s (q c) then LinearMap.id
  else LinearMap.mulLeft R (ι R (pointDiff R (p c) (q c)))

omit [Fintype X] [DecidableEq ι'] in
/-- The map of a splitting edge. -/
theorem pointEdge_of_eq {s : ι' → Bool} {c : ι'} (h : circ s (p c) = circ s (q c))
    (ω : ExteriorAlgebra R (X → R)) : pointEdge R circ p q s c ω = ω := by
  rw [pointEdge, if_pos h, LinearMap.id_apply]

omit [Fintype X] [DecidableEq ι'] in
/-- The map of a merging edge. -/
theorem pointEdge_of_ne {s : ι' → Bool} {c : ι'} (h : circ s (p c) ≠ circ s (q c))
    (ω : ExteriorAlgebra R (X → R)) :
    pointEdge R circ p q s c ω = ι R (pointDiff R (p c) (q c)) * ω := by
  rw [pointEdge, if_neg h, LinearMap.mulLeft_apply]

namespace IsPointCube

variable {s : ι' → Bool} {c : ι'}

omit [Fintype X] in
/-- An edge maps the space of its start into the space of its end. -/
theorem pointEdge_mem (h : IsPointCube circ p q) (hs : s c = false)
    {ω : ExteriorAlgebra R (X → R)} (hω : ω ∈ pointSpace R (circ s)) :
    pointEdge R circ p q s c ω ∈ pointSpace R (circ (Function.update s c true)) := by
  by_cases he : circ s (p c) = circ s (q c)
  · rw [pointEdge_of_eq he]
    exact Refines.pointSpace_le ((h s c hs).split he) hω
  · rw [pointEdge_of_ne he]
    exact Refines.ι_mul_mem ((h s c hs).merge he) hω

end IsPointCube

section Degree

omit [Fintype X] [DecidableEq X] in
/-- A vector raises the exterior degree by one. -/
theorem ι_mul_mem_exteriorPower (v : X → R) {d : ℕ} {ω : ExteriorAlgebra R (X → R)}
    (hω : ω ∈ ⋀[R]^d (X → R)) : ι R v * ω ∈ ⋀[R]^(d + 1) (X → R) := by
  rw [exteriorPower, pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) hω

variable (R) in
/-- The piece of quantum degree `j` of the point space of a division `f` of the points into
`k` circles in a state of height `h`: exterior degree `d` with `2 |X| - 2 d - k + h = j`. -/
def pointPiece {A : Type*} [Fintype A] (f : X → A) (h j : ℤ) :
    Submodule R (ExteriorAlgebra R (X → R)) :=
  pointSpace R f ⊓
    ⨆ d ∈ {d : ℕ | 2 * (Fintype.card X : ℤ) - 2 * d - Fintype.card A + h = j}, ⋀[R]^d (X → R)

/-- A piece is the part of one exterior degree. -/
theorem pointPiece_eq {A : Type*} [Fintype A] (f : X → A) {h j : ℤ} {d : ℕ}
    (hd : 2 * (Fintype.card X : ℤ) - 2 * d - Fintype.card A + h = j) :
    pointPiece R f h j = pointSpace R f ⊓ ⋀[R]^d (X → R) := by
  rw [pointPiece]
  congr 1
  refine le_antisymm (iSup₂_le fun e he => ?_) (le_iSup₂_of_le d hd le_rfl)
  have he' : 2 * (Fintype.card X : ℤ) - 2 * e - Fintype.card A + h = j := he
  obtain rfl : e = d := by omega
  exact le_rfl

/-- A piece without an exterior degree is zero. -/
theorem pointPiece_eq_bot {A : Type*} [Fintype A] (f : X → A) {h j : ℤ}
    (hd : ∀ d : ℕ, 2 * (Fintype.card X : ℤ) - 2 * d - Fintype.card A + h ≠ j) :
    pointPiece R f h j = ⊥ := by
  refine eq_bot_iff.2 (inf_le_right.trans (iSup₂_le fun e he => absurd ?_ (hd e)))
  exact he

omit [Fintype X] [DecidableEq X] [∀ s, DecidableEq (Circ s)] in
/-- A merge lowers the number of circles by one and a split raises it by one. -/
theorem IsPointCube.card_update (h : IsPointCube circ p q) [∀ s, Fintype (Circ s)]
    (hsurj : ∀ s, Function.Surjective (circ s)) {s : ι' → Bool} {c : ι'} (hs : s c = false) :
    (circ s (p c) ≠ circ s (q c) ∧
        Fintype.card (Circ (Function.update s c true)) + 1 = Fintype.card (Circ s)) ∨
      (circ s (p c) = circ s (q c) ∧
        Fintype.card (Circ (Function.update s c true)) = Fintype.card (Circ s) + 1) := by
  by_cases he : circ s (p c) = circ s (q c)
  · refine Or.inr ⟨he, ?_⟩
    have key := CubeDegree.Refines.sum_label ((h s c hs).split he) (hsurj _) (hsurj s)
      (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ)) (fun _ _ _ => rfl)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at key
    omega
  · refine Or.inl ⟨he, ?_⟩
    have key := CubeDegree.Refines.sum_label ((h s c hs).merge he) (hsurj s) (hsurj _)
      (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ)) (fun _ _ _ => rfl)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at key
    omega

/-- **An edge keeps the quantum degree**, the height going up by one. -/
theorem IsPointCube.pointEdge_mem_pointPiece (h : IsPointCube circ p q) [∀ s, Fintype (Circ s)]
    (hsurj : ∀ s, Function.Surjective (circ s)) {s : ι' → Bool} {c : ι'} (hs : s c = false)
    {n j : ℤ} {ω : ExteriorAlgebra R (X → R)} (hω : ω ∈ pointPiece R (circ s) n j) :
    pointEdge R circ p q s c ω ∈
      pointPiece R (circ (Function.update s c true)) (n + 1) j := by
  by_cases hd : ∃ d : ℕ, 2 * (Fintype.card X : ℤ) - 2 * d - Fintype.card (Circ s) + n = j
  · obtain ⟨d, hd⟩ := hd
    rw [pointPiece_eq _ hd, Submodule.mem_inf] at hω
    rcases h.card_update hsurj hs with ⟨he, hk⟩ | ⟨he, hk⟩
    · rw [pointPiece_eq (d := d + 1) _ (by omega), Submodule.mem_inf]
      refine ⟨h.pointEdge_mem hs hω.1, ?_⟩
      rw [pointEdge_of_ne he]
      exact ι_mul_mem_exteriorPower _ hω.2
    · rw [pointPiece_eq (d := d) _ (by omega), Submodule.mem_inf]
      refine ⟨h.pointEdge_mem hs hω.1, ?_⟩
      rw [pointEdge_of_eq he]
      exact hω.2
  · push Not at hd
    rw [pointPiece_eq_bot _ hd, Submodule.mem_bot] at hω
    rw [hω, map_zero]
    exact zero_mem _

end Degree

section ChangeOfPoints

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
/-- The change of points raises the exterior degree by the number of extra points. -/
theorem pointCollapse_mem_exteriorPower (i : Y → X) (g : X → Y) {d : ℕ}
    {ξ : ExteriorAlgebra R (Y → R)} (hξ : ξ ∈ ⋀[R]^d (Y → R)) :
    pointCollapse R i g ξ ∈
      ⋀[R]^(d + (Finset.univ.filter fun x => ∀ y, i y ≠ x).card) (X → R) := by
  have hw : ∀ l : List (X → R), wedgeList (R := R) l ∈ ⋀[R]^l.length (X → R) := by
    intro l
    induction l with
    | nil => rw [List.length_nil, exteriorPower, pow_zero]; exact Submodule.one_le.1 le_rfl
    | cons v l ih => exact ι_mul_mem_exteriorPower v ih
  have hm : map (pushPoints R i) ξ ∈ ⋀[R]^d (X → R) := by
    have h2 := Submodule.mem_map_of_mem (f := (map (pushPoints R i)).toLinearMap) hξ
    rw [exteriorPower, Submodule.map_pow] at h2
    refine pow_le_pow_left' (M := Submodule R (ExteriorAlgebra R (X → R))) ?_ d h2
    rw [ι_range_map_map]
    exact Submodule.map_le_iff_le_comap.2 fun v _ => LinearMap.mem_range_self _ v
  rw [pointCollapse, collapse_apply, exteriorPower, pow_add]
  refine Submodule.mul_mem_mul hm ?_
  have hlen : ((extraDiffs R i g).map Prod.fst).length =
      (Finset.univ.filter fun x => ∀ y, i y ≠ x).card := by
    rw [extraDiffs, List.length_map, List.length_map, Finset.length_toList]
  rw [← hlen]
  exact hw _

/-- The component of the change of points in a degree is the change of points of the component
in that degree less the number of extra points. -/
theorem decompose_pointCollapse (i : Y → X) (g : X → Y) (k : ℕ)
    (η : ExteriorAlgebra R (Y → R)) :
    (DirectSum.decompose (fun e : ℕ => ⋀[R]^e (X → R)) (pointCollapse R i g η)
        (k + (Finset.univ.filter fun x => ∀ y, i y ≠ x).card) : ExteriorAlgebra R (X → R)) =
      pointCollapse R i g
        (DirectSum.decompose (fun e : ℕ => ⋀[R]^e (Y → R)) η k : ExteriorAlgebra R (Y → R)) := by
  induction η using DirectSum.Decomposition.inductionOn (fun e : ℕ => ⋀[R]^e (Y → R)) with
  | zero => simp
  | @homogeneous e η =>
    have hη := pointCollapse_mem_exteriorPower (R := R) i g η.2
    by_cases he : e = k
    · subst he
      rw [DirectSum.decompose_of_mem_same (fun e : ℕ => ⋀[R]^e (X → R)) hη,
        DirectSum.decompose_of_mem_same (fun e : ℕ => ⋀[R]^e (Y → R)) η.2]
    · rw [DirectSum.decompose_of_mem_ne (fun e : ℕ => ⋀[R]^e (X → R)) hη (by omega),
        DirectSum.decompose_of_mem_ne (fun e : ℕ => ⋀[R]^e (Y → R)) η.2 he, map_zero]
  | add a b ha hb => simp [ha, hb]

/-- **The change of points is homogeneous**: exterior degree `d` comes exactly from exterior
degree `d` less the number of extra points. -/
theorem pointCollapse_mem_exteriorPower_iff {i : Y → X} {g : X → Y} (hg : ∀ y, g (i y) = y)
    {d : ℕ} {ξ : ExteriorAlgebra R (Y → R)} :
    pointCollapse R i g ξ ∈
        ⋀[R]^(d + (Finset.univ.filter fun x => ∀ y, i y ≠ x).card) (X → R) ↔
      ξ ∈ ⋀[R]^d (Y → R) := by
  refine ⟨fun hC => ?_, pointCollapse_mem_exteriorPower i g⟩
  set m := (Finset.univ.filter fun x => ∀ y, i y ≠ x).card
  classical
  rw [← DirectSum.sum_support_decompose (fun e : ℕ => ⋀[R]^e (Y → R)) ξ]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k = d
  · subst hk
    exact (DirectSum.decompose (fun e : ℕ => ⋀[R]^e (Y → R)) ξ k).2
  · have h0 := decompose_pointCollapse (R := R) i g k ξ
    rw [DirectSum.decompose_of_mem_ne (fun e : ℕ => ⋀[R]^e (X → R)) hC (by omega), eq_comm,
      ← map_zero (pointCollapse R i g), (pointCollapse_injective hg).eq_iff] at h0
    rw [h0]
    exact zero_mem _

/-- **The change of points keeps the quantum pieces**, when every circle meets the chosen
points. -/
theorem map_pointCollapse_pointPiece {A : Type*} [Fintype A] {f : X → A} {i : Y → X} {g : X → Y}
    (hg : ∀ y, g (i y) = y) (hfg : ∀ x, f (i (g x)) = f x) (h j : ℤ) :
    (pointPiece R (f ∘ i) h j).map (pointCollapse R i g) = pointPiece R f h j := by
  have hi : Function.Injective i := Function.LeftInverse.injective hg
  set m := (Finset.univ.filter fun x => ∀ y, i y ≠ x).card with hm
  have hcard : Fintype.card X = Fintype.card Y + m := by
    rw [hm, ← Finset.card_univ (α := X), ← Finset.card_univ (α := Y),
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ) fun x => ∃ y, i y = x]
    congr 1
    · rw [← Finset.card_image_of_injective _ hi]
      exact congrArg Finset.card (Finset.ext fun x => by simp)
    · exact congrArg Finset.card (Finset.ext fun x => by simp)
  apply le_antisymm
  · rintro _ ⟨ξ, hξ, rfl⟩
    by_cases hd : ∃ d : ℕ, 2 * (Fintype.card Y : ℤ) - 2 * d - Fintype.card A + h = j
    · obtain ⟨d, hd⟩ := hd
      rw [pointPiece_eq _ (d := d + m) (by omega), Submodule.mem_inf]
      rw [SetLike.mem_coe, pointPiece_eq _ hd, Submodule.mem_inf] at hξ
      exact ⟨(map_pointCollapse_pointSpace hg hfg).le ⟨ξ, hξ.1, rfl⟩,
        pointCollapse_mem_exteriorPower i g hξ.2⟩
    · push Not at hd
      rw [SetLike.mem_coe, pointPiece_eq_bot _ hd, Submodule.mem_bot] at hξ
      rw [hξ, map_zero]
      exact zero_mem _
  · intro ω hω
    by_cases hd : ∃ d : ℕ, 2 * (Fintype.card X : ℤ) - 2 * d - Fintype.card A + h = j
    · obtain ⟨d, hd⟩ := hd
      rw [pointPiece_eq _ hd, Submodule.mem_inf] at hω
      obtain ⟨ξ, hξ, rfl⟩ := (map_pointCollapse_pointSpace hg hfg).ge hω.1
      rcases eq_or_ne (pointCollapse R i g ξ) 0 with h0 | h0
      · exact ⟨0, zero_mem _, by rw [map_zero, h0]⟩
      classical
      obtain ⟨e, he⟩ : ∃ e, d = e + m := by
        by_contra hne
        push Not at hne
        apply h0
        have hz : ξ = 0 := by
          rw [← DirectSum.sum_support_decompose (fun e : ℕ => ⋀[R]^e (Y → R)) ξ]
          refine Finset.sum_eq_zero fun k _ => ?_
          apply pointCollapse_injective hg
          rw [map_zero, ← decompose_pointCollapse,
            DirectSum.decompose_of_mem_ne (fun e : ℕ => ⋀[R]^e (X → R)) hω.2 (hne k)]
        rw [hz, map_zero]
      subst he
      refine ⟨ξ, ?_, rfl⟩
      rw [SetLike.mem_coe, pointPiece_eq _ (d := e) (by omega), Submodule.mem_inf]
      exact ⟨hξ, (pointCollapse_mem_exteriorPower_iff hg).1 hω.2⟩
    · push Not at hd
      rw [pointPiece_eq_bot _ hd, Submodule.mem_bot] at hω
      subst hω
      exact zero_mem _

/-- **An edge passes the change of points.**  Let the division `f'` of the points of `X` have a
projection `g` along its circles, and let the points `p`, `q` lie on the circles of `i p₀`,
`i q₀`.  Then multiplication by the difference of `p` and `q` corresponds, on the point space, to
multiplication by the difference of `p₀` and `q₀`. -/
theorem ι_mul_pointCollapse {A : Type*} {f : X → A} {i : Y → X} {g : X → Y}
    (hg : ∀ y, g (i y) = y) (hfg : ∀ x, f (i (g x)) = f x) {p q : X} {p₀ q₀ : Y}
    (hp : f p = f (i p₀)) (hq : f q = f (i q₀)) {ξ : ExteriorAlgebra R (Y → R)}
    (hξ : ξ ∈ pointSpace R (f ∘ i)) :
    ι R (pointDiff R p q) * pointCollapse R i g ξ =
      pointCollapse R i g (ι R (pointDiff R p₀ q₀) * ξ) := by
  rw [ι_pointDiff_mul_pointCollapse hg]
  congr 1
  have h1 : ι R (pointDiff R (g p) p₀) * ξ = 0 :=
    mem_pointSpace.1 hξ _ _ ((hfg p).trans hp)
  have h2 : ι R (pointDiff R q₀ (g q)) * ξ = 0 :=
    mem_pointSpace.1 hξ _ _ (((hfg q).trans hq).symm)
  rw [← pointDiff_add R (g p) p₀ (g q), ← pointDiff_add R p₀ q₀ (g q), map_add, map_add, add_mul,
    add_mul, h1, h2, zero_add, add_zero]

omit [DecidableEq ι'] in
/-- **An edge of the cube passes the change of points.**  Let the circles of the states on `X`
restrict along `i` to those of a cube on `Y`, every point lying on the circle of its projection,
and let the marked points at a crossing lie on the circles of the images of those of the cube on
`Y`.  Then the change of points intertwines the two maps of the edge. -/
theorem pointEdge_pointCollapse {κ : Type*} {Circ' : (κ → Bool) → Type*}
    [∀ s, DecidableEq (Circ' s)] {circ' : ∀ s, Y → Circ' s} {p₀ q₀ : κ → Y} {s : ι' → Bool}
    {c : ι'} {t : κ → Bool} {k : κ} {i : Y → X} {g : X → Y} (hg : ∀ y, g (i y) = y)
    (hfg : ∀ x, circ s (i (g x)) = circ s x)
    (hcirc : ∀ y y', circ s (i y) = circ s (i y') ↔ circ' t y = circ' t y')
    (hp : circ s (p c) = circ s (i (p₀ k))) (hq : circ s (q c) = circ s (i (q₀ k)))
    {ξ : ExteriorAlgebra R (Y → R)} (hξ : ξ ∈ pointSpace R (circ' t)) :
    pointEdge R circ p q s c (pointCollapse R i g ξ) =
      pointCollapse R i g (pointEdge R circ' p₀ q₀ t k ξ) := by
  by_cases he : circ' t (p₀ k) = circ' t (q₀ k)
  · rw [pointEdge_of_eq he, pointEdge_of_eq (hp.trans (((hcirc _ _).2 he).trans hq.symm))]
  · rw [pointEdge_of_ne he,
      pointEdge_of_ne fun h => he ((hcirc _ _).1 (hp.symm.trans (h.trans hq)))]
    refine ι_mul_pointCollapse hg hfg hp hq ?_
    rwa [pointSpace_congr (f := circ s ∘ i) (g := circ' t) hcirc]

end ChangeOfPoints

end KhovanovOdd
