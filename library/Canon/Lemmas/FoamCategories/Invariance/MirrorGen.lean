/-
The mirror image in a vertical axis of the generators of the Kac–Moody 2-category.
-/
import Canon.Lemmas.FoamCategories.Invariance.PresentedMirror
import Canon.Lemmas.KacMoody.Brundan.InvSeries
import Canon.Lemmas.KacMoody.Canonical.Reflection
import Canon.Lemmas.KLR.FlipVertical

/-!
# The generators of `U` read from right to left

Reading a diagram of `U` from right to left and negating the weights sends a dot to a dot, the
crossing `τ_ij` to `-τ_ji`, and exchanges the unit `η` with `η'` and the counit `ε` with `ε'`.
The bubbles of the two orientations change places (`FoamCat.mirrorU_cwBubble`,
`FoamCat.mirrorU_ccwBubble`), the parameters `c` becoming `c'` with `c' μ i = (c (-μ) i)⁻¹`.

* `FoamCat.mirrorGen`, `FoamCat.mirrorSign`: the images of the generators.
* `FoamCat.mirrorU`: the map on spans of diagrams, with its values on the generators.
-/

universe u v w

open PresentedBicategory KacMoody

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- The mirror image of a generator: its region is minus the region on the left of the
generator. -/
def mirrorGen (α : I → X) : Gen I X (LeftGen I X) → Gen I X (LeftGen I X)
  | Sum.inl (i, lam) => Gen.dot i (-(lam + α i))
  | Sum.inr (Sum.inl (i, j, lam)) => Gen.cross j i (-(lam + α j + α i))
  | Sum.inr (Sum.inr (Sum.inl (i, lam))) => Gen.lunit i (-lam)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))) => Gen.lcounit i (-lam)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam))))) => Gen.unit i (-lam)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, lam))))) => Gen.counit i (-lam)

/-- The sign of a generator in the mirror image: `-1` on crossings. -/
def mirrorSign (k : Type w) [CommRing k] : Gen I X (LeftGen I X) → k
  | Sum.inr (Sum.inl _) => -1
  | _ => 1

variable {k : Type w} [CommRing k] {α : I → X}

variable (α) in
/-- The mirror image of spans of diagrams of `U`. -/
abbrev mirrorU : PreCell k (Letter I) (Gen I X (LeftGen I X)) →ₐ[k]
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  mirrorCell k (mirrorGen α) (mirrorSign k)

/-- A letter leads from minus its target to minus its source. -/
theorem act_mirror (l : Letter I) (lam : X) : act α l (-act α l lam) = -lam := by
  simp only [act]
  abel

/-- The value of the mirror image on a generator between two words, over a named weight. -/
theorem mirrorU_gen {g g' : X → Gen I X (LeftGen I X)} {s : k} {w : List (Letter I)}
    (hg : ∀ mu, mirrorGen α (g mu) = g' (-wordAct (act α) w mu))
    (hs : ∀ mu, mirrorSign k (g mu) = s) (lam M : X) (u v : List (Letter I))
    (hM : -wordAct (act α) (u ++ w ++ v) lam = M) :
    mirrorU α (gen k α lam u g v) = s • gen k α M v.reverse g' u.reverse := by
  subst hM
  rw [gen, mirrorCell_ι, gen, hg, hs, List.append_assoc, wordAct_append, wordAct_append,
    wordAct_reverse (neg := Neg.neg) act_mirror]

/-- A dot goes to a dot. -/
theorem mirrorU_gen_dot (M lam : X) (u v : List (Letter I)) (i : I)
    (hM : -wordAct (act α) (u ++ [(1, i)] ++ v) lam = M) :
    mirrorU α (gen k α lam u (Gen.dot i) v) = gen k α M v.reverse (Gen.dot i) u.reverse := by
  rw [mirrorU_gen (g' := Gen.dot i) (s := 1) (w := [(1, i)])
    (fun mu => by simp [mirrorGen, Gen.dot]) (fun _ => rfl) lam M u v hM, one_smul]

/-- The crossing `τ_ij` goes to `-τ_ji`. -/
theorem mirrorU_gen_cross (M lam : X) (u v : List (Letter I)) (i j : I)
    (hM : -wordAct (act α) (u ++ [(1, i), (1, j)] ++ v) lam = M) :
    mirrorU α (gen k α lam u (Gen.cross i j) v) =
      -gen k α M v.reverse (Gen.cross j i) u.reverse := by
  rw [mirrorU_gen (g' := Gen.cross j i) (s := -1) (w := [(1, i), (1, j)])
    (fun mu => by simp [mirrorGen, Gen.cross]) (fun _ => rfl) lam M u v hM, neg_one_smul]

/-- The unit `η` goes to `η'`. -/
theorem mirrorU_gen_unit (M lam : X) (u v : List (Letter I)) (i : I)
    (hM : -wordAct (act α) (u ++ v) lam = M) :
    mirrorU α (gen k α lam u (Gen.unit i) v) = gen k α M v.reverse (Gen.lunit i) u.reverse := by
  rw [mirrorU_gen (g' := Gen.lunit i) (s := 1) (w := []) (fun mu => by simp [mirrorGen, Gen.unit])
    (fun _ => rfl) lam M u v (by simpa using hM), one_smul]

/-- The counit `ε` goes to `ε'`. -/
theorem mirrorU_gen_counit (M lam : X) (u v : List (Letter I)) (i : I)
    (hM : -wordAct (act α) (u ++ v) lam = M) :
    mirrorU α (gen k α lam u (Gen.counit i) v) =
      gen k α M v.reverse (Gen.lcounit i) u.reverse := by
  rw [mirrorU_gen (g' := Gen.lcounit i) (s := 1) (w := [])
    (fun mu => by simp [mirrorGen, Gen.counit]) (fun _ => rfl) lam M u v (by simpa using hM),
    one_smul]

/-- The unit `η'` goes to `η`. -/
theorem mirrorU_gen_lunit (M lam : X) (u v : List (Letter I)) (i : I)
    (hM : -wordAct (act α) (u ++ v) lam = M) :
    mirrorU α (gen k α lam u (Gen.lunit i) v) = gen k α M v.reverse (Gen.unit i) u.reverse := by
  rw [mirrorU_gen (g' := Gen.unit i) (s := 1) (w := [])
    (fun mu => by simp [mirrorGen, Gen.lunit, Gen.extra]) (fun _ => rfl) lam M u v
    (by simpa using hM), one_smul]

/-- The counit `ε'` goes to `ε`. -/
theorem mirrorU_gen_lcounit (M lam : X) (u v : List (Letter I)) (i : I)
    (hM : -wordAct (act α) (u ++ v) lam = M) :
    mirrorU α (gen k α lam u (Gen.lcounit i) v) =
      gen k α M v.reverse (Gen.counit i) u.reverse := by
  rw [mirrorU_gen (g' := Gen.counit i) (s := 1) (w := [])
    (fun mu => by simp [mirrorGen, Gen.lcounit, Gen.extra]) (fun _ => rfl) lam M u v
    (by simpa using hM), one_smul]

/-- The mirror image of a sideways crossing is the other one, with a sign. -/
theorem mirrorU_sigma (M lam : X) (i j : I) (hM : -(lam - α j + α i) = M) :
    mirrorU α (sigma k α lam i j) = -sigma' k α M i j := by
  subst hM
  simp (disch := (simp <;> abel)) only [sigma, sigma', map_mul,
    mirrorU_gen_unit (-(lam - α j + α i)), mirrorU_gen_cross (-(lam - α j + α i)),
    mirrorU_gen_counit (-(lam - α j + α i))]
  simp

/-- The mirror image of the other sideways crossing is the first one, with a sign. -/
theorem mirrorU_sigma' (M lam : X) (i j : I) (hM : -(lam - α j + α i) = M) :
    mirrorU α (sigma' k α lam i j) = -sigma k α M i j := by
  subst hM
  simp (disch := (simp <;> abel)) only [sigma, sigma', map_mul,
    mirrorU_gen_lunit (-(lam - α j + α i)), mirrorU_gen_cross (-(lam - α j + α i)),
    mirrorU_gen_lcounit (-(lam - α j + α i))]
  simp

/-- A clockwise bubble goes to a counterclockwise one. -/
theorem mirrorU_bubbleCW (lam : X) (i : I) (m : ℕ) :
    mirrorU α (bubbleCW k α lam i m) = bubbleCCW k α (-lam) i m := by
  simp (disch := simp) only [bubbleCW, bubbleCCW, map_mul, map_pow,
    mirrorU_gen_lunit (-lam), mirrorU_gen_dot (-lam), mirrorU_gen_counit (-lam)]
  simp

/-- A counterclockwise bubble goes to a clockwise one. -/
theorem mirrorU_bubbleCCW (lam : X) (i : I) (m : ℕ) :
    mirrorU α (bubbleCCW k α lam i m) = bubbleCW k α (-lam) i m := by
  simp (disch := simp) only [bubbleCW, bubbleCCW, map_mul, map_pow,
    mirrorU_gen_unit (-lam), mirrorU_gen_dot (-lam), mirrorU_gen_lcounit (-lam)]
  simp

variable {h : I → X →+ ℤ} {c c' : X → I → kˣ} (hc : ∀ mu i, c' mu i = (c (-mu) i)⁻¹)

include hc in
/-- A clockwise bubble, fake or not, goes to the counterclockwise one of the same excess. -/
theorem mirrorU_cwBubble (lam : X) (i : I) (a : ℕ) :
    mirrorU α (cwBubble k α h c lam i a) = ccwBubble k α h c' (-lam) i a := by
  rw [cwBubble, ccwBubble, hc, neg_neg, inv_inv, map_neg, neg_neg]
  split_ifs
  · rw [mirrorU_bubbleCW]
  · rw [map_invSeries]
    simp only [mirrorU_bubbleCCW]

include hc in
/-- A counterclockwise bubble, fake or not, goes to the clockwise one of the same excess. -/
theorem mirrorU_ccwBubble (lam : X) (i : I) (a : ℕ) :
    mirrorU α (ccwBubble k α h c lam i a) = cwBubble k α h c' (-lam) i a := by
  rw [cwBubble, ccwBubble, hc, map_neg]
  simp only [neg_neg]
  split_ifs
  · rw [mirrorU_bubbleCCW]
  · rw [map_invSeries]
    simp only [mirrorU_bubbleCW]

/-- The mirror image keeps the degrees of the generators. -/
theorem deg_mirrorGen (C : QuantumGroup.CartanDatum I) (g : Gen I X (LeftGen I X)) :
    Gen.deg C h (leftDeg C h) (mirrorGen α g) = Gen.deg C h (leftDeg C h) g := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · rfl
  · exact congrArg Neg.neg (C.symm j i)
  all_goals
    simp [mirrorGen, Gen.deg, leftDeg, Gen.unit, Gen.counit, Gen.lunit, Gen.lcounit, Gen.extra,
      sub_eq_add_neg]

end FoamCat
