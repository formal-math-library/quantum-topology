/-
Weights of points carried through the moves: the weights of circles that they give.
-/
import Canon.Lemmas.Khovanov.CircleWeight
import Canon.Lemmas.Khovanov.WeightedMoves
import Canon.Lemmas.KhovanovR3.TrianglePair
import Canon.Lemmas.Khovanov.EraseFace

/-!
# Weights of points and the moves

An integer weight on the points of a cube of circles gives weights to the circles
(`KhovanovB.CircleWeight.circleWeight`).  The matchings of the Reidemeister moves respect
weights of circles that satisfy three kinds of conditions (`KhovanovB.WeightedCube.Respects`,
`KhovanovB.WeightedCube.SameWeights`).  This file derives these conditions from weights of
points: the points inside a move have weight zero, and the weights of the small cube are the
weights of the large cube pushed forward along a map `ψ` of points that, in every state of the
face, keeps every weighted point on its circle.

## Main results

* `KhovanovB.WeightedCube.exists_uniform_cover`: for codes of diagrams such a map `ψ` exists.
* `KhovanovB.WeightedCube.respects_of_curl_points_true`, `respects_of_curl_points_false`,
  `KhovanovB.WeightedCube.sameWeights_of_curl_points`: a curl.
* `KhovanovB.WeightedCube.respects_of_bigon_points`,
  `KhovanovB.WeightedCube.sameWeights_of_bigon_points`: a bigon.
* `KhovanovB.WeightedCube.respects_of_triangle_points`,
  `KhovanovB.WeightedCube.sameWeights_of_triangle_points`: a triangle.
-/

namespace KhovanovB

namespace WeightedCube

open CircleWeight Function ReidemeisterII CubeFace KhovanovR3

section Points

variable {X X' Y A B C : Type*} [Fintype X] [DecidableEq A] [DecidableEq B]

/-- Weights pushed forward along a map of points give every circle the weight of the points that
are carried to it. -/
theorem circleWeight_comp [Fintype X'] [DecidableEq X] (ψ : X' → X) (f : X → A) (w : X' → ℤ)
    (a : A) : circleWeight f (circleWeight ψ w) a = circleWeight (f ∘ ψ) w a := by
  unfold circleWeight
  calc (∑ x, if f x = a then ∑ z, if ψ z = x then w z else 0 else 0)
      = ∑ x, ∑ z, if ψ z = x then (if f x = a then w z else 0) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
    _ = ∑ z, if (f ∘ ψ) z = a then w z else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), comp_apply]

/-- Two circles through the same weighted points have the same weight. -/
theorem circleWeight_congr {f : X → A} {g : X → B} {w : X → ℤ} {a : A} {b : B}
    (h : ∀ z, w z ≠ 0 → (f z = a ↔ g z = b)) : circleWeight f w a = circleWeight g w b := by
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : w z = 0
  · simp [hz]
  · exact if_congr (h z hz) rfl rfl

/-- A circle through points of weight zero only has weight zero. -/
theorem circleWeight_eq_zero {f : X → A} {w : X → ℤ} {a : A} (h : ∀ z, f z = a → w z = 0) :
    circleWeight f w a = 0 :=
  Finset.sum_eq_zero fun z _ => by
    split_ifs with hz
    · exact h z hz
    · rfl

/-- A small circle through points of weight zero has weight zero. -/
theorem circleWeight_small {f : X → A} {W : Set X} {w : X → ℤ}
    (hsmall : ∀ o ∈ W, ∀ y, f o = f y ↔ y ∈ W) (hw : ∀ z ∈ W, w z = 0) {z : X} (hz : z ∈ W) :
    circleWeight f w (f z) = 0 :=
  circleWeight_eq_zero fun y hy => hw y ((hsmall z hz y).1 hy.symm)

/-- When a small circle of points of weight zero is absorbed, the other circles keep their
weights. -/
theorem circleWeight_absorb {f : X → A} {g : X → B} {W : Set X} {w : X → ℤ}
    (hsame : ∀ x, x ∉ W → ∀ y, y ∉ W → (g x = g y ↔ f x = f y)) (hw : ∀ z ∈ W, w z = 0) {z : X}
    (hz : z ∉ W) : circleWeight f w (f z) = circleWeight g w (g z) :=
  circleWeight_congr fun x hx => (hsame x (fun h => hx (hw x h)) z hz).symm

/-- The circles of a face have the weights of the small cube whose points carry the weights
pushed forward along a map that keeps every weighted point on its circle. -/
theorem circleWeight_face [Fintype X'] [DecidableEq X] {f : X → A} {f' : X' → B} {w' : X' → ℤ}
    (φ : X → X') (ψ : X' → X) (hiff : ∀ x y, f' (φ x) = f' (φ y) ↔ f x = f y)
    (hψ : ∀ z, w' z ≠ 0 → f' z = f' (φ (ψ z))) (x : X) :
    circleWeight f' w' (f' (φ x)) = circleWeight f (circleWeight ψ w') (f x) := by
  rw [circleWeight_comp]
  refine circleWeight_congr fun z hz => ?_
  rw [hψ z hz, hiff, comp_apply]

/-- Circles that match along common points have the same weights, when the weights live on the
common points and agree there and the common points are the same in both systems. -/
theorem circleWeight_matches [Fintype X'] {φ : Y → X} {φ' : Y → X'} {f : X → A} {f' : X' → B}
    {w : X → ℤ} {w' : X' → ℤ} (hfib : ∀ y₁ y₂, φ y₁ = φ y₂ ↔ φ' y₁ = φ' y₂)
    (hiff : ∀ y₁ y₂, f (φ y₁) = f (φ y₂) ↔ f' (φ' y₁) = f' (φ' y₂))
    (hsupp : ∀ x, w x ≠ 0 → ∃ y, φ y = x) (hsupp' : ∀ x, w' x ≠ 0 → ∃ y, φ' y = x)
    (hw : ∀ y, w' (φ' y) = w (φ y)) (y : Y) :
    circleWeight f' w' (f' (φ' y)) = circleWeight f w (f (φ y)) := by
  classical
  have hne : ∀ x, (if f x = f (φ y) then w x else 0) ≠ 0 → ∃ z, φ z = x ∧ f x = f (φ y) := by
    intro x hx
    split_ifs at hx with h
    · obtain ⟨z, hz⟩ := hsupp x hx
      exact ⟨z, hz, h⟩
    · exact absurd rfl hx
  symm
  refine Finset.sum_bij_ne_zero (fun x _ hx => φ' (hne x hx).choose)
    (fun x _ hx => Finset.mem_univ _) ?_ ?_ ?_
  · intro x₁ _ h₁ x₂ _ h₂ h
    rw [← (hne x₁ h₁).choose_spec.1, ← (hne x₂ h₂).choose_spec.1]
    exact (hfib _ _).2 h
  · intro x' _ hx'
    split_ifs at hx' with h
    · obtain ⟨z, rfl⟩ := hsupp' x' hx'
      have hx : (if f (φ z) = f (φ y) then w (φ z) else 0) ≠ 0 := by
        rw [if_pos ((hiff z y).2 h), ← hw]
        exact hx'
      exact ⟨φ z, Finset.mem_univ _, hx, (hfib _ _).1 (hne _ hx).choose_spec.1⟩
    · exact absurd rfl hx'
  · intro x _ hx
    obtain ⟨hz, hf⟩ := (hne x hx).choose_spec
    have hf' : f' (φ' (hne x hx).choose) = f' (φ' y) := (hiff _ _).1 (by rw [hz]; exact hf)
    rw [if_pos hf, if_pos hf', hw, hz]

end Points

section Moves

variable {ι ι' X X' Y : Type*} [Fintype X] [Fintype X'] [DecidableEq X]
  {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*}
  [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]
  [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  [DecidableEq ι] [DecidableEq ι']
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'}
  {j : ι → ι'} {φ : X → X'} {W : Set X'} {w' : X' → ℤ} {ψ : X' → X}

section Curl

variable {κ : ι'} {ext : Bool → (ι → Bool) → ι' → Bool} {Z : X'} {b : Bool}
  (hMS' : ∀ (s' : ι' → Bool) (c' : ι'), s' c' = false →
    CubeCommutes.MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))

omit [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)] in
include hMS' in
/-- In both states over a state of the small cube the circles keep their weights. -/
theorem circleWeight_curl (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    (hW : ∀ z ∈ W, w' z = 0)
    (hψ : ∀ s z, w' z ≠ 0 → circ' (ext (!b) s) z = circ' (ext (!b) s) (φ (ψ z))) (t : Bool)
    (s : ι → Bool) (x : X) :
    circleWeight (circ' (ext t s)) w' (circ' (ext t s) (φ x)) =
      circleWeight (circ s) (circleWeight ψ w') (circ s x) := by
  have h := circleWeight_face φ ψ (hC.face.iff s) (hψ s) x
  by_cases ht : t = !b
  · rw [ht]
    exact h
  · obtain rfl : t = b := by cases t <;> cases b <;> simp_all
    rw [circleWeight_absorb (hC.absorb hMS' s).1 hW (hC.notMem x)]
    exact h

omit [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)] [DecidableEq X] [Fintype X]
  [∀ s, DecidableEq (Circ s)] in
/-- The small circle of a curl has weight zero. -/
theorem circleWeight_curl_zero (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    (hW : ∀ z ∈ W, w' z = 0) (s : ι → Bool) :
    ∀ z ∈ W, circleWeight (circ' (ext b s)) w' (circ' (ext b s) z) = 0 := fun _ hz =>
  circleWeight_small (hC.small s) hW hz

include hMS' in
/-- The matching of a curl whose small circle appears for the resolution `false` respects the
weights of circles given by weights of points. -/
theorem respects_of_curl_points_false (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z false)
    (hW : ∀ z ∈ W, w' z = 0)
    (hψ : ∀ s z, w' z ≠ 0 → circ' (ext true s) z = circ' (ext true s) (φ (ψ z)))
    (e : Gen Circ ⊕ Gen Circ ⊕ Gen Circ ≃ Gen Circ')
    (h₁ : ∀ k, Lift circ circ' (ext false) φ W false k (e (Sum.inl k)))
    (h₂ : ∀ k, Lift circ circ' (ext true) φ ∅ false k (e (Sum.inr (Sum.inl k))))
    (h₃ : ∀ r, Lift circ circ' (ext false) φ W true r (e (Sum.inr (Sum.inr r)))) :
    Respects (fun s => circleWeight (circ' s) w') e :=
  respects_of_curl_false (ε := fun s => circleWeight (circ s) (circleWeight ψ w')) hMS' hC
    (fun t s x => circleWeight_curl hMS' hC hW hψ t s x) (circleWeight_curl_zero hC hW) e h₁ h₂ h₃

include hMS' in
/-- The matching of a curl whose small circle appears for the resolution `true` respects the
weights of circles given by weights of points. -/
theorem respects_of_curl_points_true (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z true)
    (hW : ∀ z ∈ W, w' z = 0)
    (hψ : ∀ s z, w' z ≠ 0 → circ' (ext false s) z = circ' (ext false s) (φ (ψ z)))
    (e : Gen Circ ⊕ Gen Circ ⊕ Gen Circ ≃ Gen Circ')
    (h₁ : ∀ k, Lift circ circ' (ext false) φ ∅ false k (e (Sum.inl k)))
    (h₂ : ∀ k, Lift circ circ' (ext true) φ W true k (e (Sum.inr (Sum.inl k))))
    (h₃ : ∀ r, Lift circ circ' (ext true) φ W false r (e (Sum.inr (Sum.inr r)))) :
    Respects (fun s => circleWeight (circ' s) w') e :=
  respects_of_curl_true (ε := fun s => circleWeight (circ s) (circleWeight ψ w')) hMS' hC
    (fun t s x => circleWeight_curl hMS' hC hW hψ t s x) (circleWeight_curl_zero hC hW) e h₁ h₂ h₃

include hMS' in
/-- The generators left at a curl have the weights of the small cube. -/
theorem sameWeights_of_curl_points (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    (hW : ∀ z ∈ W, w' z = 0)
    (hψ : ∀ s z, w' z ≠ 0 → circ' (ext (!b) s) z = circ' (ext (!b) s) (φ (ψ z))) {R : Type*}
    {ℓ : Bool} {a : R → Gen Circ} {a' : R → Gen Circ'}
    (h : ∀ r, Lift circ circ' (ext b) φ W ℓ (a r) (a' r)) :
    SameWeights (fun s => circleWeight (circ s) (circleWeight ψ w'))
      (fun s => circleWeight (circ' s) w') a a' :=
  sameWeights_of_lift (hC.faceO hMS') (fun s x => circleWeight_curl hMS' hC hW hψ b s x)
    (circleWeight_curl_zero hC hW) h

end Curl

section Bigon

variable {a b : ι'} {A B : X'} {ext : (ι → Bool) → ι' → Bool}

omit [Fintype X] [DecidableEq X] [∀ s, Fintype (Circ s)] [∀ s, DecidableEq (Circ s)]
  [DecidableEq ι] in
/-- The matching of a bigon respects the weights of circles given by weights of points. -/
theorem respects_of_bigon_points (hB : IsBigon circ' p' q' a b W A B)
    (hW : ∀ z ∈ W, w' z = 0) (hFa : ∀ s, ext s a = false) (hFb : ∀ s, ext s b = true)
    (e : ({T : Gen Circ' // T.1 a = false ∧ T.1 b = false} ⊕
          {T : Gen Circ' // T.1 a = true ∧ T.1 b = true}) ⊕
        ({T : Gen Circ' // T.1 a = false ∧ T.1 b = false} ⊕
          {T : Gen Circ' // T.1 a = true ∧ T.1 b = true}) ⊕ Gen Circ ≃ Gen Circ')
    (h₀ : ∀ T, e (Sum.inl (Sum.inl T)) = T.1)
    (hU : ∀ T, UnitLift circ' a b W T.1 (e (Sum.inl (Sum.inr T))))
    (hK : ∀ T, CounitLift circ' a b W T.1 (e (Sum.inr (Sum.inl (Sum.inl T)))))
    (h₁ : ∀ T, e (Sum.inr (Sum.inl (Sum.inr T))) = T.1)
    (hR : ∀ r, Lift circ circ' ext φ ∅ false r (e (Sum.inr (Sum.inr r)))) :
    Respects (fun s => circleWeight (circ' s) w') e :=
  respects_of_bigon hB hFa hFb
    (fun s ha hb _ hz => circleWeight_small (hB.small s ha hb) hW hz)
    (fun s ha hb _ hz => circleWeight_absorb (hB.same_a s ha hb) hW hz)
    (fun s ha hb _ hz => circleWeight_absorb (hB.same_b s ha hb) hW hz) e h₀ hU hK h₁ hR

/-- The generators of the kept face of a bigon have the weights of the small cube. -/
theorem sameWeights_of_bigon_points (hF : IsFace circ p q circ' p' q' j ext φ ∅)
    (hψ : ∀ s z, w' z ≠ 0 → circ' (ext s) z = circ' (ext s) (φ (ψ z))) {R : Type*} {ℓ : Bool}
    {c : R → Gen Circ} {c' : R → Gen Circ'}
    (h : ∀ r, Lift circ circ' ext φ ∅ ℓ (c r) (c' r)) :
    SameWeights (fun s => circleWeight (circ s) (circleWeight ψ w'))
      (fun s => circleWeight (circ' s) w') c c' :=
  sameWeights_of_lift hF (fun s x => circleWeight_face φ ψ (hF.iff s) (hψ s) x)
    (fun _ o ho => absurd ho (Set.notMem_empty o)) h

end Bigon

section Triangle

variable {k₁ k₂ k₃ : ι} {b₃ : Bool} {V : Set X} {w : X → ℤ}

omit [∀ s, Fintype (Circ' s)] [DecidableEq X] in
/-- The matching of a cube with a triangle respects the weights of circles given by weights of
points. -/
theorem respects_of_triangle_points (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ V)
    (hV : ∀ z ∈ V, w z = 0)
    {e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
      (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ}
    (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ V e) :
    Respects (fun s => circleWeight (circ s) w) e :=
  respects_of_triangle hT
    (fun s h₁ h₂ h₃ _ hz => circleWeight_small (hT.small s h₁ h₂ h₃) hV hz)
    (fun s h₁ h₂ h₃ _ hz => by
      have hA := hT.absorbs₁ (s := update s k₁ false) (update_self k₁ false s)
        (by rw [update_of_ne hT.ne₁₂.symm, h₂]) (by rw [update_of_ne hT.ne₁₃.symm, h₃])
      rw [update_idem, update_eq_self_iff.2 h₁.symm] at hA
      exact circleWeight_absorb hA.same hV hz)
    (fun s h₁ h₂ h₃ _ hz => circleWeight_absorb (hT.absorbs₂ h₁ h₂ h₃).same hV hz) hM

variable {Circ'' : (ι → Bool) → Type*} [∀ s, Fintype (Circ'' s)] [∀ s, DecidableEq (Circ'' s)]
  {circ'' : ∀ s, X' → Circ'' s} {p'' q'' : ι → X'} {φ₁ : Y → X} {φ₂ : Y → X'}

omit [DecidableEq X] in
/-- The generators left by the matchings of the two cubes of a move across a triangle have the
same weights, when the weights of the two cubes vanish inside the triangles and agree at the
common points. -/
theorem sameWeights_of_triangle_points
    (hP : IsTrianglePair circ p q circ'' p'' q'' k₁ k₂ k₃ b₃ V W φ₁ φ₂)
    (hfib : ∀ y₁ y₂, φ₁ y₁ = φ₁ y₂ ↔ φ₂ y₁ = φ₂ y₂) (hV : ∀ z ∈ V, w z = 0)
    (hW : ∀ z ∈ W, w' z = 0) (hw : ∀ y, w' (φ₂ y) = w (φ₁ y))
    {β : Rest Circ k₁ k₂ k₃ b₃ ≃ Rest Circ'' k₁ k₂ k₃ b₃}
    (hβ : ∀ r, GenMatches φ₁ φ₂ circ circ'' r.1 (β r).1)
    (hst : ∀ r, (β r).1.1 = if r.1.1 k₃ = b₃ then r.1.1 else r.1.1 ∘ Equiv.swap k₁ k₂) :
    SameWeights (fun s => circleWeight (circ s) w) (fun s => circleWeight (circ'' s) w')
      (fun r : Rest Circ k₁ k₂ k₃ b₃ => r.1) (fun r => (β r).1) := by
  have hk : ∀ r : Rest Circ k₁ k₂ k₃ b₃, ∀ s' : ι → Bool,
      (s' = if r.1.1 k₃ = b₃ then r.1.1 else r.1.1 ∘ Equiv.swap k₁ k₂) → s' k₃ = r.1.1 k₃ := by
    intro r s' hs'
    rw [hs']
    split_ifs
    · rfl
    · rw [comp_apply, Equiv.swap_apply_of_ne_of_ne hP.tri.ne₁₃.symm hP.tri.ne₂₃.symm]
  refine sameWeights_of_genMatches hP.tri.surj hP.tri'.surj hβ (fun r r' => ?_) fun r y => ?_
  · have h1 := hk r _ (hst r)
    have h2 := hk r' _ (hst r')
    constructor
    · intro h
      rw [h] at h2
      have h3 : r'.1.1 k₃ = r.1.1 k₃ := h2.symm.trans h1
      rw [hst, hst, h3] at h
      split_ifs at h
      · exact h
      · exact (Equiv.swap k₁ k₂).surjective.injective_comp_right h
    · intro h
      rw [hst, hst, h]
  · exact circleWeight_matches hfib (hβ r).1.iff
      (fun x hx => hP.surj x fun h => hx (hV x h)) (fun x hx => hP.surj' x fun h => hx (hW x h))
      hw y

end Triangle

end Moves

section Cover

open Diagram Diagram.PD

variable {D D' : PD} {f : D.Crossing → D'.Crossing} {ext : D.State → D'.State}
  {φ : D.Edge → D'.Edge} {O : Set D'.Edge}

/-- Let a cube of a code `D` be a face of the cube of a code `D'`, such that for every dart at a
kept crossing one arc of `D` is carried to its circle in every state of the face.  Then one map
of arcs carries every arc off the spectator to its circle in every state of the face. -/
theorem exists_uniform_cover {p q : D.Crossing → D.Edge} {p' q' : D'.Crossing → D'.Edge}
    (hF : IsFace D.circleOf p q D'.circleOf p' q' f ext φ O) (hO : ∃ z, z ∉ O)
    (hkept : ∀ u : D'.Dart, (∃ c, f c = u.1) → ∃ x, ∀ t, D'.circleOf (ext t) (φ x) =
      D'.dartCircle (ext t) u) :
    ∃ ψ : D'.Edge → D.Edge, ∀ t, ∀ z, z ∉ O →
      D'.circleOf (ext t) z = D'.circleOf (ext t) (φ (ψ z)) := by
  classical
  suffices h : ∀ z, z ∉ O → ∃ x, ∀ t, D'.circleOf (ext t) z = D'.circleOf (ext t) (φ x) by
    obtain ⟨z₀, hz₀⟩ := hO
    refine ⟨fun z => if hz : z ∉ O then (h z hz).choose else (h z₀ hz₀).choose, fun t z hz => ?_⟩
    simp only [dif_pos hz]
    exact (h z hz).choose_spec t
  intro z hz
  let t₀ : D.State := fun _ => false
  obtain ⟨x₀, hx₀⟩ := hF.cover t₀ z hz
  induction z using D'.edge_cases with
  | dart u =>
    rw [circleOf_edgeOf] at hx₀
    -- the passages that are the same in all states of the face
    let g : D'.Dart → D'.Dart := fun v =>
      if ∃ c, f c = v.1 then v else D'.smooth (ext t₀) v
    have hg : ∀ {v v' : D'.Dart}, Linked D'.edge g v v' →
        ∀ t, D'.dartCircle (ext t) v = D'.dartCircle (ext t) v' := by
      intro v v' hl t
      refine Linked.rec_on (r := fun v v' => D'.dartCircle (ext t) v = D'.dartCircle (ext t) v')
        ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ ?_ ?_ hl
      · intro v
        exact (D'.dartCircle_edge _ v).symm
      · intro v
        show D'.dartCircle (ext t) v =
          D'.dartCircle (ext t) (if ∃ c, f c = v.1 then v else D'.smooth (ext t₀) v)
        split_ifs with hv
        · rfl
        · rw [D'.smooth_of_state_eq (hF.ext_off t₀ t v.1 fun c hc => hv ⟨c, hc⟩)]
          exact (D'.dartCircle_smooth _ v).symm
    by_cases hu : ∃ v, (∃ c, f c = v.1) ∧ Linked D'.edge g u v
    · obtain ⟨v, hv, huv⟩ := hu
      obtain ⟨x, hx⟩ := hkept v hv
      exact ⟨x, fun t => by rw [hx, circleOf_edgeOf]; exact hg huv t⟩
    · -- the circle of `u` stays at the erased crossings
      have hcl : ∀ {v}, Linked D'.edge (D'.smooth (ext t₀)) u v → Linked D'.edge g u v := by
        intro v hl
        refine (Linked.rec_on (r := fun v v' => Linked D'.edge g u v ↔ Linked D'.edge g u v')
          ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩ ?_ ?_ hl).1
          (Linked.refl _ _ _)
        · intro v
          exact ⟨fun h => h.trans (linked_left _ _ v), fun h => h.trans (linked_left _ _ v).symm⟩
        · intro v
          constructor
          · intro h
            have hv : ¬ ∃ c, f c = v.1 := fun hv => hu ⟨v, hv, h⟩
            have h' := h.trans (linked_right D'.edge g v)
            rwa [show g v = D'.smooth (ext t₀) v from if_neg hv] at h'
          · intro h
            have hv : ¬ ∃ c, f c = v.1 := fun hv => hu ⟨_, by rwa [D'.smooth_fst], h⟩
            have h' := linked_right D'.edge g v
            rw [show g v = D'.smooth (ext t₀) v from if_neg hv] at h'
            exact h.trans h'.symm
      refine ⟨x₀, fun t => ?_⟩
      generalize φ x₀ = z' at hx₀ ⊢
      induction z' using D'.edge_cases with
      | dart d =>
        rw [circleOf_edgeOf] at hx₀
        rw [circleOf_edgeOf, circleOf_edgeOf]
        exact hg (hcl ((dartCircle_eq_iff_linked D' _ _ _).1 hx₀)) t
      | loop l => exact absurd hx₀ Sum.inl_ne_inr
  | loop l =>
    refine ⟨x₀, fun t => ?_⟩
    generalize φ x₀ = z' at hx₀ ⊢
    induction z' using D'.edge_cases with
    | dart d => exact absurd hx₀ Sum.inr_ne_inl
    | loop l' => exact congrArg Sum.inr (Sum.inr_injective hx₀)

end Cover

end WeightedCube

end KhovanovB
