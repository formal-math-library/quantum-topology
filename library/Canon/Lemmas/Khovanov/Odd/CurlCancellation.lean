/-
The first Reidemeister move for the odd cube: the cancellation at a curl.
-/
import Canon.Lemmas.Khovanov.Odd.BigonCancellation
import Canon.Lemmas.Khovanov.CurlCube
import Canon.Lemmas.Khovanov.Odd.CircleComparison
import Mathlib.Algebra.Ring.NegOnePow

/-!
# A curl in the odd cube

Let a cube of circles have a curl at the crossing `κ` with small circle `W`, present for the
resolution `b` of `κ`.  The edge at `κ` cancels one of the two labels of the small circle against
the layer without it.  The layer that is left is carried to the layer without the small circle by
`x ↦ z ∧ φ⌋x` if the small circle is merged by the edge, and by `x ↦ z ∧ x` if it is split off,
where `z` is the difference of a point of the small circle and the point `Z` next to it and `φ` is
the indicator of the small circle.  On a square over the edge at `κ` the anticommutation of the
face turns the signs of one layer into those of the other up to a sign at every vertex.

## Main results

* `KhovanovOdd.nonempty_homologyEquiv_curl_merge`: a small circle at the resolution `0`; the
  homology of the large cube in degree `i` and quantum degree `j` is that of the other layer in
  degree `i` and quantum degree `j + 2`.
* `KhovanovOdd.nonempty_homologyEquiv_curl_split`: a small circle at the resolution `1`; the
  homology of the large cube in degree `i + 1` and quantum degree `j` is that of the other layer
  in degree `i` and quantum degree `j - 2`.
-/

namespace KhovanovOdd

open ExteriorAlgebra KhovanovB Function
open CliffordAlgebra (contractLeft)

variable {R : Type*} [CommRing R] {X : Type*} [Fintype X] [DecidableEq X]

/-- A piece of one division lies in the piece of another with the same exterior degree, when the
point spaces do. -/
theorem pointPiece_le {A B : Type*} [Fintype A] [Fintype B] {f : X → A} {g : X → B}
    (hle : pointSpace R f ≤ pointSpace R g) {n j m l : ℤ}
    (h : n - Fintype.card A - j = m - Fintype.card B - l) :
    pointPiece R f n j ≤ pointPiece R g m l := by
  by_cases hd : ∃ d : ℕ, 2 * (Fintype.card X : ℤ) - 2 * d - Fintype.card A + n = j
  · obtain ⟨d, hd⟩ := hd
    rw [pointPiece_eq _ hd, pointPiece_eq _ (d := d) (by omega)]
    exact inf_le_inf_right _ hle
  · push Not at hd
    rw [pointPiece_eq_bot _ hd]
    exact bot_le

/-- The contraction with the indicator of a circle raises the quantum degree of a piece by two. -/
theorem contractLeft_mem_pointPiece {A : Type*} [Fintype A] [DecidableEq A] (f : X → A) (a : A)
    {n j : ℤ} {ω : ExteriorAlgebra R (X → R)} (hω : ω ∈ pointPiece R f n j) :
    contractLeft (circleIndicator R f a) ω ∈ pointPiece R f n (j + 2) := by
  by_cases hd : ∃ d : ℕ, 2 * (Fintype.card X : ℤ) - 2 * d - Fintype.card A + n = j
  · obtain ⟨d, hd⟩ := hd
    rw [pointPiece_eq _ hd, Submodule.mem_inf] at hω
    obtain ⟨h1, h0⟩ := contractLeft_mem_exteriorPower_sub_one (circleIndicator R f a) hω.2
    cases d with
    | zero => rw [h0 rfl]; exact zero_mem _
    | succ e =>
      rw [pointPiece_eq _ (d := e) (by push_cast at hd; omega)]
      exact ⟨contractLeft_mem_pointSpace f a hω.1, h1⟩
  · push Not at hd
    rw [pointPiece_eq_bot _ hd, Submodule.mem_bot] at hω
    rw [hω, map_zero]
    exact zero_mem _

/-- Multiplication by the difference of the marked points keeps a piece of the finer division in
the coarser one, at the same height, lowering the quantum degree by one. -/
theorem ι_mul_mem_pointPiece {A B : Type*} [Fintype A] [Fintype B] {f : X → A}
    {g : X → B} {p q : X} (h : CubeCommutes.Refines f g p q)
    (hcard : Fintype.card A = Fintype.card B + 1) {n j : ℤ} {ω : ExteriorAlgebra R (X → R)}
    (hω : ω ∈ pointPiece R f n j) :
    ι R (pointDiff R p q) * ω ∈ pointPiece R g n (j - 1) := by
  by_cases hd : ∃ d : ℕ, 2 * (Fintype.card X : ℤ) - 2 * d - Fintype.card A + n = j
  · obtain ⟨d, hd⟩ := hd
    rw [pointPiece_eq _ hd, Submodule.mem_inf] at hω
    rw [pointPiece_eq _ (d := d + 1) (by omega)]
    exact ⟨Refines.ι_mul_mem h hω.1, ι_mul_mem_exteriorPower _ hω.2⟩
  · push Not at hd
    rw [pointPiece_eq_bot _ hd, Submodule.mem_bot] at hω
    rw [hω, mul_zero]
    exact zero_mem _

variable {I I' : Type*} [DecidableEq I] [Fintype I] [DecidableEq I'] [Fintype I']
  {X₀ : Type*} {Circ₀ : (I → Bool) → Type*} {circ₀ : ∀ s, X₀ → Circ₀ s} {p₀ q₀ : I → X₀}
  {Circ : (I' → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]
  {circ : ∀ s, X → Circ s} {p q : I' → X} {ε : (I' → Bool) → I' → ℤˣ} {f : I → I'} {κ : I'}
  {ext : Bool → (I → Bool) → I' → Bool} {φ : X₀ → X} {W : Set X} {Z : X} {b : Bool}

omit [Fintype X] [DecidableEq X] [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] [Fintype I]
  [Fintype I'] in
/-- The two layers of a curl are joined by the edge at its crossing. -/
theorem curl_update_κ (hC : CubeFace.IsCurl circ₀ p₀ q₀ circ p q f κ ext φ W Z b) (s t : Bool)
    (v : I → Bool) : update (ext s v) κ t = ext t v := by
  funext c
  rcases hC.cases c with rfl | ⟨c₀, rfl⟩
  · rw [update_self, hC.ext_κ]
  · rw [update_of_ne (hC.j_ne c₀), hC.ext_j, hC.ext_j]

omit [Fintype X] [DecidableEq X] [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] [Fintype I]
  [Fintype I'] in
/-- The layer of a curl in which the small circle is present is finer, by the difference of a
point of the small circle and the point `Z`, and the edge at the crossing of the curl multiplies
or includes accordingly. -/
theorem curl_refines (hC : CubeFace.IsCurl circ₀ p₀ q₀ circ p q f κ ext φ W Z b)
    (hP : IsPointCube circ p q) {w : X} (hw : w ∈ W) (v : I → Bool) :
    CubeCommutes.Refines (circ (ext b v)) (circ (ext (!b) v)) w Z := by
  have h := hP (ext false v) κ (hC.ext_κ false v)
  rw [curl_update_κ hC] at h
  have hWW : ∀ u ∈ W, circ (ext b v) u = circ (ext b v) w := fun u hu =>
    (hC.small v u hu w).2 hw
  have hZw : circ (ext b v) w ≠ circ (ext b v) Z := fun e =>
    hC.Z_notMem ((hC.small v w hw Z).1 e)
  have key : CubeCommutes.Refines (circ (ext b v)) (circ (ext (!b) v)) (p κ) (q κ) := by
    have hne : circ (ext b v) (p κ) ≠ circ (ext b v) (q κ) := by
      rcases hC.pq_κ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hWW _ h1, h2]; exact hZw
      · rw [hWW _ h1, h2]; exact hZw.symm
    cases b
    · exact h.merge hne
    · rcases h with h | h
      · exact absurd h.2.1 hne
      · exact h
  rcases hC.pq_κ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e := hWW _ h1
    rw [h2] at key
    refine ⟨hZw, ?_, fun x y => ?_⟩
    · rw [← key.of_fine_eq e]; exact key.2.1
    · rw [key.2.2 x y, e]
  · have e := hWW _ h1
    rw [h2] at key
    refine ⟨hZw, ?_, fun x y => ?_⟩
    · rw [← key.of_fine_eq e]; exact key.2.1.symm
    · rw [key.2.2 x y, e]
      tauto

/-- The vertex sign that turns the signs of one layer into those of the other: it changes along
the edges that split, and not along those that merge. -/
def splitSign (v : I' → Bool) [Fintype (Circ v)] : ℤˣ :=
  ((ModCube.weight v + Fintype.card (Circ v)) / 2).negOnePow

omit [Fintype X] [DecidableEq X] in
/-- The vertex sign along an edge. -/
theorem splitSign_update (hP : IsPointCube circ p q) (hsurj : ∀ s, Surjective (circ s))
    {v : I' → Bool} {c : I'} (hc : v c = false) :
    splitSign (Circ := Circ) (update v c true) =
      (if circ v (p c) = circ v (q c) then -1 else 1) * splitSign (Circ := Circ) v := by
  unfold splitSign
  rw [ModCube.weight_update hc]
  rcases hP.card_update hsurj hc with ⟨he, hk⟩ | ⟨he, hk⟩
  · rw [if_neg he, one_mul]
    congr 2
    omega
  · rw [if_pos he, show ((ModCube.weight v + 1 + Fintype.card (Circ (update v c true))) / 2 : ℤ) =
        (ModCube.weight v + Fintype.card (Circ v)) / 2 + 1 by omega, Int.negOnePow_succ,
      neg_one_mul]

omit [Fintype X] [DecidableEq X] [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] in
/-- The weight of a state of a layer of a curl. -/
theorem curl_weight (hC : CubeFace.IsCurl circ₀ p₀ q₀ circ p q f κ ext φ W Z b) (t : Bool)
    (v : I → Bool) : ModCube.weight (ext t v) = ModCube.weight v + if t then 1 else 0 := by
  have e : (Finset.univ.filter fun c => ext t v c = true) =
      (if t then {κ} else ∅) ∪ ((Finset.univ.filter fun c => v c = true).image f) := by
    ext c
    rcases hC.cases c with rfl | ⟨c₀, rfl⟩
    · cases t <;> simp [hC.ext_κ, hC.j_ne]
    · cases t <;> simp [hC.ext_j, hC.face.inj.eq_iff, hC.j_ne c₀]
  rw [ModCube.weight, ModCube.weight, e]
  cases t
  · simp [Finset.card_image_of_injective _ hC.face.inj]
  · rw [if_pos rfl, if_pos rfl, Finset.card_union_of_disjoint (by simp [hC.j_ne]),
      Finset.card_singleton, Finset.card_image_of_injective _ hC.face.inj]
    push_cast
    ring

omit [∀ s, DecidableEq (Circ s)] [Fintype X] [Fintype I] [Fintype I'] [DecidableEq X] [∀ s, Fintype (Circ s)] in
/-- Off the crossing of a curl an edge has the same kind in the two layers. -/
theorem curl_kind (hC : CubeFace.IsCurl circ₀ p₀ q₀ circ p q f κ ext φ W Z b)
    (hP : IsPointCube circ p q) (v : I → Bool) (c : I) :
    circ (ext (!b) v) (p (f c)) = circ (ext (!b) v) (q (f c)) ↔
      circ (ext b v) (p (f c)) = circ (ext b v) (q (f c)) := by
  obtain ⟨w, hw⟩ := hC.nonempty
  have h := curl_refines hC hP hw v
  have hn : ∀ u, u ∉ W → circ (ext b v) u ≠ circ (ext b v) w := fun u hu e =>
    hu ((hC.small v w hw u).1 e.symm)
  rw [h.2.2 _ _]
  constructor
  · rintro (e | ⟨h1, h2⟩)
    · exact e
    · exact (h1.resolve_left (hn _ (hC.pq_other c).1)).trans
        (h2.resolve_left (hn _ (hC.pq_other c).2)).symm
  · exact Or.inl

omit [Fintype I] [Fintype I'] [∀ s, Fintype (Circ s)] in
/-- The indicator of the small circle is the same along the edges of its layer. -/
theorem curl_indicator (hC : CubeFace.IsCurl circ₀ p₀ q₀ circ p q f κ ext φ W Z b) {w : X}
    (hw : w ∈ W) (v v' : I → Bool) :
    circleIndicator R (circ (ext b v)) (circ (ext b v) w) =
      circleIndicator R (circ (ext b v')) (circ (ext b v') w) :=
  circleIndicator_congr fun x =>
    (eq_comm.trans (hC.small v w hw x)).trans (eq_comm.trans (hC.small v' w hw x)).symm

omit [Fintype I] [Fintype I'] [∀ s, Fintype (Circ s)] in
/-- An edge off the crossing of a curl passes the contraction with the small circle up to sign:
it commutes if it splits and anticommutes if it merges. -/
theorem contractLeft_pointEdge (hC : CubeFace.IsCurl circ₀ p₀ q₀ circ p q f κ ext φ W Z b)
    {w : X} (hw : w ∈ W) (v : I → Bool) (c : I) (x : ExteriorAlgebra R (X → R)) :
    contractLeft (circleIndicator R (circ (ext b v)) (circ (ext b v) w))
        (pointEdge R circ p q (ext b v) (f c) x) =
      (if circ (ext b v) (p (f c)) = circ (ext b v) (q (f c)) then (1 : ℤ) else -1) •
        pointEdge R circ p q (ext b v) (f c)
          (contractLeft (circleIndicator R (circ (ext b v)) (circ (ext b v) w)) x) := by
  by_cases he : circ (ext b v) (p (f c)) = circ (ext b v) (q (f c))
  · rw [pointEdge_of_eq he, pointEdge_of_eq he, if_pos he, one_smul]
  · have hn : ∀ u, u ∉ W → circ (ext b v) u ≠ circ (ext b v) w := fun u hu e =>
      hu ((hC.small v w hw u).1 e.symm)
    rw [pointEdge_of_ne he, pointEdge_of_ne he, if_neg he, contractLeft_ι_mul',
      circleIndicator_pointDiff, if_neg (hn _ (hC.pq_other c).1),
      if_neg (hn _ (hC.pq_other c).2), sub_zero, zero_smul, zero_sub, neg_one_smul]

omit [DecidableEq I'] [Fintype I] [Fintype I'] [Fintype X] [∀ s, Fintype (Circ s)] in
/-- An edge passes multiplication by a vector up to sign: it commutes if it splits and
anticommutes if it merges. -/
theorem pointEdge_ι_mul (v : I' → Bool) (c : I') (u : X → R) (x : ExteriorAlgebra R (X → R)) :
    pointEdge R circ p q v c (ι R u * x) =
      (if circ v (p c) = circ v (q c) then (1 : ℤ) else -1) •
        (ι R u * pointEdge R circ p q v c x) := by
  by_cases he : circ v (p c) = circ v (q c)
  · rw [pointEdge_of_eq he, pointEdge_of_eq he, if_pos he, one_smul]
  · rw [pointEdge_of_ne he, pointEdge_of_ne he, if_neg he, neg_one_smul, ι_mul_ι_mul_swap]

omit [Fintype X] [Fintype I] [Fintype I'] [∀ s, Fintype (Circ s)] in
/-- The maps of an edge in the two layers of a curl agree. -/
theorem curl_pointEdge (hC : CubeFace.IsCurl circ₀ p₀ q₀ circ p q f κ ext φ W Z b)
    (hP : IsPointCube circ p q) (v : I → Bool) (c : I) (x : ExteriorAlgebra R (X → R)) :
    pointEdge R circ p q (ext (!b) v) (f c) x = pointEdge R circ p q (ext b v) (f c) x := by
  by_cases he : circ (ext b v) (p (f c)) = circ (ext b v) (q (f c))
  · rw [pointEdge_of_eq he, pointEdge_of_eq ((curl_kind hC hP v c).2 he)]
  · rw [pointEdge_of_ne he, pointEdge_of_ne fun e => he ((curl_kind hC hP v c).1 e)]

omit [Fintype X] [Fintype I] [Fintype I'] [∀ s, Fintype (Circ s)] in
/-- The edge at the crossing of a curl that merges the small circle multiplies by the difference
of a point of the circle and `Z`, up to one sign for all states. -/
theorem exists_sign_curl_edge (hC : CubeFace.IsCurl circ₀ p₀ q₀ circ p q f κ ext φ W Z false)
    {w : X} (hw : w ∈ W) :
    ∃ σ : ℤˣ, ∀ v, ∀ ω ∈ pointSpace R (circ (ext false v)),
      pointEdge R circ p q (ext false v) κ ω = (σ : ℤ) • (ι R (pointDiff R w Z) * ω) := by
  have hne : ∀ v, circ (ext false v) (p κ) ≠ circ (ext false v) (q κ) := fun v e => by
    rcases hC.pq_κ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hC.Z_notMem ((hC.small v _ h1 Z).1 (h2 ▸ e))
    · exact hC.Z_notMem ((hC.small v _ h1 Z).1 (h2 ▸ e).symm)
  rcases hC.pq_κ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨1, fun v ω hω => ?_⟩
    have h0 := mem_pointSpace.1 hω _ _ ((hC.small v _ h1 w).2 hw)
    rw [pointEdge_of_ne (hne v), h2, ← pointDiff_add R (p κ) w Z, map_add, add_mul, h0, zero_add,
      Units.val_one, one_smul]
  · refine ⟨-1, fun v ω hω => ?_⟩
    have h0 := mem_pointSpace.1 hω _ _ ((hC.small v _ h1 w).2 hw)
    rw [pointEdge_of_ne (hne v), h2, ← neg_pointDiff R (q κ) Z, ← pointDiff_add R (q κ) w Z,
      map_neg, map_add, neg_mul, add_mul, h0, zero_add, Units.val_neg, Units.val_one,
      neg_one_smul]

/-- **The first move in the odd cube, the small circle at the resolution `0`.**  The homology of
the cube of quantum degree `j` in degree `i` is that of the layer without the small circle of
quantum degree `j + 2` in degree `i`. -/
theorem nonempty_homologyEquiv_curl_merge (hP : IsPointCube circ p q)
    (hsurj : ∀ s, Surjective (circ s)) (hε : IsOddSign R circ p q ε)
    (hC : CubeFace.IsCurl circ₀ p₀ q₀ circ p q f κ ext φ W Z false) (j i : ℤ) :
    Nonempty ((circleCube hP hsurj hε j).Homology i ≃ₗ[R]
      ((circleCube hP hsurj hε (j + 2)).restrictFace f hC.face.inj (ext true) (hC.ext_j true)
        (fun t c v => hC.ext_update true t c v)).Homology i) := by
  classical
  obtain ⟨w, hw⟩ := hC.nonempty
  obtain ⟨σ, hσ⟩ := exists_sign_curl_edge (R := R) hC hw
  let L : (I' → Bool) → Fin 3 := fun v => if v κ = true then 2 else 1
  have hextv : ∀ v : I' → Bool, v = ext (v κ) (fun c => v (f c)) := fun v => funext fun c => by
    rcases hC.cases c with rfl | ⟨c₀, rfl⟩
    · rw [hC.ext_κ]
    · rw [hC.ext_j]
  have hsm : ∀ v : I' → Bool, v κ = false → ∀ u ∈ W, ∀ y, circ v u = circ v y ↔ y ∈ W := by
    intro v hv u hu y
    rw [hextv v, hv]
    exact hC.small _ u hu y
  have hL : LevelsClosed circ p q (fun _ => w) L := by
    intro v c hc
    cases hv : v κ with
    | true =>
      have hcκ : c ≠ κ := fun h => by simp [h, hv] at hc
      exact Or.inr (Or.inl (by simp [L, update_of_ne hcκ.symm, hv]))
    | false =>
      by_cases hcκ : c = κ
      · exact Or.inr (Or.inl (by simp [L, hcκ]))
      · obtain ⟨c₀, rfl⟩ := (hC.cases c).resolve_left hcκ
        refine Or.inr (Or.inr ⟨by simp [L, hv],
          by simp [L, update_of_ne (Ne.symm hcκ), hv], ?_, ?_, fun x => ?_⟩)
        · exact fun e => (hC.pq_other c₀).1 ((hsm v hv w hw _).1 e.symm)
        · exact fun e => (hC.pq_other c₀).2 ((hsm v hv w hw _).1 e.symm)
        · exact (eq_comm.trans (hsm v hv w hw x)).trans (eq_comm.trans
            (hsm _ (by rw [update_of_ne (Ne.symm hcκ), hv]) w hw x)).symm
  have hnone : LevelsClosed circ p q (fun _ => w) fun _ => (0 : Fin 3) :=
    fun v c _ => Or.inl rfl
  have hK : (circleCube hP hsurj hε j).RelAcyclic (levelPart R circ (fun _ => w) j L)
      fun _ => ⊥ := by
    have hbot : levelPart R circ (fun _ => w) j (fun _ => (0 : Fin 3)) = fun _ => ⊥ := by
      funext v
      rw [levelPart, if_pos rfl]
    rw [← hbot]
    refine relAcyclic_levelPart hP hsurj hε j hL hnone κ fun v hv => ?_
    refine Or.inr (Or.inl ⟨by simp [L, hv], rfl, by simp [L], rfl, ?_⟩)
    rcases hC.pq_κ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun e => hC.Z_notMem ((hsm v hv _ h1 Z).1 (h2 ▸ e)),
        Or.inl ((hsm v hv w hw _).2 h1)⟩
    · exact ⟨fun e => hC.Z_notMem ((hsm v hv _ h1 Z).1 (h2 ▸ e).symm),
        Or.inr ((hsm v hv w hw _).2 h1)⟩
  have hR : ∀ t, CubeCommutes.Refines (circ (ext false t)) (circ (ext true t)) w Z := fun t =>
    curl_refines hC hP hw t
  have hz : ∀ t, circleIndicator R (circ (ext false t)) (circ (ext false t) w)
      (pointDiff R w Z) = 1 := fun t => Refines.circleIndicator_apply (hR t)
  have hcard : ∀ t, Fintype.card (Circ (ext false t)) = Fintype.card (Circ (ext true t)) + 1 :=
    fun t => card_circles_of_refines (hR t) (hsurj _) (hsurj _)
  let η : (I → Bool) → ℤˣ := fun t => ε (ext false t) κ * splitSign (Circ := Circ) (ext false t)
  let g : (I → Bool) → ExteriorAlgebra R (X → R) →ₗ[R] ExteriorAlgebra R (X → R) := fun t =>
    ((η t : ℤˣ) : ℤ) • (LinearMap.mulLeft R (ι R (pointDiff R w Z)) ∘ₗ
      contractLeft (circleIndicator R (circ (ext false t)) (circ (ext false t) w)))
  have hmem : ∀ t, ∀ x ∈ pointPiece R (circ (ext false t)) (ModCube.weight (ext false t)) j,
      ι R (pointDiff R w Z) *
          contractLeft (circleIndicator R (circ (ext false t)) (circ (ext false t) w)) x ∈
        pointPiece R (circ (ext true t)) (ModCube.weight (ext true t)) (j + 2) := by
    intro t x hx
    have h1 := ι_mul_mem_pointPiece (hR t) (hcard t)
      (contractLeft_mem_pointPiece _ (circ (ext false t) w) hx)
    refine pointPiece_le le_rfl ?_ h1
    rw [curl_weight hC true, curl_weight hC false]
    simp only [if_true, Bool.false_eq_true, if_false]
    ring
  have hη : ∀ t, ((η t : ℤˣ) : ℤ) * ((η t : ℤˣ) : ℤ) = 1 := fun t => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hobj : ∀ v, (circleCube hP hsurj hε j).obj v =
      pointPiece R (circ v) (ModCube.weight v) j := fun _ => rfl
  suffices h : Nonempty ((circleCube hP hsurj hε j).Homology (i + 0) ≃ₗ[R]
      ((circleCube hP hsurj hε (j + 2)).restrictFace f hC.face.inj (ext true) (hC.ext_j true)
        (fun t c v => hC.ext_update true t c v)).Homology i) by
    rwa [add_zero] at h
  refine ModCube.nonempty_homologyEquiv_of_face (N := (circleCube hP hsurj hε j).obj)
    (fun _ => le_rfl) (circleCube hP hsurj hε j).isStable_obj
    (fun v => levelPart_le _ j L v) (ModCube.RelAcyclic.refl _) hK (ext false)
    (fun t t' h => funext fun c => by rw [← hC.ext_j false t c, ← hC.ext_j false t' c, h]) f
    hC.face.inj (hC.ext_j false) (fun t c v => hC.ext_update false t c v) 0
    (fun t => by rw [curl_weight hC]; simp) (fun v hv => ?_) (fun t c hc hcf => ?_) g
    (fun t x hx => ?_) (fun t y hy => ?_) (fun t x hx => ?_) (fun t c htc x hx => ?_) i
  · have hvκ : v κ = true := by
      by_contra h
      exact hv ⟨fun c => v (f c), by
        conv_rhs => rw [hextv v, eq_false_of_ne_true h]⟩
    rw [hobj, levelPart, if_neg (by simp [L, hvκ]), if_neg (by simp [L, hvκ])]
  · have : c = κ := (hC.cases c).resolve_right hcf
    rw [this, hC.ext_κ] at hc
    exact Bool.noConfusion hc
  · exact zsmul_mem (hmem t x hx) _
  · have h0 := ((Refines.mem_pointSpace_coarse (hR t)).1 (Submodule.mem_inf.1 hy).1).2
    refine ⟨((η t : ℤˣ) : ℤ) • y, ?_, ?_⟩
    · refine zsmul_mem (pointPiece_le (Refines.pointSpace_le (hR t)) ?_ hy) _
      rw [curl_weight hC true, curl_weight hC false, hcard t]
      simp only [if_true, Bool.false_eq_true, if_false]
      push_cast
      ring
    · simp only [g, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        map_zsmul, smul_smul, hη, one_smul]
      exact mul_contractLeft_of_mul_eq_zero (hz t) h0
  · rw [levelPart, if_neg (by simp [L, hC.ext_κ]), if_pos (by simp [L, hC.ext_κ]),
      Submodule.mem_inf, mem_smallPart]
    simp only [g, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    constructor
    · intro h
      have h' : ι R (pointDiff R w Z) *
          contractLeft (circleIndicator R (circ (ext false t)) (circ (ext false t) w)) x = 0 := by
        have := congrArg (fun u => ((η t : ℤˣ) : ℤ) • u) h
        simpa only [smul_smul, hη, one_smul, smul_zero] using this
      have := congrArg
        (contractLeft (circleIndicator R (circ (ext false t)) (circ (ext false t) w))) h'
      rw [contractLeft_ι_mul', hz t, one_smul, CliffordAlgebra.contractLeft_contractLeft,
        mul_zero, sub_zero, map_zero] at this
      exact ⟨hx, this⟩
    · rintro ⟨-, h⟩
      rw [h, mul_zero, smul_zero]
  · have hu : ext false (update t c true) = update (ext false t) (f c) true :=
      hC.ext_update false t c true
    have hc' : ext false t (f c) = false := (hC.ext_j false t c).trans htc
    set P := pointEdge R circ p q (ext false t) (f c) with hPdef
    set hφ := contractLeft (Q := (0 : QuadraticForm R (X → R)))
      (circleIndicator R (circ (ext false t)) (circ (ext false t) w)) with hhφ
    have hx' : x ∈ pointSpace R (circ (ext false t)) := (Submodule.mem_inf.1 hx).1
    set y := ι R (pointDiff R w Z) * hφ x with hy
    set s : ℤ :=
      if circ (ext false t) (p (f c)) = circ (ext false t) (q (f c)) then (1 : ℤ) else -1 with hs
    have hss : s * s = 1 := by rw [hs]; split_ifs <;> norm_num
    -- the composite of the two maps in front of `x`
    have hgP : ι R (pointDiff R w Z) *
        contractLeft (circleIndicator R (circ (ext false (update t c true)))
          (circ (ext false (update t c true)) w)) (P x) = P y := by
      rw [curl_indicator hC hw (update t c true) t, hPdef, contractLeft_pointEdge hC hw,
        hy, pointEdge_ι_mul, mul_smul_comm]
    -- the face over the edge
    have hface := hε (ext false t) κ (f c) (hC.j_ne c).symm (hC.ext_κ false t) hc' (hφ x)
      (contractLeft_mem_pointSpace _ _ hx')
    have e1 : update (ext false t) κ true = ext true t := curl_update_κ hC false true t
    have hP1 : ∀ u, pointEdge R circ p q (ext true t) (f c) u = P u :=
      curl_pointEdge hC hP t c
    rw [hσ t _ (contractLeft_mem_pointSpace _ _ hx'), e1, map_zsmul,
      hP1, ← hu, hσ _ (P (hφ x)) (by
        rw [hu]
        exact hP.pointEdge_mem hc' (contractLeft_mem_pointSpace _ _ hx'))] at hface
    have e2 : P y = s • (ι R (pointDiff R w Z) * P (hφ x)) := by
      rw [hy, hPdef, pointEdge_ι_mul]
    have e3 : ι R (pointDiff R w Z) * P (hφ x) = s • P y := by
      rw [e2, smul_smul, hss, one_smul]
    rw [← hy, e3, smul_smul, smul_smul, smul_smul] at hface
    have hθ := splitSign_update hP hsurj hc' (Circ := Circ)
    rw [← hu] at hθ
    show ((η (update t c true) : ℤˣ) : ℤ) • (ι R (pointDiff R w Z) *
        contractLeft (circleIndicator R (circ (ext false (update t c true)))
          (circ (ext false (update t c true)) w))
          (((ε (ext false t) (f c) : ℤˣ) : ℤ) • P x)) =
      ((ε (ext true t) (f c) : ℤˣ) : ℤ) • pointEdge R circ p q (ext true t) (f c)
        (((η t : ℤˣ) : ℤ) • y)
    rw [map_zsmul, mul_smul_comm, hgP, map_zsmul, hP1, smul_smul,
      smul_smul]
    have hsθ : (splitSign (Circ := Circ) (ext false (update t c true)) : ℤ) =
        -s * (splitSign (Circ := Circ) (ext false t) : ℤ) := by
      rw [hθ, Units.val_mul, hs]
      split_ifs <;> simp
    have hσσ : (σ : ℤ) * (σ : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    -- compare the two coefficients through the face
    have hcoef : ∀ u v : ℤ, u • P y + v • P y = 0 → v • P y = (-u) • P y := fun u v h => by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right h
    have hrel := hcoef _ _ hface
    simp only [η, Units.val_mul]
    rw [hsθ]
    simp only [Units.val_mul] at hrel
    calc _ = (-(splitSign (Circ := Circ) (ext false t) : ℤ) * (σ : ℤ)) •
          ((((ε (ext false t) (f c) : ℤˣ) : ℤ) *
              ((ε (ext false (update t c true)) κ : ℤˣ) : ℤ) * (σ : ℤ) * s) • P y) := by
            rw [smul_smul]
            congr 1
            linear_combination (((ε (ext false t) (f c) : ℤˣ) : ℤ) *
              ((ε (ext false (update t c true)) κ : ℤˣ) : ℤ) * s *
              (splitSign (Circ := Circ) (ext false t) : ℤ)) * hσσ
      _ = (-(splitSign (Circ := Circ) (ext false t) : ℤ) * (σ : ℤ)) •
          ((-(((ε (ext false t) κ : ℤˣ) : ℤ) * ((ε (ext true t) (f c) : ℤˣ) : ℤ) * (σ : ℤ))) •
            P y) := by rw [← hrel]
      _ = _ := by
            rw [smul_smul]
            congr 1
            linear_combination (((ε (ext false t) κ : ℤˣ) : ℤ) *
              ((ε (ext true t) (f c) : ℤˣ) : ℤ) *
              (splitSign (Circ := Circ) (ext false t) : ℤ)) * hσσ

/-- **The first move in the odd cube, the small circle at the resolution `1`.**  The homology of
the cube of quantum degree `j` in degree `i + 1` is that of the layer without the small circle of
quantum degree `j - 2` in degree `i`. -/
theorem nonempty_homologyEquiv_curl_split (hP : IsPointCube circ p q)
    (hsurj : ∀ s, Surjective (circ s)) (hε : IsOddSign R circ p q ε)
    (hC : CubeFace.IsCurl circ₀ p₀ q₀ circ p q f κ ext φ W Z true) (j i : ℤ) :
    Nonempty ((circleCube hP hsurj hε j).Homology (i + 1) ≃ₗ[R]
      ((circleCube hP hsurj hε (j - 2)).restrictFace f hC.face.inj (ext false) (hC.ext_j false)
        (fun t c v => hC.ext_update false t c v)).Homology i) := by
  classical
  obtain ⟨w, hw⟩ := hC.nonempty
  let L : (I' → Bool) → Fin 3 := fun v => if v κ = true then 1 else 0
  have hextv : ∀ v : I' → Bool, v = ext (v κ) (fun c => v (f c)) := fun v => funext fun c => by
    rcases hC.cases c with rfl | ⟨c₀, rfl⟩
    · rw [hC.ext_κ]
    · rw [hC.ext_j]
  have hsm : ∀ v : I' → Bool, v κ = true → ∀ u ∈ W, ∀ y, circ v u = circ v y ↔ y ∈ W := by
    intro v hv u hu y
    rw [hextv v, hv]
    exact hC.small _ u hu y
  have hR : ∀ t, CubeCommutes.Refines (circ (ext true t)) (circ (ext false t)) w Z := fun t =>
    curl_refines hC hP hw t
  have hz : ∀ t, circleIndicator R (circ (ext true t)) (circ (ext true t) w)
      (pointDiff R w Z) = 1 := fun t => Refines.circleIndicator_apply (hR t)
  have hcard : ∀ t, Fintype.card (Circ (ext true t)) = Fintype.card (Circ (ext false t)) + 1 :=
    fun t => card_circles_of_refines (hR t) (hsurj _) (hsurj _)
  have hL : LevelsClosed circ p q (fun _ => w) L := by
    intro v c hc
    cases hv : v κ with
    | false => exact Or.inl (by simp [L, hv])
    | true =>
      have hcκ : c ≠ κ := fun h => by simp [h, hv] at hc
      obtain ⟨c₀, rfl⟩ := (hC.cases c).resolve_left hcκ
      refine Or.inr (Or.inr ⟨by simp [L, hv],
        by simp [L, update_of_ne (Ne.symm hcκ), hv], ?_, ?_, fun x => ?_⟩)
      · exact fun e => (hC.pq_other c₀).1 ((hsm v hv w hw _).1 e.symm)
      · exact fun e => (hC.pq_other c₀).2 ((hsm v hv w hw _).1 e.symm)
      · exact (eq_comm.trans (hsm v hv w hw x)).trans (eq_comm.trans
          (hsm _ (by rw [update_of_ne (Ne.symm hcκ), hv]) w hw x)).symm
  have hall : LevelsClosed circ p q (fun _ => w) fun _ => (2 : Fin 3) :=
    fun v c _ => Or.inr (Or.inl rfl)
  have hQ : (circleCube hP hsurj hε j).RelAcyclic (circleCube hP hsurj hε j).obj
      (levelPart R circ (fun _ => w) j L) := by
    have hobj : levelPart R circ (fun _ => w) j (fun _ => (2 : Fin 3)) =
        (circleCube hP hsurj hε j).obj := by
      funext v
      rw [levelPart, if_neg (by decide), if_neg (by decide)]
      rfl
    rw [← hobj]
    refine relAcyclic_levelPart hP hsurj hε j hall hL κ fun v hv => ?_
    have hu : update v κ true κ = true := update_self ..
    obtain ⟨t, ht⟩ : ∃ t, v = ext false t := ⟨_, by rw [hextv v, hv]⟩
    refine Or.inr (Or.inr ⟨rfl, by simp [L, hv], rfl, by simp [L], ?_, ?_⟩)
    · have h' : circ v w = circ v Z := by rw [ht]; exact (hR t).2.1
      have hWv : ∀ u ∈ W, circ v u = circ v w := fun u hu' => by
        rw [ht]
        exact (hR t).of_fine_eq ((hC.small t u hu' w).2 hw)
      rcases hC.pq_κ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hWv _ h1, h2, h']
      · rw [hWv _ h1, h2, h']
    · rcases hC.pq_κ with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl ((hsm _ hu w hw _).2 h1)
      · exact Or.inr ((hsm _ hu w hw _).2 h1)
  let η : (I → Bool) → ℤˣ := fun t => ε (ext false t) κ * splitSign (Circ := Circ) (ext true t)
  let g : (I → Bool) → ExteriorAlgebra R (X → R) →ₗ[R] ExteriorAlgebra R (X → R) := fun t =>
    ((η t : ℤˣ) : ℤ) • LinearMap.mulLeft R (ι R (pointDiff R w Z))
  have hη : ∀ t, ((η t : ℤˣ) : ℤ) * ((η t : ℤˣ) : ℤ) = 1 := fun t => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hN : ∀ t, levelPart R circ (fun _ => w) j L (ext true t) =
      pointPiece R (circ (ext true t)) (ModCube.weight (ext true t)) j ⊓
        smallPart R (circ (ext true t)) w := fun t => by
    rw [levelPart, if_neg (by simp [L, hC.ext_κ]), if_pos (by simp [L, hC.ext_κ])]
  refine ModCube.nonempty_homologyEquiv_of_face (N := levelPart R circ (fun _ => w) j L)
    (K := fun _ => ⊥)
    (fun v => levelPart_le _ j L v) (hL.isStable hP hsurj hε j)
    (fun _ => bot_le) hQ (ModCube.RelAcyclic.refl _) (ext true)
    (fun t t' h => funext fun c => by rw [← hC.ext_j true t c, ← hC.ext_j true t' c, h]) f
    hC.face.inj (hC.ext_j true) (fun t c v => hC.ext_update true t c v) 1
    (fun t => by rw [curl_weight hC]; simp) (fun v hv => ?_) (fun t c hc hcf => ?_) g
    (fun t x hx => ?_) (fun t y hy => ?_) (fun t x hx => ?_) (fun t c htc x hx => ?_) i
  · have hvκ : v κ = false := by
      by_contra h
      exact hv ⟨fun c => v (f c), by
        conv_rhs => rw [hextv v, eq_true_of_ne_false h]⟩
    rw [levelPart, if_pos (by simp [L, hvκ])]
  · have : c = κ := (hC.cases c).resolve_right hcf
    rw [this, levelPart, if_pos (by simp [L])]
  · rw [hN, Submodule.mem_inf] at hx
    refine zsmul_mem (pointPiece_le le_rfl ?_ (ι_mul_mem_pointPiece (hR t) (hcard t) hx.1)) _
    rw [curl_weight hC true, curl_weight hC false]
    simp only [if_true, Bool.false_eq_true, if_false]
    ring
  · have h0 := ((Refines.mem_pointSpace_coarse (hR t)).1 (Submodule.mem_inf.1 hy).1).2
    refine ⟨((η t : ℤˣ) : ℤ) •
      contractLeft (circleIndicator R (circ (ext true t)) (circ (ext true t) w)) y, ?_, ?_⟩
    · rw [hN]
      refine zsmul_mem (Submodule.mem_inf.2 ⟨?_, CliffordAlgebra.contractLeft_contractLeft _ _⟩) _
      have h1 := contractLeft_mem_pointPiece (circ (ext true t)) (circ (ext true t) w)
        (pointPiece_le (m := ModCube.weight (ext true t)) (l := j - 2)
          (Refines.pointSpace_le (hR t)) (by
          rw [curl_weight hC true, curl_weight hC false, hcard t]
          simp only [if_true, Bool.false_eq_true, if_false]
          push_cast
          ring) hy)
      rwa [sub_add_cancel] at h1
    · simp only [g, LinearMap.smul_apply, LinearMap.mulLeft_apply, mul_smul_comm,
        smul_smul, hη, one_smul]
      exact mul_contractLeft_of_mul_eq_zero (hz t) h0
  · rw [hN, Submodule.mem_inf] at hx
    rw [Submodule.mem_bot]
    simp only [g, LinearMap.smul_apply, LinearMap.mulLeft_apply]
    refine ⟨fun h => ?_, fun h => by rw [h, mul_zero, smul_zero]⟩
    have h' : ι R (pointDiff R w Z) * x = 0 := by
      have := congrArg (fun u => ((η t : ℤˣ) : ℤ) • u) h
      simpa only [smul_smul, hη, one_smul, smul_zero] using this
    have h1 := mul_contractLeft_of_mul_eq_zero (hz t) h'
    rw [mem_smallPart.1 hx.2, mul_zero] at h1
    exact h1.symm
  · rw [hN, Submodule.mem_inf] at hx
    have hu : ext true (update t c true) = update (ext true t) (f c) true :=
      hC.ext_update true t c true
    have hu' : ext false (update t c true) = update (ext false t) (f c) true :=
      hC.ext_update false t c true
    have hc' : ext true t (f c) = false := (hC.ext_j true t c).trans htc
    have hc0 : ext false t (f c) = false := (hC.ext_j false t c).trans htc
    have hx' : x ∈ pointSpace R (circ (ext true t)) := (Submodule.mem_inf.1 hx.1).1
    set P := pointEdge R circ p q (ext true t) (f c) with hPdef
    set y := ι R (pointDiff R w Z) * x with hy
    set s : ℤ :=
      if circ (ext true t) (p (f c)) = circ (ext true t) (q (f c)) then (1 : ℤ) else -1 with hs
    have hss : s * s = 1 := by rw [hs]; split_ifs <;> norm_num
    have hgP : ι R (pointDiff R w Z) * P x = s • P y := by
      rw [hy, hPdef, pointEdge_ι_mul, smul_smul, ← hs, hss, one_smul]
    have hP0 : pointEdge R circ p q (ext false t) (f c) y = P y := curl_pointEdge hC hP t c y
    have hκ : ∀ v, ∀ u ∈ pointSpace R (circ (ext false v)),
        pointEdge R circ p q (ext false v) κ u = u := fun v u _ => by
      refine pointEdge_of_eq ?_ u
      have hWv : ∀ u' ∈ W, circ (ext false v) u' = circ (ext false v) w := fun u' hu'' =>
        (hR v).of_fine_eq ((hC.small v u' hu'' w).2 hw)
      rcases hC.pq_κ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hWv _ h1, h2, (hR v).2.1]
      · rw [hWv _ h1, h2, (hR v).2.1]
    have hym : y ∈ pointSpace R (circ (ext false t)) := Refines.ι_mul_mem (hR t) hx'
    have hface := hε (ext false t) κ (f c) (hC.j_ne c).symm (hC.ext_κ false t) hc0 y hym
    rw [hκ t y hym, curl_update_κ hC false true t, ← hPdef, ← hu',
      hκ _ _ (by rw [hu']; exact hP.pointEdge_mem hc0 hym), hP0] at hface
    show ((η (update t c true) : ℤˣ) : ℤ) • (ι R (pointDiff R w Z) *
        (((ε (ext true t) (f c) : ℤˣ) : ℤ) • P x)) =
      ((ε (ext false t) (f c) : ℤˣ) : ℤ) • pointEdge R circ p q (ext false t) (f c)
        (((η t : ℤˣ) : ℤ) • y)
    rw [mul_smul_comm, hgP, map_zsmul, hP0, smul_smul, smul_smul, smul_smul]
    have hθ := splitSign_update hP hsurj hc' (Circ := Circ)
    rw [← hu] at hθ
    have hsθ : (splitSign (Circ := Circ) (ext true (update t c true)) : ℤ) =
        -s * (splitSign (Circ := Circ) (ext true t) : ℤ) := by
      rw [hθ, Units.val_mul, hs]
      split_ifs <;> simp
    have hrel : ((ε (ext false t) (f c) : ℤˣ) * ε (ext false (update t c true)) κ : ℤˣ).val • P y =
        (-((ε (ext false t) κ * ε (ext true t) (f c) : ℤˣ) : ℤ)) • P y := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right hface
    simp only [Units.val_mul] at hrel
    simp only [η, Units.val_mul]
    rw [hsθ]
    have hεε : ∀ v c', ((ε v c' : ℤˣ) : ℤ) * ((ε v c' : ℤˣ) : ℤ) = 1 := fun v c' => by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    calc _ = (-(splitSign (Circ := Circ) (ext true t) : ℤ) *
          ((ε (ext true t) (f c) : ℤˣ) : ℤ) * ((ε (ext false t) (f c) : ℤˣ) : ℤ)) •
          ((((ε (ext false t) (f c) : ℤˣ) : ℤ) *
              ((ε (ext false (update t c true)) κ : ℤˣ) : ℤ)) • P y) := by
            rw [smul_smul]
            congr 1
            linear_combination (-(((ε (ext false (update t c true)) κ : ℤˣ) : ℤ)) *
                (splitSign (Circ := Circ) (ext true t) : ℤ) *
                ((ε (ext true t) (f c) : ℤˣ) : ℤ)) * hss +
              ((((ε (ext false (update t c true)) κ : ℤˣ) : ℤ)) *
                (splitSign (Circ := Circ) (ext true t) : ℤ) *
                ((ε (ext true t) (f c) : ℤˣ) : ℤ)) * hεε (ext false t) (f c)
      _ = _ := by
            rw [hrel, smul_smul]
            congr 1
            linear_combination ((((ε (ext false t) κ : ℤˣ) : ℤ)) *
                (splitSign (Circ := Circ) (ext true t) : ℤ) *
                ((ε (ext false t) (f c) : ℤˣ) : ℤ)) * hεε (ext true t) (f c)

end KhovanovOdd
