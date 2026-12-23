/-
Cycle steps round cycles without common point commute.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepExit
import Canon.Lemmas.LinkPoly.FoamEvaluation.FarEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamComposite

/-!
# Far commutation of cycle steps

Two steps round cycles without common point can be taken in either order.  A colouring of the one
stack of foams gives one of the other with the same pigments on the two membranes, its surfaces
have the same Euler characteristics and its circles join the planes alike.  So the stacks have the
same colour matrix, if along either cycle no circle can close up.

* `GlFoam.HasExits`: no circle closes up along the cycle of a step.
* `GlFoam.IsCycleStep.eulerChar_selection`: the surfaces of a coloured cycle step.
* `GlFoam.IsCycleStep.IsExchanged`,
  `GlFoam.IsCycleStep.exists_exchanged`: the colouring in the other order.
* `GlFoam.IsCycleStep.colourMatrix_stack_comm`: **far commutation**.
* `GlFoam.IsCycleStep.colourMatrix_mul_comm`: the same for the products of the colour matrices.
-/

namespace GlFoam

open Triangulation

variable {n k : ℕ} [NeZero n] [NeZero k] {N : ℕ} {Γ Γ₁ Γ₂ Γ' : PlaneWeb} {m l : ℕ}
  {P : Fin n → ℝ × ℝ} {Q : Fin k → ℝ × ℝ} {a a' b b' : Bool}

/-- The first web does not run forward along the whole cycle, the second not backward along all of
it, and it is not that the first runs backward and the second forward all the way. -/
structure HasExits (Γ Γ' : PlaneWeb) (P : Fin n → ℝ × ℝ) : Prop where
  /-- A side at which the first web does not run forward. -/
  first : ∃ j, Γ.netFlow (P j) (P (j + 1)) ≤ 0
  /-- A side at which the second web does not run backward. -/
  second : ∃ j, 0 ≤ Γ'.netFlow (P j) (P (j + 1))
  /-- A side at which the first does not run backward or the second not forward. -/
  both : ∃ j, 0 ≤ Γ.netFlow (P j) (P (j + 1)) ∨ Γ'.netFlow (P j) (P (j + 1)) ≤ 0

/-- The exits depend only on the flows along the cycle. -/
theorem HasExits.congr (e : HasExits Γ Γ₁ P)
    (h : ∀ j, Γ₂.netFlow (P j) (P (j + 1)) = Γ.netFlow (P j) (P (j + 1)))
    (h' : ∀ j, Γ'.netFlow (P j) (P (j + 1)) = Γ₁.netFlow (P j) (P (j + 1))) :
    HasExits Γ₂ Γ' P :=
  ⟨e.first.imp fun j hj => by rwa [h], e.second.imp fun j hj => by rwa [h'],
    e.both.imp fun j hj => by rwa [h, h']⟩

/-- Away from the cycle of a step the pigments part in both webs or in neither. -/
theorem parted_coloursAt_congr_of_step {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {S : Finset (Fin N)} (hs : IsPigmentStep γ γ' S P)
    {p : ℝ × ℝ} (hp : p ∉ Set.range P) (i j : Fin N) :
    Parted (Γ'.coloursAt γ' p) i j ↔ Parted (Γ.coloursAt γ p) i j := by
  rw [Γ.parted_coloursAt_iff, Γ'.parted_coloursAt_iff, show Γ'.flowColour γ' p = Γ.flowColour γ p
    from funext fun q => Finset.filter_congr fun x _ => by
      rw [hs, polygonTurns_eq_zero_of_not_corner (fun c e => hp ⟨c, e⟩), ite_self, add_zero]]

/-- Along the first of two far cycles the rims part alike in both orders. -/
theorem parted_rimColours_exchange {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ₁ : Fin Γ₁.numEdges → Finset (Fin N)} {γ₂ : Fin Γ₂.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {S T : Finset (Fin N)} (hPQ : ∀ i j, P i ≠ Q j)
    (s₁ : IsPigmentStep γ γ₁ S P) (s₂ : IsPigmentStep γ₁ γ' T Q)
    (t₁ : IsPigmentStep γ γ₂ T Q) (t₂ : IsPigmentStep γ₂ γ' S P) (p q : ℝ × ℝ) (i j : Fin N) :
    Parted (rimColours P γ₂ γ' S p q) i j ↔ Parted (rimColours P γ γ₁ S p q) i j := by
  by_cases hc : ∃ c, s(P c, P (c + 1)) = s(p, q)
  · have hp : ∀ d, Q d ≠ p := by
      obtain ⟨c, hc⟩ := hc
      rcases Sym2.eq_iff.1 hc with ⟨e, -⟩ | ⟨-, e⟩ <;> exact fun d h => hPQ _ d (e.trans h.symm)
    obtain ⟨e₁, e₂, -⟩ := (flowColour_exchange hPQ s₁ s₂ t₁ p q).2 hp
    simp only [parted_rimColours_iff, e₁, e₂]
  · exact iff_of_false (fun h => hc (exists_corner_of_parted_rimColours t₂ h))
      fun h => hc (exists_corner_of_parted_rimColours s₁ h)

/-- A renaming by the increasing list of some pigments depends only on the pigments. -/
theorem rename_orderEmbOfFin_congr {S S' : Finset (Fin N)} (e : S = S') (hS : S.card = m)
    (hS' : S'.card = m) (p : MvPolynomial (Fin m) ℤ) :
    MvPolynomial.rename (S.orderEmbOfFin hS) p = MvPolynomial.rename (S'.orderEmbOfFin hS') p := by
  subst e
  rfl

namespace IsCycleStep

/-- The flows of the two webs of a cycle step, with the turns. -/
theorem netFlow_eq (h : IsCycleStep Γ Γ' m P a) (p q : ℝ × ℝ) :
    Γ'.netFlow p q = Γ.netFlow p q + (m : ℤ) * polygonTurns P p q := by
  rw [h.step p q]
  simp [polygonTurns, Finset.sum_sub_distrib, Finset.sum_boole]

/-- A step has exits if its first web runs both ways along the cycle or rests somewhere. -/
theorem hasExits_of_bottom (h : IsCycleStep Γ Γ' m P a)
    (hle : ∃ j, Γ.netFlow (P j) (P (j + 1)) ≤ 0) (hge : ∃ j, 0 ≤ Γ.netFlow (P j) (P (j + 1))) :
    HasExits Γ Γ' P := by
  refine ⟨hle, hge.imp fun j hj => ?_, hge.imp fun _ => Or.inl⟩
  rw [h.netFlow_eq, polygonTurns_side h.injective h.three_le]
  omega

/-- A step has exits if its second web runs both ways along the cycle or rests somewhere. -/
theorem hasExits_of_top (h : IsCycleStep Γ Γ' m P a)
    (hle : ∃ j, Γ'.netFlow (P j) (P (j + 1)) ≤ 0) (hge : ∃ j, 0 ≤ Γ'.netFlow (P j) (P (j + 1))) :
    HasExits Γ Γ' P := by
  refine ⟨hle.imp fun j hj => ?_, hge, hle.imp fun _ => Or.inr⟩
  rw [h.netFlow_eq, polygonTurns_side h.injective h.three_le] at hj
  omega

open Classical in
/-- **The surfaces of a coloured cycle step**: the membrane, if selected, and the graph of the
selected pairs of points in the middle plane. -/
theorem eulerChar_selection (h : IsCycleStep Γ Γ' m P a)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (c : Colouring N h.foam)
    (Sel : Finset (Fin N) → Prop) :
    eulerChar (h.slab D).vertex (Finset.univ.filter fun t => Sel (c.pigments t)) =
      (if Sel (c.1 h.membraneFacet) then 1 else 0) +
        pairEuler (middleGraph P ((h.slab D).bottomPigments c) ((h.slab D).topPigments c)
          (c.1 h.membraneFacet) Sel) := by
  set γ := (h.slab D).bottomPigments c
  set γ' := (h.slab D).topPigments c
  set S := c.1 h.membraneFacet
  have hset : (Finset.univ.filter fun t : Fin (polygonSize Γ Γ' n) =>
      Sel (polygonPigments γ γ' S n t)) =
      (((Finset.univ.filter fun e => Sel (γ e)) ×ˢ Finset.univ).image (polygonLower Γ Γ' n) ∪
        ((Finset.univ.filter fun e => Sel (γ' e)) ×ˢ Finset.univ).image (polygonUpper Γ Γ' n) ∪
        if Sel S then Finset.univ.image (polygonMembrane Γ Γ') else ∅) := by
    ext t
    have inj := polygonTriangle_inj (Γ := Γ) (Γ' := Γ') (n := n)
    rcases polygonTriangle_cases Γ Γ' t with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · have e₂ : ∀ y, polygonUpper Γ Γ' n y ≠ polygonLower Γ Γ' n x := fun y e =>
        Sum.inr_ne_inl (inj (a₁ := Sum.inr (Sum.inl y)) (a₂ := Sum.inl x) e)
      have e₃ : ∀ y, polygonMembrane Γ Γ' y ≠ polygonLower Γ Γ' n x := fun y e =>
        Sum.inr_ne_inl (inj (a₁ := Sum.inr (Sum.inr y)) (a₂ := Sum.inl x) e)
      have e₁ : ∀ y, polygonLower Γ Γ' n y = polygonLower Γ Γ' n x ↔ y = x := fun y =>
        ⟨fun e => Sum.inl_injective (inj (a₁ := Sum.inl y) (a₂ := Sum.inl x) e), by rintro rfl; rfl⟩
      split_ifs <;> simp [γ, γ', S, e₁, e₂, e₃, polygonPigments_lower]
    · have e₁ : ∀ y, polygonLower Γ Γ' n y ≠ polygonUpper Γ Γ' n x := fun y e =>
        Sum.inl_ne_inr (inj (a₁ := Sum.inl y) (a₂ := Sum.inr (Sum.inl x)) e)
      have e₃ : ∀ y, polygonMembrane Γ Γ' y ≠ polygonUpper Γ Γ' n x := fun y e =>
        Sum.inr_ne_inl (Sum.inr_injective
          (inj (a₁ := Sum.inr (Sum.inr y)) (a₂ := Sum.inr (Sum.inl x)) e))
      have e₂ : ∀ y, polygonUpper Γ Γ' n y = polygonUpper Γ Γ' n x ↔ y = x := fun y =>
        ⟨fun e => Sum.inl_injective (Sum.inr_injective
          (inj (a₁ := Sum.inr (Sum.inl y)) (a₂ := Sum.inr (Sum.inl x)) e)), by rintro rfl; rfl⟩
      split_ifs <;> simp [γ, γ', S, e₁, e₂, e₃, polygonPigments_upper]
    · have e₁ : ∀ y, polygonLower Γ Γ' n y ≠ polygonMembrane Γ Γ' x := fun y e =>
        Sum.inl_ne_inr (inj (a₁ := Sum.inl y) (a₂ := Sum.inr (Sum.inr x)) e)
      have e₂ : ∀ y, polygonUpper Γ Γ' n y ≠ polygonMembrane Γ Γ' x := fun y e =>
        Sum.inl_ne_inr (Sum.inr_injective
          (inj (a₁ := Sum.inr (Sum.inl y)) (a₂ := Sum.inr (Sum.inr x)) e))
      have e₃ : ∀ y, polygonMembrane Γ Γ' y = polygonMembrane Γ Γ' x ↔ y = x := fun y =>
        ⟨fun e => Sum.inr_injective (Sum.inr_injective
          (inj (a₁ := Sum.inr (Sum.inr y)) (a₂ := Sum.inr (Sum.inr x)) e)), by rintro rfl; rfl⟩
      split_ifs with hS <;> simp [S, e₁, e₂, e₃, polygonPigments_membrane] at hS ⊢ <;> exact hS
  rw [h.pigments_eq D c]
  show eulerChar (polygonVertex Γ Γ' P h.centre)
    (Finset.univ.filter fun t : Fin (polygonSize Γ Γ' n) => Sel (polygonPigments γ γ' S n t)) = _
  rw [hset]
  refine (eulerChar_polygonFans (C := h.centre) h.flowStep.isFanTriangulation _ _ (Sel S)).trans ?_
  unfold middleGraph PlaneWeb.selectedPairs
  congr 2

section Exchange

variable (h₁ : IsCycleStep Γ Γ₁ m P a) (h₂ : IsCycleStep Γ₁ Γ' l Q b)
  (k₁ : IsCycleStep Γ Γ₂ l Q b') (k₂ : IsCycleStep Γ₂ Γ' m P a')
  (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (E : MvPolynomial.symmetricSubalgebra (Fin l) ℤ)

/-- Two coloured steps and two in the other order with the same outer webs and pigments of the
membranes. -/
structure IsExchanged (y : Colouring N h₁.foam) (y' : Colouring N h₂.foam)
    (z : Colouring N k₁.foam) (z' : Colouring N k₂.foam) : Prop where
  /-- The steps in the one order follow each other. -/
  middle : (h₁.slab D).topPigments y = (h₂.slab E).bottomPigments y'
  /-- So do those in the other. -/
  middle' : (k₁.slab E).topPigments z = (k₂.slab D).bottomPigments z'
  /-- The same colouring below. -/
  bottom : (k₁.slab E).bottomPigments z = (h₁.slab D).bottomPigments y
  /-- The same colouring above. -/
  top : (k₂.slab D).topPigments z' = (h₂.slab E).topPigments y'
  /-- The same pigments on the membrane in the first cycle. -/
  first : z'.1 k₂.membraneFacet = y.1 h₁.membraneFacet
  /-- The same pigments on the membrane in the second cycle. -/
  second : z.1 k₁.membraneFacet = y'.1 h₂.membraneFacet

variable {h₁ h₂ k₁ k₂ D E}

/-- The colourings of all four steps of an exchange differ by turns. -/
theorem IsExchanged.steps {y : Colouring N h₁.foam} {y' : Colouring N h₂.foam}
    {z : Colouring N k₁.foam} {z' : Colouring N k₂.foam}
    (hx : IsExchanged h₁ h₂ k₁ k₂ D E y y' z z') :
    IsPigmentStep ((h₁.slab D).bottomPigments y) ((h₁.slab D).topPigments y)
        (y.1 h₁.membraneFacet) P ∧
      IsPigmentStep ((h₁.slab D).topPigments y) ((h₂.slab E).topPigments y')
        (y'.1 h₂.membraneFacet) Q ∧
      IsPigmentStep ((h₁.slab D).bottomPigments y) ((k₁.slab E).topPigments z)
        (y'.1 h₂.membraneFacet) Q ∧
      IsPigmentStep ((k₁.slab E).topPigments z) ((h₂.slab E).topPigments y')
        (y.1 h₁.membraneFacet) P := by
  have s₂ := h₂.isPigmentStep E y'
  have t₁ := k₁.isPigmentStep E z
  have t₂ := k₂.isPigmentStep D z'
  rw [← hx.middle] at s₂
  rw [hx.bottom, hx.second] at t₁
  rw [← hx.middle', hx.top, hx.first] at t₂
  exact ⟨h₁.isPigmentStep D y, s₂, t₁, t₂⟩

open Classical in
/-- The surfaces of an exchange have the same Euler characteristics. -/
theorem IsExchanged.eulerChar_add {y : Colouring N h₁.foam} {y' : Colouring N h₂.foam}
    {z : Colouring N k₁.foam} {z' : Colouring N k₂.foam}
    (hx : IsExchanged h₁ h₂ k₁ k₂ D E y y' z z') (hPQ : ∀ i j, P i ≠ Q j)
    (Sel : Finset (Fin N) → Prop) (hSel : ¬ Sel ∅)
    (hclosed : ∀ (Δ : PlaneWeb) (δ : Fin Δ.numEdges → Finset (Fin N)), Δ.IsColouring δ →
      Δ.eulerOf (Finset.univ.filter fun e => Sel (δ e)) = 0) :
    eulerChar (k₁.slab E).vertex (Finset.univ.filter fun t => Sel (z.pigments t)) +
        eulerChar (k₂.slab D).vertex (Finset.univ.filter fun t => Sel (z'.pigments t)) =
      eulerChar (h₁.slab D).vertex (Finset.univ.filter fun t => Sel (y.pigments t)) +
        eulerChar (h₂.slab E).vertex (Finset.univ.filter fun t => Sel (y'.pigments t)) := by
  obtain ⟨s₁, s₂, t₁, -⟩ := hx.steps
  have key := pairEuler_middleGraph_exchange hPQ s₁ s₂ t₁ hSel
  have closed : ∀ (Δ : PlaneWeb) (δ : Fin Δ.numEdges → Finset (Fin N)), Δ.IsColouring δ →
      pairEuler (Δ.selectedPairs δ Sel) = 0 := fun Δ δ hδ => by
    refine Eq.trans ?_ (hclosed Δ δ hδ)
    rw [PlaneWeb.selectedPairs, pairEuler, PlaneWeb.pairEnds_image,
      Finset.card_image_of_injective _ fun e e' he => Δ.eq_of_ends he, PlaneWeb.eulerOf]
  rw [closed _ _ ((h₁.slab D).isColouring_topPigments y),
    closed _ _ ((k₁.slab E).isColouring_topPigments z)] at key
  rw [k₁.eulerChar_selection E z, k₂.eulerChar_selection D z', h₁.eulerChar_selection D y,
    h₂.eulerChar_selection E y', hx.bottom, hx.top, hx.first, hx.second, ← hx.middle, ← hx.middle']
  omega

/-- The circles of an exchange are those of two far steps. -/
theorem IsExchanged.isFarPair {y : Colouring N h₁.foam} {y' : Colouring N h₂.foam}
    {z : Colouring N k₁.foam} {z' : Colouring N k₂.foam}
    (hx : IsExchanged h₁ h₂ k₁ k₂ D E y y' z z') (hPQ : ∀ i j, P i ≠ Q j)
    (eP : HasExits Γ Γ₁ P) (eQ : HasExits Γ₁ Γ' Q) (i j : Fin N) :
    ∃ A A₁ A₂ A' B₁ B₂, SlabFoam.IsFarPair (W := h₁.slab D) (W' := h₂.slab E) (V := k₁.slab E)
      (V' := k₂.slab D) (Set.range P) (Set.range Q) i j y y' z z' A A₁ A₂ A' B₁ B₂ := by
  obtain ⟨s₁, s₂, t₁, t₂⟩ := hx.steps
  have hQP : ∀ i j, Q i ≠ P j := fun i j e => hPQ j i e.symm
  set γ := (h₁.slab D).bottomPigments y
  set γ₁ := (h₁.slab D).topPigments y
  set γ₂ := (k₁.slab E).topPigments z
  set γ' := (h₂.slab E).topPigments y'
  set S := y.1 h₁.membraneFacet
  set T := y'.1 h₂.membraneFacet
  have hγ : Γ.IsColouring γ := (h₁.slab D).isColouring_bottomPigments y
  have hγ₁ : Γ₁.IsColouring γ₁ := (h₁.slab D).isColouring_topPigments y
  have hγ₂ : Γ₂.IsColouring γ₂ := (k₁.slab E).isColouring_topPigments z
  have hγ' : Γ'.IsColouring γ' := (h₂.slab E).isColouring_topPigments y'
  have B₁ : (fun p q => Parted (rimColours P γ₂ γ' S p q) i j) =
      fun p q => Parted (rimColours P γ γ₁ S p q) i j :=
    funext fun p => funext fun q =>
      propext (parted_rimColours_exchange hPQ s₁ s₂ t₁ t₂ p q i j)
  have B₂ : (fun p q => Parted (rimColours Q γ₁ γ' T p q) i j) =
      fun p q => Parted (rimColours Q γ γ₂ T p q) i j :=
    funext fun p => funext fun q =>
      propext (parted_rimColours_exchange hQP t₁ t₂ s₁ s₂ p q i j)
  have eP' : HasExits Γ₂ Γ' P := eP.congr
    (fun d => by rw [k₁.netFlow_eq, polygonTurns_eq_zero_of_corner hQP, mul_zero, add_zero])
    fun d => by rw [h₂.netFlow_eq, polygonTurns_eq_zero_of_corner hQP, mul_zero, add_zero]
  have eQ' : HasExits Γ Γ₂ Q := eQ.congr
    (fun d => by rw [h₁.netFlow_eq, polygonTurns_eq_zero_of_corner hPQ, mul_zero, add_zero])
    fun d => by rw [k₂.netFlow_eq, polygonTurns_eq_zero_of_corner hPQ, mul_zero, add_zero]
  have hy' : y'.pigments = polygonPigments γ₁ γ' T k := by
    have e := h₂.pigments_eq E y'
    rwa [← hx.middle] at e
  have hz : z.pigments = polygonPigments γ γ₂ T k := by
    have e := k₁.pigments_eq E z
    rwa [hx.bottom, hx.second] at e
  have hz' : z'.pigments = polygonPigments γ₂ γ' S n := by
    have e := k₂.pigments_eq D z'
    rwa [hx.top, hx.first, ← hx.middle'] at e
  have mem : ∀ {n : ℕ} [NeZero n] {P : Fin n → ℝ × ℝ} {p q : ℝ × ℝ},
      (∃ d, s(P d, P (d + 1)) = s(p, q)) → p ∈ Set.range P ∧ q ∈ Set.range P := by
    rintro n _ P p q ⟨d, hd⟩
    rcases Sym2.eq_iff.1 hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨⟨_, rfl⟩, _, rfl⟩, ⟨⟨_, rfl⟩, _, rfl⟩]
  refine ⟨fun p => Parted (Γ.coloursAt γ p) i j, fun p => Parted (Γ₁.coloursAt γ₁ p) i j,
    fun p => Parted (Γ₂.coloursAt γ₂ p) i j, fun p => Parted (Γ'.coloursAt γ' p) i j,
    fun p q => Parted (rimColours P γ γ₁ S p q) i j,
    fun p q => Parted (rimColours Q γ₁ γ' T p q) i j,
    ⟨?_, ?_, ?_, ?_, fun p hp => parted_coloursAt_congr_of_step s₁ hp i j,
      fun p hp => parted_coloursAt_congr_of_step s₂ hp i j,
      fun p hp => parted_coloursAt_congr_of_step t₁ hp i j,
      fun p hp => parted_coloursAt_congr_of_step t₂ hp i j,
      fun p q hp => mem (exists_corner_of_parted_rimColours s₁ hp),
      fun p q hp => mem (exists_corner_of_parted_rimColours s₂ hp),
      fun p q hp => exists_exit_of_parted_rimColours h₁.injective h₁.three_le hγ hγ₁ s₁ eP.first
        eP.second eP.both hp,
      fun p q hp => exists_exit_of_parted_rimColours h₂.injective h₂.three_le hγ₁ hγ' s₂
        eQ.first eQ.second eQ.both hp, ?_, ?_⟩⟩
  · exact SlabFoam.hasArcs_cycleStep (W := h₁.slab D) (Equiv.refl _) (fun _ => rfl)
      h₁.flowStep.isFanTriangulation y (fun t => congrFun (h₁.pigments_eq D y) t) i j
  · exact SlabFoam.hasArcs_cycleStep (W := h₂.slab E) (Equiv.refl _) (fun _ => rfl)
      h₂.flowStep.isFanTriangulation y' (fun t => congrFun hy' t) i j
  · rw [B₂]
    exact SlabFoam.hasArcs_cycleStep (W := k₁.slab E) (Equiv.refl _) (fun _ => rfl)
      k₁.flowStep.isFanTriangulation z (fun t => congrFun hz t) i j
  · rw [← B₁]
    exact SlabFoam.hasArcs_cycleStep (W := k₂.slab D) (Equiv.refl _) (fun _ => rfl)
      k₂.flowStep.isFanTriangulation z' (fun t => congrFun hz' t) i j
  · intro p q hp
    have hp' := (congrFun (congrFun B₂ p) q).mp hp
    rw [B₂]
    exact exists_exit_of_parted_rimColours k₁.injective k₁.three_le hγ hγ₂ t₁ eQ'.first
      eQ'.second eQ'.both hp'
  · intro p q hp
    have hp' := (congrFun (congrFun B₁ p) q).mpr hp
    rw [← B₁]
    exact exists_exit_of_parted_rimColours k₂.injective k₂.three_le hγ₂ hγ' t₂ eP'.first
      eP'.second eP'.both hp'

/-- **The colouring in the other order.** -/
theorem exists_exchanged (h₁ : IsCycleStep Γ Γ₁ m P a) (h₂ : IsCycleStep Γ₁ Γ' l Q b)
    (k₁ : IsCycleStep Γ Γ₂ l Q b') (k₂ : IsCycleStep Γ₂ Γ' m P a')
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
    (E : MvPolynomial.symmetricSubalgebra (Fin l) ℤ) (hPQ : ∀ i j, P i ≠ Q j)
    (c : Colouring N ((h₁.slab D).stack (h₂.slab E)).toFoam) :
    ∃ c' : Colouring N ((k₁.slab E).stack (k₂.slab D)).toFoam,
      IsExchanged h₁ h₂ k₁ k₂ D E ((h₁.slab D).lowerColouring (h₂.slab E) c)
        ((h₁.slab D).upperColouring (h₂.slab E) c) ((k₁.slab E).lowerColouring (k₂.slab D) c')
        ((k₁.slab E).upperColouring (k₂.slab D) c') := by
  set y := (h₁.slab D).lowerColouring (h₂.slab E) c
  set y' := (h₁.slab D).upperColouring (h₂.slab E) c
  have hm : (h₁.slab D).topPigments y = (h₂.slab E).bottomPigments y' :=
    (h₁.slab D).topPigments_lowerColouring (h₂.slab E) c
  have s₁ := h₁.isPigmentStep D y
  have s₂ := h₂.isPigmentStep E y'
  rw [← hm] at s₂
  obtain ⟨γ₂, hγ₂, t₁, t₂⟩ := exists_exchanged_colouring hPQ
    ((h₁.slab D).isColouring_bottomPigments y) ((h₂.slab E).isColouring_topPigments y')
    (h₂.card_membrane y') k₁.netFlow_eq s₁ s₂
  obtain ⟨z, hz₀, hz₁, hzS⟩ := k₁.exists_colouring E ((h₁.slab D).isColouring_bottomPigments y)
    hγ₂ (h₂.card_membrane y') t₁
  obtain ⟨z', hz₀', hz₁', hzS'⟩ := k₂.exists_colouring D hγ₂
    ((h₂.slab E).isColouring_topPigments y') (h₁.card_membrane y) t₂
  obtain ⟨c', hc'⟩ := ((k₁.slab E).stackColouringEquiv (k₂.slab D) (N := N)).surjective
    ⟨(z, z'), hz₁.trans hz₀'.symm⟩
  have hl : (k₁.slab E).lowerColouring (k₂.slab D) c' = z := congrArg (fun p => p.1.1) hc'
  have hu : (k₁.slab E).upperColouring (k₂.slab D) c' = z' := congrArg (fun p => p.1.2) hc'
  refine ⟨c', ?_⟩
  rw [hl, hu]
  exact ⟨hm, hz₁.trans hz₀'.symm, hz₀, hz₁', hzS', hzS⟩

end Exchange

/-- A colouring of two steps is told by the first web and the pigments of the membranes. -/
theorem stackColouring_ext (h₁ : IsCycleStep Γ Γ₁ m P a) (h₂ : IsCycleStep Γ₁ Γ' l Q b)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
    (E : MvPolynomial.symmetricSubalgebra (Fin l) ℤ)
    {c c' : Colouring N ((h₁.slab D).stack (h₂.slab E)).toFoam}
    (hb : (h₁.slab D).bottomPigments ((h₁.slab D).lowerColouring (h₂.slab E) c) =
      (h₁.slab D).bottomPigments ((h₁.slab D).lowerColouring (h₂.slab E) c'))
    (hS : ((h₁.slab D).lowerColouring (h₂.slab E) c).1 h₁.membraneFacet =
      ((h₁.slab D).lowerColouring (h₂.slab E) c').1 h₁.membraneFacet)
    (hT : ((h₁.slab D).upperColouring (h₂.slab E) c).1 h₂.membraneFacet =
      ((h₁.slab D).upperColouring (h₂.slab E) c').1 h₂.membraneFacet) : c = c' := by
  set y := (h₁.slab D).lowerColouring (h₂.slab E) c
  set x := (h₁.slab D).lowerColouring (h₂.slab E) c'
  set y' := (h₁.slab D).upperColouring (h₂.slab E) c
  set x' := (h₁.slab D).upperColouring (h₂.slab E) c'
  have sy := h₁.isPigmentStep D y
  have sx := h₁.isPigmentStep D x
  rw [← hb, ← hS] at sx
  have htop : (h₁.slab D).topPigments y = (h₁.slab D).topPigments x :=
    exchanged_colouring_unique sy sx
  have hbot : (h₂.slab E).bottomPigments y' = (h₂.slab E).bottomPigments x' :=
    ((h₁.slab D).topPigments_lowerColouring (h₂.slab E) c).symm.trans
      (htop.trans ((h₁.slab D).topPigments_lowerColouring (h₂.slab E) c'))
  have sy' := h₂.isPigmentStep E y'
  have sx' := h₂.isPigmentStep E x'
  rw [← hbot, ← hT] at sx'
  refine ((h₁.slab D).stackColouringEquiv (h₂.slab E)).injective (Subtype.ext (Prod.ext ?_ ?_))
  · exact h₁.colouring_ext D hb htop
  · exact h₂.colouring_ext E hbot (exchanged_colouring_unique sy' sx')

/-- **Far commutation.**  Two steps round cycles without common point give the same colour matrix
in either order, if circles along the cycles have exits. -/
theorem colourMatrix_stack_comm (h₁ : IsCycleStep Γ Γ₁ m P a)
    (h₂ : IsCycleStep Γ₁ Γ' l Q b) (k₁ : IsCycleStep Γ Γ₂ l Q b')
    (k₂ : IsCycleStep Γ₂ Γ' m P a') (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
    (E : MvPolynomial.symmetricSubalgebra (Fin l) ℤ) (hPQ : ∀ i j, P i ≠ Q j)
    (eP : HasExits Γ Γ₁ P) (eQ : HasExits Γ₁ Γ' Q) :
    SlabFoam.colourMatrix N ((h₁.slab D).stack (h₂.slab E)) =
      SlabFoam.colourMatrix N ((k₁.slab E).stack (k₂.slab D)) := by
  classical
  have hQP : ∀ i j, Q i ≠ P j := fun i j e => hPQ j i e.symm
  choose f hf using h₁.exists_exchanged h₂ k₁ k₂ D E hPQ (N := N)
  choose g hg using k₁.exists_exchanged k₂ h₁ h₂ E D hQP (N := N)
  have hgf : ∀ c, g (f c) = c := fun c =>
    h₁.stackColouring_ext h₂ D E ((hg _).bottom.trans (hf c).bottom)
      ((hg _).second.trans (hf c).first) ((hg _).first.trans (hf c).second)
  have hfg : ∀ c, f (g c) = c := fun c =>
    k₁.stackColouring_ext k₂ E D ((hf _).bottom.trans (hg c).bottom)
      ((hf _).second.trans (hg c).first) ((hf _).first.trans (hg c).second)
  refine SlabFoam.colourMatrix_stack_eq_of_far (h₁.slab D) (h₂.slab E) (k₁.slab E) (k₂.slab D)
    (C := Set.range P) (D := Set.range Q)
    (Set.disjoint_left.2 fun p ⟨i, hi⟩ ⟨j, hj⟩ => hPQ i j (hi.trans hj.symm))
    ⟨f, g, hgf, hfg⟩ (fun c => (hf c).bottom) (fun c => (hf c).top) (fun c => ?_) (fun c i => ?_)
    (fun c i j => ?_) fun c i j => (hf c).isFarPair hPQ eP eQ i j
  · refine (congrArg₂ (· * ·) (k₁.numerator_slab E _) (k₂.numerator_slab D _)).trans
      (Eq.trans ?_ (congrArg₂ (· * ·) (h₁.numerator_slab D _) (h₂.numerator_slab E _)).symm)
    rw [mul_comm]
    exact congrArg₂ (· * ·) (rename_orderEmbOfFin_congr (hf c).first _ _ _)
      (rename_orderEmbOfFin_congr (hf c).second _ _ _)
  · convert (hf c).eulerChar_add hPQ (fun s => i ∈ s) (by simp) fun Δ δ hδ => by
      convert hδ.eulerOf_monochrome i using 2; ext; simp
    all_goals (unfold Colouring.monochrome; congr!)
  · convert (hf c).eulerChar_add hPQ (fun s => ¬ (i ∈ s ↔ j ∈ s)) (by simp) fun Δ δ hδ => by
      convert PlaneWeb.eulerOf_bichrome hδ i j using 2; ext; simp
    all_goals (unfold Colouring.bichrome; congr!)

/-- **Far commutation of the colour matrices.** -/
theorem colourMatrix_mul_comm (h₁ : IsCycleStep Γ Γ₁ m P a)
    (h₂ : IsCycleStep Γ₁ Γ' l Q b) (k₁ : IsCycleStep Γ Γ₂ l Q b')
    (k₂ : IsCycleStep Γ₂ Γ' m P a') (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
    (E : MvPolynomial.symmetricSubalgebra (Fin l) ℤ) (hPQ : ∀ i j, P i ≠ Q j)
    (eP : HasExits Γ Γ₁ P) (eQ : HasExits Γ₁ Γ' Q)
    (f₁ : ∀ γ : Fin Γ₁.numEdges → Finset (Fin N), Γ₁.IsColouring γ → FoamBetween.IsFillable γ)
    (f₂ : ∀ γ : Fin Γ₂.numEdges → Finset (Fin N), Γ₂.IsColouring γ → FoamBetween.IsFillable γ) :
    SlabFoam.colourMatrix N (h₁.slab D) * SlabFoam.colourMatrix N (h₂.slab E) =
      SlabFoam.colourMatrix N (k₁.slab E) * SlabFoam.colourMatrix N (k₂.slab D) := by
  rw [← SlabFoam.colourMatrix_stack _ _ f₁, ← SlabFoam.colourMatrix_stack _ _ f₂,
    h₁.colourMatrix_stack_comm h₂ k₁ k₂ D E hPQ eP eQ]

end IsCycleStep

end GlFoam
