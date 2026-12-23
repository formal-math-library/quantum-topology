/-
A cube of rational vector spaces whose edge maps are non-zero multiples of the edge maps of the
Khovanov cube has the Khovanov homology.
-/
import Canon.Lemmas.Khovanov.MergeSplit
import Canon.Lemmas.Khovanov.CubeGaugeGroup
import Canon.Lemmas.Homology.Subquotient
import Canon.Khovanov.Homology

/-!
# Comparison of a cube of vector spaces with the Khovanov cube

Let `D` be a diagram code all of whose cube edges merge two circles or split one.  Suppose given,
for every state `s` and every labelling `u` of the components without crossings, a rational
vector space embedded in the functions on the labellings of the circles of `s`, and a matrix of
linear maps between these spaces whose total map squares to zero, which vanishes away from the
edges of the cube and is, on every edge, a non-zero multiple of the unsigned Khovanov edge map.
Then the homology of the total map is the Khovanov homology of the bracket of `D`.

The proof has three steps.  The two products of the scalars around every square of the cube are
opposite, because the composite of two unsigned edge maps does not vanish on a labelling with
the label `1` on all circles through crossings.  Hence the scalars are the signs of the edges up
to a rescaling of the vertices (`KhovanovB.CubeGauge.exists_gauge_field`).  The rescaled
embeddings assemble to an injective map to the Khovanov chains that intertwines the total map
with the Khovanov differential and respects the gradings.

## Main results

* `KhovanovB.CubeCommutes.exists_sum_edgeEntry_mul_edgeEntry_ne_zero`: the composite of two
  unsigned edge maps of a square has a non-zero coefficient from an enhanced state with the label
  `1` on the circles through the two crossings.
* `KhovanovB.mul_eq_neg_mul_of_matTotal_comp_self`: the scalars anticommute around a square.
* `KhovanovB.cubeComparison`, `KhovanovB.cubeComparison_injective`,
  `KhovanovB.cubeComparison_matTotal`, `KhovanovB.map_cubeComparison_degPiece`: the comparison map.
* `KhovanovB.nonempty_subquotient_linearEquiv_bracketHomology`: the homology of the cube is the
  Khovanov homology of the bracket.
-/

namespace KhovanovB

namespace CubeCommutes

open Finset

section Nonvanishing

variable {X A B : Type*} [Fintype X] [DecidableEq X] [DecidableEq A] [DecidableEq B] [Fintype A]

omit [DecidableEq X] in
/-- The image of an enhanced state takes no negative value. -/
theorem image_nonneg (f : X → A) (ℓ : A → Bool) (L : X → Bool) : 0 ≤ image f ℓ L := by
  unfold image
  split_ifs
  · exact zero_le_one
  · exact le_rfl

omit [Fintype X] in
/-- Multiplication by a variable keeps the values non-negative. -/
theorem mulVar_nonneg (e : X) {F : (X → Bool) → ℤ} (hF : ∀ L, 0 ≤ F L) (L : X → Bool) :
    0 ≤ mulVar e F L := by
  unfold mulVar
  split_ifs
  · exact hF _
  · exact le_rfl

omit [Fintype X] in
/-- The value of the product with the variable of `e` at a labelling in which `e` has been given
the label `x`. -/
theorem mulVar_update_true (e : X) (F : (X → Bool) → ℤ) {L : X → Bool} (hL : L e = false) :
    mulVar e F (Function.update L e true) = F L := by
  unfold mulVar
  rw [Function.update_self, if_pos rfl, Function.update_idem, ← hL, Function.update_eq_self]

omit [Fintype A] in
/-- A point labelling in the image of an enhanced state: on every circle labelled `1` the chosen
point of the circle carries the label `1`. -/
theorem inImage_of_section {f : X → A} (σ : A → X) (hσ : ∀ a, f (σ a) = a) (ℓ : A → Bool) :
    InImage f ℓ fun x => ℓ (f x) || !decide (x = σ (f x)) := by
  intro a
  unfold count1
  by_cases hℓ : ℓ a = true
  · rw [if_pos hℓ, card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨rfl, h2⟩
    simp [hℓ] at h2
  · rw [if_neg hℓ]
    have : (univ.filter fun x => f x = a ∧ (ℓ (f x) || !decide (x = σ (f x))) = false) = {σ a} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨rfl, h2⟩
        simp at h2
        exact h2.2
      · rintro rfl
        refine ⟨hσ a, ?_⟩
        simp [hσ a, hℓ]
    rw [this, card_singleton]

omit [Fintype A] in
/-- A point labelling in the image of an enhanced state in which a given point of a circle
labelled `1` carries the label `1`. -/
theorem exists_inImage_eq_false {f : X → A} (hf : Function.Surjective f) (ℓ : A → Bool) (e : X)
    (he : ℓ (f e) = false) : ∃ L : X → Bool, InImage f ℓ L ∧ L e = false := by
  refine ⟨_, inImage_of_section (Function.update (Function.surjInv hf) (f e) e) (fun a => ?_) ℓ,
    ?_⟩
  · by_cases ha : a = f e
    · rw [ha, Function.update_self]
    · rw [Function.update_of_ne ha, Function.surjInv_eq hf]
  · simp [he]

omit [Fintype A] in
/-- A point labelling in the image of an enhanced state in which two given points of different
circles labelled `1` carry the label `1`. -/
theorem exists_inImage_eq_false_eq_false {f : X → A} (hf : Function.Surjective f) (ℓ : A → Bool)
    (e e' : X) (he : ℓ (f e) = false) (he' : ℓ (f e') = false) (hne : f e ≠ f e') :
    ∃ L : X → Bool, InImage f ℓ L ∧ L e = false ∧ L e' = false := by
  refine ⟨_, inImage_of_section
    (Function.update (Function.update (Function.surjInv hf) (f e) e) (f e') e') (fun a => ?_) ℓ,
    ?_, ?_⟩
  · by_cases ha' : a = f e'
    · rw [ha', Function.update_self]
    · rw [Function.update_of_ne ha']
      by_cases ha : a = f e
      · rw [ha, Function.update_self]
      · rw [Function.update_of_ne ha, Function.surjInv_eq hf]
  · simp [he, Function.update_of_ne hne]
  · simp [he']

/-- The composite of two edge operators does not kill the image of an enhanced state whose
circles through the first crossing and through one strand of the second are labelled `1`. -/
theorem exists_edgeOp_edgeOp_image_ne_zero (f : X → A) (g : X → B) (p q p' q' : X)
    (hf : Function.Surjective f) (ℓ : A → Bool) (hp : ℓ (f p) = false) (hq : ℓ (f q) = false)
    (hp' : ℓ (f p') = false) :
    ∃ L : X → Bool, edgeOp g p' q' (edgeOp f p q (image f ℓ)) L ≠ 0 := by
  have hG : ∀ L, 0 ≤ edgeOp f p q (image f ℓ) L := by
    intro L
    unfold edgeOp
    split_ifs
    · exact image_nonneg f ℓ L
    · exact add_nonneg (mulVar_nonneg p (image_nonneg f ℓ) L) (mulVar_nonneg q (image_nonneg f ℓ) L)
  -- a labelling with the label `1` at `p'` at which the first operator does not vanish
  obtain ⟨L', hL', hL'p⟩ : ∃ L', 0 < edgeOp f p q (image f ℓ) L' ∧ L' p' = false := by
    by_cases hpq : f p = f q
    · obtain ⟨L, hL, hLp⟩ := exists_inImage_eq_false hf ℓ p' hp'
      refine ⟨L, ?_, hLp⟩
      unfold edgeOp image
      rw [if_pos hpq, if_pos hL]
      exact zero_lt_one
    · obtain ⟨e, he, hee, hep⟩ : ∃ e, ℓ (f e) = false ∧ (e = p ∨ e = q) ∧ f e ≠ f p' := by
        by_cases h : f p = f p'
        · exact ⟨q, hq, Or.inr rfl, fun h' => hpq (h.trans h'.symm)⟩
        · exact ⟨p, hp, Or.inl rfl, h⟩
      obtain ⟨L, hL, hLe, hLp⟩ := exists_inImage_eq_false_eq_false hf ℓ e p' he hp' hep
      have hne : p' ≠ e := fun h => hep (by rw [h])
      refine ⟨Function.update L e true, ?_, by rw [Function.update_of_ne hne, hLp]⟩
      have h1 : mulVar e (image f ℓ) (Function.update L e true) = 1 := by
        rw [mulVar_update_true e _ hLe]
        unfold image
        rw [if_pos hL]
      unfold edgeOp
      rw [if_neg hpq]
      rcases hee with rfl | rfl
      · have := mulVar_nonneg q (image_nonneg f ℓ) (Function.update L e true)
        omega
      · have := mulVar_nonneg p (image_nonneg f ℓ) (Function.update L e true)
        omega
  by_cases hpq' : g p' = g q'
  · refine ⟨L', ?_⟩
    unfold edgeOp at hL' ⊢
    rw [if_pos hpq']
    exact hL'.ne'
  · refine ⟨Function.update L' p' true, ?_⟩
    have h1 : mulVar p' (edgeOp f p q (image f ℓ)) (Function.update L' p' true) =
        edgeOp f p q (image f ℓ) L' := mulVar_update_true p' _ hL'p
    have h2 := mulVar_nonneg q' hG (Function.update L' p' true)
    show edgeOp g p' q' (edgeOp f p q (image f ℓ)) (Function.update L' p' true) ≠ 0
    rw [edgeOp, if_neg hpq']
    show mulVar p' (edgeOp f p q (image f ℓ)) (Function.update L' p' true) +
      mulVar q' (edgeOp f p q (image f ℓ)) (Function.update L' p' true) ≠ 0
    omega

end Nonvanishing

section NonvanishingEntry

variable {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- From an enhanced state whose circles through the first crossing and through one strand of
the second are labelled `1`, the composite of the unsigned maps of two edges of a square of the
cube has a non-zero coefficient. -/
theorem exists_sum_edgeEntry_mul_edgeEntry_ne_zero (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {s : Fin n → Bool} {c c' : Fin n} (hc : s c = false) (hc' : s c' = false) (hne : c ≠ c')
    (s11 : Fin n → Bool) (h11 : s11 = Function.update (Function.update s c true) c' true)
    (ℓ : Circ s → Bool) (hp : ℓ (circleOf s (p c)) = false) (hq : ℓ (circleOf s (q c)) = false)
    (hp' : ℓ (circleOf s (p c')) = false) :
    ∃ ℓ'' : Circ s11 → Bool, ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
      edgeEntry circleOf p q mulCoeff comulCoeff c ⟨s, ℓ⟩ y *
        edgeEntry circleOf p q mulCoeff comulCoeff c' y ⟨s11, ℓ''⟩ ≠ 0 := by
  obtain ⟨L, hL⟩ := exists_edgeOp_edgeOp_image_ne_zero (circleOf s)
    (circleOf (Function.update s c true)) (p c) (q c) (p c') (q c') (hsurj s) ℓ hp hq hp'
  by_contra hcon
  apply hL
  rw [← sum_sum_edgeEntry_mul_image circleOf p q hsurj hMS hc hc' hne s11 h11 ℓ L]
  refine Finset.sum_eq_zero fun ℓ'' _ => ?_
  rw [not_exists] at hcon
  rw [not_not.1 (hcon ℓ''), zero_mul]

end NonvanishingEntry

end CubeCommutes


namespace PlanarCube

open CubeCommutes

/-- The unsigned coefficient of the map of the edge of the cube of resolutions of `D` that
changes the crossing `c`, on states with a labelling of their circles: the coefficient of `y` in
the image of `x`. -/
def edgeEntry (D : Diagram.PD) (c : D.Crossing) (x y : Σ s : D.State, D.Circle s → Bool) : ℤ :=
  CubeCommutes.edgeEntry D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
    CubeCommutes.mulCoeff CubeCommutes.comulCoeff c x y

/-- The incidence numbers of the cube of resolutions are the signed sums of the coefficients of
its edges. -/
theorem incidence_eq_sum_edgeEntry (D : Diagram.PD) (x y : Σ s : D.State, D.Circle s → Bool) :
    incidence D x y = ∑ c, edgeSign x.1 c * edgeEntry D c x y :=
  cubeIncidence_eq _ _ _ _ _ x y

/-- A non-zero coefficient of the edge at `c` goes from a state with the `0`-smoothing at `c` to
the state with the `1`-smoothing there, and keeps the labels of the components without
crossings. -/
theorem edgeEntry_ne_zero {D : Diagram.PD} {c : D.Crossing}
    {x y : Σ s : D.State, D.Circle s → Bool} (h : edgeEntry D c x y ≠ 0) :
    x.1 c = false ∧ y.1 = Function.update x.1 c true ∧
      ∀ l, y.2 (D.loopCircle y.1 l) = x.2 (D.loopCircle x.1 l) := by
  unfold edgeEntry CubeCommutes.edgeEntry at h
  by_cases h1 : x.1 c = false ∧ y.1 = Function.update x.1 c true
  · refine ⟨h1.1, h1.2, fun l => ?_⟩
    rw [if_pos h1] at h
    unfold edgeCoeff at h
    by_cases h2 : ∀ z : D.Edge, D.circleOf x.1 z ≠ D.circleOf x.1 (D.edgeOf (c, 0)) →
        D.circleOf x.1 z ≠ D.circleOf x.1 (D.edgeOf (c, 2)) →
        y.2 (D.circleOf y.1 z) = x.2 (D.circleOf x.1 z)
    · exact h2 (Sum.inr l) (D.dartCircle_ne_loopCircle x.1 (c, 0) l).symm
        (D.dartCircle_ne_loopCircle x.1 (c, 2) l).symm
    · rw [if_neg h2] at h
      exact absurd rfl h
  · rw [if_neg h1] at h
    exact absurd rfl h

end PlanarCube

open CubeCommutes

section Total

variable {T : Type} [Fintype T] {W : T → Type} [∀ t, AddCommGroup (W t)] [∀ t, Module ℚ (W t)]

/-- The endomorphism of the product of a family of spaces given by a matrix of linear maps. -/
noncomputable def matTotal (mat : ∀ t t', W t →ₗ[ℚ] W t') : (∀ t, W t) →ₗ[ℚ] (∀ t, W t) :=
  LinearMap.pi fun t' => ∑ t, mat t t' ∘ₗ LinearMap.proj t

/-- The components of the image under the total map of a matrix of linear maps. -/
theorem matTotal_apply (mat : ∀ t t', W t →ₗ[ℚ] W t') (x : ∀ t, W t) (t' : T) :
    matTotal mat x t' = ∑ t, mat t t' (x t) := by
  simp only [matTotal, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply]

/-- The elements of the product that are concentrated in the factors of degree `k`. -/
def degPiece (W : T → Type) [∀ t, AddCommGroup (W t)] [∀ t, Module ℚ (W t)] (deg : T → ℤ)
    (k : ℤ) : Submodule ℚ (∀ t, W t) where
  carrier := {x | ∀ t, deg t ≠ k → x t = 0}
  add_mem' := by
    intro x y hx hy t ht
    rw [Pi.add_apply, hx t ht, hy t ht, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro r x hx t ht
    rw [Pi.smul_apply, hx t ht, smul_zero]

end Total

section Comparison

variable {D : Diagram.PD} {W : D.State × (Fin D.loops → Bool) → Type}
  [∀ t, AddCommGroup (W t)] [∀ t, Module ℚ (W t)]
  {mat : ∀ t t', W t →ₗ[ℚ] W t'}
  {Θ : ∀ t, W t →ₗ[ℚ] ((D.Circle t.1 → Bool) → ℚ)}
  {a : D.State → (Fin D.loops → Bool) → D.Crossing → ℚ}

/-- The entries of a matrix of maps that vanishes away from the edges of the cube and is, on
the edges, a multiple of the unsigned Khovanov edge map: one formula for all pairs of indices. -/
theorem theta_mat_apply
    (hzero : ∀ t t', (∀ c, t.1 c = false → t' ≠ (Function.update t.1 c true, t.2)) →
      mat t t' = 0)
    (hedge : ∀ (t : D.State × (Fin D.loops → Bool)) (c : D.Crossing), t.1 c = false →
      ∀ (w : W t) (ℓ' : D.Circle (Function.update t.1 c true) → Bool),
        Θ (Function.update t.1 c true, t.2) (mat t (Function.update t.1 c true, t.2) w) ℓ' =
          a t.1 t.2 c * ∑ ℓ : D.Circle t.1 → Bool, Θ t w ℓ *
            (edgeCoeff (D.circleOf t.1) (D.circleOf (Function.update t.1 c true))
              (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) KhovanovB.mulCoeff KhovanovB.comulCoeff ℓ ℓ' : ℚ))
    (t t' : D.State × (Fin D.loops → Bool)) (w : W t) (ℓ' : D.Circle t'.1 → Bool) :
    Θ t' (mat t t' w) ℓ' = if t'.2 = t.2 then
      ∑ c, a t.1 t.2 c * ∑ ℓ : D.Circle t.1 → Bool, Θ t w ℓ *
        (PlanarCube.edgeEntry D c ⟨t.1, ℓ⟩ ⟨t'.1, ℓ'⟩ : ℚ) else 0 := by
  obtain ⟨s, u⟩ := t
  obtain ⟨s', u'⟩ := t'
  have hm : (KhovanovB.mulCoeff : Bool → Bool → Bool → ℤ) = CubeCommutes.mulCoeff :=
    funext fun x => funext fun y => funext fun z => mulCoeff_eq_cube x y z
  have hΔ : (KhovanovB.comulCoeff : Bool → Bool → Bool → ℤ) = CubeCommutes.comulCoeff :=
    funext fun x => funext fun y => funext fun z => comulCoeff_eq_cube x y z
  by_cases hu : u' = u
  · subst hu
    rw [if_pos rfl]
    by_cases hex : ∃ c, s c = false ∧ s' = Function.update s c true
    · obtain ⟨c₀, hc₀, rfl⟩ := hex
      rw [Fintype.sum_eq_single c₀, hedge (s, u') c₀ hc₀ w ℓ', hm, hΔ]
      · refine congrArg _ (Finset.sum_congr rfl fun ℓ _ => ?_)
        unfold PlanarCube.edgeEntry CubeCommutes.edgeEntry
        rw [if_pos ⟨hc₀, rfl⟩]
      · intro c hc
        have h0 : ∀ ℓ : D.Circle s → Bool,
            PlanarCube.edgeEntry D c ⟨s, ℓ⟩ ⟨Function.update s c₀ true, ℓ'⟩ = 0 := by
          intro ℓ
          by_contra hne
          obtain ⟨-, h2, -⟩ := PlanarCube.edgeEntry_ne_zero hne
          have h3 := congrFun h2 c₀
          simp only [Function.update_self] at h3
          rw [Function.update_of_ne (Ne.symm hc), hc₀] at h3
          exact Bool.noConfusion h3
        simp only [h0, Int.cast_zero, mul_zero, Finset.sum_const_zero]
    · rw [hzero (s, u') (s', u') fun c hc h => hex ⟨c, hc, (Prod.ext_iff.1 h).1⟩]
      have h0 : ∀ (c : D.Crossing) (ℓ : D.Circle s → Bool),
          PlanarCube.edgeEntry D c ⟨s, ℓ⟩ ⟨s', ℓ'⟩ = 0 := by
        intro c ℓ
        by_contra hne
        obtain ⟨h1, h2, -⟩ := PlanarCube.edgeEntry_ne_zero hne
        exact hex ⟨c, h1, h2⟩
      simp only [h0, Int.cast_zero, mul_zero, Finset.sum_const_zero, LinearMap.zero_apply,
        map_zero, Pi.zero_apply]
  · rw [if_neg hu, hzero (s, u) (s', u') fun c _ h => hu (Prod.ext_iff.1 h).2]
    simp only [LinearMap.zero_apply, map_zero, Pi.zero_apply]


/-- ANTICOMMUTATION.  If the total map of a matrix squares to zero and the matrix is, through
`Θ`, made of the multiples `a` of the unsigned Khovanov edge maps, then the two products of the
scalars `a` around a square of the cube are opposite, as soon as the indicator of a labelling
with the label `1` on all circles through crossings lies in the range of `Θ` at the initial
vertex of the square. -/
theorem mul_eq_neg_mul_of_matTotal_comp_self (hD : IsMergeSplit D)
    (hsq : ∀ x, matTotal mat (matTotal mat x) = 0)
    (hentry : ∀ (t t' : D.State × (Fin D.loops → Bool)) (w : W t) (ℓ' : D.Circle t'.1 → Bool),
      Θ t' (mat t t' w) ℓ' = if t'.2 = t.2 then
        ∑ c, a t.1 t.2 c * ∑ ℓ : D.Circle t.1 → Bool, Θ t w ℓ *
          (PlanarCube.edgeEntry D c ⟨t.1, ℓ⟩ ⟨t'.1, ℓ'⟩ : ℚ) else 0)
    (s : D.State) (u : Fin D.loops → Bool) {c c' : D.Crossing} (hne : c ≠ c')
    (hc : s c = false) (hc' : s c' = false) (ℓ₀ : D.Circle s → Bool)
    (hℓ₀ : ∀ d, ℓ₀ (D.dartCircle s d) = false) (w : W (s, u))
    (hw : Θ (s, u) w = Pi.single ℓ₀ 1) :
    a s u c * a (Function.update s c true) u c' =
      -(a s u c' * a (Function.update s c' true) u c) := by
  classical
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : D.State, s₁ = Function.update (Function.update s c true) c' true :=
    ⟨_, rfl⟩
  obtain ⟨ℓ'', hT⟩ := exists_sum_edgeEntry_mul_edgeEntry_ne_zero D.circleOf
    (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D.circleOf_surjective hD.mergeOrSplit
    hc hc' hne s₁ hs₁ ℓ₀ (hℓ₀ _) (hℓ₀ _) (hℓ₀ _)
  -- the coefficients of the composites of two edges
  set T : D.Crossing → D.Crossing → ℤ := fun k k' =>
    ∑ y : Σ s : D.State, D.Circle s → Bool,
      PlanarCube.edgeEntry D k ⟨s, ℓ₀⟩ y * PlanarCube.edgeEntry D k' y ⟨s₁, ℓ''⟩ with hTdef
  have hcomm : T c c' = T c' c :=
    sum_edgeEntry_mul_edgeEntry_comm D.circleOf _ _ D.circleOf_surjective hD.mergeOrSplit hne
      ⟨s, ℓ₀⟩ ⟨s₁, ℓ''⟩
  have hT0 : ∀ k k', T k k' ≠ 0 → (k = c ∧ k' = c') ∨ (k = c' ∧ k' = c) := by
    intro k k' hkk
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hkk
    obtain ⟨h1', h2', h3, h4⟩ := edgeEntry_mul_edgeEntry_ne_zero D.circleOf _ _ _ _ hy
    have h1 : s k = false := h1'
    have h2 : s k' = false := h2'
    have h4' : s₁ = Function.update (Function.update s k true) k' true := h4
    have hk : k = c ∨ k = c' := by
      by_contra hcon
      rw [not_or] at hcon
      have h5 := congrFun h4' k
      rw [hs₁, Function.update_of_ne hcon.2, Function.update_of_ne hcon.1,
        Function.update_of_ne h3, Function.update_self, h1] at h5
      exact Bool.noConfusion h5
    have hk' : k' = c ∨ k' = c' := by
      by_contra hcon
      rw [not_or] at hcon
      have h5 := congrFun h4' k'
      rw [hs₁, Function.update_of_ne hcon.2, Function.update_of_ne hcon.1,
        Function.update_self, h2] at h5
      exact Bool.noConfusion h5
    rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
    · exact absurd rfl h3
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl h3
  have hTcast : ∀ k k', (T k k' : ℚ) = ∑ s' : D.State, ∑ ℓ' : D.Circle s' → Bool,
      (PlanarCube.edgeEntry D k ⟨s, ℓ₀⟩ ⟨s', ℓ'⟩ : ℚ) *
        (PlanarCube.edgeEntry D k' ⟨s', ℓ'⟩ ⟨s₁, ℓ''⟩ : ℚ) := by
    intro k k'
    rw [hTdef]
    simp only
    rw [Fintype.sum_sigma]
    push_cast
    rfl
  -- the square of the total map on the vector `w` in the factor `(s, u)`
  have key : ∑ k, ∑ k', a s u k * a (Function.update s k true) u k' * (T k k' : ℚ) = 0 := by
    have h1 : ∀ t', matTotal mat (Pi.single (s, u) w) t' = mat (s, u) t' w := by
      intro t'
      rw [matTotal_apply, Fintype.sum_eq_single (s, u), Pi.single_eq_same]
      intro t ht
      rw [Pi.single_eq_of_ne ht, map_zero]
    have h2 : ∑ t', Θ (s₁, u) (mat t' (s₁, u) (mat (s, u) t' w)) ℓ'' = 0 := by
      have h3 : matTotal mat (matTotal mat (Pi.single (s, u) w)) (s₁, u) = 0 := by
        rw [hsq]
        rfl
      rw [matTotal_apply] at h3
      simp only [h1] at h3
      rw [← Finset.sum_apply, ← map_sum, h3, map_zero]
      rfl
    rw [← h2, Fintype.sum_prod_type]
    simp only [hentry, hw]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq']
    simp only [hTcast, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (β := ℚ)]
    conv_rhs => rw [Finset.sum_comm (β := ℚ)]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_comm (β := ℚ)]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_comm (β := ℚ)]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hE : PlanarCube.edgeEntry D k ⟨s, ℓ₀⟩ ⟨s', ℓ'⟩ = 0
    · rw [hE]
      simp only [Int.cast_zero, mul_zero, zero_mul]
    · obtain ⟨-, h5, -⟩ := PlanarCube.edgeEntry_ne_zero hE
      have h5' : s' = Function.update s k true := h5
      subst h5'
      ring
  rw [Fintype.sum_eq_add c c' hne, Fintype.sum_eq_single c', Fintype.sum_eq_single c,
    ← hcomm] at key
  · have hTne : (T c c' : ℚ) ≠ 0 := Int.cast_ne_zero.2 hT
    have h6 : (a s u c * a (Function.update s c true) u c' +
        a s u c' * a (Function.update s c' true) u c) * (T c c' : ℚ) = 0 := by
      linear_combination key
    have h7 := (mul_eq_zero.1 h6).resolve_right hTne
    linear_combination h7
  · intro k hk
    have h0 : T c' k = 0 := by
      by_contra h
      rcases hT0 c' k h with ⟨h8, -⟩ | ⟨-, h8⟩
      · exact hne h8.symm
      · exact hk h8
    rw [h0, Int.cast_zero, mul_zero]
  · intro k hk
    have h0 : T c k = 0 := by
      by_contra h
      rcases hT0 c k h with ⟨-, h8⟩ | ⟨h8, -⟩
      · exact hk h8
      · exact hne h8
    rw [h0, Int.cast_zero, mul_zero]
  · intro k hk
    refine Finset.sum_eq_zero fun k' _ => ?_
    have h0 : T k k' = 0 := by
      by_contra h
      rcases hT0 k k' h with ⟨h8, -⟩ | ⟨h8, -⟩
      · exact hk.1 h8
      · exact hk.2 h8
    rw [h0, Int.cast_zero, mul_zero]


/-- The index of the summand of the cube in which an enhanced state lies: its state together
with the labels of the components without crossings. -/
abbrev EnhancedState.cubeIndex (y : EnhancedState D) : D.State × (Fin D.loops → Bool) :=
  (y.state, fun l => y.label (D.loopCircle y.state l))

/-- The comparison map from a cube of spaces, each embedded by `Θ` in the functions on the
labellings of the circles of a state, to the Khovanov chains: the value at an enhanced state is
read off in the summand of its index, divided by the scalar `η` of that summand. -/
noncomputable def cubeComparison (Θ : ∀ t, W t →ₗ[ℚ] ((D.Circle t.1 → Bool) → ℚ))
    (η : (Fin D.loops → Bool) → D.State → ℚ) : (∀ t, W t) →ₗ[ℚ] (EnhancedState D → ℚ) :=
  LinearMap.pi fun y => (η y.cubeIndex.2 y.state)⁻¹ •
    (LinearMap.proj (R := ℚ) (φ := fun _ : D.Circle y.state → Bool => ℚ) y.label ∘ₗ
      Θ y.cubeIndex ∘ₗ LinearMap.proj y.cubeIndex)

/-- The value of the comparison map at an enhanced state. -/
theorem cubeComparison_apply (η : (Fin D.loops → Bool) → D.State → ℚ) (x : ∀ t, W t)
    (y : EnhancedState D) :
    cubeComparison Θ η x y = (η y.cubeIndex.2 y.state)⁻¹ * Θ y.cubeIndex (x y.cubeIndex) y.label :=
  rfl

/-- The comparison map is injective when the maps `Θ` are injective with values supported on
the labellings that restrict to the index on the components without crossings. -/
theorem cubeComparison_injective (hinj : ∀ t, Function.Injective (Θ t))
    (hsupp : ∀ t (w : W t) (ℓ : D.Circle t.1 → Bool), Θ t w ℓ ≠ 0 →
      ∀ l, ℓ (D.loopCircle t.1 l) = t.2 l)
    (η : (Fin D.loops → Bool) → D.State → ℚ) (hη : ∀ u s, η u s ≠ 0) :
    Function.Injective (cubeComparison Θ η) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  funext t
  obtain ⟨s, u⟩ := t
  apply hinj (s, u)
  rw [Pi.zero_apply, map_zero]
  refine funext fun (ℓ : D.Circle s → Bool) => ?_
  by_contra hne
  have hu : (fun l => ℓ (D.loopCircle s l)) = u := funext (hsupp (s, u) (x (s, u)) ℓ hne)
  subst hu
  have h1 : (η (fun l => ℓ (D.loopCircle s l)) s)⁻¹ *
      Θ (s, fun l => ℓ (D.loopCircle s l)) (x (s, fun l => ℓ (D.loopCircle s l))) ℓ = 0 :=
    congrFun hx ⟨s, ℓ⟩
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact hη _ _ (inv_eq_zero.1 h2)
  · exact hne h2

/-- The comparison map intertwines the total map of the cube with the Khovanov differential,
when the matrix of the cube is made of the multiples `a` of the unsigned Khovanov edge maps and
the scalars `η` turn `a` into the signs of the edges. -/
theorem cubeComparison_matTotal (hD : IsMergeSplit D)
    (hentry : ∀ (t t' : D.State × (Fin D.loops → Bool)) (w : W t) (ℓ' : D.Circle t'.1 → Bool),
      Θ t' (mat t t' w) ℓ' = if t'.2 = t.2 then
        ∑ c, a t.1 t.2 c * ∑ ℓ : D.Circle t.1 → Bool, Θ t w ℓ *
          (PlanarCube.edgeEntry D c ⟨t.1, ℓ⟩ ⟨t'.1, ℓ'⟩ : ℚ) else 0)
    (η : (Fin D.loops → Bool) → D.State → ℚ) (hη0 : ∀ u s, η u s ≠ 0)
    (hη : ∀ u s c, s c = false →
      a s u c * η u s = (CubeCommutes.edgeSign s c : ℚ) * η u (Function.update s c true))
    (x : ∀ t, W t) :
    cubeComparison Θ η (matTotal mat x) = differential ℚ D (cubeComparison Θ η x) := by
  funext y'
  obtain ⟨s', ℓ'⟩ := y'
  rw [differential_apply]
  have hR : ∑ y : EnhancedState D, cubeComparison Θ η x y * (incidence D y ⟨s', ℓ'⟩ : ℚ) =
      ∑ s : D.State, ∑ ℓ : D.Circle s → Bool, cubeComparison Θ η x ⟨s, ℓ⟩ *
        ((∑ c, CubeCommutes.edgeSign s c * PlanarCube.edgeEntry D c ⟨s, ℓ⟩ ⟨s', ℓ'⟩ : ℤ) : ℚ) := by
    rw [← Fintype.sum_sigma' (fun s : D.State => fun ℓ : D.Circle s → Bool =>
      cubeComparison Θ η x ⟨s, ℓ⟩ * ((∑ c, CubeCommutes.edgeSign s c *
        PlanarCube.edgeEntry D c ⟨s, ℓ⟩ ⟨s', ℓ'⟩ : ℤ) : ℚ))]
    refine Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun y => ?_
    rw [hD.incidence_eq_planarCube, PlanarCube.incidence_eq_sum_edgeEntry]
    rfl
  rw [hR]
  show (η (fun l => ℓ' (D.loopCircle s' l)) s')⁻¹ *
    Θ (s', fun l => ℓ' (D.loopCircle s' l))
      (matTotal mat x (s', fun l => ℓ' (D.loopCircle s' l))) ℓ' = _
  rw [matTotal_apply, map_sum, Finset.sum_apply]
  simp only [hentry]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_comm (β := ℚ)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hE : PlanarCube.edgeEntry D c ⟨s, ℓ⟩ ⟨s', ℓ'⟩ = 0
  · rw [hE]
    simp only [Int.cast_zero, mul_zero]
  · obtain ⟨hsc, hs', hloop⟩ := PlanarCube.edgeEntry_ne_zero hE
    have hs'' : s' = Function.update s c true := hs'
    subst hs''
    have hu : (fun l => ℓ (D.loopCircle s l)) =
        fun l => ℓ' (D.loopCircle (Function.update s c true) l) :=
      funext fun l => (hloop l).symm
    show _ = (η (fun l => ℓ (D.loopCircle s l)) s)⁻¹ *
      Θ (s, fun l => ℓ (D.loopCircle s l)) (x (s, fun l => ℓ (D.loopCircle s l))) ℓ * _
    rw [hu]
    have h1 := hη (fun l => ℓ' (D.loopCircle (Function.update s c true) l)) s c hsc
    have h2 := hη0 (fun l => ℓ' (D.loopCircle (Function.update s c true) l)) s
    have h3 := hη0 (fun l => ℓ' (D.loopCircle (Function.update s c true) l))
      (Function.update s c true)
    have h4 : (η (fun l => ℓ' (D.loopCircle (Function.update s c true) l))
          (Function.update s c true))⁻¹ *
        a s (fun l => ℓ' (D.loopCircle (Function.update s c true) l)) c =
        (η (fun l => ℓ' (D.loopCircle (Function.update s c true) l)) s)⁻¹ *
          (CubeCommutes.edgeSign s c : ℚ) := by
      field_simp
      linear_combination h1
    linear_combination
      (Θ (s, fun l => ℓ' (D.loopCircle (Function.update s c true) l))
        (x (s, fun l => ℓ' (D.loopCircle (Function.update s c true) l))) ℓ *
        (PlanarCube.edgeEntry D c ⟨s, ℓ⟩ ⟨Function.update s c true, ℓ'⟩ : ℚ)) * h4

/-- The comparison map carries the elements concentrated in the degree `k` of the cube onto the
Khovanov chains of height `k + sh` and degree `j`, when the range of every `Θ` consists of the
functions supported on the labellings of degree `j` that restrict to the index on the components
without crossings. -/
theorem map_cubeComparison_degPiece (sh j : ℤ) (deg : D.State × (Fin D.loops → Bool) → ℤ)
    (hdeg : ∀ t, deg t + sh = ((Finset.univ.filter fun c => t.1 c = true).card : ℤ))
    (hinj : ∀ t, Function.Injective (Θ t))
    (hrange : ∀ t (F : (D.Circle t.1 → Bool) → ℚ), F ∈ LinearMap.range (Θ t) ↔
      ∀ ℓ, F ℓ ≠ 0 → (∀ l, ℓ (D.loopCircle t.1 l) = t.2 l) ∧
        (EnhancedState.mk t.1 ℓ).qDegree = j)
    (η : (Fin D.loops → Bool) → D.State → ℚ) (hη : ∀ u s, η u s ≠ 0) (k : ℤ) :
    (degPiece W deg k).map (cubeComparison Θ η) = bracketPiece ℚ D (k + sh) j := by
  ext f
  constructor
  · rintro ⟨x, hx, rfl⟩ y hy
    rw [cubeComparison_apply] at hy
    have h1 : Θ y.cubeIndex (x y.cubeIndex) y.label ≠ 0 := right_ne_zero_of_mul hy
    have h2 : deg y.cubeIndex = k := by
      by_contra h
      apply h1
      rw [hx _ h, map_zero]
      rfl
    obtain ⟨-, h4⟩ := (hrange y.cubeIndex _).1 ⟨_, rfl⟩ y.label h1
    refine ⟨?_, h4⟩
    rw [← h2]
    exact (hdeg y.cubeIndex).symm
  · intro hf
    have hF : ∀ t, ∃ w : W t, Θ t w = fun ℓ =>
        if ∀ l, ℓ (D.loopCircle t.1 l) = t.2 l then η t.2 t.1 * f ⟨t.1, ℓ⟩ else 0 := by
      intro t
      apply LinearMap.mem_range.1
      apply (hrange t _).2
      intro ℓ hℓ
      by_cases hl : ∀ l, ℓ (D.loopCircle t.1 l) = t.2 l
      · rw [if_pos hl] at hℓ
        exact ⟨hl, (hf ⟨t.1, ℓ⟩ (right_ne_zero_of_mul hℓ)).2⟩
      · rw [if_neg hl] at hℓ
        exact absurd rfl hℓ
    choose x hx using hF
    refine ⟨x, ?_, ?_⟩
    · intro t ht
      apply hinj t
      rw [hx t, map_zero]
      funext ℓ
      by_cases hl : ∀ l, ℓ (D.loopCircle t.1 l) = t.2 l
      · rw [if_pos hl]
        have h0 : f ⟨t.1, ℓ⟩ = 0 := by
          by_contra hne
          apply ht
          have h5 : (EnhancedState.mk t.1 ℓ).height = k + sh := (hf _ hne).1
          have h6 := hdeg t
          have h7 : (EnhancedState.mk t.1 ℓ).height =
              ((Finset.univ.filter fun c => t.1 c = true).card : ℤ) := rfl
          linarith
        rw [h0, mul_zero]
        rfl
      · rw [if_neg hl]
        rfl
    · funext y
      have h1 : Θ y.cubeIndex (x y.cubeIndex) y.label = η y.cubeIndex.2 y.state * f y := by
        rw [hx]
        exact if_pos fun l => rfl
      rw [cubeComparison_apply, h1]
      exact inv_mul_cancel_left₀ (hη _ _) _

end Comparison

/-- COMPARISON.  `D` is a diagram code all of whose cube edges merge or split.  For every
internal degree `j` we are given spaces `W j (s, u)` indexed by the states `s` and the labellings
`u` of the components without crossings, with a matrix `mat j` of linear maps whose total map
squares to zero, and injective maps `Θ j (s, u)` to the functions on the labellings of the
circles of `s`, whose range consists of the functions supported on the labellings that restrict
to `u` on the components without crossings and have Khovanov degree `j`.  The matrix vanishes
away from the edges of the cube, and on the edge that changes the crossing `c` it is, through
`Θ`, the non-zero multiple `a s u c` (not depending on `j`) of the unsigned Khovanov edge map.
Then the homology of the total map, in the degree `i` of the grading `deg (s, u) + sh = |s|`, is
the Khovanov homology of the bracket of `D` in height `i + sh` and degree `j`. -/
theorem nonempty_subquotient_linearEquiv_bracketHomology (D : Diagram.PD)
    (hD : IsMergeSplit D) (sh : ℤ)
    (W : ℤ → D.State × (Fin D.loops → Bool) → Type)
    [∀ j t, AddCommGroup (W j t)] [∀ j t, Module ℚ (W j t)]
    (mat : ∀ j t t', W j t →ₗ[ℚ] W j t')
    (hsq : ∀ j x, matTotal (mat j) (matTotal (mat j) x) = 0)
    (deg : D.State × (Fin D.loops → Bool) → ℤ)
    (hdeg : ∀ t, deg t + sh = ((Finset.univ.filter fun c => t.1 c = true).card : ℤ))
    (Θ : ∀ j t, W j t →ₗ[ℚ] ((D.Circle t.1 → Bool) → ℚ))
    (hinj : ∀ j t, Function.Injective (Θ j t))
    (hrange : ∀ j t (F : (D.Circle t.1 → Bool) → ℚ), F ∈ LinearMap.range (Θ j t) ↔
      ∀ ℓ, F ℓ ≠ 0 → (∀ l, ℓ (D.loopCircle t.1 l) = t.2 l) ∧
        (EnhancedState.mk t.1 ℓ).qDegree = j)
    (a : D.State → (Fin D.loops → Bool) → D.Crossing → ℚ)
    (ha : ∀ s u c, s c = false → a s u c ≠ 0)
    (hzero : ∀ j t t', (∀ c, t.1 c = false → t' ≠ (Function.update t.1 c true, t.2)) →
      mat j t t' = 0)
    (hedge : ∀ j (t : D.State × (Fin D.loops → Bool)) (c : D.Crossing), t.1 c = false →
      ∀ (w : W j t) (ℓ' : D.Circle (Function.update t.1 c true) → Bool),
        Θ j (Function.update t.1 c true, t.2) (mat j t (Function.update t.1 c true, t.2) w) ℓ' =
          a t.1 t.2 c * ∑ ℓ : D.Circle t.1 → Bool, Θ j t w ℓ *
            (edgeCoeff (D.circleOf t.1) (D.circleOf (Function.update t.1 c true))
              (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) mulCoeff comulCoeff ℓ ℓ' : ℚ))
    (i j : ℤ) :
    Nonempty ((↥(LinearMap.ker (matTotal (mat j)) ⊓ degPiece (W j) deg i) ⧸
        ((degPiece (W j) deg (i - 1)).map (matTotal (mat j))).comap
          (LinearMap.ker (matTotal (mat j)) ⊓ degPiece (W j) deg i).subtype) ≃ₗ[ℚ]
      bracketHomology ℚ D (i + sh) j) := by
  classical
  have hentry := fun j => theta_mat_apply (hzero j) (hedge j)
  -- the two products of the scalars around every square of the cube are opposite
  have hanti : ∀ u s c c', c ≠ c' → s c = false → s c' = false →
      a s u c * a (Function.update s c true) u c' =
        -(a s u c' * a (Function.update s c' true) u c) := by
    intro u s c c' hne hc hc'
    obtain ⟨ℓ₀, hd, hl⟩ : ∃ ℓ₀ : D.Circle s → Bool,
        (∀ d, ℓ₀ (D.dartCircle s d) = false) ∧ ∀ l, ℓ₀ (D.loopCircle s l) = u l :=
      ⟨Sum.elim (fun _ => false) u, fun _ => rfl, fun _ => rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, Θ (EnhancedState.mk s ℓ₀).qDegree (s, u) w = Pi.single ℓ₀ 1 := by
      apply LinearMap.mem_range.1
      rw [hrange]
      intro ℓ hℓ
      have h : ℓ = ℓ₀ := by
        by_contra h
        exact hℓ (Pi.single_eq_of_ne h _)
      subst h
      exact ⟨hl, rfl⟩
    exact mul_eq_neg_mul_of_matTotal_comp_self hD (hsq _) (hentry _) s u hne hc hc' ℓ₀ hd w hw
  -- so they are the signs of the edges up to a rescaling of the vertices
  choose η hη0 hη using fun u => CubeGauge.exists_gauge_field (fun s c => a s u c)
    (fun s c h => ha s u c h) (hanti u)
  have hΦ := cubeComparison_injective (hinj j)
    (fun t w ℓ h => ((hrange j t _).1 ⟨w, rfl⟩ ℓ h).1) η hη0
  have hcomm := cubeComparison_matTotal hD (hentry j) η hη0 hη
  have himage := map_cubeComparison_degPiece sh j deg hdeg (hinj j) (hrange j) η hη0
  have key := Submodule.nonempty_subquotient_linearEquiv_of_injective (differential ℚ D)
    (matTotal (mat j)) (cubeComparison (Θ j) η) hΦ (fun x => (hcomm x).symm)
    (degPiece (W j) deg i) (degPiece (W j) deg (i - 1))
  rw [himage i, himage (i - 1), show i - 1 + sh = i + sh - 1 from sub_add_eq_add_sub _ _ _] at key
  exact key

end KhovanovB
