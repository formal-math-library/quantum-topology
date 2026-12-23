/-
Restrictions of families of cocycles of several groups.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Codimension
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Cocycle
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Cut

/-!
# Cocycles of several groups

Finitely presented groups `X v` are mapped to a group `P` with finite quotients.  A family of
cocycles, one of each `X v`, is restricted to finitely many elements of the groups.  The projection
onto these restrictions respects the groups: on a basis vector it is approximated by functions
supported in one coset of the image of one of them.

## Main definitions

* `Canon.ProfiniteBoundary.familyRestrictions`: restrictions of families of cocycles.

## Main results

* `Canon.ProfiniteBoundary.familyRestrictions_starProjection_single`: the projection is on a basis
  vector that of one group.
* `Canon.ProfiniteBoundary.exists_forall_norm_familyRestrictions_sub_le`: it is local.
* `Canon.ProfiniteBoundary.exists_eventually_norm_starProjection_sub_le`: so are projections onto
  invariant subspaces of small codimension.
-/

open Filter Finset Module
open scoped RealInnerProductSpace

namespace Canon.ProfiniteBoundary

variable {P G : Type*} [Group P] [Group G] {V κ I : Type} {X : V → Type} [∀ v, Group (X v)]

/-- The values at elements `b _ k _` of families of cocycles of groups `X v`, with values in
functions on a quotient, up to a coboundary for each class of elements. -/
def familyRestrictions (f : P →* G) (u : ∀ v, X v →* P) (v : I → V) (i : κ → I)
    (b : ∀ v₀ k, v (i k) = v₀ → X v₀) : Submodule ℝ (EuclideanSpace ℝ (κ × G)) where
  carrier := {z | ∃ w : ∀ v, X v → G → ℝ, (∀ v, IsCocycle (f.comp (u v)) (w v)) ∧
    ∃ t : I → G → ℝ, ∀ k x,
      z (k, x) = w _ (b _ k rfl) x + t (i k) (x * f (u _ (b _ k rfl))) - t (i k) x}
  zero_mem' := ⟨0, fun _ _ _ _ => by simp, 0, fun _ _ => by simp⟩
  add_mem' := by
    rintro z z' ⟨w, hw, t, h⟩ ⟨w', hw', t', h'⟩
    refine ⟨w + w', fun v g k x => ?_, t + t', fun k x => ?_⟩
    · simp only [Pi.add_apply, hw v g k x, hw' v g k x]
      ring
    · simp only [Pi.add_apply, PiLp.add_apply, h, h']
      ring
  smul_mem' := by
    rintro r z ⟨w, hw, t, h⟩
    refine ⟨r • w, fun v g k x => ?_, r • t, fun k x => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hw v g k x]
      ring
    · simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, h]
      ring

variable {f : P →* G} {u : ∀ v, X v →* P} {v : I → V} {i : κ → I}
  {b : ∀ v₀ k, v (i k) = v₀ → X v₀}

open scoped Classical in
variable (b) in
/-- The elements of one of the groups, and the identity in place of the others. -/
noncomputable def elementsOf (v₀ : V) (k : κ) : X v₀ :=
  if h : v (i k) = v₀ then b v₀ k h else 1

theorem elementsOf_of_eq {v₀ : V} {k : κ} (h : v (i k) = v₀) : elementsOf b v₀ k = b v₀ k h :=
  dif_pos h

theorem elementsOf_of_ne {v₀ : V} {k : κ} (h : v (i k) ≠ v₀) : elementsOf b v₀ k = 1 :=
  dif_neg h

/-- Restrictions of cocycles of one of the groups vanish at elements of the others. -/
theorem apply_eq_zero_of_mem {v₀ : V} {z : EuclideanSpace ℝ (κ × G)}
    (hz : z ∈ restrictions (f.comp (u v₀)) (elementsOf b v₀) i) {k : κ} (h : v (i k) ≠ v₀) (x : G) :
    z (k, x) = 0 := by
  obtain ⟨w, hw, t, ht⟩ := hz
  rw [ht, elementsOf_of_ne h, hw.map_one, map_one, mul_one]
  ring

/-- Restrictions of cocycles of one of the groups are restrictions of families. -/
theorem restrictions_le_familyRestrictions (v₀ : V) :
    restrictions (f.comp (u v₀)) (elementsOf b v₀) i ≤ familyRestrictions f u v i b := by
  classical
  intro z hz
  have h0 := fun {k} h x => apply_eq_zero_of_mem hz (k := k) h x
  obtain ⟨w, hw, t, ht⟩ := hz
  refine ⟨fun v₁ => if h : v₁ = v₀ then h ▸ w else 0, fun v₁ => ?_,
    fun i x => if v i = v₀ then t i x else 0, fun k x => ?_⟩
  · by_cases h : v₁ = v₀
    · subst h
      simpa using hw
    · simp only [h, dite_false]
      exact fun _ _ _ => by simp
  · by_cases h : v (i k) = v₀
    · subst h
      simp [ht, elementsOf_of_eq]
    · simp [h0 h, h]

/-- The part of a restriction of a family that belongs to one group. -/
theorem exists_mem_of_mem_familyRestrictions {z : EuclideanSpace ℝ (κ × G)}
    (hz : z ∈ familyRestrictions f u v i b) (v₀ : V) :
    ∃ z' ∈ restrictions (f.comp (u v₀)) (elementsOf b v₀) i,
      ∀ k x, v (i k) = v₀ → z' (k, x) = z (k, x) := by
  obtain ⟨w, hw, t, ht⟩ := hz
  refine ⟨WithLp.toLp 2 fun a => w v₀ (elementsOf b v₀ a.1) a.2 +
    t (i a.1) (a.2 * f (u v₀ (elementsOf b v₀ a.1))) - t (i a.1) a.2,
    ⟨w v₀, hw v₀, t, fun k x => rfl⟩, fun k x h => ?_⟩
  subst h
  simp [ht, elementsOf_of_eq]

/-- Left translations keep the restrictions of families. -/
theorem toLp_mem_familyRestrictions {z : EuclideanSpace ℝ (κ × G)}
    (hz : z ∈ familyRestrictions f u v i b) (g : G) :
    WithLp.toLp 2 (fun a : κ × G => z (a.1, g * a.2)) ∈ familyRestrictions f u v i b := by
  obtain ⟨w, hw, t, ht⟩ := hz
  refine ⟨fun v y x => w v y (g * x), fun v y y' x => ?_, fun i x => t i (g * x), fun k x => ?_⟩
  · simp [hw v y y' (g * x), mul_assoc]
  · simp [ht, mul_assoc]

section Projection

variable [Fintype G] [Fintype κ] [DecidableEq κ] [DecidableEq G]

/-- **The projection onto restrictions of families** is on a basis vector that of one group. -/
theorem familyRestrictions_starProjection_single (k : κ) (g : G) :
    (familyRestrictions f u v i b).starProjection (EuclideanSpace.single (k, g) 1) =
      (restrictions (f.comp (u (v (i k)))) (elementsOf b (v (i k))) i).starProjection
        (EuclideanSpace.single (k, g) 1) := by
  set R := restrictions (f.comp (u (v (i k)))) (elementsOf b (v (i k))) i
  set δ : EuclideanSpace ℝ (κ × G) := EuclideanSpace.single (k, g) 1 with hδ
  have hmem : R.starProjection δ ∈ R := Submodule.starProjection_apply_mem _ _
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (restrictions_le_familyRestrictions _ hmem) fun z hz => ?_
  obtain ⟨z', hz', h⟩ := exists_mem_of_mem_familyRestrictions hz (v (i k))
  rw [← Submodule.starProjection_inner_eq_zero (K := R) δ z' hz', PiLp.inner_apply,
    PiLp.inner_apply]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : v (i a.1) = v (i k)
  · rw [← h a.1 a.2 ha]
  · have h1 : a ≠ (k, g) := fun h => ha (by rw [h])
    rw [PiLp.sub_apply, apply_eq_zero_of_mem hmem ha a.2, hδ, PiLp.single_apply,
      if_neg h1]
    simp

end Projection

section Local

omit [Group P] in
/-- Cutting a function on `κ × P` down to a part of `κ`. -/
theorem pushVec_filter_apply {Q : Type*} (f : P → Q) (q : κ → Prop) [DecidablePred q]
    (y : κ × P →₀ ℝ) (a : κ × Q) :
    pushVec (Prod.map id f) (y.filter fun m => q m.1) a =
      if q a.1 then pushVec (Prod.map id f) y a else 0 := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add y z hy hz =>
    rw [Finsupp.filter_add, map_add, PiLp.add_apply, hy, hz, map_add, PiLp.add_apply]
    split_ifs <;> simp
  | single n r =>
    by_cases hn : q n.1
    · rw [Finsupp.filter_single_of_pos (fun m : κ × P => q m.1) hn, pushVec_single]
      split_ifs with h
      · rfl
      · have h1 : a ≠ Prod.map id f n := fun h' => h (by rwa [h'])
        simp [h1]
    · rw [Finsupp.filter_single_of_neg (fun m : κ × P => q m.1) hn, map_zero, pushVec_single]
      split_ifs with h
      · have h1 : a ≠ Prod.map id f n := fun h' => hn (by rwa [h'] at h)
        simp [h1]
      · rfl

variable {J : Type*} {G : J → Type} [∀ j, Group (G j)] [∀ j, Fintype (G j)] {π : ∀ j, P →* G j}
  [Fintype κ]

variable (π b) in
/-- **The projection onto restrictions of families is local**: on a basis vector it is approximated
by functions supported in one coset of the image of one of the groups. -/
theorem exists_forall_norm_familyRestrictions_sub_le [Finite I]
    [∀ v, Group.IsFinitelyPresented (X v)] (n : κ × P) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : κ × P →₀ ℝ,
      (∀ m ∈ y.support, v (i m.1) = v (i n.1) ∧ n.2⁻¹ * m.2 ∈ (u (v (i n.1))).range) ∧
      ∀ j, ‖(familyRestrictions (π j) u v i b).starProjection
          (pushVec (Prod.map id (π j)) (Finsupp.single n 1)) -
        pushVec (Prod.map id (π j)) y‖ ≤ ε := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨w, hw⟩ := isApprox_starProjection_restrictions
    (fun j => (π j).comp (u (v (i n.1)))) (elementsOf b (v (i n.1))) i n.1 ε hε
  set y : κ × P →₀ ℝ := w.mapDomain fun a => (a.1, n.2 * u _ a.2) with hy
  refine ⟨y.filter fun m => v (i m.1) = v (i n.1), fun m hm => ?_, fun j => ?_⟩
  · rw [Finsupp.support_filter, mem_filter] at hm
    obtain ⟨a, -, rfl⟩ := mem_image.1 (Finsupp.mapDomain_support hm.1)
    exact ⟨hm.2, by simp⟩
  · have h1 : pushVec (Prod.map id (π j)) y =
        spread (fun j => (π j).comp (u (v (i n.1)))) j (π j n.2) w := by
      rw [hy, pushVec, spread, Finsupp.linearCombination_mapDomain]
      refine congrArg (fun F => Finsupp.linearCombination ℝ F w) (funext fun a => ?_)
      simp only [Function.comp_apply, Prod.map_apply, id_eq, map_mul, MonoidHom.comp_apply]
      congr!
    set R := restrictions ((π j).comp (u (v (i n.1)))) (elementsOf b (v (i n.1))) i
    have h2 : ‖R.starProjection (EuclideanSpace.single (n.1, π j n.2) 1) -
        pushVec (Prod.map id (π j)) y‖ ≤ ε := h1 ▸ hw j (π j n.2)
    have h3 : (familyRestrictions (π j) u v i b).starProjection
        (pushVec (Prod.map id (π j)) (Finsupp.single n 1)) =
        R.starProjection (EuclideanSpace.single (n.1, π j n.2) 1) := by
      rw [← familyRestrictions_starProjection_single, pushVec_single, one_smul]
      congr!
    have h4 : R.starProjection (EuclideanSpace.single (n.1, π j n.2) 1) ∈ R :=
      Submodule.starProjection_apply_mem _ _
    rw [h3]
    refine le_trans ?_ h2
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (sum_le_sum fun a _ => ?_)
    rw [PiLp.sub_apply, PiLp.sub_apply,
      pushVec_filter_apply (π j) (fun k => v (i k) = v (i n.1)) y a]
    split_ifs with h
    · rfl
    · rw [apply_eq_zero_of_mem h4 h a.2, sub_zero, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _

variable {l : Filter J} {E : ∀ j, Submodule ℝ (EuclideanSpace ℝ (κ × G j))}
  (hE : ∀ j, E j ≤ familyRestrictions (π j) u v i b)
  (hshift : ∀ j g, ∀ z ∈ E j, WithLp.toLp 2 (fun a : κ × G j => z (a.1, g * a.2)) ∈ E j)
  (hdim : ∀ ε > 0, ∀ᶠ j in l, (finrank ℝ (familyRestrictions (π j) u v i b) : ℝ) ≤
    finrank ℝ (E j) + ε * Fintype.card (G j))

include hE hshift hdim

/-- Invariant subspaces of small codimension in the restrictions of families have almost the same
projections. -/
theorem eventually_norm_starProjection_sub_familyRestrictions_le (n : κ × P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, ‖(E j).starProjection (pushVec (Prod.map id (π j)) (Finsupp.single n 1)) -
      (familyRestrictions (π j) u v i b).starProjection
        (pushVec (Prod.map id (π j)) (Finsupp.single n 1))‖ ≤ ε := by
  classical
  filter_upwards [hdim (ε ^ 2) (by positivity)] with j hj
  have h1 : ∀ F : Submodule ℝ (EuclideanSpace ℝ (κ × G j)),
      (∀ g, ∀ z ∈ F, WithLp.toLp 2 (fun a : κ × G j => z (a.1, g * a.2)) ∈ F) →
      ∀ g, ∀ z ∈ F, shift g z ∈ F := fun F hF g z hz => by
    convert hF g⁻¹ z hz using 1
    ext a
    rw [shift_apply]
  have h2 : pushVec (Prod.map id (π j)) (Finsupp.single n 1) =
      EuclideanSpace.single (n.1, π j n.2) 1 := by
    rw [pushVec_single, one_smul]
    congr!
  rw [h2, norm_sub_rev]
  exact norm_starProjection_sub_single_le (hE j) (h1 _ (hshift j))
    (h1 _ fun g z hz => toLp_mem_familyRestrictions hz g) hε.le (by linarith) n.1 (π j n.2)

/-- The projections onto invariant subspaces of small codimension in the restrictions of families
are local. -/
theorem exists_eventually_norm_starProjection_sub_le [Finite I]
    [∀ v, Group.IsFinitelyPresented (X v)] (n : κ × P) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : κ × P →₀ ℝ,
      (∀ m ∈ y.support, v (i m.1) = v (i n.1) ∧ n.2⁻¹ * m.2 ∈ (u (v (i n.1))).range) ∧
      ∀ᶠ j in l, ‖(E j).starProjection (pushVec (Prod.map id (π j)) (Finsupp.single n 1)) -
        pushVec (Prod.map id (π j)) y‖ ≤ ε := by
  obtain ⟨y, hy, hy'⟩ := exists_forall_norm_familyRestrictions_sub_le b π n (half_pos hε)
  refine ⟨y, hy, (eventually_norm_starProjection_sub_familyRestrictions_le hE hshift hdim n
    (half_pos hε)).mono fun j hj => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hj (hy' j)).trans_eq (add_halves ε))⟩

end Local

end Canon.ProfiniteBoundary
