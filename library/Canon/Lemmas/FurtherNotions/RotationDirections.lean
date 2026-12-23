/-
Links that a rotation carries to themselves as sets of points.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.RotationSymmetryLift

/-!
# Directions invariant under a rotation

A link off the axis of a rotation that the rotation carries to itself as a set of points can be
directed so that the rotation keeps the directions.  Indeed no power of the rotation reverses a
component: the power would have a fixed point on it, so it would be the identity.  In a smooth
family of such links one choice of directions does for all times.  So the invariant links and the
equivariant isotopies of `Canon.Knot.RotationSymmetry`, where directions are kept, are those
without directions, with suitable directions added.

## Main results

* `Knot.Link.image_carrier_eq_iff`: links carried to themselves as sets of points.
* `Knot.Link.exists_family_iff_exists_rotationIsotopic`: isotopies through such links.
-/

open Set Function
open scoped Manifold ContDiff

namespace Knot

/-- A permutation with signs, as a permutation of the signed points. -/
def signedPointPerm {X : Type*} (π : Equiv.Perm X) (s : X → Bool) : Equiv.Perm (X × Bool) where
  toFun x := (π x.1, x.2 ^^ s x.1)
  invFun x := (π.symm x.1, x.2 ^^ s (π.symm x.1))
  left_inv x := by simp
  right_inv x := by simp

/-- If no power of a permutation with signs changes the sign of a point, then the points have signs
that it preserves. -/
theorem exists_sign {X : Type*} (π : Equiv.Perm X) (s : X → Bool)
    (h : ∀ (k : ℕ) x b, (signedPointPerm π s ^ k) (x, b) ≠ (x, !b)) :
    ∃ ε : X → Bool, ∀ x, ε (π x) = (ε x ^^ s x) := by
  set τ := signedPointPerm π s
  have h' : ∀ (k : ℤ) x b, (τ ^ k) (x, b) ≠ (x, !b) := fun k x b he => by
    obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact h k x b (by simpa using he)
    · rw [zpow_neg, Equiv.Perm.inv_eq_iff_eq, zpow_natCast] at he
      exact h k x (!b) (by rw [← he, Bool.not_not])
  have hfst : ∀ (k : ℤ) x, ((τ ^ k) x).1 = (π ^ k) x.1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro x; rw [zpow_add_one, zpow_add_one]; exact ih _
    | pred k ih => intro x; rw [zpow_sub_one, zpow_sub_one]; exact ih _
  let r : X → X := fun x => (Quotient.mk (Equiv.Perm.SameCycle.setoid π) x).out
  have hr : ∀ x, π.SameCycle (r x) x := fun x =>
    Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid π) x
  choose k hk using hr
  have key : ∀ x (l : ℤ), (π ^ l) (r x) = x → (τ ^ l) (r x, false) =
      (x, ((τ ^ k x) (r x, false)).2) := fun x l hl => by
    refine Prod.ext ((hfst _ _).trans hl) ?_
    by_contra hne
    refine h' (l - k x) x ((τ ^ k x) (r x, false)).2 ?_
    have h0 : (τ ^ k x) (r x, false) = (x, ((τ ^ k x) (r x, false)).2) :=
      Prod.ext ((hfst _ _).trans (hk x)) rfl
    rw [← h0, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
    exact Prod.ext ((hfst _ _).trans hl) (Bool.eq_not.2 hne)
  refine ⟨fun x => ((τ ^ k x) (r x, false)).2, fun x => ?_⟩
  have hrx : r (π x) = r x :=
    congrArg Quotient.out (Quotient.sound ((Equiv.Perm.sameCycle_apply_left.2 (.refl _ _))))
  have h1 := key (π x) (1 + k x) (by rw [hrx, zpow_one_add, Equiv.Perm.mul_apply, hk])
  have h2 := key x (k x) (hk x)
  rw [hrx, zpow_one_add, Equiv.Perm.mul_apply, h2] at h1
  simp only [hrx]
  exact (congrArg Prod.snd h1).symm

/-! ### The direction of a free symmetry -/

/-- A curve that a power of the rotation carries to itself, off the axis, keeps its direction: no
decreasing change of parameter does it. -/
theorem not_iterate_rotZ_eq_neg {θ : ℝ} {k : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, horiz (γ t) ≠ 0) (hinj : ∀ s t, γ s = γ t → ∃ m : ℤ, s - t = m * (2 * Real.pi))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hmono : Monotone φ)
    (h : ∀ t, (rotZ θ)^[k] (γ t) = γ (-φ t)) : False := by
  have hsurj : Surjective fun t => t + φ t := by
    refine (continuous_id.add hφ).surjective ?_ ?_
    · refine Filter.tendsto_atTop_add_right_of_le' _ (φ 0) Filter.tendsto_id ?_
      filter_upwards [Filter.eventually_ge_atTop 0] with t ht using hmono ht
    · refine Filter.tendsto_atBot_add_right_of_ge' _ (φ 0) Filter.tendsto_id ?_
      filter_upwards [Filter.eventually_le_atBot 0] with t ht using hmono ht
  obtain ⟨t, ht⟩ := hsurj 0
  obtain ⟨u, hu⟩ := hsurj Real.pi
  have hid : ∀ x, (rotZ θ)^[k] x = x := fun x => by
    have h0 := congrArg horiz (h t)
    rw [(horiz_rotZ_iterate θ k _).1, show -φ t = t by linarith] at h0
    have h1 := (mul_left_eq_self₀.1 h0).resolve_right (hγ t)
    refine eq_of_horiz_eq ?_ (horiz_rotZ_iterate θ k x).2
    rw [(horiz_rotZ_iterate θ k x).1, h1, one_mul]
  have h2 := h u
  rw [hid] at h2
  obtain ⟨m, hm⟩ := hinj _ _ h2
  have h3 : (1 : ℝ) = (2 * m : ℤ) := by
    push_cast
    have : Real.pi * (1 - 2 * m) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h Real.pi_ne_zero
    · linarith
  have h4 : (1 : ℤ) = 2 * m := by exact_mod_cast h3
  omega

/-- The points at which a closed condition on a parameter of the circle holds for some parameter are
closed. -/
theorem isClosed_setOf_exists_parameter {X : Type*} [TopologicalSpace X] {A : Set (X × ℝ)}
    (hA : IsClosed A) (h : ∀ x s, (x, s) ∈ A → ∃ s' ∈ Icc 0 (2 * Real.pi), (x, s') ∈ A) :
    IsClosed {x | ∃ s, (x, s) ∈ A} := by
  have h1 : IsClosed ((fun y : X × Icc 0 (2 * Real.pi) => (y.1, (y.2 : ℝ))) ⁻¹' A) :=
    hA.preimage (by fun_prop)
  convert isClosedMap_fst_of_compactSpace _ h1 using 1
  ext x
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨s', hs', h'⟩ := h x s hs
    exact ⟨(x, ⟨s', hs'⟩), h', rfl⟩
  · rintro ⟨⟨y, s⟩, hy, rfl⟩
    exact ⟨s, hy⟩

/-- The velocity of a smooth family of curves depends continuously on time and parameter. -/
theorem continuous_deriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ × ℝ → E}
    (hG : ContDiff ℝ ∞ G) : Continuous fun q : ℝ × ℝ => deriv (fun t => G (q.1, t)) q.2 := by
  have h : ∀ q : ℝ × ℝ, deriv (fun t => G (q.1, t)) q.2 = fderiv ℝ G q (0, 1) := fun q =>
    ((hG.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
  simp only [h]
  exact (hG.continuous_fderiv (by simp)).clm_apply continuous_const

variable {n p : ℕ}

/-- The rotation carries a component of a family of links, all of which it carries to themselves as
sets of points, to one component for all times. -/
theorem exists_component_of_family {θ : ℝ} {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (h : ∀ u i t, ∃ j s, rotZ θ (F u i t) = F u j s) (i : Fin n) :
    ∃ j, ∀ u t, ∃ s, rotZ θ (F u i t) = F u j s := by
  let C : Fin n → Set (ℝ × ℝ) := fun j => {q | ∃ s, rotZ θ (F q.1 i q.2) = F q.1 j s}
  have hC : ∀ j, IsClosed (C j) := fun j => by
    refine isClosed_setOf_exists_parameter (A := {x : (ℝ × ℝ) × ℝ |
      rotZ θ (F x.1.1 i x.1.2) = F x.1.1 j x.2}) (isClosed_eq
        ((rotZ θ).continuous.comp ((hF i).continuous.comp continuous_fst))
        ((hF j).continuous.comp (continuous_fst.fst.prodMk continuous_snd))) fun x s hs => ?_
    obtain ⟨s', hs', he⟩ := ((F x.1).periodic j).exists_mem_Ico₀ (by positivity) s
    exact ⟨s', Ico_subset_Icc_self hs', hs.trans he⟩
  obtain ⟨j, s, hs⟩ := h 0 i 0
  have hcompl : (C j)ᶜ = ⋃ k : {k // k ≠ j}, C k.1 := by
    ext q
    simp only [mem_compl_iff, mem_iUnion]
    constructor
    · intro hq
      obtain ⟨k, s, hs⟩ := h q.1 i q.2
      exact ⟨⟨k, fun he => hq ⟨s, he ▸ hs⟩⟩, s, hs⟩
    · rintro ⟨⟨k, hk⟩, s, hs⟩ ⟨s', hs'⟩
      exact hk ((F q.1).injective (hs.symm.trans hs')).1
  have huniv : C j = univ := IsClopen.eq_univ ⟨hC j, by
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun k => hC k.1⟩ ⟨(0, 0), s, hs⟩
  exact ⟨j, fun u t => (huniv.symm ▸ mem_univ (u, t) : (u, t) ∈ C j)⟩

/-- The rotation carries a component of such a family to another one with the same direction at all
times or against it at all times. -/
theorem exists_direction_of_family {θ : ℝ} {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2) {i j : Fin n}
    (h : ∀ u t, ∃ s, rotZ θ (F u i t) = F u j s) :
    ∃ b : Bool, ∀ u t, ∃ s, rotZ θ (F u i t) = F u j s ∧ ∃ r : ℝ, 0 < r ∧
      deriv (fun t => rotZ θ (F u i t)) t = (if b then -r else r) • deriv (F u j) s := by
  have hγ : ContDiff ℝ ∞ fun q : ℝ × ℝ => rotZ θ (F q.1 i q.2) := (rotZ θ).contDiff.comp (hF i)
  -- the two velocities are parallel
  have hpar : ∀ u t s, rotZ θ (F u i t) = F u j s → ∃ r : ℝ, r ≠ 0 ∧
      deriv (fun t => rotZ θ (F u i t)) t = r • deriv (F u j) s := fun u t s hs => by
    obtain ⟨ψ, hψ, hγψ⟩ := Link.exists_contDiff_lift_of_range_subset ((F u).contDiff j)
      ((F u).periodic j) ((F u).deriv_ne_zero j) (fun s t he => ((F u).injective he).2)
      ((rotZ θ).contDiff.comp ((F u).contDiff i)) (by
        rintro _ ⟨t, rfl⟩
        obtain ⟨s, hs⟩ := h u t
        exact ⟨s, hs.symm⟩)
    have hd : HasDerivAt (fun x => F u j (ψ x)) (deriv ψ t • deriv (F u j) (ψ t)) t :=
      (((F u).contDiff j).differentiable (by simp) _).hasDerivAt.scomp t
        (hψ.differentiable (by simp) t).hasDerivAt
    have hds : deriv (F u j) s = deriv (F u j) (ψ t) := by
      obtain ⟨-, k, hk⟩ := (F u).injective (hs.symm.trans (hγψ t))
      rw [sub_eq_iff_eq_add'.1 hk, (Link.deriv_periodic_of_periodic ((F u).periodic j)).int_mul k]
    have he : deriv (fun t => rotZ θ (F u i t)) t = deriv ψ t • deriv (F u j) s := by
      rw [hds, ← hd.deriv]
      exact congrArg (fun f => deriv f t) (funext hγψ)
    refine ⟨deriv ψ t, fun h0 => ?_, he⟩
    have h1 : deriv (fun t => rotZ θ (F u i t)) t = rotZ θ (deriv (F u i) t) :=
      ((rotZ θ).hasFDerivAt.comp_hasDerivAt t
        (((F u).contDiff i).differentiable (by simp) t).hasDerivAt).deriv
    rw [h1, h0, zero_smul] at he
    exact (F u).deriv_ne_zero i t (rotZ_injective θ (he.trans (map_zero _).symm))
  let g : ℝ × ℝ → ℝ → ℝ := fun q s =>
    inner ℝ (deriv (fun t => rotZ θ (F q.1 i t)) q.2) (deriv (F q.1 j) s)
  have hg : Continuous fun x : (ℝ × ℝ) × ℝ => g x.1 x.2 :=
    ((continuous_deriv_snd hγ).comp continuous_fst).inner
      ((continuous_deriv_snd (hF j)).comp (continuous_fst.fst.prodMk continuous_snd))
  let C : Set ℝ → Set (ℝ × ℝ) := fun J => {q | ∃ s, rotZ θ (F q.1 i q.2) = F q.1 j s ∧ g q s ∈ J}
  have hC : ∀ J, IsClosed J → IsClosed (C J) := fun J hJ => by
    refine isClosed_setOf_exists_parameter (A := {x : (ℝ × ℝ) × ℝ |
      rotZ θ (F x.1.1 i x.1.2) = F x.1.1 j x.2 ∧ g x.1 x.2 ∈ J}) ((isClosed_eq
        (hγ.continuous.comp continuous_fst) ((hF j).continuous.comp
          (continuous_fst.fst.prodMk continuous_snd))).inter (hJ.preimage hg)) fun x s hs => ?_
    obtain ⟨s', hs', he⟩ := Periodic.exists_mem_Ico₀ (c := 2 * Real.pi)
      (f := fun s => (F x.1 j s, deriv (F x.1 j) s)) (fun s => Prod.ext ((F x.1).periodic j s)
        (Link.deriv_periodic_of_periodic ((F x.1).periodic j) s)) (by positivity) s
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact ⟨s', Ico_subset_Icc_self hs', hs.1.trans h1, by
      have h3 := hs.2
      simp only [g] at h3 ⊢
      rwa [← h2]⟩
  have hval : ∀ q s, rotZ θ (F q.1 i q.2) = F q.1 j s → ∃ r : ℝ, r ≠ 0 ∧
      deriv (fun t => rotZ θ (F q.1 i t)) q.2 = r • deriv (F q.1 j) s ∧
        (0 ≤ g q s ↔ 0 < r) ∧ (g q s ≤ 0 ↔ r < 0) := fun q s hs => by
    obtain ⟨r, hr, he⟩ := hpar q.1 q.2 s hs
    have hpos : 0 < inner ℝ (deriv (F q.1 j) s) (deriv (F q.1 j) s) :=
      real_inner_self_pos.2 ((F q.1).deriv_ne_zero j s)
    have hg : g q s = r * inner ℝ (deriv (F q.1 j) s) (deriv (F q.1 j) s) := by
      simp only [g]
      rw [he, real_inner_smul_left]
    refine ⟨r, hr, he, ?_, ?_⟩
    · rw [hg, mul_nonneg_iff_of_pos_right hpos, hr.symm.le_iff_lt]
    · rw [hg, ← not_lt, mul_pos_iff_of_pos_right hpos, not_lt, hr.le_iff_lt]
  have huniq : ∀ q s s', rotZ θ (F q.1 i q.2) = F q.1 j s → rotZ θ (F q.1 i q.2) = F q.1 j s' →
      g q s = g q s' := fun q s s' hs hs' => by
    obtain ⟨-, k, hk⟩ := (F q.1).injective (hs.symm.trans hs')
    simp only [g]
    rw [sub_eq_iff_eq_add'.1 hk,
      (Link.deriv_periodic_of_periodic ((F q.1).periodic j)).int_mul k]
  have hcompl : (C (Ici 0))ᶜ = C (Iic 0) := by
    ext q
    obtain ⟨s, hs⟩ := h q.1 q.2
    obtain ⟨r, hr, -, hgr⟩ := hval q s hs
    have h1 : q ∈ C (Ici 0) ↔ 0 ≤ g q s :=
      ⟨fun ⟨s', hs', h'⟩ => by rwa [huniq q s s' hs hs'], fun h' => ⟨s, hs, h'⟩⟩
    have h2 : q ∈ C (Iic 0) ↔ g q s ≤ 0 :=
      ⟨fun ⟨s', hs', h'⟩ => by rwa [huniq q s s' hs hs'], fun h' => ⟨s, hs, h'⟩⟩
    rw [mem_compl_iff, h1, h2, hgr.1, hgr.2, not_lt, hr.le_iff_lt]
  rcases isClopen_iff.1 (⟨hC _ isClosed_Ici, isClosed_compl_iff.1 (by
    rw [hcompl]; exact hC _ isClosed_Iic)⟩ : IsClopen (C (Ici 0))) with h0 | h0
  · refine ⟨true, fun u t => ?_⟩
    obtain ⟨s, hs, hgs⟩ : (u, t) ∈ C (Iic 0) := by rw [← hcompl, h0, compl_empty]; trivial
    obtain ⟨r, -, he, -, hr⟩ := hval _ s hs
    exact ⟨s, hs, -r, neg_pos.2 (hr.1 hgs), by simpa using he⟩
  · refine ⟨false, fun u t => ?_⟩
    obtain ⟨s, hs, hgs⟩ : (u, t) ∈ C (Ici 0) := by rw [h0]; trivial
    obtain ⟨r, -, he, hr, -⟩ := hval _ s hs
    exact ⟨s, hs, r, hr.1 hgs, by simpa using he⟩

/-- The velocity of a curve that may be run through backwards. -/
theorem deriv_comp_flip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (b : Bool)
    (t : ℝ) : deriv (fun t => f (Link.flip b t)) t =
      (if b then (-1 : ℝ) else 1) • deriv f (Link.flip b t) := by
  cases b
  · simp [Link.flip]
  · simp [Link.flip, deriv_comp_neg]

/-- **Links that a rotation carries to themselves as sets of points have invariant directions.**  In
a smooth family of such links off the axis one choice of directions does for all times. -/
theorem exists_reorient_isRotationInvariant (hp : 1 < p)
    {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2) (hax : ∀ u i t, ¬ IsOnAxis (F u i t))
    (h : ∀ u, axisTurnBy p '' (F u).carrier ⊆ (F u).carrier) :
    ∃ ε, ∀ u, ((F u).reorient ε).IsRotationInvariant p := by
  set θ := 2 * Real.pi / p
  have h' : ∀ u i t, ∃ j s, rotZ θ (F u i t) = F u j s := fun u i t => by
    obtain ⟨j, s, hs⟩ := Link.mem_carrier.1 (h u ⟨_, (F u).apply_mem_carrier i t, rfl⟩)
    exact ⟨j, s, hs.symm⟩
  choose σ hσ using exists_component_of_family hF h'
  choose b hb using fun i => exists_direction_of_family hF (hσ i)
  have hlift : ∀ i, ∃ φ : ℝ → ℝ, Continuous φ ∧ Monotone φ ∧ Surjective φ ∧
      ∀ t, rotZ θ (F 0 i t) = F 0 (σ i) (Link.flip (b i) (φ t)) := fun i => by
    obtain ⟨j, φ, N, hN, hφ, hpos, hper, he⟩ := ((F 0).reorient fun _ => b i).exists_forward_lift
      (γ := fun t => rotZ θ (F 0 i t)) ((rotZ _).contDiff.comp ((F 0).contDiff i))
      (fun t => congrArg (rotZ θ) ((F 0).periodic i t)) fun t => by
        obtain ⟨s, hs, r, hr, hd⟩ := hb i 0 t
        refine ⟨σ i, Link.flip (b i) s, by rw [Link.reorient_apply, Link.flip_flip, hs], r, hr, ?_⟩
        rw [hd, show ⇑((F 0).reorient fun _ => b i) (σ i) = fun t => F 0 (σ i) (Link.flip (b i) t)
          from rfl, deriv_comp_flip, Link.flip_flip, smul_smul]
        cases b i <;> simp
    have hj : j = σ i := by
      obtain ⟨s, hs⟩ := hσ i 0 0
      exact ((F 0).injective ((he 0).symm.trans hs)).1
    subst hj
    exact ⟨φ, hφ.continuous, (strictMono_of_deriv_pos hpos).monotone,
      surjective_of_add_period hφ.continuous hN.ne' hper, he⟩
  choose φ hφ hmono hsurj he using hlift
  have hinj : Injective σ := fun i i' hi => by
    obtain ⟨t, ht⟩ := hsurj i (Link.flip (b i) (Link.flip (b i') (φ i' 0)))
    refine ((F 0).injective (rotZ_injective θ ?_ : F 0 i t = F 0 i' 0)).1
    rw [he, he, ht, Link.flip_flip, hi]
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj)
  have hpow : ∀ (k : ℕ) i c, ∃ Φ : ℝ → ℝ, Continuous Φ ∧ Monotone Φ ∧ ∀ t,
      (rotZ θ)^[k] (F 0 i (Link.flip c t)) = F 0 ((signedPointPerm π b ^ k) (i, c)).1
        (Link.flip ((signedPointPerm π b ^ k) (i, c)).2 (Φ t)) := fun k i c => by
    induction k with
    | zero => exact ⟨id, continuous_id, monotone_id, fun t => rfl⟩
    | succ k ih =>
      obtain ⟨Φ, hΦ, hΦm, h1⟩ := ih
      rw [pow_succ', Equiv.Perm.mul_apply]
      generalize (signedPointPerm π b ^ k) (i, c) = x at h1
      obtain ⟨j, d⟩ := x
      refine ⟨fun t => Link.flip d (φ j (Link.flip d (Φ t))), ?_, ?_, fun t => ?_⟩
      · exact (Link.contMDiff_flip d).continuous.comp
          ((hφ j).comp ((Link.contMDiff_flip d).continuous.comp hΦ))
      · cases d
        · exact (hmono j).comp hΦm
        · exact fun s t hst => neg_le_neg (hmono j (neg_le_neg (hΦm hst)))
      · rw [iterate_succ_apply', h1, he]
        change F 0 (σ j) _ = F 0 (σ j) (Link.flip (d ^^ b j) _)
        cases d <;> cases b j <;> simp [Link.flip]
  obtain ⟨ε, hε⟩ := exists_sign π b fun k i c hk => by
    obtain ⟨Φ, hΦ, hΦm, h1⟩ := hpow k i c
    rw [hk] at h1
    refine not_iterate_rotZ_eq_neg (θ := θ) (k := k) (γ := fun t => F 0 i (Link.flip c t))
      (fun t => (horiz_ne_zero_iff _).2 (hax 0 i _))
      (fun s t hst => ((F 0).injective_comp_flip (fun _ => c) i i s t hst).2) hΦ hΦm fun t => ?_
    rw [h1]
    cases c <;> simp [Link.flip]
  refine ⟨ε, fun u => ⟨hp, fun i t => hax u i _, fun i t => ?_⟩⟩
  obtain ⟨s, hs, r, hr, hd⟩ := hb i u (Link.flip (ε i) t)
  refine ⟨σ i, Link.flip (ε (σ i)) s, by rw [Link.reorient_apply, Link.reorient_apply,
    Link.flip_flip, axisTurnBy_eq_rotZ, hs], r, hr, ?_⟩
  have h1 := deriv_comp_flip (fun t => rotZ θ (F u i t)) (ε i) t
  have h2 := deriv_comp_flip (F u (σ i)) (ε (σ i)) (Link.flip (ε (σ i)) s)
  rw [Link.flip_flip] at h2
  refine h1.trans (Eq.trans ?_ (congrArg (r • ·) h2).symm)
  rw [hd, show ε (σ i) = (ε i ^^ b i) from hε i]
  cases ε i <;> cases b i <;> simp

namespace Link

/-- The rotation carries an invariant link onto itself. -/
theorem IsRotationInvariant.image_carrier {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsRotationInvariant p) : axisTurnBy p '' L.carrier = L.carrier := by
  obtain ⟨π, φ, h, hφ, -, hper⟩ := hL.exists_symmetry
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_carrier.1 hx
    exact mem_carrier.2 ⟨π i, φ i t, (h i t).symm⟩
  · obtain ⟨i, t, rfl⟩ := mem_carrier.1 hx
    obtain ⟨s, hs⟩ := surjective_of_add_period (hφ (π.symm i)).continuous one_ne_zero
      (by simpa using hper (π.symm i)) t
    exact ⟨_, L.apply_mem_carrier (π.symm i) s, by
      rw [axisTurnBy_eq_rotZ, h, hs, Equiv.apply_symm_apply]⟩

/-- **Rotation invariance without directions.**  A link off the axis is carried to itself by the
rotation as a set of points exactly if with suitable directions it is rotation invariant. -/
theorem image_carrier_eq_iff (hp : 1 < p) {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : ∀ i t, ¬ IsOnAxis (L i t)) :
    axisTurnBy p '' L.carrier = L.carrier ↔ ∃ ε, (L.reorient ε).IsRotationInvariant p := by
  constructor
  · intro h
    obtain ⟨ε, hε⟩ := exists_reorient_isRotationInvariant hp (F := fun _ => L)
      (fun i => (L.contDiff i).comp contDiff_snd) (fun _ => hL) fun _ => h.subset
    exact ⟨ε, hε 0⟩
  · rintro ⟨ε, hε⟩
    simpa using hε.image_carrier

/-- **Equivariant isotopy without directions.**  Two links are isotopic through links off the axis
that the rotation carries to themselves as sets of points exactly if, with suitable directions, they
are equivariantly isotopic. -/
theorem exists_family_iff_exists_rotationIsotopic (hp : 1 < p)
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    (∃ F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun q : ℝ × ℝ => F q.1 i q.2) ∧
        F 0 = L ∧ F 1 = L' ∧ ∀ u, (∀ i t, ¬ IsOnAxis (F u i t)) ∧
          axisTurnBy p '' (F u).carrier = (F u).carrier) ↔
      ∃ ε, (L.reorient ε).RotationIsotopic p (L'.reorient ε) := by
  constructor
  · rintro ⟨F, hF, rfl, rfl, h⟩
    obtain ⟨ε, hε⟩ := exists_reorient_isRotationInvariant hp
      (fun i => contMDiff_prod_iff_contDiff.1 (hF i)) (fun u => (h u).1) fun u => (h u).2.subset
    exact ⟨ε, fun u => (F u).reorient ε, IsSmoothFamily.reorient hF ε, rfl, rfl, hε⟩
  · rintro ⟨ε, F, hF, h0, h1, h⟩
    refine ⟨fun u => (F u).reorient ε, IsSmoothFamily.reorient hF ε, by simp [h0], by simp [h1],
      fun u => ⟨fun i t => (h u).2.1 i _, by simpa using (h u).image_carrier⟩⟩

end Link

end Knot
