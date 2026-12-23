/-
Cocycles of a finitely presented group with values in functions on its finite quotients.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Projections
import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# Cocycles as kernels of integral matrices

The cocycles of a finitely presented group with values in functions on a finite quotient are the
kernel of an integral matrix made of steps, and so are restrictions of cocycles to finitely many
elements the images of kernels.  The projection onto the restrictions is approximable.

## Main definitions

* `Canon.ProfiniteBoundary.IsCocycle`: cocycles;
* `Canon.ProfiniteBoundary.freeCocycle`: the cocycle of a free group with given values;
* `Canon.ProfiniteBoundary.restrictions`: values of cocycles at finitely many elements.

## Main results

* `Canon.ProfiniteBoundary.exists_restrictions_eq`: they are images of kernels;
* `Canon.ProfiniteBoundary.isApprox_starProjection_restrictions`: their projections.
-/

open Finset Module

namespace Canon.ProfiniteBoundary

/-- A cocycle with values in functions on a group `G`, on which the elements act by right
translation through a homomorphism to `G`. -/
def IsCocycle {X G R : Type*} [Group X] [Group G] [Add R] (f : X →* G) (z : X → G → R) : Prop :=
  ∀ g h x, z (g * h) x = z g x + z h (x * f g)

section Free

variable {G R ι : Type*} [Group G] [CommRing R]

/-- The affine bijection with given translation and right translation as its linear part. -/
def affinePerm (c : G → R) (g : G) : Equiv.Perm (G → R) where
  toFun m x := c x + m (x * g)
  invFun m x := m (x * g⁻¹) - c (x * g⁻¹)
  left_inv m := by ext x; simp
  right_inv m := by ext x; simp

/-- The cocycle of a free group with given values at the generators. -/
def freeCocycle (s : ι → G) (c : ι × G → R) (w : FreeGroup ι) : G → R :=
  FreeGroup.lift (fun i => affinePerm (fun x => c (i, x)) (s i)) w 0

variable (s : ι → G) (c : ι × G → R)

/-- The affine bijection of a word. -/
theorem lift_affinePerm (w : FreeGroup ι) (m : G → R) (x : G) :
    FreeGroup.lift (fun i => affinePerm (fun x => c (i, x)) (s i)) w m x =
      freeCocycle s c w x + m (x * FreeGroup.lift s w) := by
  induction w using FreeGroup.induction_on generalizing m x with
  | C1 => simp [freeCocycle]
  | of i => simp [freeCocycle, affinePerm]
  | inv_of i _ => simp [freeCocycle, affinePerm]; ring
  | mul a b ha hb =>
    rw [freeCocycle, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, hb, ha, hb]
    simp [mul_assoc, add_assoc]

/-- It is a cocycle. -/
theorem isCocycle_freeCocycle : IsCocycle (FreeGroup.lift s) (freeCocycle s c) := fun a b x => by
  conv_lhs => rw [freeCocycle, map_mul, Equiv.Perm.mul_apply, lift_affinePerm]
  rfl

/-- Its values at the generators. -/
@[simp] theorem freeCocycle_of (i : ι) (x : G) : freeCocycle s c (FreeGroup.of i) x = c (i, x) := by
  simp [freeCocycle, affinePerm]

end Free

namespace IsCocycle

variable {X G R : Type*} [Group X] [Group G] [AddCommGroup R] {f : X →* G} {z : X → G → R}

/-- A cocycle vanishes at the identity. -/
theorem map_one (hz : IsCocycle f z) (x : G) : z 1 x = 0 := by
  simpa using hz 1 1 x

/-- The value at an inverse. -/
theorem map_inv (hz : IsCocycle f z) (g : X) (x : G) : z g⁻¹ x = - z g (x * (f g)⁻¹) := by
  have := hz g⁻¹ g x
  rw [inv_mul_cancel, hz.map_one, _root_.map_inv] at this
  exact eq_neg_of_add_eq_zero_left this.symm

/-- The pullback of a cocycle. -/
theorem comp {Y : Type*} [Group Y] (hz : IsCocycle f z) (p : Y →* X) :
    IsCocycle (f.comp p) fun g => z (p g) := fun g h x => by
  beta_reduce
  rw [map_mul, hz]
  rfl

/-- A cocycle of a free group is given by its values at the generators. -/
theorem ext_free {ι : Type*} {f : FreeGroup ι →* G} {z z' : FreeGroup ι → G → R}
    (hz : IsCocycle f z) (hz' : IsCocycle f z')
    (h : ∀ i x, z (FreeGroup.of i) x = z' (FreeGroup.of i) x) (w : FreeGroup ι) (x : G) :
    z w x = z' w x := by
  induction w using FreeGroup.induction_on generalizing x with
  | C1 => rw [hz.map_one, hz'.map_one]
  | of i => exact h i x
  | inv_of i _ => rw [hz.map_inv, hz'.map_inv, h]
  | mul v w hv hw => rw [hz, hz', hv, hw]

/-- A cocycle that vanishes at relators comes from the group that they present. -/
theorem exists_of_forall_relator {Y ι : Type*} [Group Y] {p : FreeGroup ι →* Y}
    (hp : Function.Surjective p) {S : Set (FreeGroup ι)} (hS : Subgroup.normalClosure S = p.ker)
    {f : Y →* G} {z : FreeGroup ι → G → R} (hz : IsCocycle (f.comp p) z)
    (h : ∀ r ∈ S, ∀ x, z r x = 0) :
    ∃ y : Y → G → R, IsCocycle f y ∧ ∀ w x, y (p w) x = z w x := by
  have hker : ∀ w ∈ p.ker, ∀ x, z w x = 0 := by
    let N : Subgroup (FreeGroup ι) :=
      { carrier := {w | p w = 1 ∧ ∀ x, z w x = 0}
        one_mem' := ⟨_root_.map_one p, hz.map_one⟩
        mul_mem' := fun {a b} ha hb =>
          ⟨by rw [map_mul, ha.1, hb.1, one_mul], fun x => by rw [hz, ha.2, hb.2, add_zero]⟩
        inv_mem' := fun {a} ha =>
          ⟨by rw [_root_.map_inv, ha.1, inv_one], fun x => by rw [hz.map_inv, ha.2, neg_zero]⟩ }
    have hN : N.Normal := ⟨fun a ha g => ⟨by simp [ha.1], fun x => by
      have h1 : (f.comp p) a = 1 := by rw [MonoidHom.comp_apply, ha.1, _root_.map_one]
      rw [hz, hz, ha.2, map_mul, h1, mul_one, add_zero, hz.map_inv, mul_inv_cancel_right,
        add_neg_cancel]⟩⟩
    have hSN : S ⊆ N := fun r hr =>
      ⟨MonoidHom.mem_ker.1 (hS ▸ Subgroup.subset_normalClosure hr), h r hr⟩
    exact fun w hw => ((Subgroup.normalClosure_le_normal hSN) (hS.symm ▸ hw)).2
  have hwd : ∀ a b, p a = p b → ∀ x, z a x = z b x := fun a b hab x => by
    have h1 : a⁻¹ * b ∈ p.ker := by
      rw [MonoidHom.mem_ker, map_mul, _root_.map_inv, hab, inv_mul_cancel]
    rw [← mul_inv_cancel_left a b, hz, hker _ h1, add_zero]
  refine ⟨fun y => z (Function.surjInv hp y), fun g k x => ?_,
    fun w x => hwd _ _ (Function.surjInv_eq hp _) x⟩
  beta_reduce
  rw [hwd _ (Function.surjInv hp g * Function.surjInv hp k) (by simp [Function.surjInv_eq]), hz]
  simp [Function.surjInv_eq]

end IsCocycle

section Fox

variable {J : Type*} {G : J → Type*} [∀ j, Group (G j)] [∀ j, DecidableEq (G j)]
  [∀ j, Fintype (G j)] {Y : Type*} [Group Y] {φ : ∀ j, Y →* G j}
  {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]

/-- The value of the cocycle of a free group at a word is given by integral matrices made of
steps. -/
theorem exists_fox (p : FreeGroup ι →* Y) (k : κ) (w : FreeGroup ι) :
    ∃ M ∈ stencils φ (ι := ι) (κ := κ), ∀ j (c : EuclideanSpace ℝ (ι × G j)) (a : κ × G j),
      op (M j) c a = if a.1 = k then
        freeCocycle (fun i => φ j (p (FreeGroup.of i))) c.ofLp w a.2 else 0 := by
  have hlift : ∀ j, FreeGroup.lift (fun i => φ j (p (FreeGroup.of i))) = (φ j).comp p :=
    fun j => FreeGroup.ext_hom _ _ fun i => by simp
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, zero_mem _, fun j c a => by simp [op_zero, freeCocycle]⟩
  | of i => exact ⟨step φ i k 1, step_mem _ _ _, fun j c a => by simp [op_step_apply]⟩
  | inv_of i _ =>
    refine ⟨- step φ i k (p (FreeGroup.of i)), neg_mem (step_mem _ _ _), fun j c a => ?_⟩
    rw [Pi.neg_apply, op_neg, LinearMap.neg_apply, PiLp.neg_apply, op_step_apply]
    split_ifs <;> simp [freeCocycle, affinePerm]
  | mul v w hv hw =>
    obtain ⟨M, hM, hv⟩ := hv
    obtain ⟨N, hN, hw⟩ := hw
    refine ⟨M + fun j => step φ k k (p v)⁻¹ j * N j,
      add_mem hM (mul_mem_stencils (step_mem _ _ _) hN), fun j c a => ?_⟩
    rw [Pi.add_apply, op_add, LinearMap.add_apply, PiLp.add_apply, op_mul, LinearMap.comp_apply,
      op_step_apply, hv, hw]
    simp only [map_inv, inv_inv, if_true]
    split_ifs with h
    · rw [isCocycle_freeCocycle, hlift]
      rfl
    · simp

/-- Matrices for the rows make a matrix. -/
theorem exists_of_forall_row {F : κ → ∀ j, EuclideanSpace ℝ (ι × G j) → G j → ℝ}
    (h : ∀ k, ∃ M ∈ stencils φ (ι := ι) (κ := κ), ∀ j c (a : κ × G j),
      op (M j) c a = if a.1 = k then F k j c a.2 else 0) :
    ∃ M ∈ stencils φ (ι := ι) (κ := κ), ∀ j c (a : κ × G j), op (M j) c a = F a.1 j c a.2 := by
  choose M hM hMv using h
  have key : ∀ s : Finset κ, ∃ M ∈ stencils φ (ι := ι) (κ := κ), ∀ j c (a : κ × G j),
      op (M j) c a = if a.1 ∈ s then F a.1 j c a.2 else 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, fun j c a => by simp [op_zero]⟩
    | insert k s hk ih =>
      obtain ⟨N, hN, h⟩ := ih
      refine ⟨M k + N, add_mem (hM k) hN, fun j c a => ?_⟩
      rw [Pi.add_apply, op_add, LinearMap.add_apply, PiLp.add_apply, hMv, h]
      rcases eq_or_ne a.1 k with h | h
      · simp [h, hk]
      · simp [h]
  simpa using key univ

/-- The values at a family of words. -/
theorem exists_fox_family (p : FreeGroup ι →* Y) (w : κ → FreeGroup ι) :
    ∃ M ∈ stencils φ (ι := ι) (κ := κ), ∀ j (c : EuclideanSpace ℝ (ι × G j)) (a : κ × G j),
      op (M j) c a = freeCocycle (fun i => φ j (p (FreeGroup.of i))) c.ofLp (w a.1) a.2 :=
  exists_of_forall_row (F := fun k j c => freeCocycle (fun i => φ j (p (FreeGroup.of i))) c.ofLp
    (w k)) fun k => exists_fox p k (w k)

/-- Coordinates, translated. -/
theorem exists_pull (h : κ → ι) (y : κ → Y) :
    ∃ M ∈ stencils φ (ι := ι) (κ := κ), ∀ j (c : EuclideanSpace ℝ (ι × G j)) (a : κ × G j),
      op (M j) c a = c (h a.1, a.2 * φ j (y a.1)) :=
  exists_of_forall_row (F := fun k j c x => c (h k, x * φ j (y k))) fun k =>
    ⟨step φ (h k) k (y k)⁻¹, step_mem _ _ _, fun j c a => by simp [op_step_apply]⟩

end Fox

section Restriction

variable {Y : Type*} [Group Y] {κ I : Type}

/-- The values at elements `b k` of the cocycles with values in functions on a quotient, up to a
coboundary for each class of elements. -/
def restrictions {G : Type*} [Group G] (f : Y →* G) (b : κ → Y) (i : κ → I) :
    Submodule ℝ (EuclideanSpace ℝ (κ × G)) where
  carrier := {v | ∃ w : Y → G → ℝ, IsCocycle f w ∧ ∃ t : I → G → ℝ,
    ∀ k x, v (k, x) = w (b k) x + t (i k) (x * f (b k)) - t (i k) x}
  zero_mem' := ⟨0, fun _ _ _ => by simp, 0, fun _ _ => by simp⟩
  add_mem' := by
    rintro v v' ⟨w, hw, t, h⟩ ⟨w', hw', t', h'⟩
    refine ⟨w + w', fun g k x => ?_, t + t', fun k x => ?_⟩
    · simp only [Pi.add_apply, hw g k x, hw' g k x]
      ring
    · simp only [Pi.add_apply, PiLp.add_apply, h, h']
      ring
  smul_mem' := by
    rintro r v ⟨w, hw, t, h⟩
    refine ⟨r • w, fun g k x => ?_, r • t, fun k x => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hw g k x]
      ring
    · simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, h]
      ring

variable {J : Type*} {G : J → Type} [∀ j, Group (G j)] [∀ j, DecidableEq (G j)]
  [∀ j, Fintype (G j)] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]

/-- **Restrictions of cocycles are images of kernels** of integral matrices made of steps, for a
finitely presented group. -/
theorem exists_restrictions_eq [Group.IsFinitelyPresented Y] (φ : ∀ j, Y →* G j) (b : κ → Y)
    (i : κ → I) :
    ∃ (n m : ℕ) (D : ∀ j, Matrix (Fin m × G j) ((Fin n ⊕ I) × G j) ℤ)
      (M : ∀ j, Matrix (κ × G j) ((Fin n ⊕ I) × G j) ℤ), D ∈ stencils φ ∧ M ∈ stencils φ ∧
      ∀ j, restrictions (φ j) b i = (LinearMap.ker (op (D j))).map (op (M j)) := by
  obtain ⟨n, p, hp, S, hS, hSp⟩ := Group.IsFinitelyPresented.out (G := Y)
  obtain ⟨m, r, hr⟩ : ∃ (m : ℕ) (r : Fin m → FreeGroup (Fin n)), Set.range r = S := by
    have := hS.fintype
    exact ⟨_, fun k => ((Fintype.equivFin S).symm k : FreeGroup (Fin n)), by
      rw [Set.range_comp' Subtype.val, (Fintype.equivFin S).symm.surjective.range_eq]; simp⟩
  choose w hw using fun k => hp (b k)
  obtain ⟨P, hP, hPv⟩ := exists_pull (φ := φ) (Sum.inl : Fin n → Fin n ⊕ I) 1
  obtain ⟨B, hB, hBv⟩ := exists_fox_family (φ := φ) p r
  obtain ⟨C, hC, hCv⟩ := exists_fox_family (φ := φ) p w
  obtain ⟨T, hT, hTv⟩ := exists_pull (φ := φ) (fun k => (Sum.inr (i k) : Fin n ⊕ I)) b
  obtain ⟨U, hU, hUv⟩ := exists_pull (φ := φ) (fun k => (Sum.inr (i k) : Fin n ⊕ I)) 1
  have hlift : ∀ j, FreeGroup.lift (fun i => φ j (p (FreeGroup.of i))) = (φ j).comp p :=
    fun j => FreeGroup.ext_hom _ _ fun i => by simp
  refine ⟨n, m, fun j => B j * P j, (fun j => C j * P j) + T - U, mul_mem_stencils hB hP,
    sub_mem (add_mem (mul_mem_stencils hC hP) hT) hU, fun j => ?_⟩
  have hM : ∀ (c : EuclideanSpace ℝ ((Fin n ⊕ I) × G j)) (a : κ × G j),
      op (((fun j => C j * P j) + T - U) j) c a =
        freeCocycle (fun i => φ j (p (FreeGroup.of i))) (op (P j) c).ofLp (w a.1) a.2 +
          c (Sum.inr (i a.1), a.2 * φ j (b a.1)) - c (Sum.inr (i a.1), a.2) := fun c a => by
    rw [Pi.sub_apply, Pi.add_apply, sub_eq_add_neg, op_add, op_add, op_neg, op_mul]
    simp [hCv, hTv, hUv, sub_eq_add_neg]
  ext v
  constructor
  · rintro ⟨z, hz, t, hv⟩
    let c : EuclideanSpace ℝ ((Fin n ⊕ I) × G j) :=
      WithLp.toLp 2 fun a => Sum.elim (fun i => z (p (FreeGroup.of i)) a.2) (fun i => t i a.2) a.1
    have hc : ∀ u x, freeCocycle (fun i => φ j (p (FreeGroup.of i))) (op (P j) c).ofLp u x =
        z (p u) x := fun u x =>
      IsCocycle.ext_free (isCocycle_freeCocycle _ _) (hlift j ▸ hz.comp p)
        (fun i x => by simp [hPv, c]) u x
    refine ⟨c, ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, op_mul]
      ext a
      rw [LinearMap.comp_apply, hBv, hc]
      have : p (r a.1) = 1 := MonoidHom.mem_ker.1
        (hSp ▸ Subgroup.subset_normalClosure (hr ▸ Set.mem_range_self a.1))
      rw [this, hz.map_one]
      rfl
    · ext a
      rw [hM, hc, hw, ← Prod.mk.eta (p := a), hv]
      simp [c]
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨z, hz, hzv⟩ := IsCocycle.exists_of_forall_relator hp hSp (f := φ j)
      (hlift j ▸ isCocycle_freeCocycle (fun i => φ j (p (FreeGroup.of i))) (op (P j) c).ofLp)
      fun u hu x => by
        obtain ⟨k, rfl⟩ := hr.symm ▸ hu
        rw [SetLike.mem_coe, LinearMap.mem_ker, op_mul, LinearMap.comp_apply] at hc
        rw [← hBv j _ (k, x), hc]
        rfl
    refine ⟨z, hz, fun i x => c (Sum.inr i, x), fun k x => ?_⟩
    rw [hM, ← hzv, hw]

/-- **The projection onto restrictions of cocycles is approximable**, for a finitely presented
group. -/
theorem isApprox_starProjection_restrictions [Group.IsFinitelyPresented Y] (φ : ∀ j, Y →* G j)
    (b : κ → Y) (i : κ → I) :
    IsApprox φ fun j => ((restrictions (φ j) b i).starProjection :
      EuclideanSpace ℝ (κ × G j) →ₗ[ℝ] EuclideanSpace ℝ (κ × G j)) := by
  obtain ⟨n, m, D, M, hD, hM, h⟩ := exists_restrictions_eq φ b i
  simp_rw [h]
  exact isApprox_starProjection_map hD hM

end Restriction

end Canon.ProfiniteBoundary
