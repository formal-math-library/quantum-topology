/-
The points of marked sets with a common completion correspond.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.GraphMarks.Completion

/-!
# Points over a common completion

Let `Y → P` and coherent maps from a marked set `V` to the finite quotients of `W` be a common
completion of marked sets.  Then every point of `V` is carried to a point of `W` by an element `p`
of the profinite group `P`, coherently in all finite quotients, and this gives a bijection of the
orbits.  Conjugation with `p` carries the elements of `X` that belong to the point of `W` to those
of `Y` that belong to the point of `V`, and the closure of its stabiliser to the closure of the
other stabiliser.

## Main results

* `UniversalPairing.IsMarkedCompletion.exists_corresponds`: the point of `W`.
* `UniversalPairing.IsMarkedCompletion.exists_orbitEquiv`: the bijection of the orbits.
* `UniversalPairing.IsMarkedCompletion.map_val_eq`: the elements of the groups.
* `UniversalPairing.IsMarkedCompletion.map_stabilizer_eq`: the stabilisers.
-/

open Function

namespace UniversalPairing

variable {O Q C ι : Type} {L M : ι → Type*} [∀ i, Group (L i)] {X W Y V : Type} [Group X]
  [Group Y] [MulAction X W] [MulAction Y V] {A : Marking O Q C X W} {B : Marking O Q C Y V}
  {a : ∀ i, L i →* X} {b : ∀ i, L i →* Y} {m : ∀ i, M i → W} {n : ∀ i, M i → V}
  {j : Y →* permLimit X} {q : ι → permLimit X} {β : ∀ k, V → OrbitQuotient W (permKernel X k)}

/-- An element of the completion carries a point of `W` to a point of `V`, in all finite
quotients. -/
def Corresponds (β : ∀ k, V → OrbitQuotient W (permKernel X k)) (v : V) (w : W) (p : permLimit X) :
    Prop :=
  ∀ k, β k v = permProj X k p • OrbitQuotient.mk (permKernel X k) w

/-- Two points of a quotient lie in one orbit exactly when the points themselves do. -/
theorem OrbitQuotient.exists_smul_mk_eq_iff {N : Subgroup X} [N.Normal] {w w' : W} :
    (∃ x : X ⧸ N, x • mk N w = mk N w') ↔ ∃ x : X, x • w = w' := by
  constructor
  · rintro ⟨x, h⟩
    induction x using QuotientGroup.induction_on with
    | _ x =>
      obtain ⟨y, -, hy⟩ := mk_eq_mk.1 h
      exact ⟨y⁻¹ * x, (mul_smul _ _ _).trans ((eq_inv_smul_iff.2 hy).symm)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩

namespace IsMarkedCompletion

variable (h : IsMarkedCompletion A a m B b n j q β)
include h

/-- **Every point of `V` corresponds to a point of `W`.** -/
theorem exists_corresponds [Group.FG X] [Finite (MulAction.orbitRel.Quotient X W)] (v : V) :
    ∃ w p, Corresponds β v w p := by
  let F : ℕ → Type := fun k => {u : MulAction.orbitRel.Quotient X W × (X ⧸ permKernel X k) //
    β k v = u.2 • OrbitQuotient.mk (permKernel X k) u.1.out}
  have : ∀ k, Nonempty (F k) := fun k => by
    obtain ⟨w, hw⟩ := OrbitQuotient.mk_surjective (β k v)
    obtain ⟨x, hx⟩ : ∃ x : X, x • (Quotient.mk (MulAction.orbitRel X W) w).out = w :=
      MulAction.orbitRel_apply.1 ((MulAction.orbitRel X W).symm (Quotient.mk_out w))
    exact ⟨⟨(Quotient.mk _ w, x), hw.symm.trans (congrArg (OrbitQuotient.mk _) hx.symm)⟩⟩
  obtain ⟨u, hu⟩ := exists_coherent (F := F) fun k f => ⟨(f.1.1, permStep X k f.1.2),
    (h.map_succ k v).symm.trans ((congrArg (OrbitQuotient.map _) f.2).trans
      ((isMarkedMap_map A (permKernel_antitone k.le_succ)).map_smul _ _))⟩
  have hu₁ : ∀ k, (u k).1.1 = (u 0).1.1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg (fun f : F k => f.1.1) (hu k)).trans ih
  refine ⟨(u 0).1.1.out, ⟨fun k => (u k).1.2, fun k => congrArg (fun f : F k => f.1.2) (hu k)⟩,
    fun k => ?_⟩
  rw [← hu₁ k]
  exact (u k).2

/-- The elements of the groups that belong to corresponding points are conjugate in the
completion. -/
theorem map_val_eq {v : V} {w : W} {p : permLimit X} (hp : Corresponds β v w p) (c : Q) :
    j (B.val c v) = p * toPermLimit X (A.val c w) * p⁻¹ :=
  Subtype.ext <| funext fun k => ((h.isMarkedExtension k).map_val c v).trans <| by
    change (A.quotient (permKernel X k)).val c (β k v) = _
    rw [hp k, (A.quotient (permKernel X k)).val_smul]
    rfl

/-- Corresponding points have the same colour. -/
theorem col_eq {v : V} {w : W} {p : permLimit X} (hp : Corresponds β v w p) :
    B.col v = A.col w := by
  rw [← (h.isMarkedExtension 0).map_col v]
  change (A.quotient (permKernel X 0)).col (β 0 v) = _
  rw [hp 0, (A.quotient (permKernel X 0)).col_smul]
  rfl

/-- The operations respect the correspondence. -/
theorem corresponds_op {v : V} {w : W} {p : permLimit X} (hp : Corresponds β v w p) (o : O) :
    Corresponds β (B.op o v) (A.op o w) p := fun k =>
  ((h.isMarkedExtension k).map_op o v).trans <| by
    change (A.quotient (permKernel X k)).op o (β k v) = _
    rw [hp k, (A.quotient (permKernel X k)).op_smul]
    rfl

/-- The actions respect the correspondence. -/
theorem corresponds_smul {v : V} {w : W} {p : permLimit X} (hp : Corresponds β v w p) (y : Y)
    (x : X) : Corresponds β (y • v) (x • w) (j y * p * (toPermLimit X x)⁻¹) := fun k =>
  ((h.isMarkedExtension k).map_smul y v).trans <| by
    change permProj X k (j y) • β k v = _
    rw [hp k, OrbitQuotient.mk_smul, ← permProj_toPermLimit, smul_smul, smul_smul, map_mul, map_mul,
      map_inv, inv_mul_cancel_right]

/-- The marked points correspond. -/
theorem corresponds_mark (i : ι) (t : M i) : Corresponds β (n i t) (m i t) (q i) := fun k =>
  (h.isMarkedExtension k).map_mark i t

/-- **The stabilisers of corresponding points have conjugate closures**: their images in all finite
quotients are conjugate by one element of the completion. -/
theorem map_stabilizer_eq {v : V} {w : W} {p : permLimit X} (hp : Corresponds β v w p) (k : ℕ) :
    (MulAction.stabilizer Y v).map ((permProj X k).comp j) =
      (MulAction.stabilizer X w).map ((MulAut.conj (permProj X k p)).toMonoidHom.comp
        ((permProj X k).comp (toPermLimit X))) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h₁ : permProj X k (j y) • β k v = β k v :=
      ((h.isMarkedExtension k).map_smul y v).symm.trans (congrArg (β k) hy)
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective
      ((permProj X k p)⁻¹ * permProj X k (j y) * permProj X k p)
    have h₂ : OrbitQuotient.mk (permKernel X k) (x • w) = OrbitQuotient.mk (permKernel X k) w := by
      rw [OrbitQuotient.mk_smul, hx, mul_smul, mul_smul, ← hp k, h₁, hp k, inv_smul_smul]
    obtain ⟨c, hc, hcw⟩ := OrbitQuotient.mk_eq_mk.1 h₂
    refine ⟨c⁻¹ * x, (mul_smul _ _ _).trans (by rw [← hcw, inv_smul_smul]), ?_⟩
    have h₃ : ((c⁻¹ * x : X) : X ⧸ permKernel X k) = x := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (inv_mem hc), one_mul]
    change permProj X k p * ((c⁻¹ * x : X) : X ⧸ permKernel X k) * (permProj X k p)⁻¹ = _
    rw [h₃, hx]
    change _ = permProj X k (j y)
    group
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := h.isCompletionMap.surjective k
      (permProj X k p * (x : X ⧸ permKernel X k) * (permProj X k p)⁻¹)
    have hy' : permProj X k (j y) = permProj X k p * (x : X ⧸ permKernel X k) *
      (permProj X k p)⁻¹ := hy
    have h₁ : β k (y • v) = β k v := by
      refine ((h.isMarkedExtension k).map_smul y v).trans ?_
      change permProj X k (j y) • β k v = β k v
      rw [hp k, hy', smul_smul, inv_mul_cancel_right, mul_smul, ← OrbitQuotient.mk_smul, hx]
    obtain ⟨c, hc, hcv⟩ := (h.eq_iff k _ _).1 h₁
    refine ⟨c⁻¹ * y, (mul_smul _ _ _).trans (by rw [← hcv, inv_smul_smul]), ?_⟩
    have h₂ : permProj X k (j c) = 1 := by
      rw [← h.isCompletionMap.ker_eq] at hc
      exact hc
    change permProj X k (j (c⁻¹ * y)) = _
    rw [map_mul, map_mul, map_inv, map_inv, h₂, inv_one, one_mul]
    exact hy

/-- **The orbits of two marked sets with a common completion correspond.** -/
theorem exists_orbitEquiv [Group.FG X] [Finite (MulAction.orbitRel.Quotient X W)] :
    ∃ e : MulAction.orbitRel.Quotient Y V ≃ MulAction.orbitRel.Quotient X W, ∀ v w,
      e (Quotient.mk _ v) = Quotient.mk _ w ↔ ∃ p, Corresponds β v w p := by
  choose f p hp using h.exists_corresponds
  have hmk : ∀ {w w' : W}, (Quotient.mk (MulAction.orbitRel X W) w =
      Quotient.mk (MulAction.orbitRel X W) w') ↔ ∃ x : X, x • w = w' := fun {w w'} =>
    eq_comm.trans Quotient.eq
  have hmk' : ∀ {v v' : V}, (Quotient.mk (MulAction.orbitRel Y V) v =
      Quotient.mk (MulAction.orbitRel Y V) v') ↔ ∃ y : Y, y • v = v' := fun {v v'} =>
    eq_comm.trans Quotient.eq
  have key : ∀ v w, (∃ x : X, x • f v = w) ↔ ∃ p, Corresponds β v w p := fun v w => by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, by simpa using h.corresponds_smul (hp v) 1 x⟩
    · rintro ⟨p', hp'⟩
      refine OrbitQuotient.exists_smul_mk_eq_iff (N := permKernel X 0).1
        ⟨(permProj X 0 p')⁻¹ * permProj X 0 (p v), ?_⟩
      rw [mul_smul, ← hp v 0, hp' 0, inv_smul_smul]
  have hlift : ∀ v v' : V, MulAction.orbitRel Y V v v' →
      Quotient.mk (MulAction.orbitRel X W) (f v) = Quotient.mk _ (f v') := fun v v' hv => by
    obtain ⟨y, rfl⟩ := hv
    exact hmk.2 ((key _ _).2 ⟨j y * p v', by simpa using h.corresponds_smul (hp v') y 1⟩)
  refine ⟨Equiv.ofBijective (Quotient.lift _ hlift) ⟨?_, ?_⟩, fun v w => hmk.trans (key v w)⟩
  · intro v v' hv
    induction v using Quotient.inductionOn with
    | _ v => induction v' using Quotient.inductionOn with
      | _ v' =>
        obtain ⟨x, hx⟩ := hmk.1 hv
        obtain ⟨y, hy⟩ := h.isCompletionMap.surjective 0
          (permProj X 0 (p v') * (x : X ⧸ permKernel X 0) * (permProj X 0 (p v))⁻¹)
        have h₁ : β 0 (y • v) = β 0 v' := by
          refine ((h.isMarkedExtension 0).map_smul y v).trans ?_
          change permProj X 0 (j y) • β 0 v = _
          have hy' : permProj X 0 (j y) = _ := hy
          rw [hy', hp v 0, smul_smul, inv_mul_cancel_right, mul_smul, ← OrbitQuotient.mk_smul, hx,
            ← hp v' 0]
        obtain ⟨c, -, hc⟩ := (h.eq_iff 0 _ _).1 h₁
        exact hmk'.2 ⟨c⁻¹ * y, by rw [mul_smul, ← hc, inv_smul_smul]⟩
  · intro w
    induction w using Quotient.inductionOn with
    | _ w =>
      obtain ⟨v, hv⟩ := h.surjective 0 (OrbitQuotient.mk _ w)
      refine ⟨Quotient.mk _ v, hmk.2 (OrbitQuotient.exists_smul_mk_eq_iff (N := permKernel X 0).1
        ⟨permProj X 0 (p v), ?_⟩)⟩
      rw [← hp v 0, hv]

end IsMarkedCompletion

end UniversalPairing
