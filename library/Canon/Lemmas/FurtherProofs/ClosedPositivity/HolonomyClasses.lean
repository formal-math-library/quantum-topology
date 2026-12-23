import Canon.Lemmas.FurtherProofs.ClosedPositivity.CircleClasses
import Canon.Lemmas.FurtherProofs.ClosedPositivity.DiscRegions
import Canon.Lemmas.FurtherProofs.ClosedPositivity.Holonomy

/-!
# The rules for the classes of the circles

Let the darts of a diagram on a surface have values `hol` in a group, such that the two darts of
an edge have inverse values and the product round a face of Euler characteristic one is `1`. A
region of Euler characteristic one then has a section, a function with the changes `hol` along the
edges, and the product along its boundary is `1`. So the holonomies of the circles satisfy the rules
for their classes.

* `HasSection`, `hasSection`: the sections of the disc regions;
* `circleHol_eq_one`: the circle round a disc region has trivial holonomy;
* `CircleClasses.ofHolonomy`: the classes of the circles from `hol`.
-/

namespace FurtherProofs.ClosedPositivity

open StateCircles Function

section Potential

variable {X G : Type*} [Group G] {f : X → X} {h : X → G} {x : X}

/-- If the product of `h` along an orbit is `1`, then `h` is the change of a function along it. -/
theorem exists_potential (hx : x ∈ periodicPts f) (h1 : turn f h x = 1) :
    ∃ φ : X → G, ∀ k, φ (f^[k + 1] x) = φ (f^[k] x) * h (f^[k] x) := by
  classical
  have key : ∀ n, orbitProd f h (n % minimalPeriod f x) x = orbitProd f h n x := fun n => by
    have h2 : ∀ k, orbitProd f h (minimalPeriod f x * k) x = 1 := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.mul_succ, add_comm, orbitProd_add, iterate_minimalPeriod, ih, mul_one]
        exact h1
    conv_rhs => rw [← Nat.div_add_mod n (minimalPeriod f x)]
    rw [orbitProd_add, h2, one_mul, iterate_mul]
    congr 1
    exact (iterate_fixed iterate_minimalPeriod _).symm
  have key' : ∀ k l, f^[k] x = f^[l] x → orbitProd f h k x = orbitProd f h l x := fun k l hkl => by
    rw [← key k, ← key l]
    congr 1
    refine iterate_injOn_Iio_minimalPeriod (f := f) (x := x) (Nat.mod_lt _ ?_) (Nat.mod_lt _ ?_) ?_
    · exact minimalPeriod_pos_of_mem_periodicPts hx
    · exact minimalPeriod_pos_of_mem_periodicPts hx
    · simpa only [iterate_mod_minimalPeriod_eq] using hkl
  refine ⟨fun y => if hy : ∃ k, f^[k] x = y then orbitProd f h hy.choose x else 1, fun k => ?_⟩
  have h2 : ∀ k, (if hy : ∃ l, f^[l] x = f^[k] x then orbitProd f h hy.choose x else 1) =
      orbitProd f h k x := fun k => by
    have hk : ∃ l, f^[l] x = f^[k] x := ⟨k, rfl⟩
    rw [dif_pos hk]
    exact key' _ _ hk.choose_spec
  simp only [h2]
  rw [orbitProd_add]
  simp [orbitProd]

end Potential

variable {C G : Type*} [Group G] {e : C × ZMod 4 → C × ZMod 4} {u : C × ZMod 4 → ℤ}
  {hol : C × ZMod 4 → G}

/-- The region of `d` has a section: a function on its corners which changes by `hol` along the
edges and is constant at the joints. -/
def HasSection (e : C × ZMod 4 → C × ZMod 4) (hol : C × ZMod 4 → G) (p : C → Option Bool)
    (d : C × ZMod 4) : Prop :=
  ∃ φ : C × ZMod 4 → G, ∀ d', region e p d d' →
    φ (faceNext e d') = φ d' * hol d' ∧ φ (join p d') = φ d'

/-- A new value at a crossing changes the partners of two corners only. -/
theorem join_update_of_ne [DecidableEq C] {p : C → Option Bool} {c : C} (hc : p c = none)
    {j : ZMod 4} {d : C × ZMod 4} (h : d ≠ (c, j)) (h' : d ≠ (c, j + 2)) :
    join (Function.update p c (some (isEven j))) d = join p d := by
  have key : ∀ i j : ZMod 4, isEven j = isEven i → i = j ∨ i = j + 2 := by decide
  obtain ⟨c', i⟩ := d
  by_cases hcc : c' = c
  · subst hcc
    have h1 : isEven j ≠ isEven i := fun h1 => (key _ _ h1).elim
      (fun h2 => h (congrArg _ h2)) fun h2 => h' (congrArg _ h2)
    simp [join, hc, h1]
  · simp [join, hcc]

variable [Fintype C] [DecidableEq C]

/-- **Disc regions have sections.** -/
theorem hasSection (he : ∀ d, e (e d) = d) (hu : ∀ d, classSum (region e fun _ => none) u d ≤ 1)
    (hface : ∀ d, classSum (region e fun _ => none) u d = 1 → turn (faceNext e) hol d = 1)
    (p : C → Option Bool) (d : C × ZMod 4) (hd : eulerTwice e u p d = 2) :
    HasSection e hol p d := by
  have hpair : ∀ (p : C → Option Bool) (c : C) (j : ZMod 4),
      (region e p ⊔ Setoid.ofPair (c, j) (c, j + 2)) (c, j + 2) (c, j) := fun p c j =>
    Setoid.symm' _ ((le_sup_right : Setoid.ofPair _ _ ≤ region e p ⊔ _) (Setoid.ofPair_rel _ _))
  refine disc_induction hu ?_ ?_ ?_ p d hd
  · intro d hd
    obtain ⟨φ, hφ⟩ := exists_potential ((facePerm he).injective.mem_periodicPts d) (hface d hd)
    refine ⟨φ, fun d' hd' => ⟨?_, by simp [join]⟩⟩
    have h1 : (facePerm he).SameCycle d d' :=
      (circleSetoid_le (fun x => ⟨1, rfl⟩) fun x => ⟨0, by simp [join]⟩ :
        region e (fun _ => none) ≤ Equiv.Perm.SameCycle.setoid _) hd'
    obtain ⟨k, -, rfl⟩ := h1.exists_pow_eq'
    have h2 := hφ k
    rwa [iterate_succ_apply', Equiv.Perm.iterate_eq_pow] at h2
  · rintro p c j d hc hd ⟨φ, hφ⟩
    refine ⟨φ, fun d' hd' => ?_⟩
    rw [region_update hc] at hd'
    have h1 : ¬ (region e p ⊔ Setoid.ofPair (c, j) (c, j + 2)) d' (c, j) := fun h =>
      hd (Setoid.trans' _ hd' h)
    rw [join_update_of_ne hc (fun h => h1 (h ▸ Setoid.refl' _ _)) fun h => h1 (h ▸ hpair p c j)]
    refine hφ d' ?_
    rcases (Setoid.sup_ofPair_rel _ _ _ _ _).1 hd' with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd ((le_sup_left : region e p ≤ _) h) hd
    · exact absurd ((le_sup_left : region e p ≤ _) (Setoid.symm' _ h)) h1
  · rintro p c j d hc hab hd ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    classical
    have h4 : ∀ j : ZMod 4, j + 2 + 2 = j := by decide
    have hjoin : join (Function.update p c (some (isEven j))) (c, j) = (c, j + 2) ∧
        join (Function.update p c (some (isEven j))) (c, j + 2) = (c, j) := by simp [join, h4]
    have hL : ∀ x y, region e p x y → region e p x (faceNext e y) ∧ region e p x (join p y) :=
      fun x y h => ⟨Setoid.trans' _ h (circleSetoid_left _ _ _),
        Setoid.trans' _ h (circleSetoid_right _ _ _)⟩
    refine ⟨fun d' => if region e p (c, j) d' then φ d' else φ (c, j) * (ψ (c, j + 2))⁻¹ * ψ d',
      fun d' hd' => ?_⟩
    rw [region_update hc] at hd'
    beta_reduce
    by_cases h : region e p (c, j) d'
    · rw [if_pos h, if_pos (hL _ _ h).1]
      refine ⟨(hφ d' h).1, ?_⟩
      by_cases h1 : d' = (c, j)
      · rw [h1, hjoin.1, if_neg hab, inv_mul_cancel_right]
      · rw [join_update_of_ne hc h1 fun h2 => hab (h2 ▸ h), if_pos (hL _ _ h).2, (hφ d' h).2]
    · have h' : region e p (c, j + 2) d' := by
        rcases (Setoid.sup_ofPair_rel _ _ _ _ _).1 (Setoid.trans' _ (Setoid.symm' _ hd) hd') with
          h' | ⟨-, h'⟩ | ⟨-, h'⟩
        · exact absurd h' h
        · exact h'
        · exact absurd h' h
      have hn : ∀ x, region e p (c, j + 2) x → ¬ region e p (c, j) x := fun x hx hx' =>
        hab (Setoid.trans' _ hx' (Setoid.symm' _ hx))
      rw [if_neg h, if_neg (hn _ (hL _ _ h').1), (hψ d' h').1, mul_assoc _ (ψ d')]
      refine ⟨rfl, ?_⟩
      by_cases h1 : d' = (c, j + 2)
      · rw [h1, hjoin.2, if_pos (Setoid.refl' _ _), inv_mul_cancel_right]
      · rw [join_update_of_ne hc (fun h2 => h (h2 ▸ Setoid.refl' _ _)) h1,
          if_neg (hn _ (hL _ _ h').2), (hψ d' h').2]

omit [Fintype C] [DecidableEq C] [Group G] in
/-- The boundary of a region of a full state runs along a circle. -/
theorem join_faceNext (s : C → Bool) (d : C × ZMod 4) :
    join (fun c => some (s c)) (faceNext e d) = next e s d := by
  have key : ∀ (b : Bool) (i : ZMod 4),
      (if some b = some (isEven (i - 1)) then i - 1 + 2 else i - 1) =
        (if b then -1 else 1) - i := by decide
  rw [next, arc, ← key]
  unfold join faceNext
  split_ifs <;> rfl

omit [DecidableEq C] in
open Classical in
/-- A region of a full state with the chips of a disc has Euler characteristic one. -/
theorem chips_eq_neg_eulerTwice (s : C → Bool) (d : C × ZMod 4) :
    chips e u (fun c => some (s c)) d = -eulerTwice e u (fun c => some (s c)) d := by
  simp [chips_eq]

/-- **The circle round a disc region has trivial holonomy.** -/
theorem circleHol_eq_one (he : ∀ d, e (e d) = d)
    (hu : ∀ d, classSum (region e fun _ => none) u d ≤ 1)
    (hface : ∀ d, classSum (region e fun _ => none) u d = 1 → turn (faceNext e) hol d = 1)
    {s : C → Bool} {d : C × ZMod 4} (hd : chips e u (fun c => some (s c)) d = -2) :
    circleHol e hol s d = 1 := by
  rw [chips_eq_neg_eulerTwice] at hd
  obtain ⟨φ, hφ⟩ := hasSection he hu hface _ d (neg_injective hd)
  have h1 : ∀ k, region e (fun c => some (s c)) d ((next e s)^[k] d) := fun k => by
    induction k with
    | zero => exact Setoid.refl' _ _
    | succ k ih =>
      rw [iterate_succ_apply', ← join_faceNext]
      exact Setoid.trans' _ ih
        (Setoid.trans' _ (circleSetoid_left _ _ _) (circleSetoid_right _ _ _))
  refine turn_eq_one (φ := φ) fun k => ?_
  rw [iterate_succ_apply', ← (hφ _ (h1 k)).1, ← join_faceNext]
  exact (hφ _ (Setoid.trans' _ (h1 k) (circleSetoid_left _ _ _))).2

/-- **The classes of the circles from the holonomy of the edges.** -/
noncomputable def CircleClasses.ofHolonomy (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d)
    (hhol : ∀ d, hol (e d) = (hol d)⁻¹)
    (hu : ∀ d, classSum (region e fun _ => none) u d ≤ 1)
    (hface : ∀ d, classSum (region e fun _ => none) u d = 1 → turn (faceNext e) hol d = 1)
    (hdisc : ∀ s d, circleHol e hol s d = 1 → ∃ d', chips e u (fun c => some (s c)) d' = -2) :
    CircleClasses e u (Quotient (conjInv G)) where
  cls s d := loopClass (circleHol e hol s d)
  cls_edge s d := loopClass_eq (conjInv_circleHol_edge he hhol d)
  cls_arc s d := loopClass_eq (conjInv_circleHol_arc he hhol d)
  cls_update s c b d h h' := congrArg loopClass (Avoids.circleHol_update ⟨h, h'⟩ b)
  cls_merge s c i h h1 := by
    have h4 : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
    have h2 := circleHol_merge (hol := hol) (i := i + 2) he hne fun h' =>
      h (Setoid.symm' _ (by rwa [h4] at h'))
    rw [h2, h4, loopClass_eq_none.1 h1, mul_one]
  cls_eq_cls s c h h1 := by
    have h2 := circleHol_merge (hol := hol) (i := 0) he hne (by simpa using h)
    rw [loopClass_eq_none.1 h1, zero_add] at h2
    refine loopClass_eq (Or.inr ?_)
    rw [eq_inv_of_mul_eq_one_left h2.symm]
  cls_disc s d h := loopClass_eq_none.2 (circleHol_eq_one he hu hface h)
  exists_disc s d h := hdisc s d (loopClass_eq_none.1 h)

end FurtherProofs.ClosedPositivity
