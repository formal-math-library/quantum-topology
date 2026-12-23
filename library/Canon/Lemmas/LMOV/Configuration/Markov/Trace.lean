/-
The value of a configuration as a trace of the element on one marked class.
-/
import Canon.Lemmas.LMOV.Configuration.Kink
import Canon.Lemmas.LMOV.Configuration.Moves

/-!
# An element on one marked class

With the other decorations of a sublink fixed, the value of a configuration is linear in the
element on a position of a marked class.  An element on another position of the class runs along
the component to it, so this functional is a trace on the algebra of the bundle.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Config.classTrace`: the functional.
* `LMOV.Configuration.Config.weight_mul_classTrace_deco`: the value.
* `LMOV.Configuration.Config.classTrace_slot`, `LMOV.Configuration.Config.classTrace_comm`.
-/

noncomputable section

namespace LMOV.Configuration.Config

open Congruence Cable HeckeAlgebraB Braid

variable {R : Type*} [CommRing R]

/-- The trace of the sublink of `S` as a functional of the element on the bundle at the position
`f`, the other classes decorated at their first positions, and without the weight of the class
`a`; `0` when the bundle does not fit. -/
def classTrace (C : Config) (P : Setting R) (N : ℕ) (S : Finset ℕ) (a f : ℕ) :
    Hk P.s P.n →ₗ[R] R :=
  if h : offset (C.sizes P.n S) f + P.n ≤ N then
    (C.weightProd P (S \ {a}) * P.circle ^ C.strands P.n S) •
      (Induced.family P.param N).comp
        ((LinearMap.mulLeft R
          (C.decoProd P N S (C.firstPositions.filter fun p => C.lab p ∉ ({a} : Finset ℕ)))).comp
          ((LinearMap.mulRight R
            (crossHom P.s N (wordBraid N C.word (C.sizes P.n S)) : Hk P.s N)).comp
              (Flip.slotHom _ _ h).toLinearMap))
  else 0

variable {C : Config} {P : Setting R} {N : ℕ} {S : Finset ℕ} {a f : ℕ}

/-- The functional, unfolded. -/
theorem classTrace_apply (h : offset (C.sizes P.n S) f + P.n ≤ N) (x : Hk P.s P.n) :
    C.classTrace P N S a f x = C.weightProd P (S \ {a}) * P.circle ^ C.strands P.n S *
      Induced.family P.param N
        (C.decoProd P N S (C.firstPositions.filter fun p => C.lab p ∉ ({a} : Finset ℕ)) *
          (slot _ _ N (offset (C.sizes P.n S) f) x *
            (crossHom P.s N (wordBraid N C.word (C.sizes P.n S)) : Hk P.s N))) := by
  rw [classTrace, dif_pos h, LinearMap.smul_apply, smul_eq_mul]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Flip.slotHom_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

/-- The bundle of a position of a marked class of the sublink fits. -/
theorem offset_add_le_of_marked (hN : C.strands P.n S ≤ N) {p : ℕ} (hp : p < C.k)
    (haS : C.lab p ∈ S) (hm : C.marked (C.lab p) = true) :
    offset (C.sizes P.n S) p + P.n ≤ N := by
  have := C.offset_sizes_add_le hN hp
  rwa [C.sizes_marked hp haS hm] at this

/-- Bundles of different positions have no common strand. -/
theorem commute_slot_of_ne {p q : ℕ} (hp : C.sizes P.n S p = P.n) (hq : C.sizes P.n S q = P.n)
    (hpq : p ≠ q) (x y : Hk P.s P.n) :
    Commute (slot _ _ N (offset (C.sizes P.n S) p) x)
      (slot _ _ N (offset (C.sizes P.n S) q) y) := by
  rcases lt_or_gt_of_ne hpq with h | h
  · refine commute_slot _ _ ?_ _ _
    simpa [hp] using offset_add_le (C.sizes P.n S) h
  · refine (commute_slot _ _ ?_ _ _).symm
    simpa [hq] using offset_add_le (C.sizes P.n S) h

/-- The decorations of the other classes commute with an element on a bundle of the class. -/
theorem commute_decoProd_filter {q : ℕ} (hq : q < C.k) (haS : a ∈ S) (hm : C.marked a = true)
    (hql : C.lab q = a) (x : Hk P.s P.n) :
    Commute (C.decoProd P N S (C.firstPositions.filter fun p => C.lab p ∉ ({a} : Finset ℕ)))
      (slot _ _ N (offset (C.sizes P.n S) q) x) := by
  refine Commute.list_prod_left _ _ fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  split_ifs with h
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h.1
    refine commute_slot_of_ne (C.sizes_marked (List.mem_range.1 hp) h.2
      (Finset.mem_filter.1 h1).2.1) (C.sizes_marked hq (hql ▸ haS) (hql ▸ hm)) ?_ _ _
    rintro rfl
    exact h2 (Finset.mem_singleton.2 hql)
  · exact Commute.one_left _

variable (hC : C.IsValid) (hN : C.strands P.n S ≤ N) (haS : a ∈ S) (hm : C.marked a = true)
  (hf : f < C.k) (hfl : C.lab f = a)
include hC hN haS hm hf hfl

/-- **An element runs along its component.** -/
theorem family_slot_along (A₀ : Hk P.s N)
    (hA₀ : ∀ q < C.k, C.lab q = a → q ≠ f → ∀ x : Hk P.s P.n,
      Commute A₀ (slot _ _ N (offset (C.sizes P.n S) q) x))
    {q : ℕ} (hq : q < C.k) (hql : C.lab q = a) (x : Hk P.s P.n) :
    Induced.family P.param N (A₀ * slot _ _ N (offset (C.sizes P.n S) q) x *
        (crossHom P.s N (wordBraid N C.word (C.sizes P.n S)) : Hk P.s N)) =
      Induced.family P.param N (slot _ _ N (offset (C.sizes P.n S) f) x * A₀ *
        (crossHom P.s N (wordBraid N C.word (C.sizes P.n S)) : Hk P.s N)) := by
  set π := wordPerm C.word with hπ
  set W := (crossHom P.s N (wordBraid N C.word (C.sizes P.n S)) : Hk P.s N) with hW
  -- one step of the component
  have step : ∀ p < C.k, C.lab p = a →
      Induced.family P.param N (A₀ * slot _ _ N (offset (C.sizes P.n S) (π p)) x * W) =
        Induced.family P.param N (slot _ _ N (offset (C.sizes P.n S) p) x * A₀ * W) := by
    intro p hp hpl
    have hsl := crossHom_wordBraid_mul_slot P.s hC.isWordOn (N := N) (sz := C.sizes P.n S) hN hp
      (l := P.n) (by rw [hC.sizesAfter_sizes, C.sizes_marked hp (hpl ▸ haS) (hpl ▸ hm)]) x
    rw [hC.sizesAfter_sizes, ← hW, ← hπ] at hsl
    rw [mul_assoc, ← hsl, ← mul_assoc, Induced.family_comm, ← mul_assoc]
  have orbit : ∀ i, (π ^ i) f < C.k ∧ C.lab ((π ^ i) f) = a := fun i => by
    induction i with
    | zero => exact ⟨hf, hfl⟩
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨wordPerm_lt hC.isWordOn ih.1, (hC.lab_perm _ ih.1).trans ih.2⟩
  have key : ∀ i, Induced.family P.param N
      (A₀ * slot _ _ N (offset (C.sizes P.n S) ((π ^ (i + 1)) f)) x * W) =
        Induced.family P.param N (slot _ _ N (offset (C.sizes P.n S) f) x * A₀ * W) := by
    intro i
    induction i with
    | zero => rw [zero_add, pow_one]; exact step f hf hfl
    | succ i ih =>
      obtain ⟨h1, h2⟩ := orbit (i + 1)
      rw [pow_succ' π (i + 1), Equiv.Perm.mul_apply, step _ h1 h2]
      by_cases he : (π ^ (i + 1)) f = f
      · rw [he]
      · rw [← (hA₀ _ h1 h2 he x).eq, ih]
  obtain ⟨i, hi⟩ := exists_pow_wordPerm_eq hC.isWordOn (wordPerm_lt hC.isWordOn hf) hq
    (hC.sameCycle _ (wordPerm_lt hC.isWordOn hf) q hq
      (by rw [hC.lab_perm f hf, hfl, hql]) (by rw [hC.lab_perm f hf, hfl]; exact hm))
  rw [← hi, ← Equiv.Perm.mul_apply, ← hπ, ← pow_succ]
  exact key i

/-- **The functional is a trace.** -/
theorem classTrace_comm (x y : Hk P.s P.n) :
    C.classTrace P N S a f (x * y) = C.classTrace P N S a f (y * x) := by
  have hh := offset_add_le_of_marked hN hf (hfl ▸ haS) (hfl ▸ hm)
  rw [classTrace_apply hh, classTrace_apply hh, Flip.slot_mul _ _ hh, Flip.slot_mul _ _ hh]
  congr 1
  set D := C.decoProd P N S (C.firstPositions.filter fun p => C.lab p ∉ ({a} : Finset ℕ))
  set sy := slot _ _ N (offset (C.sizes P.n S) f) y with hsy
  have hDy : Commute D sy := commute_decoProd_filter hf haS hm hfl y
  have h := family_slot_along hC hN haS hm hf hfl
    (D * slot _ _ N (offset (C.sizes P.n S) f) x)
    (fun q hq hql hne z => (commute_decoProd_filter hq haS hm hql z).mul_left
      (commute_slot_of_ne (C.sizes_marked hf (hfl ▸ haS) (hfl ▸ hm))
        (C.sizes_marked hq (hql ▸ haS) (hql ▸ hm)) (Ne.symm hne) x z)) hf hfl y
  rw [← hsy] at h
  simp only [← mul_assoc] at h ⊢
  rw [h, ← hDy.eq]

omit hC hN in
/-- The weight of the class. -/
theorem weightProd_eq_mul :
    C.weightProd P S = P.weight ^ ((C.positions a).card - 1) * C.weightProd P (S \ {a}) := by
  have ha : a ∈ C.markedClasses.filter fun c => c ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨hfl ▸ C.lab_mem_classes hf, hm⟩, haS⟩
  rw [weightProd, ← Finset.mul_prod_erase _ _ ha, weightProd]
  congr 2
  ext c
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
  tauto

variable (hfirst : ∀ q < f, C.lab q ≠ a)
include hfirst

omit hC hN in
/-- The decorations are those of the other classes and the one of the class. -/
theorem decoProd_firstPositions :
    C.decoProd P N S C.firstPositions =
      C.decoProd P N S (C.firstPositions.filter fun p => C.lab p ∉ ({a} : Finset ℕ)) *
        slot _ _ N (offset (C.sizes P.n S) f) P.deco := by
  have hmem : f ∈ C.firstPositions :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hf, hfl ▸ hm, hfl ▸ hfirst⟩
  have he : C.firstPositions.erase f =
      C.firstPositions.filter fun p => C.lab p ∉ ({a} : Finset ℕ) := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hne, hp⟩ => ⟨hp, fun e => ?_⟩, fun ⟨hp, hne⟩ => ⟨fun e => hne (e ▸ hfl), hp⟩⟩
    obtain ⟨-, -, h2⟩ := Finset.mem_filter.1 hp
    rcases lt_or_gt_of_ne hne with h | h
    · exact hfirst p h e
    · exact h2 f h (hfl.trans e.symm)
  obtain ⟨e, hc⟩ := C.decoProd_eq_mul P (N := N)
    (fun q hq _ _ => (Finset.mem_filter.1 hq).2.1) hf hmem (hfl ▸ haS)
  rw [e, hc.eq, he]

/-- **An element on any bundle of the class** above the decorations. -/
theorem classTrace_slot {q : ℕ} (hq : q < C.k) (hql : C.lab q = a) (x : Hk P.s P.n) :
    C.weightProd P (S \ {a}) * P.circle ^ C.strands P.n S *
        Induced.family P.param N (C.decoProd P N S C.firstPositions *
          slot _ _ N (offset (C.sizes P.n S) q) x *
            (crossHom P.s N (wordBraid N C.word (C.sizes P.n S)) : Hk P.s N)) =
      C.classTrace P N S a f (x * P.deco) := by
  have hh := offset_add_le_of_marked hN hf (hfl ▸ haS) (hfl ▸ hm)
  rw [classTrace_apply hh]
  congr 1
  rw [decoProd_firstPositions haS hm hf hfl hfirst]
  set D := C.decoProd P N S (C.firstPositions.filter fun p => C.lab p ∉ ({a} : Finset ℕ)) with hD
  rw [family_slot_along hC hN haS hm hf hfl
    (D * slot _ _ N (offset (C.sizes P.n S) f) P.deco)
    (fun p hp hpl hne z => (commute_decoProd_filter hp haS hm hpl z).mul_left
      (commute_slot_of_ne (C.sizes_marked hf (hfl ▸ haS) (hfl ▸ hm))
        (C.sizes_marked hp (hpl ▸ haS) (hpl ▸ hm)) (Ne.symm hne) _ z)) hq hql x,
    Flip.slot_mul _ _ hh, ← mul_assoc (slot _ _ N (offset (C.sizes P.n S) f) x) D,
    ← (commute_decoProd_filter hf haS hm hfl x).eq, ← hD]
  simp only [mul_assoc]

omit hC in
/-- **The value through the functional.** -/
theorem weight_mul_classTrace_deco :
    P.weight ^ ((C.positions a).card - 1) * C.classTrace P N S a f P.deco =
      C.value P N S := by
  have hh := offset_add_le_of_marked hN hf (hfl ▸ haS) (hfl ▸ hm)
  have hw := weightProd_eq_mul (P := P) haS hm hf hfl
  rw [classTrace_apply hh, value, valueAt, decoProd_firstPositions haS hm hf hfl hfirst, hw]
  simp only [mul_assoc]

end LMOV.Configuration.Config
