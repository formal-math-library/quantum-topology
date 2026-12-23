/-
The standardization of the part of a module at one stratum maps to the module.
-/
import Canon.Lemmas.Stratified.Standardization
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Modules seen from one stratum

For a standard stratification of `A` and a module `M` over `A / Jᵢ`, the elements fixed by `ēᵢ`
form a module over the algebra `Cᵢ` of the stratum, and the action gives a map from its
standardization to `M`. Its cokernel and its kernel are killed by `Jᵢ₊₁`, so they are modules of
the later strata.

## Main definitions

* `FloerLinks.Webster.stratumPart`: the part `ēᵢ M`.
* `FloerLinks.Webster.standardizationCounit`: the map `Sᵢ(ēᵢ M) → M`.

## Main results

* `FloerLinks.Webster.smul_mem_range_standardizationCounit`
* `FloerLinks.Webster.smul_eq_zero_of_mem_ker_standardizationCounit`
* `FloerLinks.Webster.isNoetherian_stratumPart`
-/

universe u

open MulOpposite

noncomputable section

namespace FloerLinks.Webster

variable {A : Type u} [Ring A] (S : StandardStratification A) (i : Fin S.length) (M : Type u)
  [AddCommGroup M] [Module (A ⧸ S.ideal i) M]

/-- The elements of `M` fixed by `ēᵢ`. -/
def stratumPart : AddSubgroup M where
  carrier := {m | S.stratumIdem i • m = m}
  add_mem' {x y} hx hy := by
    show S.stratumIdem i • (x + y) = x + y
    rw [smul_add, show S.stratumIdem i • x = x from hx, show S.stratumIdem i • y = y from hy]
  zero_mem' := smul_zero _
  neg_mem' {x} hx := by
    show S.stratumIdem i • -x = -x
    rw [smul_neg, show S.stratumIdem i • x = x from hx]

/-- The algebra of the stratum acts on the part of a module at the stratum. -/
instance stratumPartModule : Module (S.StratumRing i) (stratumPart S i M) where
  smul c m := ⟨c.1 • m.1, by
    show S.stratumIdem i • c.1 • m.1 = c.1 • m.1
    rw [smul_smul,
      ((Subsemigroup.mem_corner_iff (S.isIdempotentElem_stratumIdem i)).1 c.2).1]⟩
  one_smul m := Subtype.ext m.2
  mul_smul c d m := Subtype.ext (mul_smul c.1 d.1 m.1)
  smul_zero c := Subtype.ext (smul_zero _)
  smul_add c x y := Subtype.ext (smul_add _ _ _)
  add_smul c d x := Subtype.ext (add_smul _ _ _)
  zero_smul x := Subtype.ext (zero_smul _ _)

variable [Module A M] [IsScalarTower A (A ⧸ S.ideal i) M]

/-- The action `(A / Jᵢ) ēᵢ × ēᵢ M → M` as a biadditive map. -/
def counitHom : S.standardBimodule i →+ stratumPart S i M →+ M :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun m => x.1 • m.1) fun m n => smul_add x.1 m.1 n.1)
    fun x y => AddMonoidHom.ext fun m => add_smul x.1 y.1 m.1

/-- The map `Sᵢ(ēᵢ M) → M` given by the action. -/
def standardizationCounit :
    Bimodule.balancedTensor A (S.StratumRing i) (S.standardBimodule i) (stratumPart S i M)
      →ₗ[A] M :=
  Bimodule.balancedTensor.lift (counitHom S i M) (fun b n p => mul_smul n.1 b.1 p.1)
    fun a n p => smul_assoc a n.1 p.1

/-- The action on an elementary tensor. -/
theorem standardizationCounit_tmul (x : S.standardBimodule i) (m : stratumPart S i M) :
    standardizationCounit S i M (Bimodule.balancedTensor.tmul A (S.StratumRing i) x m) =
      x.1 • m.1 :=
  rfl

/-- The ring `A` acts on `M` through `A / Jᵢ`. -/
theorem mk_smul_eq (a : A) (m : M) : Ideal.Quotient.mk (S.ideal i) a • m = a • m := by
  have h : Ideal.Quotient.mk (S.ideal i) a = a • (1 : A ⧸ S.ideal i) := by
    rw [← mul_one (Ideal.Quotient.mk (S.ideal i) a)]
    rfl
  rw [h, smul_assoc, one_smul]

/-- The element `ēᵢ` of the bimodule of the stratum. -/
def stratumGenerator : S.standardBimodule i :=
  ⟨S.stratumIdem i, (S.isIdempotentElem_stratumIdem i).eq⟩

omit [Module A M] [IsScalarTower A (A ⧸ S.ideal i) M] in
/-- `ēᵢ` times a tensor is the tensor of `ēᵢ` with an element of the part at the stratum. -/
theorem exists_idem_smul_eq_tmul (t : Bimodule.balancedTensor A (S.StratumRing i)
    (S.standardBimodule i) (stratumPart S i M)) :
    ∃ m, S.idem i • t =
      Bimodule.balancedTensor.tmul A (S.StratumRing i) (stratumGenerator S i) m := by
  induction t using Bimodule.balancedTensor.induction_on with
  | zero => exact ⟨0, by rw [smul_zero, Bimodule.balancedTensor.tmul_zero]⟩
  | add t t' ht ht' =>
    obtain ⟨⟨m, hm⟩, ⟨m', hm'⟩⟩ := And.intro ht ht'
    exact ⟨m + m', by rw [smul_add, hm, hm', Bimodule.balancedTensor.tmul_add]⟩
  | tmul x m =>
    have hx : x.1 * S.stratumIdem i = x.1 := x.2
    let c : S.StratumRing i := ⟨S.stratumIdem i * x.1,
      (Subsemigroup.mem_corner_iff (S.isIdempotentElem_stratumIdem i)).2
        ⟨by rw [← mul_assoc, (S.isIdempotentElem_stratumIdem i).eq], by rw [mul_assoc, hx]⟩⟩
    refine ⟨c • m, ?_⟩
    rw [Bimodule.balancedTensor.smul_tmul, ← Bimodule.balancedTensor.op_smul_tmul]
    refine congrArg (fun y => Bimodule.balancedTensor.tmul A (S.StratumRing i) y m)
      (Subtype.ext ?_)
    show S.idem i • x.1 = S.stratumIdem i * (S.stratumIdem i * x.1)
    rw [← mul_assoc, (S.isIdempotentElem_stratumIdem i).eq]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.1
    rw [← ha]
    rfl

/-- The idempotent `eᵢ` sends `M` into the image of the map. -/
theorem idem_smul_mem_range (m : M) :
    S.idem i • m ∈ LinearMap.range (standardizationCounit S i M) := by
  have hm : S.idem i • m = S.stratumIdem i • m := (mk_smul_eq S i M _ m).symm
  refine ⟨Bimodule.balancedTensor.tmul A (S.StratumRing i) (stratumGenerator S i)
    ⟨S.stratumIdem i • m, by
      show S.stratumIdem i • S.stratumIdem i • m = S.stratumIdem i • m
      rw [smul_smul, (S.isIdempotentElem_stratumIdem i).eq]⟩, ?_⟩
  rw [standardizationCounit_tmul, hm]
  show S.stratumIdem i • S.stratumIdem i • m = S.stratumIdem i • m
  rw [smul_smul, (S.isIdempotentElem_stratumIdem i).eq]

omit [Module A M] [IsScalarTower A (A ⧸ S.ideal i) M] in
/-- A standardization from the stratum `i` is killed by `Jᵢ`. -/
theorem smul_standardization_eq_zero {a : A} (ha : a ∈ S.ideal i)
    (t : Bimodule.balancedTensor A (S.StratumRing i) (S.standardBimodule i) (stratumPart S i M)) :
    a • t = 0 := by
  induction t using Bimodule.balancedTensor.induction_on with
  | zero => rw [smul_zero]
  | add t t' ht ht' => rw [smul_add, ht, ht', add_zero]
  | tmul x m =>
    rw [Bimodule.balancedTensor.smul_tmul]
    refine (congrArg (fun y => Bimodule.balancedTensor.tmul A (S.StratumRing i) y m)
      (Subtype.ext ?_)).trans (Bimodule.balancedTensor.zero_tmul m)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective x.1
    show a • x.1 = 0
    rw [← hb]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right b _ ha)

omit [Module A M] [IsScalarTower A (A ⧸ S.ideal i) M] in
/-- The idempotents up to the stratum generate the next ideal: an element of it times a member
of a submodule killed by them is zero. -/
theorem smul_eq_zero_of_mem_ideal_succ {V : Type u} [AddCommGroup V] [Module A V]
    (K : Submodule A V) (hK : ∀ j : Fin S.length, (j : ℕ) ≤ i → ∀ v ∈ K, S.idem j • v = 0)
    {a : A} (ha : a ∈ S.ideal (i + 1)) {v : V} (hv : v ∈ K) : a • v = 0 := by
  have ha' := TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1 (TwoSidedIdeal.mem_asIdeal.1 ha)
  clear ha
  induction ha' using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_, ⟨p, -, _, ⟨j, hj, rfl⟩, rfl⟩, q, -, rfl⟩ := hx
    show (p * S.idem j * q) • v = 0
    rw [mul_smul, mul_smul, hK j (Nat.lt_succ_iff.1 hj) _ (K.smul_mem q hv), smul_zero]
  | zero => rw [zero_smul]
  | add x y _ _ hx hy => rw [add_smul, hx, hy, add_zero]
  | neg x _ hx => rw [neg_smul, hx, neg_zero]

/-- The idempotents before the stratum lie in its ideal. -/
theorem idem_mem_ideal_of_lt {j : Fin S.length} (hj : (j : ℕ) < i) : S.idem j ∈ S.ideal i :=
  TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨j, hj, rfl⟩)

/-- The kernel of `Sᵢ(ēᵢ M) → M` is killed by `Jᵢ₊₁`. -/
theorem smul_eq_zero_of_mem_ker_standardizationCounit {a : A} (ha : a ∈ S.ideal (i + 1))
    {t : Bimodule.balancedTensor A (S.StratumRing i) (S.standardBimodule i) (stratumPart S i M)}
    (ht : t ∈ LinearMap.ker (standardizationCounit S i M)) : a • t = 0 := by
  refine smul_eq_zero_of_mem_ideal_succ S i _ (fun j hj v hv => ?_) ha ht
  rcases hj.lt_or_eq with h | h
  · exact smul_standardization_eq_zero S i M (idem_mem_ideal_of_lt S i h) v
  · obtain rfl : j = i := Fin.ext h
    obtain ⟨m, hm⟩ := exists_idem_smul_eq_tmul S j M v
    have h0 : standardizationCounit S j M (S.idem j • v) = 0 := by
      rw [map_smul, LinearMap.mem_ker.1 hv, smul_zero]
    rw [hm, standardizationCounit_tmul] at h0
    have hm0 : m = 0 := Subtype.ext (m.2.symm.trans h0)
    rw [hm, hm0, Bimodule.balancedTensor.tmul_zero]

/-- The cokernel of `Sᵢ(ēᵢ M) → M` is killed by `Jᵢ₊₁`. -/
theorem smul_mem_range_standardizationCounit {a : A} (ha : a ∈ S.ideal (i + 1)) (m : M) :
    a • m ∈ LinearMap.range (standardizationCounit S i M) := by
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
  refine smul_eq_zero_of_mem_ideal_succ S i (⊤ : Submodule A _) (fun j hj v _ => ?_) ha
    (Submodule.mem_top)
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  rcases hj.lt_or_eq with h | h
  · rw [← one_smul (A ⧸ S.ideal i) w, ← smul_assoc,
      show S.idem j • (1 : A ⧸ S.ideal i) = 0 from Ideal.Quotient.eq_zero_iff_mem.2
        (by simpa using idem_mem_ideal_of_lt S i h), zero_smul]
    exact zero_mem _
  · obtain rfl : j = i := Fin.ext h
    exact idem_smul_mem_range S j M w

/-- The part at a stratum of a Noetherian module is Noetherian. -/
theorem isNoetherian_stratumPart [IsNoetherian A M] :
    IsNoetherian (S.StratumRing i) (stratumPart S i M) := by
  let F : Submodule (S.StratumRing i) (stratumPart S i M) → Submodule A M :=
    fun X => Submodule.span A (Subtype.val '' (X : Set (stratumPart S i M)))
  have hmono : Monotone F := fun X Y h => Submodule.span_mono (Set.image_mono h)
  have hback : ∀ (X : Submodule (S.StratumRing i) (stratumPart S i M)) (m : stratumPart S i M),
      m.1 ∈ F X → m ∈ X := by
    intro X m hm
    have key : ∀ y ∈ F X, ∀ a : A, ∀ h : S.stratumIdem i • a • y ∈ stratumPart S i M,
        (⟨_, h⟩ : stratumPart S i M) ∈ X := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨x, hx, rfl⟩ := hx
        intro a h
        have hc : S.stratumIdem i * Ideal.Quotient.mk _ a * S.stratumIdem i ∈
            Subsemigroup.corner (S.stratumIdem i) := ⟨_, rfl⟩
        convert X.smul_mem (⟨_, hc⟩ : S.StratumRing i) hx using 1
        refine Subtype.ext ?_
        show S.stratumIdem i • a • x.1 = (S.stratumIdem i * Ideal.Quotient.mk _ a *
          S.stratumIdem i) • x.1
        rw [mul_smul, mul_smul, show S.stratumIdem i • x.1 = x.1 from x.2, mk_smul_eq]
      | zero =>
        intro a h
        convert X.zero_mem using 1
        exact Subtype.ext (by simp)
      | add x y _ _ hx hy =>
        intro a h
        have h' : ∀ z, S.stratumIdem i • a • z ∈ stratumPart S i M := fun z => by
          show S.stratumIdem i • S.stratumIdem i • a • z = _
          rw [smul_smul, (S.isIdempotentElem_stratumIdem i).eq]
        convert X.add_mem (hx a (h' x)) (hy a (h' y)) using 1
        exact Subtype.ext (by simp)
      | smul c x _ hx =>
        intro a h
        have h' : S.stratumIdem i • (a * c) • x ∈ stratumPart S i M := by
          rw [mul_smul]; exact h
        convert hx (a * c) h' using 1
        refine Subtype.ext ?_
        show S.stratumIdem i • a • c • x = S.stratumIdem i • (a * c) • x
        rw [mul_smul]
    have h1 : S.stratumIdem i • (1 : A) • m.1 ∈ stratumPart S i M := by
      rw [one_smul, show S.stratumIdem i • m.1 = m.1 from m.2]
      exact m.2
    convert key _ hm 1 h1 using 1
    refine Subtype.ext ?_
    show m.1 = S.stratumIdem i • (1 : A) • m.1
    rw [one_smul]
    exact m.2.symm
  have hstrict : StrictMono F := fun X Y h => lt_of_le_of_ne (hmono h.le) fun he => h.ne
    (le_antisymm h.le fun m hm =>
      hback X m (he ▸ Submodule.subset_span ⟨m, hm, rfl⟩))
  rw [isNoetherian_iff']
  exact hstrict.wellFoundedGT

end FloerLinks.Webster

end
