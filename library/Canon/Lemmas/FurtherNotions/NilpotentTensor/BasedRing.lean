import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.TensorCat.CentralSeries
import Canon.RingTheory.ZPlusRing.Grading

/-!
# Central series and the Grothendieck ring

Let `C` be a fusion category over an algebraically closed field and `R` its Grothendieck ring as
a based ring, the basis being the classes of the simple objects.  Then `C` has a central series
exactly when the based ring `R` is nilpotent (Etingof–Gelaki–Nikshych–Ostrik, Remark 4.14.15).

## Main results

* `FurtherNotions.exists_isCentralSeries_iff_isNilpotent_basedRing`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat

universe w v u

namespace FurtherNotions

section BasedRing

variable {ι A : Type*} [Ring A]

/-- An element of a ring with a basis lies in a subring that contains every basis element with a
non-zero coefficient in it. -/
theorem mem_of_repr_ne_zero (b : Basis ι ℤ A) (T : Subring A) (x : A)
    (h : ∀ k, b.repr x k ≠ 0 → b k ∈ T) : x ∈ T := by
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  exact sum_mem fun k hk => zsmul_mem (h k (Finsupp.mem_support_iff.1 hk)) _

/-- The elements of a ring with a basis all of whose constituents have their index in `S`, for a
set `S` of indices that contains the constituents of the identity and of all products of basis
elements with index in `S`. -/
def subringOfIndices (b : Basis ι ℤ A) (S : Set ι) (h1 : ∀ k, b.repr 1 k ≠ 0 → k ∈ S)
    (hS : ∀ i j k, i ∈ S → j ∈ S → b.repr (b i * b j) k ≠ 0 → k ∈ S) : Subring A where
  carrier := {x | ∀ k, b.repr x k ≠ 0 → k ∈ S}
  mul_mem' {x y} hx hy k hk := by
    have e : b.repr (x * y) k = ∑ i ∈ (b.repr x).support, ∑ j ∈ (b.repr y).support,
        b.repr x i * (b.repr y j * b.repr (b i * b j) k) := by
      conv_lhs => rw [← b.linearCombination_repr x, ← b.linearCombination_repr y,
        Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
        Finset.sum_mul_sum]
      simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, smul_mul_smul_comm, map_smul,
        Finsupp.smul_apply, smul_eq_mul, mul_assoc]
    rw [e] at hk
    obtain ⟨i, hi, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    obtain ⟨j, hj, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    exact hS i j k (hx i (Finsupp.mem_support_iff.1 hi)) (hy j (Finsupp.mem_support_iff.1 hj))
      fun h0 => hk (by rw [h0, mul_zero, mul_zero])
  one_mem' := h1
  add_mem' {x y} hx hy k hk := by
    rw [map_add, Finsupp.add_apply] at hk
    by_cases h : b.repr x k = 0
    · exact hy k fun h' => hk (by rw [h, h', add_zero])
    · exact hx k h
  zero_mem' k hk := absurd (by rw [map_zero, Finsupp.zero_apply]) hk
  neg_mem' {x} hx k hk := hx k fun h => hk (by rw [map_neg, Finsupp.neg_apply, h, neg_zero])

/-- The constituents of the elements of a term of the upper central series of a unital based ring
lie in that term. -/
theorem basis_mem_upperCentralSeries (R : BasedRing ι A) {i₀ : ι} (h1 : R.basis i₀ = 1) (n : ℕ)
    {x : A} (hx : x ∈ R.upperCentralSeries n) {k : ι} (hk : R.basis.repr x k ≠ 0) :
    R.basis k ∈ R.upperCentralSeries n := by
  classical
  cases n with
  | zero => exact Subring.mem_top _
  | succ n =>
    rw [BasedRing.upperCentralSeries, Function.iterate_succ_apply'] at hx ⊢
    have hone : ∀ j, R.basis.repr 1 j ≠ 0 → j = i₀ := fun j hj => by
      rw [← h1, Basis.repr_self, Finsupp.single_apply] at hj
      exact (not_not.1 fun h => hj (if_neg h)).symm
    have hd : R.dual i₀ = i₀ := by
      refine hone _ fun h => ?_
      have h' := R.tau_mul_dual i₀
      rw [h1, one_mul, ZPlusRing.tau, Basis.constr_basis,
        Set.indicator_of_notMem (show R.dual i₀ ∉ R.unitIndices from fun h'' => h'' h)] at h'
      exact zero_ne_one h'
    let I : Set ι := ⋂₀ {S : Set ι |
      (∀ i k, R.basis i ∈ R.adjoint^[n] ⊤ →
        R.basis.repr (R.basis i * R.basis (R.dual i)) k ≠ 0 → k ∈ S) ∧
      ∀ i j k, i ∈ S → j ∈ S → R.basis.repr (R.basis i * R.basis j) k ≠ 0 → k ∈ S}
    have hI1 : ∀ j, R.basis.repr 1 j ≠ 0 → j ∈ I := fun j hj S hS => by
      refine hS.1 i₀ j (by rw [h1]; exact one_mem _) ?_
      rwa [hd, h1, one_mul]
    have hI : ∀ i j l, i ∈ I → j ∈ I → R.basis.repr (R.basis i * R.basis j) l ≠ 0 → l ∈ I :=
      fun i j l hi hj hl S hS => hS.2 i j l (hi S hS) (hj S hS) hl
    have hle : R.adjoint (R.adjoint^[n] ⊤) ≤ subringOfIndices R.basis I hI1 hI := by
      refine Subring.closure_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩ j hj
      rw [Basis.repr_self, Finsupp.single_apply] at hj
      exact (not_not.1 fun h => hj (if_neg h) : i = j) ▸ hi
    exact Subring.subset_closure ⟨k, hle hx k hk, rfl⟩

/-- A term of the upper central series of a based ring contains the products of the basis elements
of the term before it with their duals. -/
theorem mul_dual_mem_upperCentralSeries_succ (R : BasedRing ι A) (n : ℕ) {i : ι}
    (hi : R.basis i ∈ R.upperCentralSeries n) :
    R.basis i * R.basis (R.dual i) ∈ R.upperCentralSeries (n + 1) := by
  rw [BasedRing.upperCentralSeries, Function.iterate_succ_apply']
  exact mem_of_repr_ne_zero R.basis _ _ fun k hk =>
    Subring.subset_closure ⟨k, fun _ hS => hS.1 i k hi hk, rfl⟩

end BasedRing

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k in
/-- In a fusion category a simple object with a non-zero morphism to an object of a fusion
subcategory lies in the fusion subcategory. -/
theorem prop_of_finrank_hom_ne_zero (Q : ObjectProperty C) [IsThickMonoidal Q] {X Y : C}
    [Simple X] (hY : Q Y) (h : finrank k (X ⟶ Y) ≠ 0) : Q X := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  refine IsThickMonoidal.prop_of_iso Q e (prop_out_of_finrank_ne_zero k Q
    (IsLocallyFinite.exists_eq_smul_id_of_simple k) hY _ ?_)
  rwa [(Linear.homCongr k e (Iso.refl Y)).finrank_eq]

include k in
/-- A fusion category has a central series exactly when its Grothendieck ring is a nilpotent based
ring, for the basis of the classes of the simple objects. -/
theorem exists_isCentralSeries_iff_isNilpotent_basedRing {ι : Type*}
    (R : BasedRing ι (GrothendieckRing C))
    (hR : Set.range R.basis = GrothendieckRing.simpleClasses C) :
    (∃ (Q : ℕ → ObjectProperty C) (n : ℕ), IsCentralSeries Q n) ↔ R.IsNilpotent := by
  classical
  have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have hex : ∀ i, ∃ X : C, Simple X ∧ R.basis i = GrothendieckRing.mk X := fun i => by
    have : R.basis i ∈ GrothendieckRing.simpleClasses C := hR ▸ Set.mem_range_self i
    exact this
  choose X hX hbX using hex
  have hrepr := fun (Y : C) (i : ι) =>
    GrothendieckRing.repr_mk_eq_finrank_hom k R.basis hX hbX Y i
  have hrepr' : ∀ (Y : C) (i : ι), R.basis.repr (GrothendieckRing.mk Y) i ≠ 0 ↔
      finrank k (X i ⟶ Y) ≠ 0 := fun Y i => by rw [hrepr, Nat.cast_ne_zero]
  -- the simple object at the dual index is the dual object
  have hdual : ∀ (i : ι) (D : C) [ExactPairing (X i) D],
      R.basis (R.dual i) = GrothendieckRing.mk D := fun i D _ => by
    have h : (finrank k (D ⟶ X (R.dual i)) : ℤ) = 1 :=
      (GrothendieckRing.tau_basis_mul_basis_eq_finrank k R.basis hX hbX i (R.dual i) D).symm.trans
        (R.tau_mul_dual i)
    have hpos : 0 < finrank k (D ⟶ X (R.dual i)) := by omega
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
    have := hX i
    have := hX (R.dual i)
    have := IsMultitensor.simple_of_exactPairing k (X i) D
    let := IsLocallyFinite.toAbelian k C
    have := isIso_of_hom_simple hf
    rw [hbX, GrothendieckRing.mk_eq_of_iso (asIso f)]
  constructor
  · rintro ⟨Q, n, hQ⟩
    have hthick := hQ.isThickMonoidal
    let T : ℕ → Subring (GrothendieckRing C) := fun m =>
      subringOfIndices R.basis {i | Q m (X i)}
        (fun i hi => by
          rw [← GrothendieckRing.mk_unit, hrepr'] at hi
          have := hX i
          exact prop_of_finrank_hom_ne_zero k (Q m) (Q m).prop_unit hi)
        (fun i j l hi hj hl => by
          rw [hbX, hbX, ← GrothendieckRing.mk_tensor, hrepr'] at hl
          have := hX l
          exact prop_of_finrank_hom_ne_zero k (Q m) ((Q m).prop_tensor hi hj) hl)
    have hle : ∀ m, R.upperCentralSeries m ≤ T m := by
      intro m
      induction m with
      | zero => exact fun _ _ i _ => hQ.zero (X i)
      | succ m ih =>
        rw [BasedRing.upperCentralSeries, Function.iterate_succ_apply']
        refine Subring.closure_le.2 ?_
        rintro _ ⟨i, hi, rfl⟩ j hj
        rw [Basis.repr_self, Finsupp.single_apply] at hj
        obtain rfl : i = j := not_not.1 fun h => hj (if_neg h)
        refine hi {i | Q (m + 1) (X i)} ⟨fun i l hi hl => ?_, fun i j l hi hj hl => ?_⟩
        · have hi' : Q m (X i) := ih hi i (by
            rw [Basis.repr_self, Finsupp.single_eq_same]; exact one_ne_zero)
          obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := C)
          rw [hdual i (X i)ᘁ, hbX, ← GrothendieckRing.mk_tensor, hrepr'] at hl
          have := hX l
          exact prop_of_finrank_hom_ne_zero k (Q (m + 1)) (hQ.tensor m _ _ (hX i) hi') hl
        · rw [hbX, hbX, ← GrothendieckRing.mk_tensor, hrepr'] at hl
          have := hX l
          exact prop_of_finrank_hom_ne_zero k (Q (m + 1)) ((Q (m + 1)).prop_tensor hi hj) hl
    refine ⟨n, le_antisymm (fun x hx => ?_) bot_le⟩
    refine mem_of_repr_ne_zero R.basis _ x fun i hi => ?_
    obtain ⟨e⟩ := hQ.last (X i) (hX i) (hle n hx i hi)
    rw [hbX, GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_unit]
    exact one_mem _
  · rintro ⟨n, hn⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, R.basis i₀ = 1 := by
      have : (1 : GrothendieckRing C) ∈ Set.range R.basis := by
        rw [hR, ← GrothendieckRing.mk_unit]
        exact ⟨𝟙_ C, IsFusion.simple_unit k C, rfl⟩
      exact this
    have hmem : ∀ (m : ℕ) (Y : C), (∀ i, finrank k (X i ⟶ Y) ≠ 0 →
        R.basis i ∈ R.upperCentralSeries m) → GrothendieckRing.mk Y ∈ R.upperCentralSeries m :=
      fun m Y h => mem_of_repr_ne_zero R.basis _ _ fun i hi => h i ((hrepr' Y i).1 hi)
    have hmem' : ∀ (m : ℕ) (Y : C), GrothendieckRing.mk Y ∈ R.upperCentralSeries m →
        ∀ i, finrank k (X i ⟶ Y) ≠ 0 → R.basis i ∈ R.upperCentralSeries m :=
      fun m Y h i hi => basis_mem_upperCentralSeries R hi₀ m h ((hrepr' Y i).2 hi)
    refine ⟨fun m Y => GrothendieckRing.mk Y ∈ R.upperCentralSeries m, n,
      fun _ => Subring.mem_top _, fun m => ?_, fun m Y Z _ hY hYm => ?_, fun Y hY hYn => ?_⟩
    · refine
        { prop_unit := ?_
          prop_tensor := fun Y Z hY hZ => ?_
          of_retract := fun {Y Z} r hZ => hmem m Y fun i hi => hmem' m Z hZ i ?_
          prop_biprod := fun {Y Z} b hb hY hZ => hmem m b.pt fun i hi => ?_ }
      · rw [GrothendieckRing.mk_unit]
        exact one_mem _
      · rw [GrothendieckRing.mk_tensor]
        exact mul_mem hY hZ
      · obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero hi)
        refine (Module.finrank_pos_iff_exists_ne_zero.2 ⟨f ≫ r.i, fun h => hf ?_⟩).ne'
        rw [← Category.comp_id f, ← r.retract, ← Category.assoc, h, zero_comp]
      · obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero hi)
        by_cases h0 : f ≫ b.fst = 0
        · refine hmem' m Z hZ i (Module.finrank_pos_iff_exists_ne_zero.2
            ⟨f ≫ b.snd, fun h0' => hf ?_⟩).ne'
          rw [← Category.comp_id f, ← IsBilimit.binary_total hb, Preadditive.comp_add,
            ← Category.assoc, ← Category.assoc, h0, h0', zero_comp, zero_comp, add_zero]
        · exact hmem' m Y hY i (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, h0⟩).ne'
    · obtain ⟨i, hi⟩ : ∃ i, R.basis i = GrothendieckRing.mk Y := by
        have : GrothendieckRing.mk Y ∈ Set.range R.basis := hR ▸ ⟨Y, hY, rfl⟩
        exact this
      have := hX i
      obtain ⟨e⟩ := GrothendieckRing.nonempty_iso_of_eq_mk k R.basis hX hbX i Y hi
      have : ExactPairing (X i) Z := exactPairingCongrLeft e
      change GrothendieckRing.mk (Y ⊗ Z) ∈ _
      rw [GrothendieckRing.mk_tensor, ← hi, ← hdual i Z]
      exact mul_dual_mem_upperCentralSeries_succ R m (hi ▸ hYm)
    · have hY1 : GrothendieckRing.mk Y ∈ (⊥ : Subring (GrothendieckRing C)) := hn ▸ hYn
      obtain ⟨i, hi⟩ : ∃ i, R.basis i = GrothendieckRing.mk Y := by
        have : GrothendieckRing.mk Y ∈ Set.range R.basis := hR ▸ ⟨Y, hY, rfl⟩
        exact this
      obtain ⟨a, ha⟩ := Subring.mem_bot.1 hY1
      have h1 : a • R.basis i₀ = R.basis i := by rw [hi₀, hi, zsmul_one, ha]
      have hii : i₀ = i := by
        by_contra h
        have h2 := congrArg (fun x => R.basis.repr x i) h1
        simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
          Finsupp.single_apply, if_neg h, smul_zero] at h2
        exact zero_ne_one h2
      obtain ⟨e⟩ := GrothendieckRing.nonempty_iso_of_eq_mk k R.basis hX hbX i Y hi
      have := IsFusion.simple_unit k C
      obtain ⟨e'⟩ := GrothendieckRing.nonempty_iso_of_eq_mk k R.basis hX hbX i (𝟙_ C)
        (by rw [← hii, hi₀, GrothendieckRing.mk_unit])
      exact ⟨e.symm ≪≫ e'⟩

end FurtherNotions
