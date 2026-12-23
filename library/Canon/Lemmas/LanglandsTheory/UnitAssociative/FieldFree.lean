import Canon.DerivedGeometry.DG.HomologyModule
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Free models of modules over a field algebra

Let `R` be a commutative dg algebra whose homology is a field in degree zero and vanishes
elsewhere.  A module with zero differential on its generators has the classes of the generators
as basis of its homology, and every module receives a quasi-isomorphism from such a one.

## Main results

* `LanglandsTheory.exists_basis_homology`: the basis, along a quasi-isomorphism;
* `LanglandsTheory.exists_free_quasiIso`: free models.
-/

universe u

open CategoryTheory DerivedGeometry CommDGAlgCat

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- The class of a cycle. -/
abbrev cycleClass (N : DGModule R.obj) {n : ℤ} {x : N.carrier} (hx : x ∈ N.cycles n) :
    N.homology n :=
  QuotientAddGroup.mk (⟨x, hx⟩ : N.cycles n)

/-- A class is zero exactly on boundaries. -/
theorem cycleClass_eq_zero_iff {N : DGModule R.obj} {n : ℤ} {x : N.carrier}
    (hx : x ∈ N.cycles n) : cycleClass N hx = 0 ↔ x ∈ N.boundaries n :=
  QuotientAddGroup.eq_zero_iff _

/-- Classes agree when the difference of the cycles bounds. -/
theorem cycleClass_eq_of_sub_mem {N : DGModule R.obj} {n : ℤ} {x y : N.carrier}
    (hx : x ∈ N.cycles n) (hy : y ∈ N.cycles n) (h : x - y ∈ N.boundaries n) :
    cycleClass N hx = cycleClass N hy := by
  refine sub_eq_zero.1 ?_
  rw [← QuotientAddGroup.mk_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2 h

/-- A cycle of degree zero times a cycle is a cycle. -/
theorem scalar_smul_mem_cycles {N : DGModule R.obj} {n : ℤ} (a : zeroCycles R) {x : N.carrier}
    (hx : x ∈ N.cycles n) : a.1 • x ∈ N.cycles n :=
  ⟨by simpa using N.smul_mem a.2.1 hx.1, by
    show N.d (a.1 • x) = 0
    simp [N.d_smul x a.2.1, a.2.2, show N.d x = 0 from hx.2]⟩

/-- A class of degree zero acts through representatives. -/
theorem toZeroHomology_smul_cycleClass {N : DGModule R.obj} {n : ℤ} (a : zeroCycles R)
    {x : N.carrier} (hx : x ∈ N.cycles n) :
    toZeroHomology R a • cycleClass N hx = cycleClass N (scalar_smul_mem_cycles a hx) :=
  rfl

/-- A sum of classes is the class of the sum. -/
theorem cycleClass_sum {ι : Type*} (s : Finset ι) {N : DGModule R.obj} {n : ℤ}
    {f : ι → N.carrier} (h : ∀ i, f i ∈ N.cycles n) :
    ∑ i ∈ s, cycleClass N (h i) =
      cycleClass N (sum_mem fun i (_ : i ∈ s) => h i : ∑ i ∈ s, f i ∈ N.cycles n) :=
  (QuotientAddGroup.mk_sum _ _).symm.trans
    (congrArg QuotientAddGroup.mk (Subtype.ext (AddSubgroup.val_finsetSum _ _ _)))

/-- A combination of classes is the class of the combination of cycles. -/
theorem sum_smul_cycleClass {ι : Type*} (s : Finset ι) (a : ι → zeroCycles R)
    {N : DGModule R.obj} {n : ℤ} {f : ι → N.carrier} (h : ∀ i, f i ∈ N.cycles n) :
    ∑ i ∈ s, toZeroHomology R (a i) • cycleClass N (h i) =
      cycleClass N (sum_mem fun i (_ : i ∈ s) => scalar_smul_mem_cycles (a i) (h i) :
        ∑ i ∈ s, (a i).1 • f i ∈ N.cycles n) :=
  (Finset.sum_congr rfl fun i _ => toZeroHomology_smul_cycleClass (a i) (h i)).trans
    (cycleClass_sum s fun i => scalar_smul_mem_cycles (a i) (h i))

/-- A map on a combination of generators. -/
theorem map_sum_single {ι : Type*} (s : Finset ι) {T : SemifreeModule R.obj} {N : DGModule R.obj}
    (g : T.toDGModule ⟶ N) (f : ι → T.basis) (a : ι → R.obj.carrier) :
    g.toLinearMap (∑ i ∈ s, Finsupp.single (f i) (a i) : T.basis →₀ R.obj.carrier) =
      ∑ i ∈ s, a i • g.toLinearMap (T.gen (f i)).val :=
  (map_sum g.toLinearMap (fun i => Finsupp.single (f i) (a i)) s).trans
    (Finset.sum_congr rfl fun i _ => ((g.toLinearMap.map_smul (a i) (T.gen (f i)).val).symm.trans
      (congrArg g.toLinearMap ((Finsupp.smul_single (a i) (f i) (1 : R.obj.carrier)).trans
        (congrArg (Finsupp.single (f i)) (mul_one (a i)))))).symm)

section Free

variable {T : SemifreeModule R.obj} (hT : ∀ i, T.differential i = 0)

include hT

/-- Without differential on the generators the differential is that of the coefficients. -/
theorem d_apply_of_differential_eq_zero (y : T.basis →₀ R.obj.carrier) (i : T.basis) :
    (SemifreeModule.extendD R.obj T.differential y) i = R.obj.d (y i) := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
  | single j c =>
    rw [SemifreeModule.extendD_single, hT, smul_zero, add_zero, Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs <;> simp

/-- A generator is a cycle. -/
theorem gen_mem_cycles {n : ℤ} (i : {i : T.basis // T.degree i = n}) :
    (T.gen i.1).val ∈ T.toDGModule.cycles n := by
  obtain ⟨i, rfl⟩ := i
  exact ⟨T.gen_mem i, (T.d_gen i).trans (hT i)⟩

/-- The coordinates of a cycle are cycles. -/
theorem coord_mem {n : ℤ} {x : T.basis →₀ R.obj.carrier} (hx : x ∈ T.toDGModule.cycles n)
    (i : T.basis) : x i ∈ R.obj.deg (n - T.degree i) ∧ R.obj.d (x i) = 0 :=
  ⟨hx.1 i, (d_apply_of_differential_eq_zero hT x i).symm.trans
    (congrArg (fun y : T.basis →₀ R.obj.carrier => y i) hx.2)⟩

/-- A combination with bounding coordinates bounds. -/
theorem mem_boundaries_of_coord {n : ℤ} {x : T.basis →₀ R.obj.carrier}
    (h : ∀ i ∈ x.support, ∃ c ∈ R.obj.deg (n + 1 - T.degree i), R.obj.d c = x i) :
    x ∈ T.toDGModule.boundaries n := by
  choose! c hc hd using h
  refine ⟨(∑ i ∈ x.support, Finsupp.single i (c i) : T.basis →₀ R.obj.carrier),
    sum_mem fun i hi => T.single_mem (hc i hi) (by ring), ?_⟩
  refine ((map_sum (SemifreeModule.extendD R.obj T.differential)
    (fun i => Finsupp.single i (c i)) x.support).trans
      (Finset.sum_congr rfl fun i hi => ?_)).trans x.sum_single
  rw [SemifreeModule.extendD_single, hd i hi, hT, smul_zero, add_zero]

/-- A combination of generators of one degree with cycles as coefficients is a cycle. -/
theorem sum_single_mem_cycles {ι : Type*} (s : Finset ι) {n : ℤ} (f : ι → T.basis)
    (hf : ∀ i, T.degree (f i) = n) (a : ι → zeroCycles R) :
    (∑ i ∈ s, Finsupp.single (f i) (a i).1 : T.basis →₀ R.obj.carrier) ∈
      T.toDGModule.cycles n :=
  sum_mem fun i _ => ⟨T.single_mem (a i).2.1 (by rw [hf i, zero_add]), by
    show SemifreeModule.extendD R.obj T.differential _ = 0
    rw [SemifreeModule.extendD_single, (a i).2.2, hT, smul_zero, add_zero, Finsupp.single_zero]⟩

/-- The coordinates of a boundary bound. -/
theorem exists_coord_of_mem_boundaries {n : ℤ} {x : T.basis →₀ R.obj.carrier}
    (h : x ∈ T.toDGModule.boundaries n) (i : T.basis) :
    ∃ c ∈ R.obj.deg (n + 1 - T.degree i), R.obj.d c = x i := by
  obtain ⟨y, hy, rfl⟩ := h
  exact ⟨_, hy i, (d_apply_of_differential_eq_zero hT y i).symm⟩

variable (hR : ∀ m : ℤ, m ≠ 0 → ∀ a ∈ R.obj.deg m, R.obj.d a = 0 →
  ∃ c ∈ R.obj.deg (m + 1), R.obj.d c = a)

include hR

/-- A cycle is, up to a boundary, the combination of the generators of its degree. -/
theorem sub_filter_mem_boundaries {n : ℤ} {x : T.basis →₀ R.obj.carrier}
    (hx : x ∈ T.toDGModule.cycles n) :
    x - x.filter (fun i => T.degree i = n) ∈ T.toDGModule.boundaries n := by
  classical
  refine mem_boundaries_of_coord hT fun i hi => ?_
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.filter_apply] at hi
  rw [Finsupp.sub_apply, Finsupp.filter_apply]
  split_ifs at hi ⊢ with h
  · simp at hi
  · obtain ⟨c, hc, hd⟩ := hR _ (sub_ne_zero.2 (Ne.symm h)) _ (coord_mem hT hx i).1
      (coord_mem hT hx i).2
    refine ⟨c, (congrArg (fun m => c ∈ R.obj.deg m) ?_).mp hc, hd.trans (sub_zero _).symm⟩
    ring

variable {N : DGModule R.obj} (g : T.toDGModule ⟶ N) (n : ℤ)

/-- The image of the class of a cycle is the combination of the images of the generators of its
degree. -/
theorem exists_coeff {x : T.basis →₀ R.obj.carrier} (hx : x ∈ T.toDGModule.cycles n) :
    ∃ c : {i : T.basis // T.degree i = n} →₀ zeroCycles R, (∀ i, (c i).1 = x i.1) ∧
      cycleClass N (DGModule.map_mem_cycles g hx) =
        ∑ i ∈ c.support, toZeroHomology R (c i) •
          cycleClass N (DGModule.map_mem_cycles g (gen_mem_cycles hT i)) := by
  classical
  let e : {i : T.basis // T.degree i = n} → zeroCycles R := fun i =>
    ⟨x i.1, by simpa [i.2] using (coord_mem hT hx i.1).1, (coord_mem hT hx i.1).2⟩
  let s : Finset {i : T.basis // T.degree i = n} := x.support.subtype _
  let c := Finsupp.onFinset s e fun i hi => by
    rw [Finset.mem_subtype, Finsupp.mem_support_iff]
    exact fun h0 => hi (Subtype.ext h0)
  refine ⟨c, fun i => rfl, ?_⟩
  have hsum : x.filter (fun i => T.degree i = n) =
      ∑ i ∈ c.support, Finsupp.single i.1 (c i).1 := by
    ext j
    rw [Finsupp.finsetSum_apply, Finsupp.filter_apply]
    by_cases hj : T.degree j = n
    · rw [if_pos hj, Finset.sum_eq_single ⟨j, hj⟩ (fun b _ hb => ?_) fun h0 => ?_]
      · exact Finsupp.single_eq_same.symm
      · exact Finsupp.single_eq_of_ne fun h0 => hb (Subtype.ext h0.symm)
      · rw [Finsupp.notMem_support_iff.1 h0]
        exact Finsupp.single_eq_same
    · rw [if_neg hj, Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne ?_]
      exact fun h0 => hj (h0 ▸ b.2)
  rw [sum_smul_cycleClass]
  refine cycleClass_eq_of_sub_mem _ _ ?_
  refine (congrArg (g.toLinearMap x - · ∈ _)
    ((congrArg g.toLinearMap hsum).trans (map_sum_single _ g _ _))).mp ?_
  exact (map_sub g.toLinearMap _ _) ▸
    DGModule.map_mem_boundaries g (sub_filter_mem_boundaries hT hR hx)

/-- **Generators give a basis of homology**, along a quasi-isomorphism out of a module without
differential on its generators. -/
theorem exists_basis_homology (hg : DGModule.quasiIsomorphisms R.obj g) :
    ∃ b : Module.Basis {i : T.basis // T.degree i = n} R.zeroHomology (N.homology n),
      ∀ i, b i = cycleClass N (DGModule.map_mem_cycles g (gen_mem_cycles hT i)) := by
  classical
  let v : {i : T.basis // T.degree i = n} → N.homology n := fun i =>
    cycleClass N (DGModule.map_mem_cycles g (gen_mem_cycles hT i))
  have hli : LinearIndependent R.zeroHomology v := by
    refine linearIndependent_iff'.2 fun s c hc i₀ hi₀ => ?_
    choose a ha using fun i => Ideal.Quotient.mk_surjective (I := zeroBoundaries R) (c i)
    let x : T.basis →₀ R.obj.carrier := ∑ i ∈ s, Finsupp.single i.1 (a i).1
    have hx : x ∈ T.toDGModule.cycles n :=
      sum_single_mem_cycles hT s _ (fun i => i.2) a
    have hb : x ∈ T.toDGModule.boundaries n := by
      refine (hg n).2 x hx ((cycleClass_eq_zero_iff (DGModule.map_mem_cycles g hx)).1 ?_)
      refine Eq.trans ?_ hc
      refine Eq.trans ?_ ((sum_smul_cycleClass s a (N := N)
        (f := fun i => g.toLinearMap (T.gen i.1).val)
        fun i => DGModule.map_mem_cycles g (gen_mem_cycles hT i)).symm.trans
          (Finset.sum_congr rfl fun i _ => congrArg (· • v i)
            (show toZeroHomology R (a i) = c i from ha i)))
      exact congrArg QuotientAddGroup.mk (Subtype.ext (map_sum_single s g _ _))
    obtain ⟨y, hy, hd⟩ := exists_coord_of_mem_boundaries hT hb i₀.1
    rw [← ha i₀]
    refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨y, by simpa [i₀.2] using hy, hd.trans ?_⟩
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i₀
      (fun j _ hj => Finsupp.single_eq_of_ne fun h0 => hj (Subtype.ext h0.symm))
      (fun h0 => absurd hi₀ h0), Finsupp.single_eq_same]
  refine ⟨Module.Basis.mk hli ?_, fun i => Module.Basis.mk_apply hli _ i⟩
  intro z _
  obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨x, hx, hxy⟩ := (hg n).1 y hy
  obtain ⟨c, -, hc⟩ := exists_coeff hT hR g n hx
  change cycleClass N hy ∈ _
  rw [← cycleClass_eq_of_sub_mem (DGModule.map_mem_cycles g hx) hy hxy, hc]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Free

/-- **Free models**: over a field algebra every module receives a quasi-isomorphism from a module
without differential on its generators. -/
theorem exists_free_quasiIso (hF : IsField R.zeroHomology)
    (hR : ∀ m : ℤ, m ≠ 0 → ∀ a ∈ R.obj.deg m, R.obj.d a = 0 →
      ∃ c ∈ R.obj.deg (m + 1), R.obj.d c = a)
    (N : DGModule R.obj) :
    ∃ (ι : Type u) (deg : ι → ℤ) (g : (SemifreeModule.free R.obj deg).toDGModule ⟶ N),
      DGModule.quasiIsomorphisms R.obj g := by
  classical
  let _ : Field R.zeroHomology := hF.toField
  let b := fun n => Module.Free.chooseBasis R.zeroHomology (N.homology n)
  let ι := Σ n : ℤ, Module.Free.ChooseBasisIndex R.zeroHomology (N.homology n)
  let deg : ι → ℤ := fun i => i.1
  choose z hz using fun i : ι => QuotientAddGroup.mk_surjective (b i.1 i.2)
  let F := SemifreeModule.free R.obj deg
  let g : F.toDGModule ⟶ N := F.lift (fun i => (z i).1) (fun i => (z i).2.1) fun i =>
    (z i).2.2.trans (map_zero (F.extend N fun j => (z j).1)).symm
  have hgen : ∀ {n : ℤ} (i : F.basis) (h : F.degree i = n),
      g.toLinearMap (F.gen i).val = (z i).1 := fun i _ => F.lift_gen _ _ _ i
  refine ⟨ι, deg, g, fun n => ⟨fun y hy => ?_, fun x hx hxb => ?_⟩⟩
  · let c := (b n).repr (cycleClass N hy)
    choose a ha using fun j => Ideal.Quotient.mk_surjective (I := zeroBoundaries R) (c j)
    let f : Module.Free.ChooseBasisIndex R.zeroHomology (N.homology n) → F.basis :=
      fun j => ⟨n, j⟩
    let x : F.basis →₀ R.obj.carrier := ∑ j ∈ c.support, Finsupp.single (f j) (a j).1
    have hx : x ∈ F.toDGModule.cycles n :=
      sum_single_mem_cycles (T := F) (fun _ => rfl) _ f (fun _ => rfl) a
    refine ⟨x, hx, ?_⟩
    refine (cycleClass_eq_zero_iff (sub_mem (DGModule.map_mem_cycles g hx) hy)).1 ?_
    refine (QuotientAddGroup.mk_sub _ (⟨_, DGModule.map_mem_cycles g hx⟩ : N.cycles n)
      ⟨y, hy⟩).trans (sub_eq_zero.2 ?_)
    refine Eq.trans ?_ ((b n).linearCombination_repr (cycleClass N hy))
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Eq.trans ?_ ((sum_smul_cycleClass c.support a (N := N)
      (f := fun j => (z (f j)).1) fun j => (z (f j)).2).symm.trans (Finset.sum_congr rfl fun j _ =>
        congrArg₂ (· • ·) (show toZeroHomology R (a j) = c j from ha j) (hz (f j))))
    refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
    exact (map_sum_single _ g f _).trans
      (Finset.sum_congr rfl fun j _ => congrArg _ (hgen (n := n) (f j) rfl))
  · obtain ⟨c, hc, he⟩ := exists_coeff (T := F) (fun _ => rfl) hR g n hx
    rw [(cycleClass_eq_zero_iff (DGModule.map_mem_cycles g hx)).2 hxb] at he
    let w : {i : ι // deg i = n} → N.homology n := fun i =>
      cycleClass N (DGModule.map_mem_cycles g (gen_mem_cycles (T := F) (fun _ => rfl) i))
    have hw : ∀ j, w ⟨⟨n, j⟩, rfl⟩ = b n j := fun j => by
      rw [← hz ⟨n, j⟩]
      exact congrArg QuotientAddGroup.mk (Subtype.ext (hgen (n := n) ⟨n, j⟩ rfl))
    let e : Module.Free.ChooseBasisIndex R.zeroHomology (N.homology n) ≃ {i : ι // deg i = n} :=
      Equiv.ofBijective (fun j => ⟨⟨n, j⟩, rfl⟩) ⟨fun j j' h =>
        eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 h)).2, fun i => by
        obtain ⟨⟨m, j⟩, rfl⟩ := i
        exact ⟨j, rfl⟩⟩
    have hli : LinearIndependent R.zeroHomology w := by
      refine (linearIndependent_equiv e).1 ?_
      convert (b n).linearIndependent using 1
      exact funext hw
    have h0 := linearIndependent_iff'.1 hli c.support _ he.symm
    refine mem_boundaries_of_coord (T := F) (fun _ => rfl) fun i hi => ?_
    by_cases h : deg i = n
    · have hci : toZeroHomology R (c ⟨i, h⟩) = 0 := by
        by_cases hs : (⟨i, h⟩ : {i : ι // deg i = n}) ∈ c.support
        · exact h0 _ hs
        · exact (congrArg (toZeroHomology R) (Finsupp.notMem_support_iff.1 hs)).trans (map_zero _)
      obtain ⟨y, hy, hd⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hci
      refine ⟨y, (congrArg (fun m => y ∈ R.obj.deg m) ?_).mp hy, hd.trans (hc ⟨i, h⟩)⟩
      show (1 : ℤ) = n + 1 - deg i
      omega
    · obtain ⟨y, hy, hd⟩ := hR _ (sub_ne_zero.2 (Ne.symm h)) _
        (coord_mem (T := F) (fun _ => rfl) hx i).1 (coord_mem (T := F) (fun _ => rfl) hx i).2
      refine ⟨y, (congrArg (fun m => y ∈ R.obj.deg m) ?_).mp hy, hd⟩
      show n - deg i + 1 = n + 1 - deg i
      ring

end LanglandsTheory

end
