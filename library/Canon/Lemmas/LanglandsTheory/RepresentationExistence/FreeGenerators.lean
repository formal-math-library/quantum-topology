import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap

/-!
# Free generators of dg modules

Cycles of degree zero freely generate a dg module exactly when the map out of the free module on
as many generators to them is a quasi-isomorphism.  A semilinear map whose extension to the base
change is a quasi-isomorphism therefore takes free generators to free generators.  The classes of
free generators may be changed by an invertible matrix of constants.

## Main results

* `LanglandsTheory.isFreelyGenerated_iff_quasiIsomorphisms`;
* `LanglandsTheory.isFreelyGenerated_map`: semilinear maps keep free generators;
* `LanglandsTheory.isFreelyGenerated_of_basis`: free generation does not depend on the basis.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k} {N : DGModule A.obj} {m : ℕ}

variable (A m) in
/-- The free module on `m` generators of degree zero. -/
abbrev freeGenerators : SemifreeModule A.obj :=
  SemifreeModule.free A.obj fun _ : ULift.{u} (Fin m) => (0 : ℤ)

/-- The map out of the free module that takes its generators to given cycles. -/
def generatorsLift (w : Fin m → N.cycles 0) : (freeGenerators A m).toDGModule ⟶ N :=
  (freeGenerators A m).lift (fun i => (w i.down).1) (fun i => (w i.down).2.1) fun i =>
    (show N.d (w i.down).1 = 0 from (w i.down).2.2).trans
      (map_zero ((freeGenerators A m).extend N fun i => (w i.down).1)).symm

/-- The lift takes the combination with given coefficients to the combination of the cycles. -/
theorem generatorsLift_apply (w : Fin m → N.cycles 0)
    (x : ULift.{u} (Fin m) →₀ A.obj.carrier) :
    (generatorsLift w).toLinearMap x = ∑ i, x ⟨i⟩ • (w i).1 := by
  refine (Finsupp.linearCombination_apply _ x).trans ?_
  refine (Finsupp.sum_fintype x (fun i a => a • (w i.down).1) fun i => zero_smul _ _).trans ?_
  exact Fintype.sum_equiv Equiv.ulift _ _ fun i => rfl

/-- The differential of the free module is that of each coefficient. -/
theorem d_freeGenerators_apply (x : ULift.{u} (Fin m) →₀ A.obj.carrier) (i : ULift.{u} (Fin m)) :
    (show ULift.{u} (Fin m) →₀ A.obj.carrier from (freeGenerators A m).toDGModule.d x) i =
      A.obj.d (x i) := by
  change SemifreeModule.extendD A.obj (fun _ => 0) x i = A.obj.d (x i)
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | single j c =>
    rw [SemifreeModule.extendD_single, smul_zero, add_zero, Finsupp.single_apply,
      Finsupp.single_apply]
    split <;> simp

/-- A combination is a cycle of degree `n` exactly when its coefficients are. -/
theorem mem_cycles_freeGenerators {n : ℤ} {x : ULift.{u} (Fin m) →₀ A.obj.carrier} :
    x ∈ (freeGenerators A m).toDGModule.cycles n ↔
      ∀ i, x ⟨i⟩ ∈ A.obj.deg n ∧ A.obj.d (x ⟨i⟩) = 0 :=
  ⟨fun h i => ⟨(sub_zero n) ▸ h.1 ⟨i⟩, (d_freeGenerators_apply x ⟨i⟩).symm.trans
      (DFunLike.congr_fun (show _ = (0 : ULift.{u} (Fin m) →₀ A.obj.carrier) from h.2) ⟨i⟩)⟩,
    fun h => ⟨fun i => (sub_zero n).symm ▸ (h i.down).1,
      Finsupp.ext fun i => (d_freeGenerators_apply x i).trans (h i.down).2⟩⟩

/-- Cycles freely generate exactly when the map out of the free module to them is a
quasi-isomorphism. -/
theorem isFreelyGenerated_iff_quasiIsomorphisms (w : Fin m → N.cycles 0) :
    IsFreelyGenerated (R := A) N w ↔ DGModule.quasiIsomorphisms A.obj (generatorsLift w) := by
  refine ⟨fun h n => ⟨fun z hz => ?_, fun x hx hb => ?_⟩,
    fun h n => ⟨fun z hz => ?_, fun r hr hb i => ?_⟩⟩
  · obtain ⟨r, hr, hb⟩ := (h n).1 z hz
    let x : ULift.{u} (Fin m) →₀ A.obj.carrier := Finsupp.equivFunOnFinite.symm fun i => r i.down
    refine ⟨x, mem_cycles_freeGenerators.2 hr, ?_⟩
    exact (congrArg (· - z ∈ N.boundaries n) (generatorsLift_apply w x)).mpr hb
  · let x : ULift.{u} (Fin m) →₀ A.obj.carrier := x
    choose b hb' hdb using (h n).2 (fun i => x ⟨i⟩) (mem_cycles_freeGenerators.1 hx)
      ((congrArg (· ∈ N.boundaries n) (generatorsLift_apply w x)).mp hb)
    let y : ULift.{u} (Fin m) →₀ A.obj.carrier := Finsupp.equivFunOnFinite.symm fun i => b i.down
    exact AddSubgroup.mem_map.2 ⟨y, fun i => (sub_zero (n + 1)).symm ▸ hb' i.down,
      Finsupp.ext fun i => (d_freeGenerators_apply y i).trans (hdb i.down)⟩
  · obtain ⟨x, hx, hb⟩ := (h n).1 z hz
    exact ⟨_, mem_cycles_freeGenerators.1 hx,
      (congrArg (· - z ∈ N.boundaries n) (generatorsLift_apply w x)).mp hb⟩
  · let x : ULift.{u} (Fin m) →₀ A.obj.carrier := Finsupp.equivFunOnFinite.symm fun i => r i.down
    obtain ⟨y, hy, hdy⟩ := AddSubgroup.mem_map.1 ((h n).2 x (mem_cycles_freeGenerators.2 hr)
      ((congrArg (· ∈ N.boundaries n) (generatorsLift_apply w x)).mpr hb))
    exact ⟨_, (sub_zero (n + 1)) ▸ hy ⟨i⟩, (d_freeGenerators_apply y ⟨i⟩).symm.trans
      (DFunLike.congr_fun (show _ = x from hdy) ⟨i⟩)⟩

/-- A semilinear map whose extension to the base change is a quasi-isomorphism takes free
generators to free generators. -/
theorem isFreelyGenerated_map {φ : A ⟶ B} {P : SemifreeModule A.obj} {Q : DGModule B.obj}
    (g : P.toDGModule ⟶ Q.restrictScalars φ.hom)
    (hg : DGModule.quasiIsomorphisms B.obj (DGModule.baseChangeLift φ.hom g))
    {w : Fin m → P.toDGModule.cycles 0} (hw : IsFreelyGenerated (R := A) P.toDGModule w) :
    IsFreelyGenerated (R := B) Q fun i => DGModule.cyclesMapAlong φ g 0 (w i) := by
  let c := SemifreeModule.baseChangeHom φ.hom (generatorsLift w) ≫
    DGModule.baseChangeLift φ.hom g
  have hc : DGModule.quasiIsomorphisms B.obj c := MorphismProperty.comp_mem _ _ _
    (SemifreeModule.quasiIsomorphisms_baseChangeHom _ _
      ((isFreelyGenerated_iff_quasiIsomorphisms w).1 hw)) hg
  refine (isFreelyGenerated_iff_quasiIsomorphisms _).2 ?_
  have hgen : ∀ i, c.toLinearMap (((freeGenerators A m).baseChange φ.hom).gen i).val =
      g.toLinearMap (w i.down).1 := fun i => by
    refine (congrArg (DGModule.baseChangeLift φ.hom g).toLinearMap
      (SemifreeModule.baseChangeHom_gen φ.hom (generatorsLift w) i)).trans ?_
    refine (congrArg (fun e => e.toLinearMap
      ((generatorsLift w).toLinearMap ((freeGenerators A m).gen i).val))
      (DGModule.toBaseChangeHom_baseChangeLift φ.hom g)).trans ?_
    exact congrArg g.toLinearMap ((freeGenerators A m).lift_gen _ _ _ i)
  have he : ∀ x, (generatorsLift fun i => DGModule.cyclesMapAlong φ g 0 (w i)).toLinearMap x =
      c.toLinearMap x := fun x => by
    refine Eq.trans ?_ (((freeGenerators A m).baseChange φ.hom).apply_eq_extend c x).symm
    exact congrArg (fun v => Finsupp.linearCombination B.obj.carrier v x)
      (funext fun i => (hgen i).symm)
  have hd : ∀ x : ULift.{u} (Fin m) →₀ B.obj.carrier,
      (freeGenerators B m).toDGModule.d x =
        ((freeGenerators A m).baseChange φ.hom).toDGModule.d x :=
    fun x => congrArg (fun δ => SemifreeModule.extendD _ δ x)
      (funext fun _ => (Finsupp.mapRange_zero (hf := map_zero φ.hom.toAlgHom)).symm)
  intro n
  refine ⟨fun z hz => ?_, fun x hx hxb => ?_⟩
  · obtain ⟨x, hx, hxb⟩ := (hc n).1 z hz
    exact ⟨x, ⟨hx.1, (hd x).trans (show _ = (0 : ULift.{u} (Fin m) →₀ B.obj.carrier) from hx.2)⟩,
      (congrArg (· - z ∈ Q.boundaries n) (he x)).mpr hxb⟩
  · obtain ⟨y, hy, hdy⟩ := AddSubgroup.mem_map.1 ((hc n).2 x
      ⟨hx.1, (hd x).symm.trans (show _ = (0 : ULift.{u} (Fin m) →₀ B.obj.carrier) from hx.2)⟩
      ((congrArg (· ∈ Q.boundaries n) (he x)).mp hxb))
    exact AddSubgroup.mem_map.2 ⟨y, hy, (hd y).trans hdy⟩

/-- A cycle times a boundary of degree zero is a boundary. -/
theorem smul_mem_boundaries_of_cycle {n : ℤ} {r : A.obj.carrier} (hr : r ∈ A.obj.deg n)
    (hdr : A.obj.d r = 0) {y : N.carrier} (hy : y ∈ N.boundaries 0) : r • y ∈ N.boundaries n := by
  obtain ⟨z, hz, rfl⟩ := AddSubgroup.mem_map.1 hy
  have h : N.d (r • z) ∈ N.boundaries n :=
    AddSubgroup.mem_map.2 ⟨r • z, (zero_add (1 : ℤ)) ▸ N.smul_mem hr hz, rfl⟩
  rw [N.d_smul z hr, hdr, zero_smul, zero_add] at h
  rcases Int.units_eq_one_or n.negOnePow with e | e
  · simpa [e] using h
  · simpa [e] using neg_mem h

/-- A matrix of constants between classes changes combinations of the cycles by a boundary. -/
theorem sum_smul_sub_mem_boundaries {w w' : Fin m → N.cycles 0} (C : Fin m → Fin m → k)
    (hC : ∀ l, (QuotientAddGroup.mk (w l) : N.homology 0) = ∑ i,
      algebraMap k A.zeroHomology (C i l) • (QuotientAddGroup.mk (w' i) : N.homology 0))
    {n : ℤ} {r : Fin m → A.obj.carrier} (hr : ∀ l, r l ∈ A.obj.deg n ∧ A.obj.d (r l) = 0) :
    ∑ l, r l • (w l).1 - ∑ i, (∑ l, C i l • r l) • (w' i).1 ∈ N.boundaries n := by
  have hl : ∀ l, (w l).1 - ∑ i, algebraMap k A.obj.carrier (C i l) • (w' i).1 ∈
      N.boundaries 0 := fun l => by
    let z : Fin m → N.cycles 0 := fun i => DGModule.cyclesMul N (w' i) (zero_add 0)
      ⟨algebraMap k A.obj.carrier (C i l),
        (algebraMap k (CommDGAlgCat.zeroCycles A) (C i l)).2⟩
    have e : (QuotientAddGroup.mk (w l) : N.homology 0) = QuotientAddGroup.mk (∑ i, z i) :=
      (hC l).trans ((Finset.sum_congr rfl fun i _ => rfl).trans
        (map_sum (QuotientAddGroup.mk' _) z Finset.univ).symm)
    have h := (QuotientAddGroup.eq_iff_sub_mem.1 e)
    rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub, AddSubgroup.val_finsetSum] at h
    exact h
  have e : ∑ l, r l • (w l).1 - ∑ i, (∑ l, C i l • r l) • (w' i).1 =
      ∑ l, r l • ((w l).1 - ∑ i, algebraMap k A.obj.carrier (C i l) • (w' i).1) := by
    simp only [smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul,
      Algebra.smul_def, Algebra.commutes (R := k) (A := A.obj.carrier)]
    rw [Finset.sum_comm]
  rw [e]
  exact sum_mem fun l _ => smul_mem_boundaries_of_cycle (hr l).1 (hr l).2 (hl l)

/-- Free generation by classes linear in a vector does not depend on the basis: it passes from
cycles with the classes of one basis to cycles with those of another. -/
theorem isFreelyGenerated_of_basis {W : Type*} [AddCommGroup W] [Module k W]
    {φ : W →+ N.homology 0}
    (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k A.zeroHomology a • φ v)
    {b b' : Module.Basis (Fin m) k W} {w w' : Fin m → N.cycles 0}
    (hw : ∀ i, QuotientAddGroup.mk (w i) = φ (b i))
    (hw' : ∀ i, QuotientAddGroup.mk (w' i) = φ (b' i))
    (h : IsFreelyGenerated (R := A) N w) : IsFreelyGenerated (R := A) N w' := by
  have hC : ∀ (b₀ b₁ : Module.Basis (Fin m) k W) (v₀ v₁ : Fin m → N.cycles 0),
      (∀ i, QuotientAddGroup.mk (v₀ i) = φ (b₀ i)) →
      (∀ i, QuotientAddGroup.mk (v₁ i) = φ (b₁ i)) → ∀ l,
        (QuotientAddGroup.mk (v₀ l) : N.homology 0) = ∑ i,
          algebraMap k A.zeroHomology (b₁.toMatrix b₀ i l) •
            (QuotientAddGroup.mk (v₁ i) : N.homology 0) := fun b₀ b₁ v₀ v₁ h₀ h₁ l => by
    rw [h₀ l]
    conv_lhs => rw [← b₁.sum_toMatrix_smul_self b₀ l]
    simp only [map_sum, hφ, h₁]
  have hdeg : ∀ {n : ℤ} {r : Fin m → A.obj.carrier} (C : Fin m → Fin m → k),
      (∀ l, r l ∈ A.obj.deg n ∧ A.obj.d (r l) = 0) →
        ∀ i, ∑ l, C i l • r l ∈ A.obj.deg n ∧ A.obj.d (∑ l, C i l • r l) = 0 := fun C hr i =>
    ⟨sum_mem fun l _ => Submodule.smul_mem _ _ (hr l).1, by
      simp only [map_sum, map_smul, (hr _).2, smul_zero, Finset.sum_const_zero]⟩
  intro n
  refine ⟨fun z hz => ?_, fun r hr hb j => ?_⟩
  · obtain ⟨r, hr, hb⟩ := (h n).1 z hz
    refine ⟨_, hdeg (fun i l => b'.toMatrix b i l) hr, ?_⟩
    have := sub_mem hb (sum_smul_sub_mem_boundaries _ (hC b b' w w' hw hw') hr)
    simpa using this
  · have hb' : ∑ i, (∑ l, b.toMatrix b' i l • r l) • (w i).1 ∈ N.boundaries n := by
      have := sub_mem hb (sum_smul_sub_mem_boundaries _ (hC b' b w' w hw' hw) hr)
      simpa using this
    choose y hy hdy using (h n).2 _ (hdeg (fun i l => b.toMatrix b' i l) hr) hb'
    refine ⟨∑ i, b'.toMatrix b j i • y i, sum_mem fun i _ => Submodule.smul_mem _ _ (hy i), ?_⟩
    simp only [map_sum, map_smul, hdy, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have hM : ∀ l, ∑ i, b'.toMatrix b j i * b.toMatrix b' i l = if j = l then 1 else 0 := fun l => by
      rw [← Matrix.mul_apply, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_apply]
    simp only [hM, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end LanglandsTheory

end
