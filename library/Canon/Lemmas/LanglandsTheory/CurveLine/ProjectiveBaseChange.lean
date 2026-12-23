import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.HomFlatBaseChange

/-!
# Base changes of discrete projective modules are discrete

Over a discrete algebra a module with homology in degree zero alone, projective there, is a
retract up to homotopy of a free module on generators of degree zero.  So its base change to a
discrete algebra has no homology in positive degrees.

## Main results

* `DerivedGeometry.SemifreeModule.homologyVanishes_free_zero`.
* `DerivedGeometry.SemifreeModule.homologyVanishes_baseChange_of_projective`.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.SemifreeModule

open DGModule

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- A free module on generators of degree zero has the vanishing homology of the algebra. -/
theorem homologyVanishes_free_zero {A : DGAlgCat.{u} k} {ι : Type u} {n : ℤ}
    (h : (unit A).toDGModule.HomologyVanishes n) :
    (free A fun _ : ι => (0 : ℤ)).toDGModule.HomologyVanishes n := by
  classical
  intro (x : ι →₀ A.carrier) hx
  let F := free A fun _ : ι => (0 : ℤ)
  have hd : ∀ (i : ι) (a : A.carrier),
      F.toDGModule.d (Finsupp.single i a) = (Finsupp.single i (A.d a) : ι →₀ A.carrier) := by
    intro i a
    refine (extendD_single _ i a).trans ?_
    change Finsupp.single i (A.d a) + Twist.twist A a • (0 : ι →₀ A.carrier) = _
    rw [smul_zero, add_zero]
  have hdeg : ∀ {m : ℤ} {i : ι} {a : A.carrier}, a ∈ A.deg m →
      (Finsupp.single i a : ι →₀ A.carrier) ∈ F.toDGModule.deg m :=
    fun ha => F.single_mem ha (add_zero _)
  have hxd : ∀ i, A.d (x i) = 0 := fun i => by
    have h₀ : F.toDGModule.d x = (0 : ι →₀ A.carrier) := hx.2
    rw [← x.sum_single, Finsupp.sum] at h₀
    have h₁ : (F.toDGModule.d (∑ j ∈ x.support, Finsupp.single j (x j)) :
        ι →₀ A.carrier) =
        ∑ j ∈ x.support, Finsupp.single j (A.d (x j)) :=
      (map_sum F.toDGModule.d _ _).trans (Finset.sum_congr rfl fun j _ => hd j (x j))
    have h₂ := DFunLike.congr_fun (α := ι) (β := fun _ => A.carrier)
      (show (∑ j ∈ x.support, Finsupp.single j (A.d (x j)) : ι →₀ A.carrier) = 0 from
        h₁.symm.trans h₀) i
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i] at h₂
    · simpa using h₂
    · exact fun j _ hj => Finsupp.single_eq_of_ne (Ne.symm hj)
    · exact fun hi => by simp [Finsupp.notMem_support_iff.1 hi]
  choose b hb hba using fun i => (homologyVanishes_unit_iff n).1 h (x i)
    (sub_zero n ▸ hx.1 i :) (hxd i)
  refine ⟨∑ i ∈ x.support, Finsupp.single i (b i), sum_mem fun i _ => hdeg (hb i), ?_⟩
  refine (map_sum F.toDGModule.d _ _).trans ((Finset.sum_congr rfl fun i _ =>
    (hd i (b i)).trans (congrArg (Finsupp.single i) (hba i))).trans x.sum_single)

/-- **The base change of a discrete projective module along discrete algebras is discrete.** -/
theorem homologyVanishes_baseChange_of_projective (f : A ⟶ B) (hA : ∀ m < 0, A.obj.deg m = ⊥)
    (hA' : ∀ m, 0 < m → (unit A.obj).toDGModule.HomologyVanishes m) {M : SemifreeModule A.obj}
    (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m)
    (hM' : ∀ m, 0 < m → M.toDGModule.HomologyVanishes m)
    [Module.Projective (CommDGAlgCat.zeroHomology A) (M.toDGModule.homology 0)]
    {m : ℤ} (hB : (unit B.obj).toDGModule.HomologyVanishes m) :
    (M.baseChange f.hom).toDGModule.HomologyVanishes m := by
  classical
  let ι : Type u := M.toDGModule.homology 0
  let F := free A.obj fun _ : ι => (0 : ℤ)
  have hgen : ∀ i : ι, (F.gen i).val ∈ F.toDGModule.cycles 0 := fun i =>
    ⟨F.gen_mem i, (F.d_gen i).trans rfl⟩
  let rep : ι → M.toDGModule.cycles 0 := fun c => Quotient.out c
  have hrep : ∀ c : ι, QuotientAddGroup.mk (rep c) = c := fun c => Quotient.out_eq c
  let p : F.toDGModule ⟶ M.toDGModule := F.lift (fun i => (rep i).1) (fun i => (rep i).2.1)
    fun i => (show M.toDGModule.d (rep i).1 = 0 from (rep i).2.2).trans (map_zero _).symm
  have hp : ∀ i, p.toLinearMap (F.gen i).val = (rep i).1 := fun i => F.lift_gen _ _ _ i
  let pH := cycleHomologyMap (homCycleOfHom p)
  have hsurj : Function.Surjective pH := fun c => ⟨QuotientAddGroup.mk ⟨_, hgen c⟩,
    (congrArg QuotientAddGroup.mk (Subtype.ext (hp c))).trans (hrep c)⟩
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property pH LinearMap.id hsurj
  obtain ⟨c, hc⟩ := (homologyZeroMap_bijective hA hM
    (N := F.toDGModule) fun j hj => homologyVanishes_free_zero (hA' j hj)).2 ψ
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hps : p.toLinearMap.toAddMonoidHom.comp s.1 ∈ homCycles M.toDGModule M.toDGModule 0 :=
    comp_mem_homCycles (zero_add 0) (homCycleOfHom p).2 s.2
  have hid : AddMonoidHom.id M.toDGModule.carrier ∈ homCycles M.toDGModule M.toDGModule 0 := by
    refine ⟨⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩, ?_⟩
    show homD _ _ 0 _ = 0
    ext x
    simp
  have hb : AddMonoidHom.id _ - p.toLinearMap.toAddMonoidHom.comp s.1 ∈
      homBoundaries M.toDGModule M.toDGModule 0 := by
    have h₁ : homClass (⟨_, hid⟩ : homCycles M.toDGModule M.toDGModule 0) =
        homClass ⟨_, hps⟩ := by
      refine (homologyZeroMap_bijective hA hM hM').1 (LinearMap.ext fun d => ?_)
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective d
      refine ((LinearMap.congr_fun hψ (QuotientAddGroup.mk x)).symm.trans ?_)
      exact congrArg pH (LinearMap.congr_fun hc (QuotientAddGroup.mk x)).symm
    exact AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 h₁)
  intro (z : M.basis →₀ B.obj.carrier) hz
  let S := homBaseChange (F := M) (G := M) f.hom 0 (p.toLinearMap.toAddMonoidHom.comp s.1)
  let T := homBaseChange (F := M) (G := F) f.hom 0 s.1
  have hT : T ∈ homCycles (M.baseChange f.hom).toDGModule (F.baseChange f.hom).toDGModule 0 :=
    homBaseChange_mem_homCycles f.hom s.2
  have hFB : (F.baseChange f.hom).toDGModule.HomologyVanishes m := by
    rw [show F.baseChange f.hom = free B.obj fun _ : ι => (0 : ℤ) by
      simp [F, free, SemifreeModule.baseChange]]
    exact homologyVanishes_free_zero hB
  obtain ⟨w, hw, hwT⟩ := hFB (x := T z) ⟨(add_zero m).symm ▸ hT.1.1 hz.1, by
    refine (d_apply_of_mem_homCycles hT z).trans ?_
    exact (congrArg T (show (M.baseChange f.hom).toDGModule.d z = 0 from hz.2)).trans
      (map_zero T)⟩
  let P := baseChangeHom (M := F) (N := M) f.hom p
  have hPT : S z = P.toLinearMap (T z) := by
    have hmem : P.toLinearMap.toAddMonoidHom.comp T ∈
        gradedHom (M.baseChange f.hom).toDGModule (M.baseChange f.hom).toDGModule 0 :=
      (comp_mem_homCycles (zero_add 0) (homCycleOfHom P).2 hT).1
    refine DFunLike.congr_fun
      (hom_ext_gen (φ := f.hom) (homBaseChange_mem hps.1) hmem fun i => ?_) z
    refine (homBaseChange_toBaseChange hps.1 _).trans ?_
    refine Eq.trans ?_ (congrArg P.toLinearMap (homBaseChange_toBaseChange s.2.1 _)).symm
    exact (baseChangeHom_toBaseChange f.hom p _).symm
  obtain ⟨H, hH, e⟩ := AddSubgroup.mem_map.1 (homBaseChange_mem_homBoundaries f hb)
  have hB' : homBaseChange (F := M) (G := M) f.hom 0
      (AddMonoidHom.id _ - p.toLinearMap.toAddMonoidHom.comp s.1) = AddMonoidHom.id _ - S := by
    refine hom_ext_gen (φ := f.hom) (homBaseChange_mem (sub_mem hid.1 hps.1))
      (sub_mem (show AddMonoidHom.id (M.baseChange f.hom).toDGModule.carrier ∈
          gradedHom _ _ 0 from
        ⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩) (homBaseChange_mem hps.1))
      fun i => ?_
    refine (homBaseChange_toBaseChange (sub_mem hid.1 hps.1) _).trans ?_
    refine (map_sub (M.toBaseChange f.hom) _ _).trans ?_
    exact congrArg₂ (· - ·) rfl (homBaseChange_toBaseChange hps.1 _).symm
  have hdH : (M.baseChange f.hom).toDGModule.d (H z) = z - S z := by
    have hh := DFunLike.congr_fun (e.trans hB') z
    refine Eq.trans ?_ hh
    refine ((DGModule.homD_apply _ _ _ _ _).trans ?_).symm
    rw [show (M.baseChange f.hom).toDGModule.d z = 0 from hz.2, map_zero, smul_zero, sub_zero]
  have hdw : (M.baseChange f.hom).toDGModule.d (P.toLinearMap w) = S z := by
    rw [hPT, ← hwT]
    exact (P.map_d w).symm
  refine AddSubgroup.mem_map.2 ⟨H z + P.toLinearMap w,
    add_mem (by simpa [add_comm] using hH.1 hz.1) (P.map_mem hw), ?_⟩
  refine (map_add (M.baseChange f.hom).toDGModule.d _ _).trans ?_
  refine (congrArg₂ (· + ·) hdH hdw).trans ?_
  exact sub_add_cancel (G := M.basis →₀ B.obj.carrier) z (S z)

end DerivedGeometry.SemifreeModule

end
