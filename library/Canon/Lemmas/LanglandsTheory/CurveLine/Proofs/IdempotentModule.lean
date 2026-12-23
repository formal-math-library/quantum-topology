import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.InvertibleLocally
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.LanglandsTheory.CurveLine.IdempotentLine
import Canon.Lemmas.LanglandsTheory.CurveLine.ProductClasses

/-!
# Products of classes of degree zero span

If the tensor product of two connective modules over a semifree algebra is isomorphic to a third,
the products of their classes of degree zero span those of the third.

## Main results

* `DerivedGeometry.exists_spanning_product_of_iso`.
* `DerivedGeometry.nonempty_iso_unit_of_idempotent`: an idempotent line is the unit.
-/

universe u

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators
open DerivedGeometry.DGModule (homClass homCycleOfHom homHomology)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **The products of classes of degree zero span**, for an isomorphism out of a tensor product of
connective modules. -/
theorem exists_spanning_product_of_iso {M N P : SemifreeModule R.1.obj}
    (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m)
    (hN : ∀ m < 0, N.toDGModule.HomologyVanishes m)
    (φ : moduleColour R M ⊗ moduleColour R N ≅ moduleColour R P) :
    ∃ μ : M.toDGModule.homology 0 →ₗ[CommDGAlgCat.zeroHomology R.1]
        N.toDGModule.homology 0 →ₗ[CommDGAlgCat.zeroHomology R.1] P.toDGModule.homology 0,
      Submodule.span (CommDGAlgCat.zeroHomology R.1) {z | ∃ x y, μ x y = z} = ⊤ := by
  classical
  let U := (SemifreeModule.unit R.1.obj).shift 0
  let i₀ : U.basis := PUnit.unit
  let T := pairTensor M N
  have hA := IsSemifree.deg_eq_bot R.2
  obtain ⟨G, hG⟩ := exists_chainColourHom_eq ((pairTensorIso M N).hom ≫ φ.hom)
  obtain ⟨Z, hZ⟩ := exists_chainColourHom_eq (φ.inv ≫ (pairTensorIso M N).inv)
  obtain ⟨S, hS, hSk⟩ := exists_chainColourHom_eq_id_of_connective hM
  obtain ⟨S', hS', hSk'⟩ := exists_chainColourHom_eq_id_of_connective hN
  obtain ⟨h, hh, hval⟩ := exists_pairTensor_map S S'
  have hh1 : chainColourHom (R := R) h = 𝟙 _ := by
    have := pairTensorIso_natural₂ S S' h hh
    rw [hS, hS', id_tensorHom_id, Category.comp_id] at this
    exact (cancel_mono (pairTensorIso M N).hom).1 (this.trans (Category.id_comp _).symm)
  obtain ⟨μ, hμ⟩ := exists_homologyZeroProduct G
  refine ⟨μ, eq_top_iff.2 fun c _ => ?_⟩
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨f, hf⟩ := SemifreeModule.exists_hom_unitShift (A := R.1.obj) z.2
  have hone : (h ≫ G).toLinearMap (Z.toLinearMap z.1) - z.1 ∈ P.toDGModule.boundaries 0 := by
    have h1 : chainColourHom (R := R) (f ≫ Z ≫ h ≫ G) = chainColourHom f := by
      simp [chainColourHom_comp, hh1, hZ, hG]
    have h2 := (SemifreeModule.homClass_eq_iff_unitShift (A := R.1.obj) (n := 0)
      (f ≫ Z ≫ h ≫ G) f i₀).1 ((chainColourHom_eq_iff _ _).1 h1)
    rwa [DGModule.comp_apply, DGModule.comp_apply, hf] at h2
  let w : T.basis →₀ R.1.obj.carrier := Z.toLinearMap z.1
  have hw : w ∈ T.degSubgroup 0 := (DGModule.map_mem_cycles Z z.2).1
  -- elements with class in the span
  let Q (v : P.toDGModule.carrier) : Prop := ∃ hv : v ∈ P.toDGModule.cycles 0,
    (QuotientAddGroup.mk (⟨v, hv⟩ : P.toDGModule.cycles 0) : P.toDGModule.homology 0) ∈
      Submodule.span (CommDGAlgCat.zeroHomology R.1) {z | ∃ x y, μ x y = z}
  have hQ0 : Q 0 := ⟨zero_mem _, zero_mem (Submodule.span _ _)⟩
  have hterm : ∀ b ∈ w.support, Q (w b • (h ≫ G).toLinearMap (T.gen b).val) := by
    intro b hb
    have hsum := SemifreeModule.degree_le_of_apply_ne_zero (M := T) hA hw
      (Finsupp.mem_support_iff.1 hb)
    rw [degree_pairTensor] at hsum
    let x : M.toDGModule.Homog := ⟨M.degree (b ⟨0, Finset.mem_univ _⟩),
      S.toLinearMap (M.gen (b ⟨0, Finset.mem_univ _⟩)).val, S.map_mem (M.gen_mem _)⟩
    let y : N.toDGModule.Homog := ⟨N.degree (b ⟨1, Finset.mem_univ _⟩),
      S'.toLinearMap (N.gen (b ⟨1, Finset.mem_univ _⟩)).val, S'.map_mem (N.gen_mem _)⟩
    have hv : (h ≫ G).toLinearMap (T.gen b).val = pairZero G x y :=
      (DGModule.comp_apply h G _).trans
        (congrArg G.toLinearMap (hval b (pairHomog x y) rfl rfl rfl rfl))
    rw [hv]
    rcases lt_or_ge (M.degree (b ⟨0, Finset.mem_univ _⟩)) 0 with hn | hn
    · rw [pairZero_zero_left x y (hSk _ hn _ (M.gen_mem _)), smul_zero]
      exact hQ0
    rcases lt_or_ge (N.degree (b ⟨1, Finset.mem_univ _⟩)) 0 with hn' | hn'
    · rw [pairZero_zero_right x y (hSk' _ hn' _ (N.gen_mem _)), smul_zero]
      exact hQ0
    have hx : M.degree (b ⟨0, Finset.mem_univ _⟩) = 0 := by omega
    have hy : N.degree (b ⟨1, Finset.mem_univ _⟩) = 0 := by omega
    have hxc : x.val ∈ M.toDGModule.cycles 0 :=
      ⟨hx ▸ x.mem, (S.map_d _).symm.trans (hSk (0 - 1) (by decide) _
        (M.toDGModule.d_mem (hx ▸ M.gen_mem _)))⟩
    have hyc : y.val ∈ N.toDGModule.cycles 0 :=
      ⟨hy ▸ y.mem, (S'.map_d _).symm.trans (hSk' (0 - 1) (by decide) _
        (N.toDGModule.d_mem (hy ▸ N.gen_mem _)))⟩
    have hwb : w b ∈ R.1.obj.deg 0 := by
      have h' := hw b
      rwa [degree_pairTensor, hx, hy, add_zero, sub_zero] at h'
    let a : CommDGAlgCat.zeroCycles R.1 := zeroCycleOfMem hwb
    have hxy : pairZero G x y = (cyclesZeroProduct G ⟨_, hxc⟩ ⟨_, hyc⟩).1 :=
      congrArg₂ (pairZero G) (DGModule.Homog.ext hx rfl) (DGModule.Homog.ext hy rfl)
    rw [hxy]
    let v := cyclesZeroProduct G ⟨_, hxc⟩ ⟨_, hyc⟩
    have hav : w b • v.1 ∈ P.toDGModule.cycles 0 :=
      ⟨by simpa using P.toDGModule.smul_mem hwb v.2.1, by
        show P.toDGModule.d _ = 0
        rw [P.toDGModule.d_smul _ hwb, show R.1.obj.d (w b) = 0 from a.2.2,
          show P.toDGModule.d v.1 = 0 from v.2.2]
        simp⟩
    exact ⟨hav, Submodule.smul_mem _ (CommDGAlgCat.toZeroHomology R.1 a)
      (Submodule.subset_span (s := {z | ∃ x y, μ x y = z})
        ⟨_, _, hμ ⟨_, hxc⟩ ⟨_, hyc⟩⟩)⟩
  have hQ : Q ((h ≫ G).toLinearMap (Z.toLinearMap z.1)) := by
    rw [show (h ≫ G).toLinearMap (Z.toLinearMap z.1) = _ from
      (T.apply_eq_extend (h ≫ G) w).trans (Finsupp.linearCombination_apply _ w)]
    refine Finset.sum_induction _ Q ?_ hQ0 hterm
    rintro v v' ⟨p, e⟩ ⟨p', e'⟩
    exact ⟨add_mem p p', Submodule.add_mem _ e e'⟩
  obtain ⟨p, e⟩ := hQ
  convert e using 1
  exact (QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2 hone)).symm

open SemifreeModule in
/-- **A discrete idempotent line is the unit**: over a discrete algebra, a module with homology in
degree zero alone, invertible there, that is its own square is the algebra. -/
theorem nonempty_iso_unit_of_idempotent {M : SemifreeModule R.1.obj}
    (hR : ∀ m, 0 < m → (SemifreeModule.unit R.1.obj).toDGModule.HomologyVanishes m)
    (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m)
    (hM' : ∀ m, 0 < m → M.toDGModule.HomologyVanishes m)
    [Module.Invertible (CommDGAlgCat.zeroHomology R.1) (M.toDGModule.homology 0)]
    (φ : moduleColour R M ⊗ moduleColour R M ≅ moduleColour R M) :
    Nonempty (moduleColour R M ≅ 𝟙_ (HomotopyMod R)) := by
  have hA := IsSemifree.deg_eq_bot R.2
  obtain ⟨μ, hμ⟩ := exists_spanning_product_of_iso hM hM φ
  obtain ⟨c, hc, -⟩ := LanglandsTheory.existsUnique_unit_of_invertible hμ
  have hbij := LanglandsTheory.bijective_smul_unit_of_invertible hμ hc
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  let U := (SemifreeModule.unit R.1.obj).shift 0
  let i₀ : U.basis := PUnit.unit
  have hgen : (U.gen i₀).val ∈ U.toDGModule.cycles 0 :=
    gen_mem_cycles_unitShift (A := R.1.obj) (n := 0) i₀
  let γ : U.toDGModule.homology 0 := QuotientAddGroup.mk ⟨_, hgen⟩
  obtain ⟨f, hf⟩ := exists_hom_unitShift (A := R.1.obj) z.2
  have hU : ∀ m, 0 < m → U.toDGModule.HomologyVanishes m := fun m hm => by
    rw [show U = SemifreeModule.unit R.1.obj from unit_shift_zero _]
    exact hR m hm
  let ψ : M.toDGModule.homology 0 →ₗ[CommDGAlgCat.zeroHomology R.1] U.toDGModule.homology 0 :=
    (LinearMap.toSpanSingleton _ _ γ).comp (LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton (CommDGAlgCat.zeroHomology R.1) (M.toDGModule.homology 0)
        (QuotientAddGroup.mk z)) hbij).symm.toLinearMap
  obtain ⟨c', hc'⟩ := (homologyZeroMap_bijective hA hM hU).2 ψ
  obtain ⟨g₀, rfl⟩ := QuotientAddGroup.mk_surjective c'
  obtain ⟨g, hg⟩ := exists_homCycleOfHom_eq (R := R) (P := M) (Q := U) g₀
  have hψ : DGModule.cycleHomologyMap (homCycleOfHom g) = ψ := by
    rw [hg]
    exact hc'
  have hγ : ψ (QuotientAddGroup.mk z) = γ := by
    refine (congrArg (LinearMap.toSpanSingleton _ _ γ) ?_).trans (one_smul _ γ)
    exact (LinearEquiv.symm_apply_eq _).2
      (one_smul (CommDGAlgCat.zeroHomology R.1)
        (QuotientAddGroup.mk z : M.toDGModule.homology 0)).symm
  refine (nonempty_unitShift_iso_unit R).map fun j => Iso.trans
    ⟨chainColourHom g, chainColourHom f, ?_, ?_⟩ j
  · rw [← chainColourHom_comp, ← chainColourHom_id]
    refine (chainColourHom_eq_iff _ _).2 ((homologyZeroMap_bijective hA hM hM').1
      (LinearMap.ext fun d => ?_))
    obtain ⟨a, rfl⟩ := hbij.2 d
    refine (map_smul _ a _).trans ((congrArg (a • ·) ?_).trans (map_smul _ a _).symm)
    have h := hγ
    rw [← hψ] at h
    obtain ⟨v, hv, hvd⟩ := AddSubgroup.mem_map.1 (AddSubgroup.mem_addSubgroupOf.1
      (QuotientAddGroup.eq_iff_sub_mem.1 h))
    refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2
      ⟨f.toLinearMap v, f.map_mem hv, (f.map_d _).symm.trans ((congrArg f.toLinearMap hvd).trans
        ?_)⟩)
    refine (map_sub f.toLinearMap _ _).trans ?_
    exact congrArg₂ (· - ·) rfl (hf i₀)
  · rw [← chainColourHom_comp, ← chainColourHom_id]
    refine (chainColourHom_eq_iff _ _).2 ((homClass_eq_iff_unitShift (A := R.1.obj) (n := 0)
      _ _ i₀).2 ?_)
    have h := hγ
    rw [← hψ] at h
    rw [DGModule.comp_apply, hf]
    exact AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 h)

end DerivedGeometry

end
