/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.Comodule.Tannaka.CorestrictionEquivalence
import Canon.Lemmas.Hopf.SmallModel
import Canon.Lemmas.LanglandsSatake.Semisimple.Data
import Canon.Lemmas.LanglandsSatake.Semisimple.TensorConstituent
import Canon.Lemmas.SatakeCategory.DualGroup.CategorySemisimple
import Canon.Lemmas.SatakeCategory.DualGroup.DegreeTwo
import Canon.Lemmas.SatakeCategory.DualGroup.HighestWeightTensor
import Canon.Lemmas.SatakeCategory.DualGroup.Recognition
import Canon.Lemmas.SatakeCategory.DualGroup.RootData
import Canon.Lemmas.SatakeCategory.Semisimple

/-!
# Dominance on the semisimple group

Let the comodules of a commutative Hopf algebra be semisimple, the simple ones being given by
highest weights, and let a Lie vector of degree two have a component at each simple root. Then
for a dominant `v` in the monoid of the simple roots the product of some simple comodule `L a`
with `L v` maps to `L a`: the group is reductive with these simple roots, `L v` has the weight
zero, and a highest weight far in the chamber is a constituent of its product with such a
representation.

## Main results

* `LanglandsSatake.wt_zero_ne_bot`: a weight in the monoid of simple roots gives the weight zero.
* `LanglandsSatake.exists_ne_zero_hom_tensorObj`: the constituent, for a triangular frame.
* `LanglandsSatake.exists_ne_zero_tensor_of_highestWeights`: the map onto `L a`.
-/

noncomputable section

universe z w

open CategoryTheory HopfAlgebra RootPairing RootPairing.Base Set

open scoped TensorProduct

namespace LanglandsSatake

attribute [local instance 100] LieRing.ofAssociativeRing

section WeightRep

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type*} [Field k] [CharZero k] {b : P.Base} {V : Type*} [AddCommGroup V] [Module k V]

/-- A simple coroot is positive only on the sums of simple roots that contain its root. -/
theorem mem_of_pos_coroot'_rootSum [Finite ι] {i : b.support} {w : List b.support}
    (h : 0 < P.coroot' i (b.rootSum w)) : i ∈ w := by
  induction w with
  | nil => simp at h
  | cons j w ih =>
    by_cases hij : i = j
    · exact hij ▸ List.mem_cons_self
    · refine List.mem_cons_of_mem _ (ih ?_)
      rw [rootSum_cons, map_add, P.root_coroot'_eq_pairing] at h
      have h2 := b.pairingIn_le_zero_of_ne (i := (j : ι)) (j := (i : ι))
        (fun hji => hij (Subtype.ext hji.symm)) j.2 i.2
      have h3 : P.pairingIn ℤ j i = P.pairing j i := P.algebraMap_pairingIn ℤ j i
      omega

/-- **A finite-dimensional representation with a weight in the monoid of simple roots has the
weight zero.** -/
theorem wt_zero_ne_bot [Fintype ι] [P.IsReduced] [FiniteDimensional k V] (ρ : WeightRep k b V)
    {μ : X} (hμ : μ ∈ AddSubmonoid.closure (P.root '' b.support)) (h : ρ.wt μ ≠ ⊥) :
    ρ.wt 0 ≠ ⊥ := by
  classical
  obtain ⟨w, rfl⟩ : ∃ w : List b.support, b.rootSum w = μ := by
    clear h
    induction hμ using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨[⟨j, hj⟩], by simp⟩
    | zero => exact ⟨[], by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u ++ v, b.rootSum_append u v⟩
  clear hμ
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hw : w = []
    · simpa [hw] using h
    obtain ⟨i, hi⟩ := b.exists_pos_coroot'_rootSum hw
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hi.le
    have hfx : ρ.f i x ≠ 0 := fun hf => by
      obtain ⟨p, hp⟩ := ρ.exists_e_pow_eq_zero i x
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact hx0 (ρ.eq_zero_of_f_pow_apply i hx hp hm
        (by rw [pow_succ, Module.End.mul_apply, hf, map_zero]))
    have hperm : b.rootSum w = P.root i + b.rootSum (w.erase i) := by
      rw [← rootSum_cons]
      exact ((List.perm_cons_erase (mem_of_pos_coroot'_rootSum hi)).map _).sum_eq
    have hlen := List.length_erase_of_mem (mem_of_pos_coroot'_rootSum hi)
    have hpos := List.length_pos_of_ne_nil hw
    refine ih _ (by omega) (w.erase i) ?_ rfl
    refine (Submodule.ne_bot_iff _).2 ⟨ρ.f i x, ?_, hfx⟩
    have := ρ.f_mem i _ x hx
    rwa [hperm, add_sub_cancel_left] at this

end WeightRep

variable {k : Type w} [Field k] [CharZero k] [IsAlgClosed k] {X : Type w} [AddCommGroup X]
  [Module.Free ℤ X] {ι Y : Type w} [AddCommGroup Y] [Fintype ι] {R : RootDatum ι X Y}
  [R.IsReduced] {b : R.Base}

/-- **For a group with a triangular frame, a simple comodule far in the chamber is a constituent
of its product with a comodule with a weight in the monoid of simple roots.** -/
theorem exists_ne_zero_hom_tensorObj {H : Type z} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {φ : H →ₐc[k] AddMonoidAlgebra k X} (G : TriangularFrame φ b) {L : X → FDComod k H}
    (hsimple : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → Simple (L μ))
    (htop : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → FDComod.weightSpace φ (L μ) μ ≠ ⊥)
    (hle : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → ∀ χ,
      FDComod.weightSpace φ (L μ) χ ≠ ⊥ → μ - χ ∈ AddSubmonoid.closure (R.root '' b.support))
    {M : FDComod k H} {v : X} (hv : v ∈ AddSubmonoid.closure (R.root '' b.support))
    (hMv : FDComod.weightSpace φ M v ≠ ⊥) :
    ∃ a, (∀ i : b.support, 0 ≤ R.coroot' i a) ∧
      ∃ g : L a ⟶ FDComod.tensorObj (L a) M, g ≠ 0 := by
  classical
  obtain ⟨a, ha, hex⟩ := exists_forall_exists_hom_tensor.{w, w, w, w, w, w} (G.weightRep M)
    (wt_zero_ne_bot (G.weightRep M) hv hMv) 0
  have ha' : ∀ i : b.support, 0 ≤ R.coroot' i a := fun i => (ha i i.2).2
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (htop a ha')
  have hC : ∀ y ∈ AddSubmonoid.closure (R.root '' b.support),
      -y ∈ AddSubmonoid.closure (R.root '' b.support) → y = 0 := by
    have hl : LinearIndependent ℤ fun i : b.support => R.root i := b.linearIndepOn_root
    rw [image_eq_range]
    exact fun y hy hy' => SatakeCategory.eq_zero_of_mem_closure_of_neg_mem hl hy hy'
  have hsing : (G.weightRep (L a)).IsSingular a x := by
    refine ⟨hx, fun i => by_contra fun h0 => ?_⟩
    have h := hle a ha' (a + R.root i)
      ((Submodule.ne_bot_iff _).2 ⟨_, (G.weightRep (L a)).e_mem i a x hx, h0⟩)
    rw [sub_add_cancel_left] at h
    exact R.ne_zero i (hC _ (AddSubmonoid.subset_closure (mem_image_of_mem _ i.2)) h)
  have := hsimple a ha'
  obtain ⟨g, hg, hg0⟩ := hex (L a) (G.weightRep (L a))
    (TriangularFrame.simple_iff_isSimple.1 inferInstance) x hsing hx0
  have hop : ∀ ξ : PointDerivation k H, ∀ y, (FDComod.tensorObj (L a) M).lieAction ξ y =
      (((L a).lieAction ξ).rTensor M + (M.lieAction ξ).lTensor (L a)) y := fun ξ y =>
    LinearMap.congr_fun (FDComod.lieAction_tensorObj (L a) M ξ) y
  have hmem : g ∈ FDComod.homSubmodule (L a) (FDComod.tensorObj (L a) M) := by
    refine (TriangularFrame.mem_homSubmodule_iff (F := G)).2
      ⟨fun μ y hy => ?_, fun i y => ?_, fun i y => ?_⟩
    · refine WeightRep.tensorWt_induction (G.weightRep (L a)) (G.weightRep M)
        (p := fun t => t ∈ FDComod.weightSpace φ (FDComod.tensorObj (L a) M) μ) (zero_mem _)
        (fun _ _ => add_mem) ?_ (hg.wt_mem μ y hy)
      intro ν ν' hν p hp q hq
      rw [← hν]
      exact SatakeCategory.tmul_mem_weightSpace φ hp hq
    · exact (hg.map_e i y).trans (hop (G.e i) (g y)).symm
    · exact (hg.map_f i y).trans (hop (G.f i) (g y)).symm
  exact ⟨a, ha', FDComod.ofHom g hmem,
    fun h => hg0 (congrArg FDComod.Hom.toLinearMap h)⟩

omit [Fintype ι] [R.IsReduced] in
/-- **Dominance.** With semisimple comodules, simple ones of the highest weights in the dominant
cone and a Lie vector of degree two with a component at each root, some product `L a ⊗ L v` maps
to `L a` when `v` is dominant and in the monoid of the roots. -/
theorem exists_ne_zero_tensor_of_highestWeights {H : Type z} [CommRing H] [HopfAlgebra k H]
    [Module.Finite ℤ X] {I : Type w} [Fintype I] (S : WeightSystem I X)
    (φ : H →ₐc[k] AddMonoidAlgebra k X) (hss : ∀ M : FDComod k H, FDComod.IsActSemisimple M)
    (L : X → FDComod k H) (hsimple : ∀ μ ∈ S.dominant, Simple (L μ))
    (hall : ∀ Z : FDComod k H, Simple Z → ∃ μ ∈ S.dominant, Nonempty (Z ≅ L μ))
    (htop : ∀ μ ∈ S.dominant, FDComod.weightSpace φ (L μ) μ ≠ ⊥)
    (hle : ∀ μ ∈ S.dominant, ∀ χ, FDComod.weightSpace φ (L μ) χ ≠ ⊥ → μ - χ ∈ S.cone)
    (l : H →ₗ[k] k) (hl : ∀ x y, l (x * y) =
      l x * Coalgebra.counit (R := k) y + Coalgebra.counit (R := k) x * l y)
    (deg : X →+ ℤ) (hdeg : ∀ i, deg (S.root i) = 2)
    (hldeg : ∀ (M : FDComod k H) (χ : X), ∀ v ∈ FDComod.weightSpace φ M χ,
      FDComod.act l M v ∈ ⨆ (ψ : X) (_ : deg ψ = deg χ + 2), FDComod.weightSpace φ M ψ)
    (hcomp : ∀ i, ∃ (M : FDComod k H) (a : X) (v : M), v ∈ FDComod.weightSpace φ M a ∧
      FDComod.act (FDComod.weightFunctional φ (a + S.root i)) M (FDComod.act l M v) ≠ 0)
    {v : X} (hv : v ∈ S.dominant) (hvc : v ∈ S.cone) :
    ∃ a ∈ S.dominant, ∃ f : FDComod.tensorObj (L a) (L v) ⟶ L a, f ≠ 0 := by
  classical
  have hC : ∀ x ∈ S.cone, -x ∈ S.cone → x = 0 := fun x hx hx' =>
    SatakeCategory.eq_zero_of_mem_closure_of_neg_mem S.linearIndependent_root hx hx'
  -- finite type, and a model in the universe of the field
  have hzero := SatakeCategory.coeffSpan_top_zero_le φ hC (D := S.dominant) htop hle hall
  have hadd := fun μ ν hμ hν => SatakeCategory.exists_injective_hom_tensorObj φ hC
    (D := S.dominant) htop hle hall hss (μ := μ) (ν := ν) hμ hν
  have hft : Algebra.FiniteType k H :=
    SatakeCategory.finiteType_of_highestWeights (c := S.form) hss hall hzero hadd
  obtain ⟨A, _, _, ⟨u⟩⟩ := exists_small_model k H
  let f : H →ₗc[k] A := (u.symm : H →ₐc[k] A).toCoalgHom
  have hf : Function.Bijective f := u.symm.bijective
  let φA : A →ₐc[k] AddMonoidAlgebra k X := φ.comp (u : A →ₐc[k] H)
  let K := FDComod.corestrict f
  have : K.IsEquivalence := FDComod.isEquivalence_corestrict f hf
  let LA : X → FDComod k A := fun μ => K.obj (L μ)
  have hwA : ∀ (M : FDComod k H) (a : X),
      FDComod.weightSpace φA (K.obj M) a = FDComod.weightSpace φ M a := fun M a =>
    SetLike.ext fun x => by
      refine Iff.trans FDComod.mem_weightSpace (Iff.trans ?_ FDComod.mem_weightSpace.symm)
      change φA.toCoalgHom.toLinearMap.lTensor M (f.toLinearMap.lTensor M (M.coact x)) = _ ↔ _
      rw [← LinearMap.lTensor_comp_apply,
        show φA.toCoalgHom.toLinearMap ∘ₗ f.toLinearMap = φ.toCoalgHom.toLinearMap from
          LinearMap.ext fun a => congrArg φ (u.apply_symm_apply a)]
      rfl
  have hssA : ∀ M : FDComod k A, FDComod.IsActSemisimple M := fun M => by
    let e := K.objObjPreimageIso M
    exact (FDComod.isActSemisimple_corestrictObj f hf (hss _)).of_surjective e.hom
      ((FDComod.isIso_iff_bijective_toLinearMap e.hom).1 inferInstance)
  have hsimpleA : ∀ μ, (∀ i, 0 ≤ S.form i μ) → Simple (LA μ) := fun μ hμ => by
    have := hsimple μ hμ
    exact FDComod.simple_corestrictObj f hf (L μ)
  have hallA : ∀ Z : FDComod k A, Simple Z →
      ∃ μ, (∀ i, 0 ≤ S.form i μ) ∧ Nonempty (Z ≅ LA μ) := fun Z hZ => by
    let e := K.objObjPreimageIso Z
    have : Simple (K.obj (K.objPreimage Z)) := Simple.of_iso e
    have := (CategoryTheory.simple_obj_iff K _).1 this
    obtain ⟨μ, hμ, ⟨e'⟩⟩ := hall (K.objPreimage Z) this
    exact ⟨μ, hμ, ⟨e.symm ≪≫ K.mapIso e'⟩⟩
  have htopA : ∀ μ, (∀ i, 0 ≤ S.form i μ) → FDComod.weightSpace φA (LA μ) μ ≠ ⊥ :=
    fun μ hμ => by
      rw [hwA]
      exact htop μ hμ
  have hleA : ∀ μ, (∀ i, 0 ≤ S.form i μ) → ∀ χ, FDComod.weightSpace φA (LA μ) χ ≠ ⊥ →
      μ - χ ∈ AddSubmonoid.closure (range S.root) := fun μ hμ χ h =>
    hle μ hμ χ (by rwa [hwA] at h)
  have hzeroA : FDComod.coeffSpan (LA 0) ≤ Submodule.span k {1} :=
    SatakeCategory.coeffSpan_top_zero_le φA hC (D := S.dominant) htopA hleA hallA
  have haddA := fun μ ν hμ hν => SatakeCategory.exists_injective_hom_tensorObj φA hC
    (D := S.dominant) htopA hleA hallA hssA (μ := μ) (ν := ν) hμ hν
  have : Algebra.FiniteType k A :=
    SatakeCategory.finiteType_of_highestWeights (c := S.form) hssA hallA hzeroA haddA
  have : ConnectedSpace (PrimeSpectrum A) :=
    SatakeCategory.connectedSpace_of_highestWeights φA hssA hallA hzeroA htopA
  obtain ⟨hred, hsurj, hmax⟩ :=
    SatakeCategory.isReductive_and_minimal_isTorus_of_highestWeights φA
      S.linearIndependent_root S.linearIndependent_form hssA hsimpleA hallA htopA hleA
  obtain ⟨ι₁, _, R₁, -, _, ⟨F₁⟩⟩ := hred.exists_rootDecomposition hsurj
    fun ξ hξ => IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero hsurj hmax hred hξ
  have := Fintype.ofFinite ι₁
  -- the Lie vector and its components at the roots
  let ξ : PointDerivation k A := PointDerivation.mk
    (l ∘ₗ (u : A →ₐc[k] H).toCoalgHom.toLinearMap) fun x y => by
      change l (u (x * y)) = _
      rw [map_mul]
      refine ((hl (u x) (u y)).trans (add_comm _ _)).trans ?_
      rw [CoalgHomClass.counit_comp_apply u x, CoalgHomClass.counit_comp_apply u y]
      rfl
  have hξact : ∀ (M : FDComod k H) (x : M),
      (K.obj M).lieAction ξ x = FDComod.act l M x := fun M x => by
    rw [FDComod.lieAction_apply]
    change FDComod.act _ (FDComod.corestrictObj f M) x = _
    rw [FDComod.act_corestrictObj]
    exact congrArg (fun ψ => FDComod.act ψ M x)
      (LinearMap.ext fun a => congrArg l (u.apply_symm_apply a))
  have hξdeg : ∀ (M : FDComod k A) (χ : X), ∀ x ∈ FDComod.weightSpace φA M χ,
      M.lieAction ξ x ∈ ⨆ (ψ : X) (_ : deg ψ = deg χ + 2), FDComod.weightSpace φA M ψ := by
    intro M χ x hx
    let g := K.objObjPreimageIso M
    let T := FDComod.Hom.toLinearMap g.hom
    obtain ⟨x₀, rfl⟩ := ((FDComod.isIso_iff_bijective_toLinearMap g.hom).1 inferInstance).2 x
    have hx₀ : x₀ ∈ FDComod.weightSpace φ (K.objPreimage M) χ := by
      have h := SatakeCategory.map_mem_weightSpace φA g.inv hx
      have hid := congrArg (fun q => FDComod.Hom.toLinearMap q x₀) g.hom_inv_id
      simp only [FDComod.toLinearMap_comp, FDComod.toLinearMap_id, LinearMap.comp_apply,
        LinearMap.id_apply] at hid
      rw [hid, hwA] at h
      exact h
    have hcomm : M.lieAction ξ (T x₀) = T ((K.obj (K.objPreimage M)).lieAction ξ x₀) :=
      (FDComod.lieAction_comm_of_mem_homSubmodule _ _ g.hom.2 ξ x₀).symm
    refine (congrArg (· ∈ _) (hcomm.trans (congrArg T (hξact _ x₀)))).mpr ?_
    have hle' : (⨆ (ψ : X) (_ : deg ψ = deg χ + 2),
        FDComod.weightSpace φ (K.objPreimage M) ψ) ≤ Submodule.comap T
          (⨆ (ψ : X) (_ : deg ψ = deg χ + 2), FDComod.weightSpace φA M ψ) :=
      iSup₂_le fun c hc y hy => by
        refine Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc ?_)
        refine SatakeCategory.map_mem_weightSpace φA g.hom ?_
        rw [hwA]
        exact hy
    exact hle' (hldeg _ χ x₀ hx₀)
  obtain ⟨e₁, he0, he, -⟩ := SatakeCategory.exists_simple_components φA F₁
    S.linearIndependent_root S.linearIndependent_form htopA hleA ξ deg hdeg hξdeg fun i => by
      obtain ⟨M, a, x, hx, hne⟩ := hcomp i
      refine ⟨K.obj M, a, x, by rw [hwA]; exact hx, ?_⟩
      rw [hξact]
      change FDComod.act _ (FDComod.corestrictObj f M) _ ≠ 0
      rw [FDComod.act_corestrictObj]
      rwa [show FDComod.weightFunctional φA (a + S.root i) ∘ₗ f.toLinearMap =
          FDComod.weightFunctional φ (a + S.root i) from LinearMap.ext fun c =>
            congrArg (fun t => (AddMonoidAlgebra.coeffLinearEquiv k (φ t)) (a + S.root i))
              (u.apply_symm_apply c)]
  -- the root datum and the constituent
  obtain ⟨b₁, -, e, heroot, heform⟩ := SatakeCategory.exists_base_equiv F₁
    S.linearIndependent_root S.linearIndependent_form S.form_root_self S.form_root_nonpos
    htopA hleA hsimpleA hallA fun i => ⟨e₁ i, he0 i, fun l => he i l⟩
  obtain ⟨G, -⟩ := F₁.exists_triangularFrame b₁ (fun i => F₁.rootVec i)
    (fun i l => F₁.lie_torus l i) fun i => F₁.rootVec_ne_zero i
  have hdom : ∀ μ, (∀ i : b₁.support, 0 ≤ R₁.coroot' i μ) ↔ μ ∈ S.dominant := fun μ =>
    ⟨fun h i => heform i ▸ h (e i), fun h j => by
      rw [← e.apply_symm_apply j, heform]; exact h (e.symm j)⟩
  have hcone : AddSubmonoid.closure (R₁.root '' b₁.support) = S.cone := by
    rw [WeightSystem.cone]
    congr 1
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨e.symm ⟨j, hj⟩, by rw [← heroot, e.apply_symm_apply]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i, (e i).2, heroot i⟩
  obtain ⟨a, ha, g, hg⟩ := exists_ne_zero_hom_tensorObj G (L := LA)
    (fun μ hμ => hsimpleA μ ((hdom μ).1 hμ)) (fun μ hμ => htopA μ ((hdom μ).1 hμ))
    (fun μ hμ χ h => by rw [hcone]; exact hleA μ ((hdom μ).1 hμ) χ h)
    (M := LA v) (hcone ▸ hvc) (htopA v hv)
  -- back to `H`, and split
  have := hsimple a ((hdom a).1 ha)
  let κ : FDComod.tensorObj (LA a) (LA v) ≅ K.obj (FDComod.tensorObj (L a) (L v)) :=
    FDComod.corestrictμIso (u.symm : H →ₐc[k] A) (L a) (L v)
  let g' : L a ⟶ FDComod.tensorObj (L a) (L v) := K.preimage (g ≫ κ.hom)
  have hg' : g' ≠ 0 := fun h => hg (by
    rw [← cancel_mono κ.hom, Limits.zero_comp, ← K.map_preimage (g ≫ κ.hom)]
    change K.map g' = 0
    rw [h, K.map_zero])
  have : Mono g' := mono_of_nonzero_from_simple hg'
  obtain ⟨r, hr⟩ := SatakeCategory.exists_retraction_of_isActSemisimple (hss _) g'
  refine ⟨a, (hdom a).1 ha, r, fun h => ?_⟩
  rw [h, Limits.comp_zero] at hr
  exact id_nonzero (L a) hr.symm

end LanglandsSatake

end
