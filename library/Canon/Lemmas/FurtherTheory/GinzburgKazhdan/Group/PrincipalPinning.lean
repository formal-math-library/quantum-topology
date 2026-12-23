/-
A principal triple of a connected semisimple group is that of a pinning.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.MaximalTorus
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.Reductive
import Canon.Lemmas.LanglandsSpectral.LS.JacobsonMorozovTriple
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer
import Mathlib.Algebra.Lie.Rank

/-!
# Principal triples and pinnings

Let `(e, h, f)` be an `sl₂`-triple in the Lie algebra of a connected semisimple group with `e`
regular.  The neutral element `h` lies in the Lie algebra of a maximal torus, no root takes the
value zero or one on it, and for the roots that are positive on `h` the simple ones take the value
two.  So `h` is the sum of the positive coroots and `e` is the sum of the vectors of a pinning.

## Main results

* `HopfAlgebra.exists_pinning_of_isSl2Triple`: the pinning.
-/

noncomputable section

open Module LieModule RootPairing SatakeTheory

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Sl2

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup M]
  [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M] {h e f : L}

/-- The kernel of the raising operator of an `sl₂`-triple has at least the dimension of the
eigenspaces zero and one of the neutral element. -/
theorem finrank_eigenspace_zero_add_one_le (t : IsSl2Triple h e f) :
    finrank K ((toEnd K L M h).eigenspace 0) + finrank K ((toEnd K L M h).eigenspace 1) ≤
      finrank K (LinearMap.ker (toEnd K L M e)) := by
  set E := toEnd K L M e
  let W : ℕ → Submodule K M := fun m ↦ (toEnd K L M h).eigenspace (m : K)
  have hW : iSupIndep W := (toEnd K L M h).eigenspaces_iSupIndep.comp Nat.cast_injective
  have hmap : (⨆ m, W m).map E ≤ ⨆ m, W (m + 2) := by
    rw [Submodule.map_iSup]
    refine iSup_mono fun m ↦ Submodule.map_le_iff_le_comap.2 fun x hx ↦ ?_
    show ⁅e, x⁆ ∈ (toEnd K L M h).eigenspace ((m + 2 : ℕ) : K)
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact Sl2.lie_e_mem_eigenspace t hx
  have hsplit : ⨆ m, W m = W 0 ⊔ (W 1 ⊔ ⨆ m, W (m + 2)) := by
    rw [← sup_iSup_nat_succ, ← sup_iSup_nat_succ (u := fun m ↦ W (m + 1))]
  have h1 := LinearMap.finrank_range_add_finrank_ker (E.domRestrict (⨆ m, W m))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 := Submodule.finrank_mono hmap
  have h3 : finrank K (Submodule.comap (⨆ m, W m).subtype (LinearMap.ker E)) ≤
      finrank K (LinearMap.ker E) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
    exact Submodule.finrank_mono inf_le_right
  have hne : ∀ {a b : ℕ}, a ≠ b → W a ≤ ⨆ (j) (_ : j ≠ b), W j := fun {a b} hab ↦
    le_iSup₂_of_le a hab le_rfl
  have hd0 : Disjoint (W 0) (W 1 ⊔ ⨆ m, W (m + 2)) :=
    (hW 0).mono_right (sup_le (hne one_ne_zero) (iSup_le fun m ↦ hne (by omega)))
  have hd1 : Disjoint (W 1) (⨆ m, W (m + 2)) :=
    (hW 1).mono_right (iSup_le fun m ↦ hne (by omega))
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (W 0) (W 1 ⊔ ⨆ m, W (m + 2))
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq (W 1) (⨆ m, W (m + 2))
  rw [hd0.eq_bot, finrank_bot, add_zero, ← hsplit] at h4
  rw [hd1.eq_bot, finrank_bot, add_zero] at h5
  have e0 : W 0 = (toEnd K L M h).eigenspace 0 := by simp [W]
  have e1 : W 1 = (toEnd K L M h).eigenspace 1 := by simp [W]
  rw [← e0, ← e1]
  omega

end Sl2

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H]

section Torus

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι : Type*} {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} (F : RootDecomposition φ R)

include F

omit [IsAlgClosed k] in
/-- The eigenvectors of a vector of the torus with a non-zero eigenvalue are combinations of the
root vectors on whose roots it takes that value. -/
theorem RootDecomposition.mem_rootSpan_of_lie_torusLie [Finite ι] {l : X →+ k} {a : k}
    (ha : a ≠ 0) {ξ : PointDerivation k H} (hξ : ⁅torusLie φ l, ξ⁆ = a • ξ) :
    ξ ∈ F.rootSpan {i | l (R.root i) = a} := by
  have := Fintype.ofFinite ι
  obtain ⟨m, c, rfl⟩ := F.exists_eq_add_sum ξ
  have h0 : torusLie φ (-(a • m)) + ∑ i, ((l (R.root i) - a) * c i) • F.rootVec i = 0 := by
    rw [lie_add, lie_torusLie_torusLie, zero_add, lie_sum, smul_add, Finset.smul_sum,
      ← sub_eq_zero] at hξ
    rw [← hξ, ← torusLieHom_apply, map_neg, map_smul, torusLieHom_apply, neg_add_eq_sub,
      sub_add_eq_sub_sub_swap, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lie_smul, F.lie_torus, sub_mul, sub_smul, mul_comm, mul_smul, mul_smul]
  obtain ⟨hm, hc⟩ := F.eq_zero_of_torusLie_add_sum_eq_zero h0
  have hm' : torusLie φ m = 0 := by
    rw [← torusLieHom_apply, map_neg, map_smul, neg_eq_zero, torusLieHom_apply] at hm
    exact (smul_eq_zero.1 hm).resolve_left ha
  rw [hm', zero_add]
  refine sum_mem fun i _ ↦ ?_
  rcases mul_eq_zero.1 (congrFun hc i) with h | h
  · exact Submodule.smul_mem _ _ (F.rootVec_mem_rootSpan (sub_eq_zero.1 h))
  · rw [h, zero_smul]
    exact zero_mem _

omit [Module.Free ℤ X] in
/-- The rank of the Lie algebra is at most the dimension of the torus. -/
theorem RootDecomposition.rank_le [Algebra.FiniteType k H] [Finite ι] :
    LieAlgebra.rank k (PointDerivation k H) ≤ finrank k (LinearMap.range (torusLieHom φ)) := by
  have hF := F.isRootSpanned
  obtain ⟨⟨_, x, rfl⟩, hx⟩ := hF.exists_regular
  refine (LieAlgebra.rank_le_finrank_engel k (PointDerivation.map φ x)).trans
    (Submodule.finrank_mono fun y hy ↦ ?_)
  rw [range_torusLieHom]
  have hss : (LieAlgebra.ad k (PointDerivation k H) (PointDerivation.map φ x)).IsSemisimple := by
    have h := (adjointComodule k H).isSemisimple_lieAction_map φ x
    rwa [show FDComod.lieAction (adjointComodule k H) (PointDerivation.map φ x) =
      LieAlgebra.ad k (PointDerivation k H) (PointDerivation.map φ x) from
      LinearMap.ext fun η ↦ lieAction_adjointComodule _ η] at h
  have hy' : y ∈ (LieAlgebra.ad k _ (PointDerivation.map φ x)).maxGenEigenspace 0 := hy
  rw [hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff,
    zero_smul] at hy'
  exact hF.mem_of_lie_eq_zero hx hy'

open Classical in
/-- Non-zero vectors of the simple roots of a base are those of a pinning. -/
theorem RootDecomposition.exists_pinning [Module.Finite ℤ X] [Algebra.FiniteType k H] [Finite ι]
    [R.IsReduced]
    (hT : Minimal (IsOppositeBorelPair.IsTorus k)
      (RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X)))
    (b : R.Base) (v : b.support → PointDerivation k H)
    (hv : ∀ i : b.support, ∀ l : X →+ k, ⁅torusLie φ l, v i⁆ = l (R.root i) • v i)
    (hv0 : ∀ i, v i ≠ 0) :
    ∃ P : Pinning k H X, P.torus = φ ∧ P.HasBasedRootDatum R b ∧
      ∀ i : b.support, P.rootVector (R.root i) = v i := by
  let B := F.toBorelTorus hT b
  have hB : B.HasBasedRootDatum R b :=
    (show RootDecomposition B.torus R from F).hasBasedRootDatum rfl
  refine ⟨{ B with
    rootVector := fun α ↦ if h : ∃ i : b.support, R.root i = α then v h.choose else 0
    rootVector_mem := fun α ↦ ?_
    rootVector_ne_zero_iff := fun α ↦ ?_ }, rfl, ⟨hB.1, hB.2, hB.3⟩, fun i ↦ ?_⟩
  · split_ifs with h
    · refine B.mem_weightSpace_iff_forall_lie.2 fun l ↦ (hv _ l).trans ?_
      rw [h.choose_spec]
    · exact zero_mem _
  · rw [← hB.image_support]
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_contra hα
      refine h (dif_neg ?_)
      rintro ⟨i, rfl⟩
      exact hα ⟨i, i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rw [dif_pos ⟨⟨i, hi⟩, rfl⟩]
      exact hv0 _
  · have h : ∃ j : b.support, R.root j = R.root i := ⟨i, rfl⟩
    exact (dif_pos h).trans (congrArg v (Subtype.ext (R.root.injective h.choose_spec)))

end Torus

variable [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.HasTrivialRadical k (PointDerivation k H)]

/-- A principal triple of a connected semisimple group is that of a pinning. -/
theorem exists_pinning_of_isSl2Triple {e h f : PointDerivation k H} (t : IsSl2Triple h e f)
    (he : finrank k (LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) e)) =
      LieAlgebra.rank k (PointDerivation k H)) :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
      (P : Pinning k H X) (ι : Type u) (_ : Fintype ι) (R : RootDatum ι X (Module.Dual ℤ X))
      (b : R.Base), R.IsReduced ∧ P.HasBasedRootDatum R b ∧
        torusLie P.torus (twoRhoCheckMap k b) = h ∧ P.principalNilpotent = e := by
  have hH : IsReductive k H := isReductive_of_isSemisimple
  have hef : ⁅e, f⁆ = h := t.lie_e_f
  have hhe : ⁅h, e⁆ = (2 : k) • e := t.lie_h_e_smul k
  have hnil : IsNilpotent (LieAlgebra.ad k (PointDerivation k H) e) :=
    isNilpotent_of_lie_eq_smul (k := k) (H := LieAlgebra.ad k (PointDerivation k H) h)
      (c := 2) two_ne_zero (by rw [← map_smul, ← hhe, LieHom.map_lie, Ring.lie_def])
  have hss : (LieAlgebra.ad k (PointDerivation k H) h).IsSemisimple := by
    rw [← hef]
    exact LanglandsSpectral.isSemisimple_ad_lie (by rw [hef, hhe])
      (by rw [hef, t.lie_lie_smul_f k]) hnil
  have htoral : PointDerivation.IsToral (Submodule.span k {h}) := by
    refine ⟨fun ξ hξ η hη ↦ ?_, fun ξ hξ ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hξ
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hη
      rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hξ
      exact semisimplePart_eq_of_isSemisimple_ad
        (by rw [map_smul]; exact Module.End.IsSemisimple_smul a hss)
  obtain ⟨X, _, _, _, φ, hφ, hmax, hle⟩ := htoral.exists_minimal_isTorus_ker
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition hφ fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax hξ
  have := Fintype.ofFinite ι
  obtain ⟨l, rfl⟩ : ∃ l, torusLie φ l = h := by
    rw [← range_torusLieHom] at hle
    exact hle (Submodule.mem_span_singleton_self h)
  have hint : ∀ i, ∃ n : ℤ, l (R.root i) = n := fun i ↦
    t.exists_int_of_lie_h (F.rootVec_ne_zero i) (F.lie_torus l i)
  choose n hn using hint
  -- no root takes the value zero or one
  let W : k → Submodule k (PointDerivation k H) :=
    fun a ↦ (toEnd k (PointDerivation k H) (PointDerivation k H) (torusLie φ l)).eigenspace a
  have hTW : LinearMap.range (torusLieHom φ) ≤ W 0 := by
    rintro _ ⟨m, rfl⟩
    exact Module.End.mem_eigenspace_iff.2 (by
      rw [toEnd_apply_apply, torusLieHom_apply, lie_torusLie_torusLie, zero_smul])
  have hdim : finrank k (W 0) + finrank k (W 1) ≤ finrank k (LinearMap.range (torusLieHom φ)) :=
    (finrank_eigenspace_zero_add_one_le t).trans (he.le.trans F.rank_le)
  have hWT : W 0 = LinearMap.range (torusLieHom φ) :=
    (Submodule.eq_of_le_of_finrank_le hTW ((Nat.le_add_right _ _).trans hdim)).symm
  have hW1 : W 1 = ⊥ := by
    have := Submodule.finrank_mono hTW
    exact Submodule.finrank_eq_zero.1 (by omega)
  have hn0 : ∀ i, n i ≠ 0 := fun i hi ↦ by
    have h1 : F.rootVec i ∈ F.torusRootSpan ∅ := by
      refine Submodule.mem_sup_left (hWT ▸ Module.End.mem_eigenspace_iff.2 ?_)
      rw [toEnd_apply_apply, F.lie_torus, hn, hi, Int.cast_zero]
    exact F.rootVec_mem_torusRootSpan_iff.1 h1
  have hn1 : ∀ i, n i ≠ 1 := fun i hi ↦ by
    have h1 : F.rootVec i ∈ W 1 := Module.End.mem_eigenspace_iff.2 (by
      rw [toEnd_apply_apply, F.lie_torus, hn, hi, Int.cast_one])
    rw [hW1, Submodule.mem_bot] at h1
    exact F.rootVec_ne_zero i h1
  -- the base of the roots that are positive on the neutral element
  have hnadd : ∀ {i j m}, R.root m = R.root i + R.root j → n m = n i + n j := fun {i j m} h ↦ by
    have := congrArg l h
    rw [map_add, hn, hn, hn] at this
    exact_mod_cast this
  have hnneg : ∀ i, n (R.reflectionPerm i i) = -n i := fun i ↦ by
    have := hn (R.reflectionPerm i i)
    rw [R.root_reflectionPerm, R.reflection_apply_self, map_neg, hn] at this
    exact_mod_cast this.symm
  obtain ⟨b, hb⟩ := exists_base_isPos_iff (P := R) (S := {i | 0 < n i})
    (fun i hi j hj m h ↦ by
      have := hnadd h
      simp only [Set.mem_ofPred_eq] at hi hj ⊢
      omega)
    (fun i ↦ by
      have := hn0 i
      simp only [Set.mem_ofPred_eq, hnneg]
      omega)
  have heig : ∀ {a : k} {ξ : PointDerivation k H}, ⁅torusLie φ l, ξ⁆ = a • ξ → ∀ m : ℤ, 0 < m →
      a = m → ξ ∈ F.heightSpan b 1 := fun {a ξ} hξ m hm ham ↦ by
    refine Submodule.span_mono (Set.image_mono fun i hi ↦ ?_) (F.mem_rootSpan_of_lie_torusLie
      (by rw [ham]; exact_mod_cast hm.ne') hξ)
    have him : n i = m := by
      have : l (R.root i) = a := hi
      rw [hn, ham] at this
      exact_mod_cast this
    have := (hb i).2 (show 0 < n i by rw [him]; exact hm)
    rw [Base.isPos_iff] at this
    exact_mod_cast this
  -- the simple roots take the value two
  have hsimple : ∀ i ∈ b.support, n i = 2 := fun i hi ↦ by
    have hpos : 0 < n i := (hb i).1 (b.isPos_of_mem_support hi)
    by_contra h2
    have h1 := hn1 i
    obtain ⟨a, ha⟩ : ∃ a : ℕ, n i = a + 2 := ⟨(n i - 2).toNat, by omega⟩
    obtain ⟨v, hv, hev⟩ := Sl2.exists_lie_e_eq (K := k) t (a := a) (w := F.rootVec i)
      (Module.End.mem_eigenspace_iff.2 (by
        rw [toEnd_apply_apply, F.lie_torus, hn, ha]
        push_cast
        rfl))
    have hi2 : F.rootVec i ∈ F.heightSpan b (1 + 1) := hev ▸ F.lie_mem_heightSpan b (by omega)
      (heig hhe 2 two_pos (by norm_num))
      (heig (Module.End.mem_eigenspace_iff.1 hv) a (by omega) (by simp))
    have := F.rootVec_mem_torusRootSpan_iff.1 (Submodule.mem_sup_right hi2)
    rw [Set.mem_ofPred_eq, Base.height_one_of_mem_support hi] at this
    norm_num at this
  have htwo : ∀ i, n i = 2 → i ∈ b.support := fun i hi ↦ by
    have : i ∈ R.indecomposables {i | b.IsPos i} :=
      ⟨(hb i).2 (by simp [hi]), fun j hj m hm h ↦ by
        have h1 := hnadd h
        have h2 : 0 < n j := (hb j).1 hj
        have h3 : 0 < n m := (hb m).1 hm
        have h4 := hn1 j
        have h5 := hn1 m
        omega⟩
    rw [← b.support_eq_indecomposables] at this
    exact this
  -- the vectors of the pinning are the components of the nilpotent element
  obtain ⟨c, hc, hce⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1
    (F.mem_rootSpan_of_lie_torusLie two_ne_zero hhe)
  have hcs : ∀ i, c i ≠ 0 → i ∈ b.support := fun i hi ↦ htwo i (by
    have : l (R.root i) = 2 := (Finsupp.mem_supported k c).1 hc (Finsupp.mem_support_iff.2 hi)
    rw [hn] at this
    exact_mod_cast this)
  have hc0 : ∀ i ∈ b.support, c i ≠ 0 := fun i hi ↦ by
    obtain ⟨v, hv, hev⟩ := Sl2.exists_lie_e_eq (K := k) t (a := 0) (w := F.rootVec i)
      (Module.End.mem_eigenspace_iff.2 (by
        rw [toEnd_apply_apply, F.lie_torus, hn, hsimple i hi]
        norm_num))
    rw [Nat.cast_zero] at hv
    obtain ⟨m, rfl⟩ : v ∈ LinearMap.range (torusLieHom φ) := hWT ▸ hv
    have he : e ∈ F.rootSpan {j | c j ≠ 0} := by
      rw [← hce]
      exact sum_mem fun j hj ↦ Submodule.smul_mem _ _
        (F.rootVec_mem_rootSpan (Finsupp.mem_support_iff.1 hj))
    have hi' : F.rootVec i ∈ F.rootSpan {j | c j ≠ 0} := by
      rw [← hev, ← lie_skew]
      exact neg_mem (F.lie_torus_mem_rootSpan m he)
    exact F.rootVec_mem_torusRootSpan_iff.1 (Submodule.mem_sup_right hi')
  obtain ⟨P, rfl, hP, hPv⟩ := F.exists_pinning hmax b (fun i ↦ c i • F.rootVec i)
    (fun i m ↦ by rw [lie_smul, F.lie_torus, smul_comm])
    fun i ↦ smul_ne_zero (hc0 i i.2) (F.rootVec_ne_zero i)
  refine ⟨X, inferInstance, inferInstance, inferInstance, P, ι, inferInstance, R, b, ‹_›, hP,
    ?_, ?_⟩
  · have hd : ∀ i, (twoRhoCheckMap k b - l) (R.root i) = 0 := fun i ↦ by
      obtain ⟨g, -, -, hg⟩ := b.exists_root_eq_sum_int i
      rw [hg, map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [map_zsmul, AddMonoidHom.sub_apply, twoRhoCheckMap_root, hn, hsimple j hj,
        Base.height_one_of_mem_support hj, mul_one, sub_self, smul_zero]
    have hcenter : torusLie P.torus (twoRhoCheckMap k b - l) ∈
        LieAlgebra.center k (PointDerivation k H) := by
      refine (LieModule.mem_maxTrivSubmodule k _ _ _).2 fun x ↦ ?_
      obtain ⟨m, a, rfl⟩ := F.exists_eq_add_sum x
      rw [add_lie, lie_torusLie_torusLie, zero_add, sum_lie]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [smul_lie, ← lie_skew, F.lie_torus, hd, zero_smul, neg_zero, smul_zero]
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot, ← torusLieHom_apply, map_sub,
      sub_eq_zero] at hcenter
    exact hcenter
  · rw [SatakeTheory.principalNilpotent_eq_sum P hP, ← hce,
      Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset c (s := b.support)
        (fun i hi ↦ hcs i (Finsupp.mem_support_iff.1 hi)) (fun i a ↦ a • F.rootVec i)
        fun i _ ↦ zero_smul _ _, ← Finset.sum_coe_sort b.support fun i ↦ c i • F.rootVec i]
    exact Finset.sum_congr rfl fun i _ ↦ hPv i

end HopfAlgebra

end
