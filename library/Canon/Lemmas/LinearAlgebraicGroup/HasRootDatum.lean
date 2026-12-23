/-
The Lie algebra of a reductive group is the one that its root datum presents.
-/
import Canon.Lemmas.Published5.GroupRootDatum.Generators
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Published2.ReductiveGroup.RootDatum

/-!
# The Lie algebra of a reductive group and its root datum

Let `D` be the root datum of a connected reductive group `G`.  The map from the Lie algebra that
`D` presents to the Lie algebra of `G` is an isomorphism: it is onto as the coweights span the
Lie algebra of the torus, and an element of its kernel is central, so it is a coweight.

* `Published2.ReductiveGroup.HasRootDatum.exists_coweightHom`: the coweights as elements of the
  Lie algebra of the torus.
* `Published2.ReductiveGroup.HasRootDatum.bijective`: the isomorphism.
-/

noncomputable section

namespace Published2.ReductiveGroup.HasRootDatum

open LinearAlgebraicGroup QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.lieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n] {I : Type*} [Fintype I] {Λ : Type*}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G T : Subgroup (GL n ℂ)}
  {D : ReductiveDatum I Λ} {w : Λ →+ Module.Dual ℂ (lieSubalgebra G T)}
  {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}

/-- The coweights as elements of the Lie algebra of the torus. -/
theorem exists_coweightHom (h : HasRootDatum G T D w φ) :
    ∃ t : (Λ →+ ℤ) →+ lieSubalgebra G T, (∀ μ x, w x (t μ) = μ x) ∧
      ∀ μ, φ (lieAlgebra.h D ℂ μ) = t μ := by
  have hw : Function.Injective w := by
    refine (injective_iff_map_eq_zero w).2 fun x hx => ?_
    refine (Module.forall_dual_apply_eq_zero_iff ℤ x).1 fun l => ?_
    obtain ⟨H, -, hw⟩ := h.exists_coweight l.toAddMonoidHom
    have e := hw x
    rw [hx, LinearMap.zero_apply] at e
    exact_mod_cast e.symm
  obtain ⟨t, ht⟩ := Published5.GroupRootDatum.exists_coweight h.isMaximalTorus hw h.range_eq
  refine ⟨t, ht, fun μ => ?_⟩
  obtain ⟨H, hH, hμ⟩ := h.exists_coweight μ
  rw [← hH, Published5.GroupRootDatum.eq_of_forall_weight h.isMaximalTorus h.range_eq fun x =>
    (hμ x).trans (ht μ x).symm]

/-- The presentation is onto the Lie algebra of the group. -/
theorem surjective (h : HasRootDatum G T D w φ) : Function.Surjective φ := by
  obtain ⟨t, ht, hφ⟩ := h.exists_coweightHom
  rw [← LieHom.range_eq_top, eq_top_iff, ← h.isChevalleyGenerators.2.2.2, LieSubalgebra.lieSpan_le]
  rintro A ((hA | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · have e := congrArg Subtype.val (Published5.GroupRootDatum.eq_sum_coweight h.isMaximalTorus
      h.range_eq ht ⟨A, hA⟩)
    change A ∈ φ.range
    rw [show A = _ from e]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ← hφ]
    exact sum_mem fun j _ => φ.range.smul_mem _ ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A sum of coweights acts on the root vectors by numbers. -/
theorem exists_lie_of_mem_span_h {z : D.lieAlgebra ℂ}
    (hz : z ∈ Submodule.span ℂ (Set.range (lieAlgebra.h D ℂ))) :
    ∃ a : I → ℂ, (∀ i, ⁅z, e D ℂ i⁆ = a i • e D ℂ i) ∧ (∀ i, ⁅z, f D ℂ i⁆ = -(a i • f D ℂ i)) ∧
      ∀ μ, ⁅z, lieAlgebra.h D ℂ μ⁆ = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨μ, rfl⟩ := hz
    exact ⟨fun i => μ (D.root i), lie_h_e D ℂ μ, lie_h_f D ℂ μ, lie_h_h D ℂ μ⟩
  | zero => exact ⟨0, by simp, by simp, by simp⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨a, h1, h2, h3⟩ := hz
    obtain ⟨a', h1', h2', h3'⟩ := hz'
    exact ⟨a + a', fun i => by rw [add_lie, h1, h1', Pi.add_apply, add_smul],
      fun i => by rw [add_lie, h2, h2', Pi.add_apply, add_smul, neg_add],
      fun μ => by rw [add_lie, h3, h3', add_zero]⟩
  | smul c z _ hz =>
    obtain ⟨a, h1, h2, h3⟩ := hz
    exact ⟨c • a, fun i => by rw [smul_lie, h1, Pi.smul_apply, smul_assoc],
      fun i => by rw [smul_lie, h2, Pi.smul_apply, smul_assoc, smul_neg],
      fun μ => by rw [smul_lie, h3, smul_zero]⟩

/-- An element that commutes with the generators is central. -/
theorem lie_eq_zero_of_generators {x : D.lieAlgebra ℂ} (hh : ∀ μ, ⁅x, lieAlgebra.h D ℂ μ⁆ = 0)
    (he : ∀ i, ⁅x, e D ℂ i⁆ = 0) (hf : ∀ i, ⁅x, f D ℂ i⁆ = 0) (a : D.lieAlgebra ℂ) : ⁅x, a⁆ = 0 :=
  mem_of_generators D ℂ
    { LinearMap.ker (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) x) with
      lie_mem' := fun {a b} (ha : ⁅x, a⁆ = 0) (hb : ⁅x, b⁆ = 0) => by
        change ⁅x, ⁅a, b⁆⁆ = 0
        rw [leibniz_lie, ha, hb, zero_lie, lie_zero, add_zero] } hh he hf a

/-- A central element of the Lie algebra of a root datum is a sum of coweights. -/
theorem mem_span_h_of_central (he : ∀ i, e D ℂ i ≠ 0) {x : D.lieAlgebra ℂ}
    (hx : ∀ a : D.lieAlgebra ℂ, ⁅x, a⁆ = 0) :
    x ∈ Submodule.span ℂ (Set.range (lieAlgebra.h D ℂ)) := by
  classical
  obtain ⟨y, hy, z, hz, rfl⟩ := Published5.GroupRootDatum.exists_add_eq_derived x
  obtain ⟨a, h1, h2, h3⟩ := exists_lie_of_mem_span_h hz
  let C : Matrix I I ℂ := D.cartan.cartan.map (Int.cast : ℤ → ℂ)
  have hC : IsUnit C.det := by
    have e : C.det = ((D.cartan.cartan.det : ℤ) : ℂ) :=
      ((Int.castRingHom ℂ).map_det D.cartan.cartan).symm
    rw [e, isUnit_iff_ne_zero]
    exact_mod_cast D.isFiniteType.det_cartan_pos.ne'
  let t : I → ℂ := Matrix.vecMul a C⁻¹
  have ht : ∀ i, ∑ j, t j * C j i = a i := fun i => by
    have e : Matrix.vecMul t C = a := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul C hC, Matrix.vecMul_one]
    exact congrFun e i
  let z' : D.lieAlgebra ℂ := ∑ j, t j • lieAlgebra.h D ℂ (D.coroot j)
  have hz' : z' ∈ Submodule.span ℂ (Set.range (lieAlgebra.h D ℂ)) :=
    sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hyz : y + z' = 0 := by
    refine Published5.GroupRootDatum.eq_zero_of_mem_derived
      (LieAlgebra.ad ℂ (D.lieAlgebra ℂ)) (fun i h0 => ?_) (add_mem hy (sum_mem fun j _ => ?_)) ?_
    · have h4 := LinearMap.congr_fun h0 (lieAlgebra.h D ℂ (D.coroot i))
      rw [LieAlgebra.ad_apply, ← lie_skew, lie_h_e, D.coroot_root, D.cartan.cartan_diag] at h4
      simp [he i] at h4
    · rw [← lie_e_f]
      exact LieSubalgebra.smul_mem _ _ (LieSubalgebra.lie_mem _
        (LieSubalgebra.subset_lieSpan (Or.inl ⟨j, rfl⟩))
        (LieSubalgebra.subset_lieSpan (Or.inr ⟨j, rfl⟩)))
    · have hy' : ∀ b : D.lieAlgebra ℂ, ⁅y, b⁆ = -⁅z, b⁆ := fun b =>
        eq_neg_of_add_eq_zero_left (by rw [← add_lie, hx])
      have h1' : ∀ i, ⁅z', e D ℂ i⁆ = a i • e D ℂ i := fun i => by
        simp only [z', sum_lie, smul_lie, lie_h_e, D.coroot_root, smul_smul,
          ← Finset.sum_smul]
        exact congrArg (· • e D ℂ i) (ht i)
      have h2' : ∀ i, ⁅z', f D ℂ i⁆ = -(a i • f D ℂ i) := fun i => by
        simp only [z', sum_lie, smul_lie, lie_h_f, D.coroot_root, smul_neg, smul_smul,
          Finset.sum_neg_distrib, ← Finset.sum_smul]
        exact congrArg (fun c : ℂ => -(c • f D ℂ i)) (ht i)
      obtain ⟨-, -, -, h3'⟩ := exists_lie_of_mem_span_h hz'
      refine LinearMap.ext (lie_eq_zero_of_generators (fun μ => ?_) (fun i => ?_) fun i => ?_)
      · rw [add_lie, hy', h3, h3', neg_zero, add_zero]
      · rw [add_lie, hy', h1, h1', neg_add_cancel]
      · rw [add_lie, hy', h2, h2', neg_add_cancel]
  rw [eq_neg_of_add_eq_zero_left hyz]
  exact add_mem (neg_mem hz') hz

/-- The presentation is injective: its kernel is central. -/
theorem injective (h : HasRootDatum G T D w φ) : Function.Injective φ := by
  obtain ⟨t, ht, hφ⟩ := h.exists_coweightHom
  have he : ∀ i, φ (e D ℂ i) ≠ 0 := fun i => (h.isChevalleyGenerators.2.1 i).2.1.e_ne_zero
  have hinj : ∀ a ∈ LieSubalgebra.lieSpan ℂ (D.lieAlgebra ℂ)
      (Set.range (e D ℂ) ∪ Set.range (f D ℂ)), φ a = 0 → a = 0 := fun a ha h0 =>
    Published5.GroupRootDatum.eq_zero_of_mem_derived ((lieAlgebra G).incl.comp φ)
      (fun i h1 => he i (Subtype.ext h1)) ha (congrArg Subtype.val h0)
  refine (injective_iff_map_eq_zero φ).2 fun x hx => ?_
  have hφx : ∀ a, φ ⁅x, a⁆ = 0 := fun a => by rw [LieHom.map_lie, hx, zero_lie]
  refine Published5.GroupRootDatum.eq_zero_of_mem_span_h ht hφ
    (mem_span_h_of_central (fun i h0 => he i (by rw [h0, map_zero])) ?_) hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Published5.GroupRootDatum.exists_add_eq_derived x
  obtain ⟨a, h1, h2, h3⟩ := exists_lie_of_mem_span_h hz
  have hE : ∀ i, e D ℂ i ∈ LieSubalgebra.lieSpan ℂ (D.lieAlgebra ℂ)
      (Set.range (e D ℂ) ∪ Set.range (f D ℂ)) := fun i =>
    LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)
  have hF : ∀ i, f D ℂ i ∈ LieSubalgebra.lieSpan ℂ (D.lieAlgebra ℂ)
      (Set.range (e D ℂ) ∪ Set.range (f D ℂ)) := fun i =>
    LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)
  refine lie_eq_zero_of_generators (fun μ => hinj _ ?_ (hφx _)) (fun i => hinj _ ?_ (hφx _))
    fun i => hinj _ ?_ (hφx _)
  · rw [add_lie, h3, add_zero, ← lie_skew]
    refine neg_mem ?_
    clear hx hφx
    induction hy using LieSubalgebra.lieSpan_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hy
      · rw [lie_h_e]; exact LieSubalgebra.smul_mem _ _ (hE i)
      · rw [lie_h_f]; exact neg_mem (LieSubalgebra.smul_mem _ _ (hF i))
    | zero => rw [lie_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
    | smul c a _ ha => rw [lie_smul]; exact LieSubalgebra.smul_mem _ _ ha
    | lie a b ha' hb' ha hb =>
      rw [leibniz_lie]
      exact add_mem (LieSubalgebra.lie_mem _ ha hb') (LieSubalgebra.lie_mem _ ha' hb)
  · rw [add_lie, h1]
    exact add_mem (LieSubalgebra.lie_mem _ hy (hE i)) (LieSubalgebra.smul_mem _ _ (hE i))
  · rw [add_lie, h2]
    exact add_mem (LieSubalgebra.lie_mem _ hy (hF i)) (neg_mem (LieSubalgebra.smul_mem _ _ (hF i)))

/-- **The Lie algebra of a reductive group is the one that its root datum presents.** -/
theorem bijective (h : HasRootDatum G T D w φ) : Function.Bijective φ :=
  ⟨h.injective, h.surjective⟩

end Published2.ReductiveGroup.HasRootDatum

end
