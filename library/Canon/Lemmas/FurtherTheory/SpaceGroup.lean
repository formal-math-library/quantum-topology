import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Bieberbach
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# The translations of a space group

A discrete cocompact group of isometries of Euclidean space contains a full lattice of
translations, of finite index (`FurtherTheory.exists_translationLattice`).  Conversely a group with
a subgroup of finite index that acts as a lattice of translations has a finite kernel and a discrete
cocompact image (`FurtherTheory.LatticeAction`).
-/

open Module
open scoped InnerProductSpace

namespace FurtherTheory

variable {d : ℕ} {Γ : Subgroup (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))}

/-- A subspace that comes within a fixed distance of every point is the whole space. -/
theorem eq_top_of_near {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (h : ∃ R : ℝ, ∀ x, ∃ w ∈ W, dist x w ≤ R) : W = ⊤ := by
  obtain ⟨R, hR⟩ := h
  by_contra hne
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 (mt Submodule.orthogonal_eq_bot_iff.1 hne)
  have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖u‖)
  obtain ⟨w, hw, h⟩ := hR ((n : ℝ) • u)
  rw [dist_eq_norm] at h
  have h₁ : ‖(n : ℝ) • u‖ ≤ ‖(n : ℝ) • u - w‖ := by
    have h₂ : ⟪(n : ℝ) • u, w⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_comm, (Submodule.mem_orthogonal W u).1 hu w hw, mul_zero]
    have h₃ := norm_sub_sq_real ((n : ℝ) • u) w
    rw [h₂] at h₃
    nlinarith [norm_nonneg ((n : ℝ) • u - w), norm_nonneg ((n : ℝ) • u), sq_nonneg ‖w‖]
  rw [norm_smul, Real.norm_natCast] at h₁
  rw [div_lt_iff₀ hpos] at hn
  linarith

/-- A subgroup of finite index moves the origin near every point if the group does. -/
theorem exists_near_of_finiteIndex {G : Type*} [Group G] (K : Subgroup G) [K.FiniteIndex]
    {f : G →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))}
    (hcc : ∃ R : ℝ, ∀ x, ∃ g, dist x (f g 0) ≤ R) :
    ∃ R : ℝ, ∀ x, ∃ g ∈ K, dist x (f g 0) ≤ R := by
  obtain ⟨R, hR⟩ := hcc
  have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨B, hB⟩ := (Set.finite_range fun q : G ⧸ K => dist 0 (f q.out 0)).bddAbove
  refine ⟨R + B, fun x => ?_⟩
  obtain ⟨g, hg⟩ := hR x
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g⁻¹
  refine ⟨k, k.2, (dist_triangle _ (f g 0) _).trans (add_le_add hg ?_)⟩
  rw [← mul_inv_cancel_left g k, ← hk, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
  exact hB ⟨_, rfl⟩

/-- The rotation parts of the elements of a group of isometries. -/
noncomputable def rotationPart
    (Γ : Subgroup (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))) :
    Γ →* (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  MonoidHom.mk' (fun f => f.1.toRealLinearIsometryEquiv) fun f g =>
    LinearIsometryEquiv.ext fun x => by
      have h := (f.1.toRealLinearIsometryEquiv).map_sub (g.1 x) (g.1 0)
      simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply] at h
      show (f.1 * g.1).toRealLinearIsometryEquiv x =
        f.1.toRealLinearIsometryEquiv (g.1.toRealLinearIsometryEquiv x)
      simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply, IsometryEquiv.mul_apply]
      rw [h]
      abel

theorem apply_eq_rotationPart (f : Γ) (x : EuclideanSpace ℝ (Fin d)) :
    f.1 x = rotationPart Γ f x + f.1 0 :=
  (sub_add_cancel (f.1 x) (f.1 0)).symm

/-- The vectors of the translations in a group of isometries. -/
def translationVectors (Γ : Subgroup (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  AddSubgroup.toIntSubmodule
    { carrier := {v | IsometryEquiv.addRight v ∈ Γ}
      add_mem' := fun {v w} hv hw => by
        have h : IsometryEquiv.addRight (v + w) =
            IsometryEquiv.addRight v * IsometryEquiv.addRight w := IsometryEquiv.ext fun x => by
          show x + (v + w) = x + w + v
          abel
        show IsometryEquiv.addRight (v + w) ∈ Γ
        rw [h]
        exact Γ.mul_mem hv hw
      zero_mem' := by
        show IsometryEquiv.addRight 0 ∈ Γ
        rw [show IsometryEquiv.addRight (0 : EuclideanSpace ℝ (Fin d)) = 1 from
          IsometryEquiv.ext add_zero]
        exact Γ.one_mem
      neg_mem' := fun {v} hv => by
        have h : IsometryEquiv.addRight (-v) = (IsometryEquiv.addRight v)⁻¹ :=
          IsometryEquiv.ext fun x => by
            rw [← (IsometryEquiv.addRight v).injective.eq_iff, IsometryEquiv.apply_inv_self]
            exact neg_add_cancel_right x v
        show IsometryEquiv.addRight (-v) ∈ Γ
        rw [h]
        exact Γ.inv_mem hv }

theorem mem_translationVectors {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ translationVectors Γ ↔ IsometryEquiv.addRight v ∈ Γ := Iff.rfl

variable (hdisc : ∀ R : ℝ, {f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) |
    f ∈ Γ ∧ dist (f 0) 0 ≤ R}.Finite)

include hdisc in
theorem discreteTopology_translationVectors : DiscreteTopology (translationVectors Γ) := by
  have hfin : {v : translationVectors Γ | ‖(v : EuclideanSpace ℝ (Fin d))‖ ≤ 1}.Finite := by
    refine Set.Finite.of_finite_image (f := fun v => IsometryEquiv.addRight v.1)
      ((hdisc 1).subset ?_) fun v _ w _ h => Subtype.ext ?_
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨v.2, ?_⟩
      rw [dist_zero_right]
      simpa using hv
    · simpa using congrArg (fun f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) => f 0) h
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have hc : IsClosed ({v : translationVectors Γ | ‖(v : EuclideanSpace ℝ (Fin d))‖ ≤ 1} \ {0}) :=
    (hfin.subset Set.sdiff_subset).isClosed
  have ho : IsOpen {v : translationVectors Γ | ‖(v : EuclideanSpace ℝ (Fin d))‖ < 1} :=
    isOpen_lt continuous_subtype_val.norm continuous_const
  convert ho.inter hc.isOpen_compl using 1
  ext v
  simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
    Set.mem_sdiff, not_and, not_not]
  exact ⟨fun h => by simp [h], fun h => h.2 h.1.le⟩

variable (hcc : ∃ R : ℝ, ∀ x, ∃ f ∈ Γ, dist x (f 0) ≤ R)

include hdisc hcc in
/-- A space group has finitely many rotation parts. -/
theorem finiteIndex_ker_rotationPart : (rotationPart Γ).ker.FiniteIndex := by
  obtain ⟨R, hR⟩ := hcc
  have h := LocalModels.finite_range_rotation (L := rotationPart Γ) (a := fun f : Γ => f.1 0)
    (fun f g => by
      show f.1 (g.1 0) = _
      rw [apply_eq_rotationPart f, add_comm])
    (fun r => Set.Finite.of_finite_image ((hdisc r).subset (by
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨f.2, by simpa using hf⟩)) Subtype.val_injective.injOn)
    (R := R) fun v => by
      obtain ⟨f, hf, h⟩ := hR v
      exact ⟨⟨f, hf⟩, by rwa [← dist_eq_norm, dist_comm]⟩
  have : Finite (rotationPart Γ).range := h.to_subtype
  exact Subgroup.finiteIndex_ker _

/-- An element with trivial rotation part is a translation. -/
theorem eq_addRight_of_mem_ker {f : Γ} (hf : f ∈ (rotationPart Γ).ker) :
    f.1 = IsometryEquiv.addRight (f.1 0) := IsometryEquiv.ext fun x => by
  rw [apply_eq_rotationPart f x, show rotationPart Γ f = 1 from hf]
  rfl

include hdisc hcc in
/-- The vectors of the translations of a space group span space. -/
theorem span_translationVectors :
    Submodule.span ℝ (translationVectors Γ : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
  have := finiteIndex_ker_rotationPart hdisc hcc
  obtain ⟨R, hR⟩ := exists_near_of_finiteIndex (rotationPart Γ).ker (f := Γ.subtype)
    (hcc.imp fun R h x => (h x).elim fun f hf => ⟨⟨f, hf.1⟩, hf.2⟩)
  refine eq_top_of_near ⟨R, fun x => ?_⟩
  obtain ⟨f, hf, h⟩ := hR x
  exact ⟨f.1 0, Submodule.subset_span (mem_translationVectors.2 (eq_addRight_of_mem_ker hf ▸ f.2)),
    h⟩

include hdisc hcc in
/-- **The lattice of a space group.** The translations in a discrete cocompact group of isometries
of `d`-dimensional space are those by the integral combinations of a basis of space. -/
theorem exists_translationLattice : ∃ b : Fin d → EuclideanSpace ℝ (Fin d),
    LinearIndependent ℝ b ∧
      ∀ v, IsometryEquiv.addRight v ∈ Γ ↔ ∃ k : Fin d → ℤ, v = ∑ j, (k j : ℝ) • b j := by
  have := discreteTopology_translationVectors hdisc
  have : IsZLattice ℝ (translationVectors Γ) := ⟨span_translationVectors hdisc hcc⟩
  have : Module.Free ℤ (translationVectors Γ) := ZLattice.module_free ℝ _
  have : Module.Finite ℤ (translationVectors Γ) := ZLattice.module_finite ℝ _
  let b := finBasisOfFinrankEq ℤ (translationVectors Γ)
    ((ZLattice.rank ℝ (translationVectors Γ)).trans finrank_euclideanSpace_fin)
  refine ⟨fun j => b j, ?_, fun v => ?_⟩
  · have h := (b.ofZLatticeBasis ℝ).linearIndependent
    rwa [show (b.ofZLatticeBasis ℝ : Fin d → EuclideanSpace ℝ (Fin d)) = fun j => (b j).1 from
      funext fun j => b.ofZLatticeBasis_apply ℝ (translationVectors Γ) j] at h
  · rw [← mem_translationVectors]
    constructor
    · intro hv
      refine ⟨b.repr ⟨v, hv⟩, (congrArg Subtype.val (b.sum_repr ⟨v, hv⟩).symm).trans ?_⟩
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun j _ => (Int.cast_smul_eq_zsmul ℝ _ _).symm
    · rintro ⟨k, rfl⟩
      exact Submodule.sum_mem _ fun j _ => by
        rw [Int.cast_smul_eq_zsmul]
        exact (translationVectors Γ).smul_mem _ (b j).2

namespace LatticeAction

variable {G : Type*} [Group G] {N : Subgroup G} {b : Multiplicative (Fin d → ℤ) ≃* N}
  {f : G →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))}
  {V : N → EuclideanSpace ℝ (Fin d)} (hV : ∀ (n : N) x, f n x = x + V n)

include hV in
/-- The vectors of translations add. -/
theorem vector_mul (m n : N) : V (m * n) = V m + V n := by
  have h := hV (m * n) 0
  rw [Subgroup.coe_mul, map_mul, IsometryEquiv.mul_apply, hV, hV, zero_add, zero_add] at h
  rw [← h, add_comm]

include hV in
/-- The vector of a translation in coordinates. -/
theorem vector_eq (k : Fin d → ℤ) : V (b (Multiplicative.ofAdd k)) =
    ∑ j, (k j : ℝ) • V (b (Multiplicative.ofAdd (Pi.single j 1))) := by
  let W : (Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d) :=
    AddMonoidHom.mk' (fun k => V (b (Multiplicative.ofAdd k))) fun k l => by
      rw [ofAdd_add, map_mul, vector_mul hV]
  show W k = ∑ j, (k j : ℝ) • W (Pi.single j 1)
  conv_lhs => rw [← Finset.univ_sum_single k, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Pi.single j (k j) = k j • (Pi.single j 1 : Fin d → ℤ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_zsmul, Int.cast_smul_eq_zsmul]

include hV in
/-- If the image is cocompact, the translations of a subgroup of finite index form a lattice. -/
theorem linearIndependent_vector [N.FiniteIndex]
    (hcc : ∃ R : ℝ, ∀ x, ∃ g, dist x (f g 0) ≤ R) :
    LinearIndependent ℝ fun j : Fin d => V (b (Multiplicative.ofAdd (Pi.single j 1))) := by
  obtain ⟨R, hR⟩ := exists_near_of_finiteIndex N hcc
  refine linearIndependent_of_top_le_span_of_card_eq_finrank
    (eq_top_of_near ⟨R, fun x => ?_⟩).ge (by simp)
  obtain ⟨g, hg, h⟩ := hR x
  obtain ⟨k, hk⟩ := b.surjective ⟨g, hg⟩
  refine ⟨_, ?_, h⟩
  rw [show f g 0 = V (b k) by rw [hk, ← zero_add (V _), ← hV], ← ofAdd_toAdd k, vector_eq hV]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

include hV in
/-- A normal subgroup of finite index holds a multiple of every translation in the image. -/
theorem exists_vector_eq_smul [N.Normal] [N.FiniteIndex] :
    ∃ q : ℕ, q ≠ 0 ∧ ∀ g v, (∀ x, f g x = x + v) → ∃ n, V n = q • v := by
  refine ⟨N.index, Subgroup.FiniteIndex.index_ne_zero, fun g v hg =>
    ⟨⟨_, N.pow_index_mem g⟩, add_left_cancel (a := (0 : EuclideanSpace ℝ (Fin d))) ?_⟩⟩
  rw [← hV]
  show f (g ^ N.index) 0 = 0 + N.index • v
  induction N.index with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, IsometryEquiv.mul_apply, ih, hg, add_assoc, succ_nsmul]

variable (hb : LinearIndependent ℝ fun j : Fin d => V (b (Multiplicative.ofAdd (Pi.single j 1))))

/-- The vectors of the basic translations as a basis of space. -/
noncomputable def basis : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  Basis.mk hb (hb.span_eq_top_of_card_eq_finrank' (by simp)).ge

theorem basis_apply (j : Fin d) :
    basis hb j = V (b (Multiplicative.ofAdd (Pi.single j 1))) := Basis.mk_apply _ _ j

include hV in
/-- The vectors of the translations are the integral combinations of the basis. -/
theorem range_vector :
    Set.range V = Submodule.span ℤ (Set.range (basis hb)) := by
  ext v
  rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨k, rfl⟩ := b.surjective n
    refine ⟨k.toAdd, ?_⟩
    rw [← ofAdd_toAdd k, vector_eq hV]
    exact Finset.sum_congr rfl fun j _ => by
      rw [basis_apply, toAdd_ofAdd, Int.cast_smul_eq_zsmul]
  · rintro ⟨k, rfl⟩
    refine ⟨b (Multiplicative.ofAdd k), ?_⟩
    rw [vector_eq hV]
    exact Finset.sum_congr rfl fun j _ => by rw [basis_apply, Int.cast_smul_eq_zsmul]

include hV hb in
/-- A translation is determined by its vector. -/
theorem vector_injective : Function.Injective V := by
  intro m n h
  obtain ⟨k, rfl⟩ := b.surjective m
  obtain ⟨l, rfl⟩ := b.surjective n
  rw [← ofAdd_toAdd k, ← ofAdd_toAdd l, vector_eq hV, vector_eq hV] at h
  exact congrArg b (Multiplicative.toAdd.injective (funext fun j => Int.cast_inj.1
    (Fintype.linearIndependent_iffₛ.1 hb (fun j => (k.toAdd j : ℝ)) (fun j => (l.toAdd j : ℝ))
      h j)))

variable [N.FiniteIndex]

include hV hb in
/-- Finitely many elements act trivially. -/
theorem finite_ker : Finite f.ker := by
  refine Finite.of_injective (fun g : f.ker => ((g : G) : G ⧸ N)) fun g h hgh => ?_
  have hm : (g : G)⁻¹ * h ∈ N := QuotientGroup.eq.1 hgh
  have h₀ : f ((g : G)⁻¹ * h) = 1 := (f.ker.mul_mem (f.ker.inv_mem g.2) h.2 :)
  have h₁ : V ⟨_, hm⟩ = V 1 := by
    have h₂ := hV ⟨_, hm⟩ 0
    have h₃ := hV 1 0
    rw [h₀, zero_add] at h₂
    rw [Subgroup.coe_one, map_one, zero_add] at h₃
    exact h₂.symm.trans h₃
  exact Subtype.ext (inv_mul_eq_one.1 (congrArg Subtype.val (vector_injective hV hb h₁)))

include hV hb in
/-- The image is discrete. -/
theorem finite_range (R : ℝ) : {φ ∈ Set.range f | dist (φ 0) 0 ≤ R}.Finite := by
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨B, hB⟩ := (Set.finite_range fun q : G ⧸ N => dist (f q.out 0) 0).bddAbove
  have hfin : {n : N | ‖V n‖ ≤ R + B}.Finite := by
    refine Set.Finite.of_finite_image ((ZSpan.setFinite_inter (basis hb)
      (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := R + B))).subset ?_)
      (vector_injective hV hb).injOn
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨by simpa using hn, range_vector hV hb ▸ ⟨n, rfl⟩⟩
  refine ((Set.finite_univ (α := G ⧸ N)).prod hfin |>.image fun p => f p.1.out * f p.2).subset ?_
  rintro _ ⟨⟨g, rfl⟩, hg⟩
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
  have h₁ : f g = f (g : G ⧸ N).out * f (n⁻¹ : N) := by
    rw [← map_mul, hn, Subgroup.coe_inv, mul_inv_cancel_right]
  refine ⟨((g : G ⧸ N), n⁻¹), ⟨trivial, ?_⟩, h₁.symm⟩
  have h₂ : dist (f g 0) (f (g : G ⧸ N).out 0) = ‖V n⁻¹‖ := by
    rw [h₁, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq, hV, zero_add, dist_zero_right]
  show ‖V n⁻¹‖ ≤ R + B
  rw [← h₂]
  refine (dist_triangle_right _ _ 0).trans (add_le_add hg (hB ⟨_, rfl⟩))

omit [N.FiniteIndex] in
include hV hb in
/-- The image is cocompact. -/
theorem exists_near : ∃ R : ℝ, ∀ x, ∃ g, dist x (f g 0) ≤ R := by
  refine ⟨∑ j, ‖basis hb j‖, fun x => ?_⟩
  obtain ⟨n, hn⟩ : (ZSpan.floor (basis hb) x : EuclideanSpace ℝ (Fin d)) ∈ Set.range V := by
    rw [range_vector hV hb]
    exact (ZSpan.floor (basis hb) x).2
  refine ⟨n, ?_⟩
  rw [hV, zero_add, hn, dist_eq_norm]
  exact ZSpan.norm_fract_le (basis hb) x

end LatticeAction

end FurtherTheory
