import Canon.Published2.GroupVonNeumann.Algebra
import Canon.Published2.GroupVonNeumann.ICC
import Canon.Subfactor.IsSubfactor

/-!
# The factors of an ICC subgroup of an ICC group

For a subgroup `K` of a group `G`, both with infinite conjugacy classes, the von Neumann algebras
`L(K)` and `L(G)` are factors, so that `L(K) ⊆ L(G)` is a subfactor. An operator in the centre of
`L(K)` takes the basis vector of the neutral element to a function on `K` that is constant on the
conjugacy classes; being square-summable, it vanishes outside the neutral element.
-/

namespace Published2.GroupVonNeumann

open _root_.GroupVonNeumann (GroupL2 delta)

variable {G : Type*} [Group G]

private theorem leftRegular_delta (g h : G) : (leftRegular G g).1 (delta h) = delta (g * h) := by
  ext k
  change delta h (g⁻¹ * k) = _
  rcases eq_or_ne k (g * h) with rfl | hk
  · simp [_root_.GroupVonNeumann.delta_apply_self]
  · rw [_root_.GroupVonNeumann.delta_apply_ne hk, _root_.GroupVonNeumann.delta_apply_ne]
    exact fun e => hk (eq_mul_of_inv_mul_eq e)

private theorem rightRegular_delta (g h : G) :
    (rightRegular G g).1 (delta h) = delta (h * g⁻¹) := by
  ext k
  change delta h (k * g⁻¹⁻¹) = _
  rcases eq_or_ne k (h * g⁻¹) with rfl | hk
  · simp [_root_.GroupVonNeumann.delta_apply_self]
  · rw [_root_.GroupVonNeumann.delta_apply_ne hk, _root_.GroupVonNeumann.delta_apply_ne]
    exact fun e => hk (eq_mul_inv_of_mul_eq (by simpa using e))

omit [Group G] in
/-- A square-summable function that is constant on an infinite set vanishes there. -/
private theorem apply_eq_zero (f : GroupL2 G) {s : Set G} (hs : s.Infinite) {c : ℂ}
    (hf : ∀ g ∈ s, f g = c) : c = 0 := by
  by_contra hc
  have h₁ := ((lp.memℓp f).summable (by norm_num)).tendsto_cofinite_zero
  have h₂ := h₁.eventually (gt_mem_nhds (Real.rpow_pos_of_pos (norm_pos_iff.2 hc)
    (ENNReal.toReal 2)))
  refine hs ((Filter.eventually_cofinite.1 h₂).subset fun g hg => ?_)
  rw [Set.mem_ofPred_eq, hf g hg]
  exact lt_irrefl _

/-- An operator of `L(K)` commutes with each operator that commutes with the translations by the
elements of `K`. -/
private theorem comm_of_mem {K : Subgroup G} {z T : GroupL2 G →L[ℂ] GroupL2 G}
    (hz : z ∈ subgroupAlgebra K)
    (hT : ∀ k ∈ K, (leftRegular G k).1 * T = T * (leftRegular G k).1) : T * z = z * T := by
  refine ((StarSubalgebra.mem_centralizer_iff ℂ).1 hz T
    ((StarSubalgebra.mem_centralizer_iff ℂ).2 ?_)).1
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨hT k hk, ?_⟩
  have := hT k⁻¹ (K.inv_mem hk)
  rwa [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star] at this

private theorem isFactorB (K : Subgroup G)
    (hK : ∀ g ∈ K, g ≠ 1 → {h | ∃ k ∈ K, h = k * g * k⁻¹}.Infinite) :
    (subgroupAlgebra K).IsFactorB := by
  intro z hz hz'
  have hr (g : G) : (rightRegular G g).1 * z = z * (rightRegular G g).1 := by
    refine comm_of_mem hz fun k _ => _root_.GroupVonNeumann.ext_delta fun h => ?_
    change (leftRegular G k).1 ((rightRegular G g).1 (delta h)) =
      (rightRegular G g).1 ((leftRegular G k).1 (delta h))
    rw [rightRegular_delta, leftRegular_delta, leftRegular_delta, rightRegular_delta, mul_assoc]
  have hP : _root_.GroupVonNeumann.restrictProj (K : Set G) * z =
      z * _root_.GroupVonNeumann.restrictProj (K : Set G) := by
    refine comm_of_mem hz fun k hk => ?_
    ext f g
    change _root_.GroupVonNeumann.restrictProj (K : Set G) f (k⁻¹ * g) =
      _root_.GroupVonNeumann.restrictProj (K : Set G) ((leftRegular G k).1 f) g
    have hg : k⁻¹ * g ∈ (K : Set G) ↔ g ∈ (K : Set G) := K.mul_mem_cancel_left (K.inv_mem hk)
    by_cases h : g ∈ (K : Set G)
    · rw [_root_.GroupVonNeumann.restrictProj_apply_of_mem _ h,
        _root_.GroupVonNeumann.restrictProj_apply_of_mem _ (hg.2 h)]
      rfl
    · rw [_root_.GroupVonNeumann.restrictProj_apply_of_notMem _ h,
        _root_.GroupVonNeumann.restrictProj_apply_of_notMem _ (mt hg.1 h)]
  have hl (k : G) (hk : k ∈ K) : (leftRegular G k).1 * z = z * (leftRegular G k).1 :=
    VonNeumannAlgebra.mem_commutant_iff.1 hz' _ (VonNeumannAlgebra.subset_generated _ ⟨k, hk, rfl⟩)
  have h₁ (g : G) (hg : g ≠ 1) : z (delta 1) g = 0 := by
    by_cases hgK : g ∈ K
    · refine apply_eq_zero (z (delta 1)) (hK g hgK hg) ?_
      rintro _ ⟨k, hk, rfl⟩
      have e : (leftRegular G k⁻¹).1 ((rightRegular G k⁻¹).1 (delta 1)) = delta 1 := by
        rw [rightRegular_delta, leftRegular_delta, one_mul, inv_inv, inv_mul_cancel]
      have h₂ : (leftRegular G k⁻¹).1 ((rightRegular G k⁻¹).1 (z (delta 1))) = z (delta 1) :=
        (congrArg (leftRegular G k⁻¹).1 (DFunLike.congr_fun (hr k⁻¹) (delta 1))).trans
          ((DFunLike.congr_fun (hl k⁻¹ (K.inv_mem hk)) _).trans (congrArg z e))
      have h₃ : z (delta 1) (k⁻¹⁻¹ * g * k⁻¹⁻¹⁻¹) = z (delta 1) g :=
        congrArg (fun f : GroupL2 G => f g) h₂
      rwa [inv_inv] at h₃
    · have e : _root_.GroupVonNeumann.restrictProj (K : Set G) (delta 1) = delta 1 := by
        ext h
        by_cases hh : h ∈ (K : Set G)
        · exact _root_.GroupVonNeumann.restrictProj_apply_of_mem _ hh
        · rw [_root_.GroupVonNeumann.restrictProj_apply_of_notMem _ hh,
            _root_.GroupVonNeumann.delta_apply_ne]
          exact fun e => hh (e ▸ K.one_mem)
      have h₂ : _root_.GroupVonNeumann.restrictProj (K : Set G) (z (delta 1)) = z (delta 1) :=
        (DFunLike.congr_fun hP (delta 1)).trans (congrArg z e)
      rw [← h₂]
      exact _root_.GroupVonNeumann.restrictProj_apply_of_notMem _ hgK
  refine ⟨z (delta 1) 1, _root_.GroupVonNeumann.ext_delta fun g => ?_⟩
  have h₂ : z (delta 1) = z (delta 1) 1 • delta 1 := by
    ext g
    rcases eq_or_ne g 1 with rfl | hg
    · simp [_root_.GroupVonNeumann.delta_apply_self]
    · simp [h₁ g hg, _root_.GroupVonNeumann.delta_apply_ne hg]
  rw [show delta g = (rightRegular G g⁻¹).1 (delta 1) by rw [rightRegular_delta, one_mul, inv_inv]]
  refine (DFunLike.congr_fun (hr g⁻¹) (delta 1)).symm.trans ?_
  change (rightRegular G g⁻¹).1 (z (delta 1)) = _
  rw [h₂, map_smul]
  simp [_root_.GroupVonNeumann.delta_apply_self]

/-- For an ICC subgroup `K` of an ICC group `G` the inclusion `L(K) ⊆ L(G)` is a subfactor. -/
theorem isSubfactor {K : Subgroup G} (hK : IsICC K) (hG : IsICC G) :
    Subfactor.IsSubfactor (subgroupAlgebra K) (algebra G) := by
  have e : algebra G = subgroupAlgebra ⊤ := by
    rw [subgroupAlgebra, algebra, Subgroup.coe_top, Set.image_univ]
  refine ⟨VonNeumannAlgebra.generated_le ?_, isFactorB K fun g hg hg1 => ?_, ?_⟩
  · exact (Set.image_subset_range _ _).trans (VonNeumannAlgebra.subset_generated _)
  · refine Set.Infinite.mono ?_ ((hK ⟨g, hg⟩ fun e => hg1 (congrArg Subtype.val e)).image
      Subtype.val_injective.injOn)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := isConj_iff.1 hx
    exact ⟨c, c.2, rfl⟩
  · rw [e]
    refine isFactorB ⊤ fun g _ hg => (hG g hg).mono fun k hk => ?_
    obtain ⟨c, rfl⟩ := isConj_iff.1 hk
    exact ⟨c, Subgroup.mem_top c, rfl⟩

end Published2.GroupVonNeumann
