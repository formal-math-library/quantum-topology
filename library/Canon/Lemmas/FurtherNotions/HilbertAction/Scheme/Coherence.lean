import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.CoherentExtension
import Canon.Lemmas.LinearAlgebra.InternalSum
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.SiteSections
import Canon.Lemmas.FurtherNotions.QuasicoherentCharts.Glue

/-!
# Coherent equivariant sheaves on the spaces of flags

An equivariant quasi-coherent sheaf is coherent if and only if the functor of its sections of each
degree over the charts is.

## Main results

* `Supplements.HilbertKTheory.isCoherent_siteSections_iff`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GluedSpectra
open AlgebraicGeometry.Scheme.Modules ComplementaryLemmas MatrixFactorization

namespace Supplements.HilbertKTheory

open Functions Site

attribute [local instance] semilatticeSupChartSet

variable {s : Finset ℕ}

theorem exists_minor_mem_piece (M : Finset (Finset (ℕ × ℕ))) (B : Finset (ℕ × ℕ)) :
    ∃ v, minor M B ∈ piece M v := by
  rw [minor]
  split_ifs
  exacts [⟨_, det_transition_mem_piece _ _⟩, ⟨0, one_mem_piece⟩]

/-- The function that cuts out a smaller chart is homogeneous. -/
theorem exists_overlap_mem_piece (M N : Finset (Finset (ℕ × ℕ))) :
    ∃ v, overlap M N ∈ piece M v := by
  choose v hv using exists_minor_mem_piece M
  exact ⟨_, prod_mem_piece N fun B _ => hv B⟩

/-- It is invertible on the smaller chart. -/
theorem isUnit_res_overlap {M N : ChartSet s} (h : M ≤ N) : IsUnit (res h (overlap M.1 N.1)) := by
  obtain ⟨C, e, he⟩ := exists_overlap_eq_minors (N.2.trans M.2.symm)
  rw [he]
  exact isUnit_res_minors C e h

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ChartSections

variable {E : (flagScheme s).Modules} [E.IsQuasicoherent] {M N : ChartSet s}

/-- The sections over a smaller chart are fractions. -/
theorem exists_restrict_eq (h : M ≤ N) (m : ChartSections E N) :
    ∃ (n : ℕ) (l : ChartSections E M), restrict E h l = res h (overlap M.1 N.1 ^ n) • m := by
  obtain ⟨n, l, hl⟩ := QuasicoherentCharts.exists_res_eq_fres_pow_smul_of_eq
    (isAffineOpen_chart _ M) (chart_eq_basicOpen (chartRings s) h).symm (chart_mono _ h)
    (show Γ(E, openChart N) from m)
  refine ⟨n, l, hl.trans (congrArg (· • (show Γ(E, openChart N) from m)) ?_)⟩
  rw [← map_pow]
  exact (congrArg _ (map_pow (chartFunctions M) (overlap M.1 N.1) n).symm).trans
    (fres_chartFunctions h _)

/-- A section that vanishes on a smaller chart is killed by a denominator. -/
theorem exists_pow_smul_eq_zero (h : M ≤ N) {m : ChartSections E M} (hm : restrict E h m = 0) :
    ∃ n : ℕ, overlap M.1 N.1 ^ n • m = 0 := by
  obtain ⟨n, hn⟩ := QuasicoherentCharts.exists_pow_smul_eq_zero_of_eq (isAffineOpen_chart _ M)
    (chart_eq_basicOpen (chartRings s) h).symm (chart_mono _ h) (show Γ(E, openChart M) from m) hm
  exact ⟨n, (congrArg (· • (show Γ(E, openChart M) from m))
    (map_pow (chartFunctions M) (overlap M.1 N.1) n)).trans hn⟩

omit [E.IsQuasicoherent] in
theorem finite_iff : Module.Finite (Functions M.1) (ChartSections E M) ↔
    Module.Finite Γ(flagScheme s, openChart M) Γ(E, openChart M) := by
  let σ := chartFunctions M
  let f : ChartSections E M →ₛₗ[σ.toRingHom] Γ(E, openChart M) :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let g : Γ(E, openChart M) →ₛₗ[σ.symm.toRingHom] ChartSections E M :=
    { toFun := id, map_add' := fun _ _ => rfl
      map_smul' := fun a m => congrArg (· • m) (σ.apply_symm_apply a).symm }
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have : RingHomSurjective σ.symm.toRingHom := ⟨σ.symm.surjective⟩
  exact ⟨fun h => .of_surjective (hM := h) f fun m => ⟨m, rfl⟩,
    fun h => .of_surjective (hM := h) g fun m => ⟨m, rfl⟩⟩

end ChartSections

variable (E : EquivariantQcSheaf torus (flagOver s)) {M N : ChartSet s}

instance (M : ChartSet s) : DirectSum.Decomposition (degreePart E.equivariance M) :=
  (isInternal_degreePart E M).chooseDecomposition

variable {E}

theorem smul_mem_degreePart {v w : ℤ × ℤ} {f : Functions M.1} (hf : f ∈ piece M.1 v)
    {m : ChartSections E.sheaf M} (hm : m ∈ degreePart E.equivariance M w) :
    f • m ∈ degreePart E.equivariance M (w + v) := by
  have h := smul_restrict_mem_degreePart (mulHom (M, w) hf) hm
  rwa [ChartSections.restrict_self] at h

theorem restrict_mem_degreePart (h : M ≤ N) {w : ℤ × ℤ} {m : ChartSections E.sheaf M}
    (hm : m ∈ degreePart E.equivariance M w) :
    ChartSections.restrict E.sheaf h m ∈ degreePart E.equivariance N w := by
  have h := smul_restrict_mem_degreePart (restrict (A := (M, w)) (B := (N, w)) h rfl) hm
  rwa [restrict_fn, one_smul] at h

/-- Finitely generated sections have homogeneous generators. -/
theorem exists_homogeneous_generators
    [Module.Finite (Functions M.1) (ChartSections E.sheaf M)] :
    ∃ (n : ℕ) (w : Fin n → ℤ × ℤ) (x : Fin n → ChartSections E.sheaf M),
      (∀ i, x i ∈ degreePart E.equivariance M (w i)) ∧
        Submodule.span (Functions M.1) (Set.range x) = ⊤ := by
  have h : Submodule.span (Functions M.1) {m | ∃ w, m ∈ degreePart E.equivariance M w} = ⊤ :=
    eq_top_iff.2 fun m _ => by
      have hle (w) : degreePart E.equivariance M w ≤ (Submodule.span (Functions M.1)
          {m | ∃ w, m ∈ degreePart E.equivariance M w}).restrictScalars ℂ :=
        fun m hm => Submodule.subset_span ⟨w, hm⟩
      exact iSup_le hle ((isInternal_degreePart E M).submodule_iSup_eq_top.ge trivial)
  obtain ⟨t, ht, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (h ▸ Module.Finite.fg_top)
  choose w hw using fun m : t => ht m.2
  refine ⟨t.card, fun i => w (t.equivFin.symm i), fun i => t.equivFin.symm i, fun i => hw _, ?_⟩
  rw [← h, hspan]
  congr 1
  refine (t.equivFin.symm.surjective.range_comp Subtype.val).trans Subtype.range_val

/-- The components of a product. -/
theorem decompose_smul_of_mem {w : ℤ × ℤ} {m : ChartSections E.sheaf M}
    (hm : m ∈ degreePart E.equivariance M w) (f : Functions M.1) (v : ℤ × ℤ) :
    (DirectSum.decompose (degreePart E.equivariance M) (f • m) (w + v) : ChartSections E.sheaf M) =
      (DirectSum.decompose (piece M.1) f v : Functions M.1) • m :=
  DirectSum.coe_decompose_map (piece M.1) (degreePart E.equivariance M)
    (f := LinearMap.toSpanSingleton (Functions M.1) _ m) (add_right_injective w)
    (fun _ _ hf => smul_mem_degreePart hf hm) f rfl

/-- Finitely generated sections over the charts are coherent. -/
theorem isCoherent_siteSections
    (hE : ∀ M, Module.Finite (Functions M.1) (ChartSections E.sheaf M)) :
    IsCoherent (siteSections E) := by
  refine ⟨fun {A B} c f g h hfg => ?_, fun {A B} ρ hρ y => ?_, fun {A B} ρ hρ x hx => ?_,
    fun A => ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext ?_)
    refine (congrArg (· • ChartSections.restrict E.sheaf (Hom.le h) m.1) hfg).trans ?_
    rw [add_smul, smul_assoc]
    rfl
  · obtain ⟨v, hv⟩ := exists_overlap_mem_piece A.chart B.chart
    obtain ⟨n, l, hl⟩ := ChartSections.exists_restrict_eq (Hom.le ρ) y.1
    have hn := SetLike.pow_mem_graded n hv
    refine ⟨n • v, _, hn, ⟨DirectSum.decompose (degreePart E.equivariance A.1) l (A.2 + n • v),
      SetLike.coe_mem _⟩, ?_, Subtype.ext ?_⟩
    · rw [map_pow]
      exact (isUnit_res_overlap (Hom.le ρ)).pow n
    · have hy := smul_mem_degreePart (one_mem_piece_neg (hρ ▸ Hom.mem ρ)) y.2
      rw [one_smul, neg_sub, add_sub_cancel] at hy
      have h := DirectSum.coe_decompose_map (degreePart E.equivariance A.1)
        (degreePart E.equivariance B.1) (f := ChartSections.restrict E.sheaf (Hom.le ρ))
        Function.injective_id (fun w m => restrict_mem_degreePart (Hom.le ρ)) l
        (k := A.2 + n • v) rfl
      rw [hl, DirectSum.decompose_of_mem_same _
        (smul_mem_degreePart (res_mem_piece (Hom.le ρ) hn) hy)] at h
      show Hom.fn ρ • ChartSections.restrict E.sheaf _ _ = _ • ChartSections.restrict E.sheaf _ y.1
      rw [hρ, one_smul, ChartSections.restrict_self]
      exact h.symm
  · obtain ⟨v, hv⟩ := exists_overlap_mem_piece A.chart B.chart
    have hx : Hom.fn ρ • ChartSections.restrict E.sheaf (Hom.le ρ) x.1 = 0 :=
      congrArg Subtype.val hx
    rw [hρ, one_smul] at hx
    obtain ⟨n, hn⟩ := ChartSections.exists_pow_smul_eq_zero (Hom.le ρ) hx
    refine ⟨n • v, _, SetLike.pow_mem_graded n hv, ?_, Subtype.ext ?_⟩
    · rw [map_pow]
      exact (isUnit_res_overlap (Hom.le ρ)).pow n
    · refine Eq.trans ?_ hn
      exact congrArg (overlap A.chart B.chart ^ n • ·) (ChartSections.restrict_self _ x.1)
  · have := hE A.1
    obtain ⟨n, w, x, hx, hspan⟩ := exists_homogeneous_generators (E := E) (M := A.1)
    refine ⟨n, fun i => w i - A.2, fun i => ⟨x i, (congrArg (x i ∈ degreePart E.equivariance A.1 ·)
      (add_sub_cancel A.2 (w i))).mpr (hx i)⟩, fun v y => ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (hspan.ge (Submodule.mem_top (x := y.1)))
    refine ⟨fun i => component A (c i) (w i - A.2) v, Subtype.ext ?_⟩
    refine (DirectSum.decompose_of_mem_same _ y.2).symm.trans ?_
    rw [← hc, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum,
      Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := decompose_smul_of_mem (hx i) (c i) (v - (w i - A.2))
    rw [show w i + (v - (w i - A.2)) = A.2 + v by abel] at h
    refine h.trans ?_
    exact congrArg (_ • ·) (ChartSections.restrict_self _ _).symm

theorem finite_of_isCoherent (h : IsCoherent (siteSections E)) (M : ChartSet s) :
    Module.Finite (Functions M.1) (ChartSections E.sheaf M) := by
  obtain ⟨n, w, x, hx⟩ := h.finite (M, 0)
  refine ⟨Submodule.fg_iff_exists_fin_generating_family.2 ⟨n, fun i => (x i).1,
    eq_top_iff.2 fun m _ => ?_⟩⟩
  have hle (v) : degreePart E.equivariance M v ≤ (Submodule.span (Functions M.1)
      (Set.range fun i => (x i).1)).restrictScalars ℂ := fun m hm => by
    obtain ⟨f, hf⟩ := hx v ⟨m, (congrArg (m ∈ degreePart E.equivariance M ·) (zero_add v)).mpr hm⟩
    have h : m = _ := (congrArg Subtype.val hf).trans (Submodule.coe_sum _ _ _)
    rw [h]
    refine sum_mem fun i _ => ?_
    show Hom.fn (f i) • ChartSections.restrict E.sheaf _ (x i).1 ∈ Submodule.span (Functions M.1) _
    rw [ChartSections.restrict_self]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact iSup_le hle ((isInternal_degreePart E M).submodule_iSup_eq_top.ge trivial)

/-- **An equivariant sheaf is coherent if and only if its sections over the charts are.** -/
theorem isCoherent_siteSections_iff :
    IsCoherent (siteSections E) ↔ Scheme.Modules.coherent E.sheaf := by
  have := E.quasicoherent
  exact ⟨fun h => ⟨E.quasicoherent, hasFiniteSections_of_iSup_eq_top openChart
    (isAffineOpen_chart _) (iSup_chart _) fun M =>
      ChartSections.finite_iff.1 (finite_of_isCoherent h M)⟩,
    fun h => isCoherent_siteSections fun M =>
      ChartSections.finite_iff.2 (h.2 _ (isAffineOpen_chart _ M))⟩

end Supplements.HilbertKTheory

end
