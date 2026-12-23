import Canon.Lemmas.DrinfeldCenter.EmbeddingClass
import Canon.Lemmas.TensorCat.CentralizerRank
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.GradingFPdim
import Canon.Lemmas.TensorCat.SurjectiveFunctorFPdim
import Canon.Lemmas.TensorCat.UniversalGrading.Centralizer
import Canon.Lemmas.TensorCat.UniversalGrading.CharacterDual
import Canon.Lemmas.TensorCat.UniversalGrading.PointedSimple

/-!
# Fusion subcategories of at least half the dimension

Let `P` be a fusion subcategory of a braided fusion category `C` with `FPdim C ≤ 2 FPdim P`. The
regular element of `P` acts on the classes of simple objects of `C`, and the inequality of Cauchy
and Schwarz for the orbit of a simple object `x` outside `P` shows that all summands of `x ⊗ x*` lie
in `P` and that every simple object outside `P` occurs in the product of `x` with an object of `P`.
So if `C` is nondegenerate, the centralizer of `P` has at most two simple objects, all of them
invertible.

## Main results

* `FurtherProofs.EmergentFermions.fusionCoeff_of_FPdimCat_le_two_mul`: the two statements on
  simple objects outside `P`.
* `FurtherProofs.EmergentFermions.isInvertible_of_centralizer`: simple objects that centralize `P`
  are invertible.
* `FurtherProofs.EmergentFermions.FPdimCat_le_two_of_centralizer`: a fusion category embedded in
  the centralizer of `P` has dimension at most two.
* `FurtherProofs.EmergentFermions.nonempty_iso_unit_of_centralizer`: if `P` has the dimension of
  `C`, the unit is the only simple object of such a category.
-/

universe w v₁ v u₁ u

open CategoryTheory Limits MonoidalCategory TensorCat

namespace FurtherProofs.EmergentFermions

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  (P : ObjectProperty C) [IsThickMonoidal P] [IsFusion k P.FullSubcategory]

/-- **Simple objects outside a fusion subcategory `P` of at least half the dimension.** The summands
of `x ⊗ x*` lie in `P`, and every simple object outside `P` occurs in the product of `x` with an
object of `P`. -/
theorem fusionCoeff_of_FPdimCat_le_two_mul
    (h : FPdimCat k C ≤ 2 * FPdimCat k P.FullSubcategory) (x : SimpleClass C) (hx : ¬ P x.out) :
    (∀ a : SimpleClass C, fusionCoeff k a.out x.out x.out ≠ 0 → P a.out) ∧
      ∀ y : SimpleClass C, ¬ P y.out →
        ∃ a : SimpleClass C, P a.out ∧ fusionCoeff k a.out x.out y.out ≠ 0 := by
  classical
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have := IsLocallyFinite.hasKernels k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨hone, hdual, hmul⟩ := IsThickMonoidal.isFusionClosed_out (k := k) hsplit P
  let d : SimpleClass C → ℝ := fun a => FPdim a.out
  let N : SimpleClass C → SimpleClass C → SimpleClass C → ℝ := fun a b c =>
    (fusionCoeff k a.out b.out c.out : ℝ)
  let S : Finset (SimpleClass C) := Finset.univ.filter fun a => P a.out
  let D : ℝ := ∑ a ∈ S, d a ^ 2
  let c : SimpleClass C → ℝ := fun y => ∑ a ∈ S, d a * N a x y
  have hd : ∀ a, 1 ≤ d a := fun a =>
    FrobeniusPerron.one_le_FPdim k a.out (Simple.not_isZero _)
  have hN0 : ∀ a b c, 0 ≤ N a b c := fun a b c => Nat.cast_nonneg _
  have hmemS : ∀ a, a ∈ S ↔ P a.out := fun a => by simp [S]
  have hfrob : ∀ a b c, N (SimpleClass.dual k a) c b = N a b c := fun a b c => by
    simp only [N, SimpleClass.fusionCoeff_frobenius_of_split k hsplit a b c]
  have hcomm : ∀ a b c, N a b c = N b a c := fun a b c => by
    simp only [N, fusionCoeff_comm k a.out b.out c.out]
  have hreg : ∀ a c, ∑ b, N a b c * d b = d a * d c := fun a c =>
    FrobeniusPerron.sum_fusionCoeff_mul_FPdim k a c
  have hprod : ∀ a b, ∑ c, N a b c * d c = d a * d b := fun a b =>
    (FrobeniusPerron.FPdim_out_mul_out k a b).symm
  have hmulS : ∀ a b c, a ∈ S → b ∈ S → N a b c ≠ 0 → c ∈ S := fun a b c ha hb hN => by
    rw [hmemS] at ha hb ⊢
    exact hmul a b c ha hb (by simpa [N] using hN)
  have hdualS : ∀ a, a ∈ S → SimpleClass.dual k a ∈ S := fun a ha => by
    rw [hmemS] at ha ⊢
    exact hdual a ha
  have hd0 : ∀ a, 0 < d a := fun a => lt_of_lt_of_le one_pos (hd a)
  have hc0 : ∀ y, 0 ≤ c y := fun y =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hd0 a).le (hN0 _ _ _)
  have hcd : ∑ y, c y * d y = D * d x := by
    calc ∑ y, c y * d y = ∑ a ∈ S, d a * ∑ y, N a x y * d y := by
          simp only [c, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => by ring
      _ = D * d x := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by rw [hprod]; ring
  have hSreg : ∀ b ∈ S, ∀ u, ∑ a ∈ S, N (SimpleClass.dual k b) a u * d a =
      if u ∈ S then d b * d u else 0 := fun b hb u => by
    split_ifs with hu
    · have hdb : d (SimpleClass.dual k b) = d b := FrobeniusPerron.FPdim_dual_out k b
      rw [← hdb, ← hreg]
      refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha => ?_
      by_contra hne
      refine ha (hmulS b u a hb hu fun h0 => hne ?_)
      rw [hfrob b u a, h0, zero_mul]
    · refine Finset.sum_eq_zero fun a ha => ?_
      have : N (SimpleClass.dual k b) a u = 0 := by
        by_contra hne
        exact hu (hmulS _ a u (hdualS b hb) ha hne)
      rw [this, zero_mul]
  have hassoc : ∀ a b, ∑ y, N b x y * N a x y =
      ∑ u, N (SimpleClass.dual k b) a u * N u x x := fun a b => by
    have h1 := SimpleClass.fusionCoeff_assoc_of_split k hsplit (SimpleClass.dual k b) a x x
    calc ∑ y, N b x y * N a x y = ∑ y, N a x y * N (SimpleClass.dual k b) y x :=
          Finset.sum_congr rfl fun y _ => by rw [hfrob, mul_comm]
      _ = ∑ u, N (SimpleClass.dual k b) a u * N u x x := by
          simp only [N]
          exact_mod_cast h1.symm
  have hcc : ∑ y, c y ^ 2 = D * c x := by
    calc ∑ y, c y ^ 2 = ∑ y, ∑ b ∈ S, ∑ a ∈ S, d b * N b x y * (d a * N a x y) :=
          Finset.sum_congr rfl fun y _ => by rw [pow_two, Finset.sum_mul_sum]
      _ = ∑ b ∈ S, ∑ a ∈ S, d b * d a * ∑ y, N b x y * N a x y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ b ∈ S, ∑ u, d b * (∑ a ∈ S, N (SimpleClass.dual k b) a u * d a) * N u x x := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_congr rfl fun a _ => by rw [hassoc, Finset.mul_sum], Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ b ∈ S, d b ^ 2 * c x := by
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [← Finset.sum_subset (Finset.subset_univ S) fun u _ hu => by
            rw [hSreg b hb, if_neg hu, mul_zero, zero_mul], Finset.mul_sum]
          exact Finset.sum_congr rfl fun u hu => by rw [hSreg b hb, if_pos hu]; ring
      _ = D * c x := (Finset.sum_mul _ _ _).symm
  have hreg2 : ∀ T : Finset (SimpleClass C), ∑ a ∈ T, d a * N a x x ≤ d x ^ 2 := fun T => by
    calc ∑ a ∈ T, d a * N a x x ≤ ∑ a, d a * N a x x :=
          Finset.sum_le_univ_sum_of_nonneg fun a => mul_nonneg (hd0 a).le (hN0 _ _ _)
      _ = ∑ a, N x a x * d a := Finset.sum_congr rfl fun a _ => by rw [hcomm, mul_comm]
      _ = d x ^ 2 := by rw [hreg, pow_two]
  have hcx : c x ≤ d x ^ 2 := hreg2 S
  have hcS : ∀ y ∈ S, c y = 0 := fun y hy => Finset.sum_eq_zero fun a ha => by
    have : N a x y = 0 := by
      by_contra hne
      rw [← hfrob] at hne
      exact hx ((hmemS x).1 (hmulS _ y x (hdualS a ha) hy hne))
    rw [this, mul_zero]
  have hDpos : 0 < D := Finset.sum_pos (fun a _ => pow_pos (hd0 a) 2)
    ⟨SimpleClass.unit k C, (hmemS _).2 hone⟩
  have hdim : ∑ a, d a ^ 2 ≤ 2 * D := by
    have h1 : FPdimCat k P.FullSubcategory = D := by
      rw [FPdimCat_fullSubcategory k P, ← Finset.sum_filter]
    rwa [h1, FPdimCat, finsum_eq_sum_of_fintype] at h
  let O : Finset (SimpleClass C) := Finset.univ.filter fun y => c y ≠ 0
  let E : ℝ := ∑ y ∈ O, d y ^ 2
  have hOS : ∀ y ∈ O, y ∉ S := fun y hy hyS => (Finset.mem_filter.1 hy).2 (hcS y hyS)
  have hcs : (D * d x) ^ 2 ≤ D * c x * E := by
    have h1 : ∑ y ∈ O, c y * d y = D * d x := by
      rw [← hcd]
      exact Finset.sum_subset (Finset.subset_univ O) fun y _ hy => by
        rw [not_not.1 fun h0 => hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, h0⟩), zero_mul]
    rw [← h1, ← hcc]
    exact (Finset.sum_mul_sq_le_sq_mul_sq O c d).trans (mul_le_mul_of_nonneg_right
      (Finset.sum_le_univ_sum_of_nonneg fun y => sq_nonneg _)
      (Finset.sum_nonneg fun y _ => sq_nonneg _))
  have hout : ∀ T : Finset (SimpleClass C), (∀ y ∈ T, y ∉ S) → ∑ y ∈ T, d y ^ 2 ≤ D :=
    fun T hT => by
      have h1 : ∑ y ∈ T, d y ^ 2 + D ≤ ∑ a, d a ^ 2 := by
        rw [← Finset.sum_union (Finset.disjoint_left.2 hT)]
        exact Finset.sum_le_univ_sum_of_nonneg fun a => sq_nonneg _
      linarith
  have hE : E ≤ D := hout O hOS
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun y _ => sq_nonneg _
  have hxx : 0 < d x ^ 2 := pow_pos (hd0 x) 2
  have hcx' : d x ^ 2 ≤ c x := by
    by_contra! hlt
    nlinarith [mul_le_mul_of_nonneg_left hE (mul_nonneg hDpos.le (hc0 x)),
      mul_lt_mul_of_pos_left hlt (mul_pos hDpos hDpos)]
  have hDE : D ≤ E := by
    by_contra! hlt
    nlinarith [mul_le_mul_of_nonneg_left hcx (mul_nonneg hDpos.le hE0),
      mul_lt_mul_of_pos_left hlt (mul_pos hDpos hxx)]
  refine ⟨fun a ha => ?_, fun y hy => ?_⟩
  · by_contra haP
    have haS : a ∉ S := fun h => haP ((hmemS a).1 h)
    have hpos : 0 < d a * N a x x := mul_pos (hd0 a) (Nat.cast_pos.2 (Nat.pos_of_ne_zero ha))
    have h1 : ∑ b ∈ insert a S, d b * N b x x ≤ d x ^ 2 := hreg2 _
    rw [Finset.sum_insert haS] at h1
    exact absurd h1 (not_le.2 (by linarith))
  · by_contra! hcon
    have hcy : c y = 0 := Finset.sum_eq_zero fun a ha => by
      simp only [N, hcon a ((hmemS a).1 ha), Nat.cast_zero, mul_zero]
    have h1 := hout (insert y O) fun z hz => by
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact fun h => hy ((hmemS z).1 h)
      · exact hOS z hz
    have hyO : y ∉ O := fun h => (Finset.mem_filter.1 h).2 hcy
    rw [Finset.sum_insert hyO] at h1
    linarith [pow_pos (hd0 y) 2]

variable [CharZero k]

/-- **A simple object that centralizes a fusion subcategory of at least half the dimension is
invertible**, in a nondegenerate braided fusion category. -/
theorem isInvertible_of_centralizer (hC : HasTrivialMugerCenter C)
    (h : FPdimCat k C ≤ 2 * FPdimCat k P.FullSubcategory) (w : C) [Simple w]
    (hw : centralizer P w) : IsInvertible w := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have hle : adjointPart k C ≤ P := (adjointPart_le_iff k P).2 fun x => by
    by_cases hx : P x.out
    · exact P.prop_tensor hx ((IsThickMonoidal.isFusionClosed_out (k := k) hsplit P).dual_mem x hx)
    · refine IsThickMonoidal.prop_of_forall_out k P fun a ha => ?_
      refine (fusionCoeff_of_FPdimCat_le_two_mul k P h x hx).1 a ?_
      rwa [SimpleClass.fusionCoeff_dual_frobenius]
  rw [← maximalPointedSubcategory_iff_isInvertible k w, ← centralizer_adjointPart k hC]
  exact fun Y hY => hw Y (hle Y hY)

/-- A simple object other than the unit that centralizes a fusion subcategory `P` of at least half
the dimension has monodromy `-1` with every simple object outside `P`. -/
theorem monodromyScalar_eq_neg_one_of_centralizer (hC : HasTrivialMugerCenter C)
    (h : FPdimCat k C ≤ 2 * FPdimCat k P.FullSubcategory) (w : C) [Simple w]
    (hw : centralizer P w) (hw1 : IsEmpty (w ≅ 𝟙_ C)) (y : SimpleClass C) (hy : ¬ P y.out) :
    monodromyScalar k w y.out = -1 := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have hinv := isInvertible_of_centralizer k P hC h w hw
  obtain ⟨hone, hdual, -⟩ := IsThickMonoidal.isFusionClosed_out (k := k) hsplit P
  have hP : ∀ a : SimpleClass C, P a.out → monodromyScalar k w a.out = 1 := fun a ha =>
    (monodromyScalar_eq_one_iff hinv a.out).2 (hw _ ha)
  have hmul : ∀ a b c : SimpleClass C, fusionCoeff k a.out b.out c.out ≠ 0 →
      monodromyScalar k w c.out = monodromyScalar k w a.out * monodromyScalar k w b.out :=
    fun a b c hN => by
      obtain ⟨f, hf⟩ := (exists_hom_ne_zero_iff k c _).2 hN
      exact monodromyScalar_eq_mul_of_hom hinv f hf
  have hconst : ∀ a b : SimpleClass C, ¬ P a.out → ¬ P b.out →
      monodromyScalar k w b.out = monodromyScalar k w a.out := fun a b ha hb => by
    obtain ⟨c, hc, hN⟩ := (fusionCoeff_of_FPdimCat_le_two_mul k P h a ha).2 b hb
    rw [hmul c a b hN, hP c hc, one_mul]
  have hne : monodromyScalar k w y.out ≠ 1 := fun h1 => by
    refine hw1.elim (eq_unit_of_forall_centralize_simple k hC w fun Z => ?_).some
    rw [← monodromyScalar_eq_one_iff (k := k) hinv]
    by_cases hZ : P Z.out
    · exact hP Z hZ
    · rw [hconst y Z hy hZ, h1]
  have hy' : ¬ P (SimpleClass.dual k y).out := fun h0 => hy (by
    have := hdual _ h0
    rwa [SimpleClass.dual_dual_of_split k hsplit] at this)
  have hsq := hmul y (SimpleClass.dual k y) (SimpleClass.unit k C) (by
    rw [SimpleClass.fusionCoeff_dual_unit]
    exact one_ne_zero)
  rw [hP _ hone, hconst y _ hy hy'] at hsq
  exact (mul_self_eq_one_iff.1 hsq.symm).resolve_left hne

/-- Two simple objects other than the unit that centralize a fusion subcategory of at least half the
dimension are isomorphic. -/
theorem nonempty_iso_of_centralizer (hC : HasTrivialMugerCenter C)
    (h : FPdimCat k C ≤ 2 * FPdimCat k P.FullSubcategory) (w w' : C) [Simple w] [Simple w']
    (hw : centralizer P w) (hw' : centralizer P w') (hw1 : IsEmpty (w ≅ 𝟙_ C))
    (hw1' : IsEmpty (w' ≅ 𝟙_ C)) : Nonempty (w ≅ w') := by
  have hinv := isInvertible_of_centralizer k P hC h w hw
  have key : ∀ v : C, Simple v → centralizer P v → IsEmpty (v ≅ 𝟙_ C) →
      Nonempty (w ⊗ v ≅ 𝟙_ C) := fun v _ hv hv1 => by
    have hinv' := isInvertible_of_centralizer k P hC h v hv
    have := hinv.simple_tensor_left k v
    refine eq_unit_of_forall_centralize_simple k hC (w ⊗ v) fun Z => ?_
    rw [← monodromyScalar_eq_one_iff (k := k) (hinv.tensor hinv'),
      monodromyScalar_tensor_left hinv hinv']
    by_cases hZ : P Z.out
    · rw [(monodromyScalar_eq_one_iff hinv Z.out).2 (hw _ hZ),
        (monodromyScalar_eq_one_iff hinv' Z.out).2 (hv _ hZ), one_mul]
    · rw [monodromyScalar_eq_neg_one_of_centralizer k P hC h w hw hw1 Z hZ,
        monodromyScalar_eq_neg_one_of_centralizer k P hC h v hv hv1 Z hZ, neg_mul_neg, one_mul]
  obtain ⟨e⟩ := key w inferInstance hw hw1
  obtain ⟨e'⟩ := key w' inferInstance hw' hw1'
  exact ⟨(ρ_ w).symm ≪≫ whiskerLeftIso w e'.symm ≪≫ (α_ w w w').symm ≪≫
    whiskerRightIso e w' ≪≫ λ_ w'⟩

variable {W : Type u₁} [Category.{v₁} W] [Preadditive W] [Linear k W] [MonoidalCategory W]
  [IsFusion k W] (G : W ⥤ C) [G.Monoidal] [G.Additive] [G.Linear k] [G.Full] [G.Faithful]

omit [CharZero k] in
/-- **Only sums of the unit centralize a fusion subcategory of full dimension** in a nondegenerate
braided fusion category. -/
theorem nonempty_iso_unit_of_centralizer (hC : HasTrivialMugerCenter C)
    (h : FPdimCat k C ≤ FPdimCat k P.FullSubcategory) (hG : ∀ w, centralizer P (G.obj w)) (w : W)
    [Simple w] : Nonempty (w ≅ 𝟙_ W) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := essSurj_of_FPdimCat_le k P.ι h
  have := simple_map_of_full k G w
  obtain ⟨e⟩ := eq_unit_of_forall_centralize_simple k hC (G.obj w) fun Z =>
    hG w _ (P.prop_of_iso (P.ι.objObjPreimageIso Z.out) (P.ι.objPreimage Z.out).2)
  exact ⟨G.preimageIso (e ≪≫ Functor.Monoidal.εIso G)⟩

/-- **At most two dimensions centralize a fusion subcategory of at least half the dimension** in a
nondegenerate braided fusion category. -/
theorem FPdimCat_le_two_of_centralizer (hC : HasTrivialMugerCenter C)
    (h : FPdimCat k C ≤ 2 * FPdimCat k P.FullSubcategory) (hG : ∀ w, centralizer P (G.obj w)) :
    FPdimCat k W ≤ 2 := by
  classical
  have := IsLocallyFinite.hasKernels k W
  have hfin : Finite (SimpleClass W) := SimpleClass.finite_of_isFiniteAbelian k W
  let _ : Fintype (SimpleClass W) := Fintype.ofFinite _
  let := IsLocallyFinite.toAbelian k C
  have := preservesFiniteLimits_of_isSemisimple k G
  have := preservesFiniteColimits_of_isSemisimple k G
  have hs : ∀ a : SimpleClass W, Simple (G.obj a.out) := fun a =>
    simple_map_of_full k G a.out
  have hdim : ∀ a : SimpleClass W, FPdim a.out = 1 := fun a => by
    rw [← FrobeniusPerron.FPdim_map_obj k k G, ← FrobeniusPerron.isInvertible_iff_FPdim_eq_one k]
    exact isInvertible_of_centralizer k P hC h _ (hG _)
  rw [FPdimCat, finsum_eq_sum_of_fintype]
  simp only [hdim, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hne : ∀ a : SimpleClass W, a ≠ SimpleClass.unit k W → IsEmpty (G.obj a.out ≅ 𝟙_ C) :=
    fun a ha => ⟨fun e => ha (SimpleClass.eq_of_nonempty_out_iso
      ⟨G.preimageIso (e ≪≫ Functor.Monoidal.εIso G) ≪≫
        (SimpleClass.nonempty_unit_out_iso k).some.symm⟩)⟩
  have hcard : ∃ b : SimpleClass W, Finset.univ ⊆ {SimpleClass.unit k W, b} := by
    by_cases hb : ∃ b : SimpleClass W, b ≠ SimpleClass.unit k W
    · obtain ⟨b, hb⟩ := hb
      refine ⟨b, fun a _ => ?_⟩
      by_cases ha : a = SimpleClass.unit k W
      · simp [ha]
      · have hab := nonempty_iso_of_centralizer k P hC h _ _ (hG a.out) (hG b.out) (hne a ha)
          (hne b hb)
        rw [SimpleClass.eq_of_nonempty_out_iso (hab.map G.preimageIso)]
        simp
    · push Not at hb
      exact ⟨SimpleClass.unit k W, fun a _ => by simp [hb a]⟩
  obtain ⟨b, hb⟩ := hcard
  exact_mod_cast (Finset.card_le_card hb).trans Finset.card_le_two

end FurtherProofs.EmergentFermions
