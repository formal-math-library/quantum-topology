import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Invariant.Proofs.Torsion
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.ClassDegrees
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.PairRelation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.PartClasses

/-!
# Counting torsion structures

The classes whose first Chern class pairs to zero with every periodic domain of a diagram embed,
by their degrees along the lower circles, in the cokernel of a nonsingular matrix with the columns
of the matrix of intersection numbers, where a set of columns in the span of the others is
replaced.  So when the torsion generators fall into as many parts as the absolute value of its
determinant, every torsion structure is that of a generator.

Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Section 10.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.hasChernPairing_zero_of_isTorsionAt`:
  the class of a torsion generator pairs to zero.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_mem_spinGenerators_of_torsion_parts`:
  the count.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.spinGenerators_nonempty_of_torsion_parts`:
  torsion structures.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_mem_part_of_torsion_parts`:
  torsion parts. -/

open scoped Manifold ContDiff

open Set Function Matrix HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.FlavourLevels FloerTheory.AbsoluteGrading
  FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- A vector orthogonal to the vectors that a matrix kills from the left has a multiple in the
image of the matrix. -/
theorem exists_smul_eq_mulVec {n m : Type*} [Fintype n] [Fintype m] (M : Matrix n m ℤ)
    {x : n → ℤ} (h : ∀ y, y ᵥ* M = 0 → y ⬝ᵥ x = 0) :
    ∃ t : ℤ, t ≠ 0 ∧ ∃ w, t • x = M *ᵥ w := by
  classical
  let Mq : Matrix n m ℚ := M.map Int.cast
  let xq : n → ℚ := fun i => x i
  have hmem : xq ∈ LinearMap.range Mq.mulVecLin := by
    by_contra hx
    obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    set c : n → ℚ := fun i => f (Pi.single i 1) with hc
    have hfc : ∀ v, f v = ∑ i, v i * c i := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp [hc, map_sum, map_smul]
    obtain ⟨⟨b, hb⟩, hbc⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors ℤ) c
    choose y hy using hbc
    have hy' : ∀ i, (y i : ℚ) = b * c i := fun i => by
      simpa [zsmul_eq_mul] using hy i
    refine hfx ?_
    have hzero : y ᵥ* M = 0 := funext fun j => by
      have hj : f (Mq *ᵥ Pi.single j 1) = 0 :=
        (Submodule.mem_bot ℚ).1 (hf ▸ Submodule.mem_map_of_mem ⟨_, rfl⟩)
      rw [hfc] at hj
      have : ((∑ i, y i * M i j : ℤ) : ℚ) = 0 := by
        push_cast
        simp only [hy', mul_assoc, ← Finset.mul_sum]
        rw [show ∑ i, c i * (M i j : ℚ) = ∑ i, (Mq *ᵥ Pi.single j 1) i * c i from
          Finset.sum_congr rfl fun i _ => by simp [Mq, mul_comm], hj, mul_zero]
      simpa [vecMul, dotProduct] using (Int.cast_eq_zero.1 this)
    have h0 : (b : ℚ) * f xq = 0 := by
      have := congrArg (fun z : ℤ => (z : ℚ)) (h y hzero)
      simp only [dotProduct, Int.cast_zero] at this
      push_cast at this
      rw [hfc, Finset.mul_sum, ← this]
      exact Finset.sum_congr rfl fun i _ => by simp [xq, hy']; ring
    exact (mul_eq_zero.1 h0).resolve_left (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hb))
  obtain ⟨v, hv⟩ := hmem
  obtain ⟨⟨t, ht⟩, htv⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  choose w hw using htv
  refine ⟨t, nonZeroDivisors.ne_zero ht, w, funext fun i => Int.cast_injective (α := ℚ) ?_⟩
  have hi := congrFun hv i
  simp only [mulVecLin_apply, mulVec, dotProduct, Mq, xq, Matrix.map_apply] at hi
  have hw' : ∀ j, (w j : ℚ) = t * v j := fun j => by simpa [zsmul_eq_mul] using hw j
  simp [mulVec, dotProduct, hw', ← hi, Finset.mul_sum, mul_left_comm]

/-- A torsion structure pairs to zero with every periodic domain of a diagram. -/
theorem hasChernPairing_zero_of_torsion {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (hs : HasTorsionChernClass o s) (D : AnalyticDiagram o) {P : D.Surface → ℤ}
    (hP : Manifold3.IsPeriodicDomain univ (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k))
      {D.basepoint} P) :
    HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion P 0) s 0 := by
  have hι := D.isDiagram.complexStructure
  have hsp := D.isDiagram.isPointed
  have : ConnectedSpace Y := hsp.isHeegaardSplitting.connectedSpace
  have he : extend D.inclusion P 0 ∘ D.inclusion = P :=
    funext fun x => hι.isEmbedding.injective.extend_apply P 0 x
  have hP' : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) {D.basepoint} P := hP
  have himg := Diag.isPeriodicDomain_image hι.isEmbedding (φ := extend D.inclusion P 0)
    (by rw [he]; exact hP')
  rw [image_univ, hι.range_eq, ← Manifold3.circleSet_comp, ← Manifold3.circleSet_comp,
    image_singleton] at himg
  obtain ⟨e, hfr, ho⟩ := SpinPairing.exists_positive_frame o
  obtain ⟨θ, hθ⟩ := Orientation.exists_isDual_of_isPeriodicDomain o hsp himg
  obtain ⟨k, hk⟩ := SpinAdmissible.exists_hasChernPairing o hfr ho
    (θ := fun y => (θ y : ℂ)) (continuous_subtype_val.comp θ.continuous)
    (fun y => Circle.norm_coe _) hθ s
  rwa [chernPairing_eq_zero hs hk] at hk

/-- **The class of a torsion generator** pairs to zero with every periodic domain. -/
theorem hasChernPairing_zero_of_isTorsionAt (D : AnalyticDiagram o)
    (hd : 0 < D.genus + 1 - 1) {x : D.Generator} (ht : IsTorsionAt (pointed D hd) x)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hx : x ∈ D.spinGenerators s) {Q : D.Surface → ℤ}
    (hQ : Manifold3.IsPeriodicDomain univ (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k))
      {D.basepoint} Q) :
    HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion Q 0) s 0 := by
  set P := pointed D hd
  have hD := D.isDiagram.isPointed
  have : ConnectedSpace Y := hD.isHeegaardSplitting.connectedSpace
  obtain ⟨e, he, ho⟩ := SpinPairing.exists_positive_frame o
  have hι := D.isDiagram.complexStructure
  obtain ⟨hS, -, -, -⟩ := GradingAgreement.isAttachingFamily_diagram D
  have : ConnectedSpace P.Surface := hS.connectedSpace
  have : CompactSpace P.Surface := hS.compactSpace
  have ha := P.isCurveFamily_lower
  have hb := P.isCurveFamily_upper
  -- a class from the generator to itself
  obtain ⟨φ, c, hf⟩ : ∃ (φ : WhitneyClass (torus (range ∘ P.lower)) (torus (range ∘ P.upper))
      x.1 x.1) (c : ℤ), IsDomain (range ∘ P.lower) (range ∘ P.upper) φ fun p => Q p + c := by
    rcases (show 2 ≤ P.d ∨ P.d = 1 by have := P.d_pos; omega) with h2 | h1
    · obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain h2 x hQ
      exact ⟨φ, 0, by simpa using hφ⟩
    · exact PointedDiagram.exists_isDomain_add_of_isPeriodicDomain h1 x.2 hQ
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb P.crosses φ
  have hμc : μ = 2 * c := by
    have h := ht _ ⟨φ, μ, fun _ => c, hμ, fun i => (hf (P.w i) (P.w_notMem i) _).2 (by
      show c = Q D.basepoint + c
      rw [hQ.2.1 D.basepoint rfl, zero_add]), rfl⟩
    simp [maslovDifference] at h
    omega
  -- the pairing read at the generator
  obtain ⟨p, hpu, hp⟩ := hx
  obtain ⟨⟨a, ha', hau⟩, b, hb', hbu⟩ := x.2
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a p).1 (hau.trans hpu.symm)
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff b a).1 (hbu.trans hau.symm)
  have ha'' : a = p ∘ π.symm := funext fun k => by simp [hπ]
  have hp' : IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) (D.inclusion ∘ a) s := by
    rw [ha'']
    exact SpinClass.isGeneratorSpinClass_comp_perm π.symm hp
  obtain ⟨w, hw, v, hv, hball, hvs⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hp'
  obtain ⟨K, hK, hKe⟩ := SpinPairing.exists_hasChernPairing_tuple (n := D.genus) hD he ho
    hι.contMDiff hι.isEmbedding hι.injective_mfderiv hι.range_eq ha hb P.crosses
    P.contMDiff_lower P.contMDiff_upper hw τ ha' (fun k => by simpa [hτ] using hb' (τ k)) hv hball
    hQ
  rw [hvs] at hK
  have hpm : pointMeasure (range ∘ P.lower) (range ∘ P.upper) Q x.1 =
      ∑ k, pointMeasureAt (range ∘ P.lower) (range ∘ P.upper) Q (a k) := by
    rw [← hau]
    exact IND.pointMeasure_mk _ _ _ _
  -- the index formula
  have hQreg : ∀ R ∈ regions (range ∘ P.lower) (range ∘ P.upper), ∀ q ∈ R,
      Q q = regionValue Q R := fun R hR q hq => by
    have hv : ∀ r ∈ R, Q r + c = regionValue (fun p => Q p + c) R := fun r hr =>
      hf.eqOn_region ha.isClosed_range hb.isClosed_range hR hr
    have hne : R.Nonempty := ⟨q, hq⟩
    rw [regionValue, dif_pos hne]
    linarith [hv q hq, hv _ hne.some_mem]
  let C : Cells.CurvePair P.Surface P.d := ⟨fun c => if c then P.upper else P.lower,
    fun c => by cases c <;> assumption, P.crosses⟩
  have hcross : ∀ q ∈ SymmetricProductSpace.points x.1,
      IsCrossing (range ∘ P.lower) (range ∘ P.upper) q := fun q hq =>
    (Cells.CurvePair.isCrossing_iff C).2
      (Cells.CurvePair.mem_crossings_of_mem_points (P := C) x.2 hq)
  have hidx := P.maslovIndex_eq_measures x x hμ hf
  rw [eulerMeasure_add_const ha hb P.crosses P.contMDiff_lower P.contMDiff_upper hQreg,
    pointMeasure_add_const Q c hcross, hpm] at hidx
  rw [show AlgebraicTopology.eulerCharacteristic P.Surface =
    AlgebraicTopology.eulerCharacteristic D.Surface from rfl,
    hS.eulerCharacteristic_eq_of_punctured] at hidx
  have hK0 : (K : ℚ) = 0 := by
    have hgd : (P.d : ℚ) = D.genus := by
      show ((D.genus + 1 - 1 : ℕ) : ℚ) = D.genus
      rw [Nat.add_sub_cancel]
    rw [hgd, hμc] at hidx
    push_cast at hKe hidx ⊢
    linear_combination hKe - hidx
  rwa [Int.cast_eq_zero.1 hK0] at hK

/-- **The count.**  Replace a set of columns in the span of the others of the matrix of
intersection numbers so that the determinant is not zero.  When at least as many parts as its
absolute value contain torsion generators, each class that pairs to zero with every periodic domain
is that of one of these generators. -/
theorem exists_mem_spinGenerators_of_torsion_parts (D : AnalyticDiagram o)
    (hd : 0 < D.genus + 1 - 1) (K : Finset (Fin (D.genus + 1 - 1)))
    (C : Matrix (Fin (D.genus + 1 - 1)) (Fin (D.genus + 1 - 1)) ℤ) (hC : C.det ≠ 0)
    (hM : ∀ w, ∃ w', (∀ k ∈ K, w' k = 0) ∧
      intersectionMatrix D.lower D.upper *ᵥ w = intersectionMatrix D.lower D.upper *ᵥ w')
    (hCM : ∀ i, ∀ k ∉ K, C i k = intersectionMatrix D.lower D.upper i k)
    {ι : Type*} (hcard : C.det.natAbs ≤ Nat.card ι) (rep : ι → D.Generator)
    (hrep : ∀ i, IsTorsionAt (pointed D hd) (rep i))
    (hinj : ∀ i j, rep j ∈ part (pointed D hd) (rep i) → i = j)
    {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (hs : ∀ P : D.Surface → ℤ,
      Manifold3.IsPeriodicDomain univ (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k))
        {D.basepoint} P → HasChernPairing o D.lowerBody D.upperBody
          (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
          (extend D.inclusion P 0) s 0) :
    ∃ i, rep i ∈ D.spinGenerators s := by
  classical
  set M := intersectionMatrix D.lower D.upper
  have hcard' : 0 < Nat.card ι := lt_of_lt_of_le (Int.natAbs_pos.2 hC) hcard
  have : Finite ι := Nat.finite_of_card_ne_zero hcard'.ne'
  obtain ⟨i₀⟩ := (Nat.card_pos_iff.1 hcard').1
  obtain ⟨v, hv, hvA⟩ := exists_classDegrees D (rep i₀)
  obtain ⟨hS, hla, hub, hab⟩ := GradingAgreement.isAttachingFamily_diagram D
  have : CompactSpace D.Surface := hS.compactSpace
  let T := {t : Manifold.VectorFieldClass (𝓡 3) Y // ∀ P : D.Surface → ℤ,
    Manifold3.IsPeriodicDomain univ (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k))
      {D.basepoint} P → HasChernPairing o D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (extend D.inclusion P 0) t 0}
  -- the vectors of the classes that pair to zero
  have horth : ∀ t t' : T, ∀ y, y ᵥ* M = 0 → y ⬝ᵥ (v t'.1 - v t.1) = 0 := fun t t' y hy => by
    obtain ⟨P, hP, hPy⟩ := exists_periodicDomain_of_vecMul_eq_zero hS hla hub hab hy
    rw [dotProduct_sub, hvA t'.1 P y hP hPy (t'.2 P hP), hvA t.1 P y hP hPy (t.2 P hP), sub_zero]
  -- the classes embed in the cokernel
  let Φ : T → (Fin (D.genus + 1 - 1) → ℤ) ⧸ LinearMap.range C.mulVecLin :=
    fun t => Submodule.Quotient.mk (v t.1)
  have hΦ : Injective Φ := fun t' t htt => by
    obtain ⟨u, hu⟩ := (Submodule.Quotient.eq _).1 htt
    rw [mulVecLin_apply] at hu
    obtain ⟨r, hr, w, hw⟩ := exists_smul_eq_mulVec M (horth t t')
    obtain ⟨w', hw'K, hww⟩ := hM w
    have hMC : ∀ z : Fin (D.genus + 1 - 1) → ℤ, (∀ k ∈ K, z k = 0) → C *ᵥ z = M *ᵥ z :=
      fun z hz => funext fun i => by
        simp only [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ K
        · simp [hz k hk]
        · simp [hCM i k hk]
    have hru : r • u = w' := by
      refine Matrix.eq_zero_of_mulVec_eq_zero hC (v := r • u - w') ?_ |> sub_eq_zero.1
      rw [mulVec_sub, mulVec_smul, hu, hw, hww, ← hMC w' hw'K, sub_self]
    have huK : ∀ k ∈ K, u k = 0 := fun k hk => by
      have := congrFun hru k
      simpa [hw'K k hk, hr] using this
    exact Subtype.ext ((hv t.1 t'.1 u (by rw [← hMC u huK, hu])).symm)
  have hquot : Finite ((Fin (D.genus + 1 - 1) → ℤ) ⧸ LinearMap.range C.mulVecLin) ∧
      Nat.card ((Fin (D.genus + 1 - 1) → ℤ) ⧸ LinearMap.range C.mulVecLin) = C.det.natAbs := by
    have h := Cᵀ.natCard_quotient_span_range
    rw [det_transpose, ← show LinearMap.range C.mulVecLin = Submodule.span ℤ (Set.range Cᵀ) from
      C.range_mulVecLin] at h
    exact ⟨Nat.finite_of_card_ne_zero (h ▸ Int.natAbs_ne_zero.2 hC), h⟩
  have := hquot.1
  have : Finite T := Finite.of_injective Φ hΦ
  -- the classes of the parts
  choose cls hcls using fun i => (SpinClass.existsUnique_mem_spinGenerators D (rep i)).exists
  let f : ι → T := fun i => ⟨cls i, fun P hP =>
    hasChernPairing_zero_of_isTorsionAt D hd (hrep i) (hcls i) hP⟩
  have hf : Injective f := fun i j hij => hinj i j ((mem_part_iff rfl).2
    (SpinClass.joined_of_mem_spinGenerators D (hcls i)
      (by rw [show cls i = cls j from congrArg Subtype.val hij]; exact hcls j)))
  have hbij : Bijective f := (Nat.bijective_iff_injective_and_card f).2 ⟨hf,
    le_antisymm (Nat.card_le_card_of_injective f hf)
      (((Nat.card_le_card_of_injective Φ hΦ).trans hquot.2.le).trans hcard)⟩
  obtain ⟨i, hi⟩ := hbij.2 ⟨s, hs⟩
  exact ⟨i, by rw [← show cls i = s from congrArg Subtype.val hi]; exact hcls i⟩

/-- **Torsion structures have generators.**  Replace a set of columns in the span of the others of
the matrix of intersection numbers so that the determinant is not zero.  When at least as many
parts as its absolute value contain torsion generators, every torsion structure has a
generator. -/
theorem spinGenerators_nonempty_of_torsion_parts (D : AnalyticDiagram o)
    (hd : 0 < D.genus + 1 - 1) (K : Finset (Fin (D.genus + 1 - 1)))
    (C : Matrix (Fin (D.genus + 1 - 1)) (Fin (D.genus + 1 - 1)) ℤ) (hC : C.det ≠ 0)
    (hM : ∀ w, ∃ w', (∀ k ∈ K, w' k = 0) ∧
      intersectionMatrix D.lower D.upper *ᵥ w = intersectionMatrix D.lower D.upper *ᵥ w')
    (hCM : ∀ i, ∀ k ∉ K, C i k = intersectionMatrix D.lower D.upper i k)
    {ι : Type*} (hcard : C.det.natAbs ≤ Nat.card ι) (rep : ι → D.Generator)
    (hrep : ∀ i, IsTorsionAt (pointed D hd) (rep i))
    (hinj : ∀ i j, rep j ∈ part (pointed D hd) (rep i) → i = j)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hs : HasTorsionChernClass o s) :
    (D.spinGenerators s).Nonempty := by
  obtain ⟨i, hi⟩ := exists_mem_spinGenerators_of_torsion_parts D hd K C hC hM hCM hcard rep
      hrep hinj
    fun P hP => hasChernPairing_zero_of_torsion hs D hP
  exact ⟨rep i, hi⟩

/-- **Every torsion part is one of those counted.** -/
theorem exists_mem_part_of_torsion_parts (D : AnalyticDiagram o)
    (hd : 0 < D.genus + 1 - 1) (K : Finset (Fin (D.genus + 1 - 1)))
    (C : Matrix (Fin (D.genus + 1 - 1)) (Fin (D.genus + 1 - 1)) ℤ) (hC : C.det ≠ 0)
    (hM : ∀ w, ∃ w', (∀ k ∈ K, w' k = 0) ∧
      intersectionMatrix D.lower D.upper *ᵥ w = intersectionMatrix D.lower D.upper *ᵥ w')
    (hCM : ∀ i, ∀ k ∉ K, C i k = intersectionMatrix D.lower D.upper i k)
    {ι : Type*} (hcard : C.det.natAbs ≤ Nat.card ι) (rep : ι → D.Generator)
    (hrep : ∀ i, IsTorsionAt (pointed D hd) (rep i))
    (hinj : ∀ i j, rep j ∈ part (pointed D hd) (rep i) → i = j)
    {x : D.Generator} (hx : IsTorsionAt (pointed D hd) x) :
    ∃ i, x ∈ part (pointed D hd) (rep i) := by
  obtain ⟨s, hs⟩ := (SpinClass.existsUnique_mem_spinGenerators D x).exists
  obtain ⟨i, hi⟩ := exists_mem_spinGenerators_of_torsion_parts D hd K C hC hM hCM hcard rep
      hrep hinj
    fun P hP => hasChernPairing_zero_of_isTorsionAt D hd hx hs hP
  exact ⟨i, (mem_part_iff rfl).2 (SpinClass.joined_of_mem_spinGenerators D hi hs)⟩

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
