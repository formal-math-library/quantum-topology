/-
The Floer cohomology of the nested matching of two points with itself, with its dot.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.ClassValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.IsolatedSign
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.TwoSphere.Pair

/-!
# The cohomology of one circle

The spheres over the two half circles meet in two points, whose degrees differ by two.  For almost
every slope exactly one disc between them has this slope at its centre, so the dot leads from one
point to the other.

## Main results

* `SeidelSmith.exists_basis_dottedClass`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov FloerAnalysis Function HeegaardFloer Metric Set
open SymplecticKhovanov
open scoped ContDiff ENNReal Manifold Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

variable {C A B : GradedSubmanifold 1}

/-- The diagonal entry determines the points in which the two spheres meet. -/
theorem eq_of_mem_lens {y z : Slice 1} (hy₀ : y ∈ lens (-1) '' hermitianSphere)
    (hy₁ : y ∈ lens 1 '' hermitianSphere) (hz₀ : z ∈ lens (-1) '' hermitianSphere)
    (hz₁ : z ∈ lens 1 '' hermitianSphere) (h : entry 0 0 y = entry 0 0 z) : y = z := by
  obtain ⟨hy, hy0⟩ := mem_hermitianSphere_of_mem_lens hy₀ hy₁
  obtain ⟨hz, hz0⟩ := mem_hermitianSphere_of_mem_lens hz₀ hz₁
  exact slice_one_ext (hy0.trans hz0.symm)
    ((entry_of_diagonal hy hy0).1.trans (entry_of_diagonal hz hz0).1.symm) h

/-- **The two common points.** -/
theorem IsLensPair.exists_poles {M : Type*} {ι : M → Slice 1} (h : IsLensPair C A B)
    (hι : Injective ι) (hr : range ι = fibre 1 fun k => (symmetricPoints 1 k : ℂ)) :
    ∃ a b : ↥(ι ⁻¹' A.carrier ∩ ι ⁻¹' B.carrier), entry 0 0 (ι a) = -1 ∧ entry 0 0 (ι b) = 1 ∧
      ∀ x, x = a ∨ x = b := by
  have h1 : ∀ c : ℂ, c ^ 2 = 1 → ‖c‖ = 1 → c.im = 0 →
      ∃ a : ↥(ι ⁻¹' A.carrier ∩ ι ⁻¹' B.carrier), entry 0 0 (ι a) = c := fun c hc hc' h0 => by
    have h2 : ∀ r : ℝ, r ^ 2 = 1 → ofEntries (0, 0, c) ∈ lens r '' hermitianSphere := fun r hr =>
      (mem_image_lens_iff hr).2 (by simp [entry_zero_one_ofEntries, entry_one_zero_ofEntries,
        entry_zero_zero_ofEntries, hc, hc', h0])
    obtain ⟨x, hx⟩ : ofEntries (0, 0, c) ∈ range ι := by
      rw [hr, mem_fibre_one_iff]
      simp [entry_zero_one_ofEntries, entry_zero_zero_ofEntries, hc]
    refine ⟨⟨x, ?_, ?_⟩, hx ▸ entry_zero_zero_ofEntries _⟩
    · rw [mem_preimage, hx, h.carrier_fst]
      exact h2 _ (by norm_num)
    · rw [mem_preimage, hx, h.carrier_snd]
      exact h2 _ (one_pow 2)
  obtain ⟨a, ha⟩ := h1 (-1) (by norm_num) (by simp) (by simp)
  obtain ⟨b, hb⟩ := h1 1 (by norm_num) (by simp) (by simp)
  have h2 : ∀ x y : ↥(ι ⁻¹' A.carrier ∩ ι ⁻¹' B.carrier), entry 0 0 (ι x) = entry 0 0 (ι y) →
      x = y := fun x y hxy => Subtype.ext (hι (eq_of_mem_lens (h.carrier_fst.subset x.2.1)
        (h.carrier_snd.subset x.2.2) (h.carrier_fst.subset y.2.1) (h.carrier_snd.subset y.2.2) hxy))
  refine ⟨a, b, ha, hb, fun x => ?_⟩
  obtain ⟨hx, h3⟩ := mem_hermitianSphere_of_mem_lens (h.carrier_fst.subset x.2.1)
    (h.carrier_snd.subset x.2.2)
  obtain ⟨-, h4, h5⟩ := entry_of_diagonal hx h3
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h5) with h6 | h6
  · exact .inr (h2 x b (h4.trans (by rw [h6, hb, Complex.ofReal_one])))
  · exact .inl (h2 x a (h4.trans (by rw [h6, ha, Complex.ofReal_neg, Complex.ofReal_one])))

/-- The centre of the strip is that of the disc. -/
theorem stripForm_centre {X : Type*} [TopologicalSpace X] (u : C(closedBall (0 : ℂ) 1, X)) :
    stripForm u PointCondition.centre = diskExtension u 0 := by
  have h : Complex.exp (Real.pi * Complex.I * 2⁻¹) = Complex.I := by
    rw [← div_eq_mul_inv, mul_div_right_comm]
    exact Complex.exp_pi_div_two_mul_I
  simp [stripForm, stripMap, PointCondition.centre, h]

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (Fin (2 * 1) → ℂ) M] {ι : M → Slice 1}

/-- **The slope** in terms of the entries. -/
theorem mem_fibre_lineCondition_iff (hv : ∀ i j, ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℂ) 𝓘(ℝ, ℂ) ∞
      fun x => rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) 0 i j) {x : M} {c : ℂ}
    (hx : ι x ∈ fibre 1 fun k => (symmetricPoints 1 k : ℂ)) (h1 : 1 + entry 0 0 (ι x) ≠ 0) :
    x ∈ (lineCondition _ hv).fibre c ↔ entry 1 0 (ι x) = c * (1 + entry 0 0 (ι x)) := by
  have h2 := (rootValue_mem (injective_symmetricPoints 1) hx 0).2
  have h3 : rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) 0 0 0 =
      -(1 + entry 0 0 (ι x)) := by
    rw [rootValue_one, neg_add']
    rfl
  have h4 : rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) 0 1 0 = -entry 1 0 (ι x) := by
    rw [rootValue_one]
    rfl
  have h5 : rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) 0 0 ≠ 0 := fun h => by
    rw [h, Pi.zero_apply, eq_comm, neg_eq_zero] at h3
    exact h1 h3
  have h6 := slope_mul h2 h5 0
  rw [h3, h4, mul_neg, neg_inj] at h6
  exact ⟨fun h => h6.symm.trans (congrArg (· * _) h.2), fun h =>
    ⟨h5, mul_right_cancel₀ h1 (h6.trans h)⟩⟩

variable [IsManifold 𝓘(ℝ, Fin (2 * 1) → ℂ) ∞ M]

/-- **The disc with a given slope** at its centre exists and is unique. -/
theorem IsLensPair.exists_disc (h : IsLensPair C A B) (hι : IsKahlerEmbedding (d := 2 * 1) ι)
    (hr : range ι = fibre 1 fun k => (symmetricPoints 1 k : ℂ))
    (hv : ∀ i j, ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℂ) 𝓘(ℝ, ℂ) ∞
      fun x => rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) 0 i j) {a b : M}
    (ha : a ∈ ι ⁻¹' A.carrier ∩ ι ⁻¹' B.carrier) (hb : b ∈ ι ⁻¹' A.carrier ∩ ι ⁻¹' B.carrier)
    (ha' : entry 0 0 (ι a) = -1) (hb' : entry 0 0 (ι b) = 1) {c : ℂ} (hc : c ≠ 0) :
    ∃ u, IsDiscBetween (ι ⁻¹' A.carrier) (ι ⁻¹' B.carrier) (complexStructurePath (d := 2 * 1) M)
        a b u ∧ stripForm u PointCondition.centre ∈ (lineCondition _ hv).fibre c ∧
      ∀ v, IsDiscBetween (ι ⁻¹' A.carrier) (ι ⁻¹' B.carrier)
        (complexStructurePath (d := 2 * 1) M) a b v →
          stripForm v PointCondition.centre ∈ (lineCondition _ hv).fibre c → v = u := by
  rw [h.carrier_fst, h.carrier_snd] at ha hb ⊢
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨f, t, hf, ht, hft, hs⟩ := exists_isLensDisc hc
  have hf0 := hf.mem_right (-Complex.I) (by simp) (by simp)
  have hf0' := hf.mem_left (-Complex.I) (by simp) (by simp)
  have hf1 := hf.mem_right Complex.I (by simp) (by simp)
  have hf1' := hf.mem_left Complex.I (by simp) (by simp)
  obtain ⟨h2, h3⟩ : entry 0 0 (f (-Complex.I)) = -1 ∧ entry 0 0 (f Complex.I) = 1 := by
    rcases hf.eq_or_exists with h1 | ⟨h2, h3, -⟩
    · have h4 := (hf.entry_ne_zero ht hft h0).1
      rw [h1 0 (ball_subset_closedBall h0)] at h4
      exact (h4 (mem_hermitianSphere_of_mem_lens hf1 hf1').2).elim
    · exact ⟨h2, h3⟩
  obtain ⟨u, hu, huf⟩ := exists_isDiscBetween_of_isLensDisc hι hr hf
    (eq_of_mem_lens ha.1 ha.2 hf0 hf0' (ha'.trans h2.symm))
    (eq_of_mem_lens hb.1 hb.2 hf1 hf1' (hb'.trans h3.symm))
  have h4 : ι (diskExtension u 0) = f 0 :=
    (congrArg ι (diskExtension_apply u ⟨0, ball_subset_closedBall h0⟩)).trans (huf _)
  refine ⟨u, hu, ?_, fun v hv' hvc => ?_⟩
  · rw [stripForm_centre, mem_fibre_lineCondition_iff hv (hr ▸ mem_range_self _), h4, hs]
    rw [h4]
    exact hf.one_add_entry_ne_zero ht hft h0
  · have hg := isLensDisc_comp hι hr hv'
    obtain ⟨t', ht', hgt⟩ : ∃ t' : ℝ, |t'| < 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
        entry 0 0 ((ι ∘ diskExtension v) z) = -Complex.I * diskTranslationFun t' z := by
      rcases hg.eq_or_exists with h5 | ⟨-, -, h5⟩
      · have h6 : ι a = ι b := (congrArg ι ((diskExtension_apply v ⟨-Complex.I, by simp⟩).trans
          (hv'.isWhitneyDisk.1 _ rfl))).symm.trans ((h5 (-Complex.I) (by simp)).trans
            (congrArg ι ((diskExtension_apply v ⟨Complex.I, by simp⟩).trans
              (hv'.isWhitneyDisk.2.1 _ rfl))))
        rw [h6, hb'] at ha'
        norm_num at ha'
      · exact h5
    have h5 := hg.one_add_entry_ne_zero ht' hgt h0
    rw [stripForm_centre, mem_fibre_lineCondition_iff hv (hr ▸ mem_range_self _) h5] at hvc
    have h6 := hg.eqOn ht' ht hf hgt hft (by rw [comp_apply, hvc, hs]; ring)
    refine ContinuousMap.ext fun z => hι.1.isEmbedding.injective ?_
    exact (congrArg ι (diskExtension_apply v z)).symm.trans ((h6 z.2).trans (huf z).symm)

/-- **The number of discs** with a regular slope from one common point to the other is one up to
sign. -/
theorem IsLensPair.dotCount_eq_one_or (h : IsLensPair C A B) (hι : IsKahlerEmbedding (d := 2 * 1) ι)
    (hr : range ι = fibre 1 fun k => (symmetricPoints 1 k : ℂ))
    (hv : ∀ i j, ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℂ) 𝓘(ℝ, ℂ) ∞
      fun x => rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) 0 i j)
    (o : CoherentOrientation {complexStructurePath (d := 2 * 1) M} (ι ⁻¹' A.carrier)
      (ι ⁻¹' B.carrier)) {c : ℂ} (hc : c ≠ 0) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hreg : (lineCondition _ hv).IsRegularValue p (ι ⁻¹' A.carrier) (ι ⁻¹' B.carrier)
      (complexStructurePath (d := 2 * 1) M) c) {a b : ↥(ι ⁻¹' A.carrier ∩ ι ⁻¹' B.carrier)}
    (ha : entry 0 0 (ι a) = -1) (hb : entry 0 0 (ι b) = 1) :
    (lineCondition _ hv).dotCount o (complexStructurePath (d := 2 * 1) M) c a b = 1 ∨
      (lineCondition _ hv).dotCount o (complexStructurePath (d := 2 * 1) M) c a b = -1 := by
  obtain ⟨u, hu, huc, huniq⟩ := h.exists_disc hι hr hv a.2 b.2 ha hb hc
  have hJ := isAlmostComplexPath_complexStructurePath hι
  obtain ⟨φ, hφ⟩ : ∃ φ : WhitneyClass (ι ⁻¹' A.carrier) (ι ⁻¹' B.carrier) (a : M) b,
      Quot.mk _ ⟨u, hu.isWhitneyDisk⟩ = φ := ⟨_, rfl⟩
  have hmem : ∀ ψ v, v ∈ (lineCondition _ hv).members (complexStructurePath (d := 2 * 1) M) c ψ →
      v = u ∧ ψ = φ := fun ψ v hv' => by
    obtain ⟨hd, rfl⟩ := (mem_moduliSpace_iff hJ a.2 b.2).1 hv'.1
    obtain rfl := huniq v hd hv'.2
    exact ⟨rfl, hφ⟩
  have hum : u ∈ (lineCondition _ hv).members (complexStructurePath (d := 2 * 1) M) c φ :=
    ⟨(mem_moduliSpace_iff hJ a.2 b.2).2 ⟨hu, hφ⟩, huc⟩
  have hcount : (lineCondition _ hv).dotCount o (complexStructurePath (d := 2 * 1) M) c a b =
      (lineCondition _ hv).dotSign o (complexStructurePath (d := 2 * 1) M) φ u := by
    refine (finsum_eq_single _ φ fun ψ hψ => finsum_mem_eq_zero_of_forall_eq_zero fun v hv' =>
      (hψ (hmem ψ v hv').2).elim).trans ?_
    rw [show (lineCondition _ hv).members (complexStructurePath (d := 2 * 1) M) c φ = {u} from
      Subset.antisymm (fun v hv' => (hmem φ v hv').1) (singleton_subset_iff.2 hum),
      finsum_mem_singleton]
  rw [hcount]
  have hP := h.isSpherePair hι hr
  obtain ⟨⟨n, hn⟩, hdeg⟩ := hP.hasIndices a a.2 b b.2 φ u hum.1
  have h1 := hdeg n hn
  rw [comp_apply, comp_apply, poleDegree, poleDegree, if_pos hb,
    if_neg (by rw [ha]; norm_num)] at h1
  obtain rfl : n = 2 := by omega
  have : T2Space M := hι.1.isEmbedding.t2Space
  exact (hreg a b u hu huc).dotSign_eq_one_or hp hp' hP.isStraightPair hP.isTamedPath hJ o rfl
    hum.1 hn

/-- **The cohomology** of the two spheres has one generator in the degree zero, and the dot of the
first root maps it to a generator in the degree two. -/
theorem IsLensPair.exists_basis (h : IsLensPair C A B) (hι : IsKahlerEmbedding (d := 2 * 1) ι)
    (hr : range ι = fibre 1 fun k => (symmetricPoints 1 k : ℂ))
    (hv : ∀ k i j, ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℂ) 𝓘(ℝ, ℂ) ∞
      fun x => rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) k i j) {F : Type} [Field F]
    {W : DottedSpace F} (hW : HasDots F (complexStructurePath (d := 2 * 1) M) (ι ⁻¹' A.carrier)
      (ι ⁻¹' B.carrier) (poleDegree ∘ ι) (fun k => lineCondition _ (hv k)) W) :
    ∃ z : Module.Basis Bool F W.carrier, z false ∈ W.part 0 ∧ z true ∈ W.part 2 ∧
      W.dot 0 (z false) = z true := by
  obtain ⟨o⟩ := hW.nonempty
  obtain ⟨q, hq, hqX⟩ := hW.exists_isClassMap o
  obtain ⟨a, b, ha, hb, hab⟩ := h.exists_poles hι.1.isEmbedding.injective hr
  have hP := h.isSpherePair hι hr
  have hda : (poleDegree ∘ ι) a = 2 := if_neg (by rw [ha]; norm_num)
  have hdb : (poleDegree ∘ ι) b = 0 := if_pos hb
  have hd : signedDifferential F o (complexStructurePath (d := 2 * 1) M) = 0 := by
    refine Finsupp.lhom_ext fun y c => ?_
    rw [signedDifferential, Finsupp.linearCombination_single,
      finsum_eq_zero_of_forall_eq_zero fun x => ?_, smul_zero, LinearMap.zero_apply]
    rw [signedCount_eq_zero o, Int.cast_zero, Finsupp.single_zero]
    rw [hP.hasIndices.rigidStrips_eq hP.isTamedPath.1 x.2 y.2]
    refine eq_empty_of_forall_notMem fun O hO => ?_
    have h1 := hO.1
    rcases hab x with rfl | rfl <;> rcases hab y with rfl | rfl <;> omega
  have hqb : Bijective q := by
    refine ⟨(injective_iff_map_eq_zero q).2 fun z hz => ?_, fun v =>
      (hq.exists_cycle v).imp fun _ h => h.2⟩
    have h1 := (hq.eq_zero_iff z (by rw [hd, LinearMap.zero_apply])).1 hz
    rwa [hd, LinearMap.range_zero] at h1
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hM := hι.1.isEmbedding
  have : T2Space M := hM.t2Space
  have : SecondCountableTopology M := hM.secondCountableTopology
  have hfin : (ι ⁻¹' A.carrier ∩ ι ⁻¹' B.carrier).Finite :=
    ((finite_singleton b.1).insert a.1).subset fun x hx =>
      (hab ⟨x, hx⟩).imp (congrArg Subtype.val) (congrArg Subtype.val)
  have hreg := (lineCondition _ (hv 0)).ae_isRegularValue hp hp' hP.isStraightPair hP.isTamedPath
    hfin (hP.hasIndices.hasRegularDiscs (isAlmostComplexPath_complexStructurePath hι)
      hP.isStraightPair hP.isTamedPath hp hp')
  obtain ⟨c, hcX, hc0, hcr⟩ := ((hqX 0).and ((MeasureTheory.measure_eq_zero_iff_ae_notMem.1
    (MeasureTheory.measure_singleton (0 : ℂ))).and hreg)).exists
  obtain ⟨ε, hε⟩ : ∃ ε : Fˣ, (ε : F) = ((lineCondition _ (hv 0)).dotCount o
      (complexStructurePath (d := 2 * 1) M) c a b : ℤ) := by
    rcases h.dotCount_eq_one_or hι hr (hv 0) o hc0 hp hp' hcr ha hb with h1 | h1
    · exact ⟨1, by rw [h1, Units.val_one, Int.cast_one]⟩
    · exact ⟨-1, by rw [h1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]⟩
  have hdot : (lineCondition _ (hv 0)).dot F o (complexStructurePath (d := 2 * 1) M) c
      (Finsupp.single b 1) = Finsupp.single a (ε : F) := by
    rw [PointCondition.dot, Finsupp.linearCombination_single, one_smul,
      finsum_eq_single _ a fun x hx => ?_, hε]
    obtain rfl := (hab x).resolve_left hx
    refine (congrArg (Finsupp.single x) ?_).trans (Finsupp.single_zero x)
    rw [← Int.cast_zero]
    refine congrArg Int.cast (finsum_eq_zero_of_forall_eq_zero fun φ =>
      finsum_mem_eq_zero_of_forall_eq_zero fun u hu => by_contra fun h0 => ?_)
    have h1 := hP.hasIndices.deg_sub_deg_of_dotSign_ne_zero hu h0
    omega
  have hg : Bijective fun i : Bool => cond i a b := by
    refine ⟨?_, fun x => ?_⟩
    · have h1 : a ≠ b := fun h => by
        rw [h, hb] at ha
        norm_num at ha
      rintro (_ | _) (_ | _) hij
      exacts [rfl, (h1 hij.symm).elim, (h1 hij).elim, rfl]
    · exact (hab x).elim (fun h => ⟨true, h.symm⟩) fun h => ⟨false, h.symm⟩
  have hz : ∀ (x : ↥(ι ⁻¹' A.carrier ∩ ι ⁻¹' B.carrier)) v,
      q (Finsupp.single x v) ∈ W.part ((poleDegree ∘ ι) x) := fun x v =>
    (hq.mem_part_iff _ _).2 ⟨_, Finsupp.single_mem_supported F v rfl, by rw [hd]; rfl, rfl⟩
  let z := ((Finsupp.basisSingleOne.reindex (Equiv.ofBijective _ hg).symm).map
    (LinearEquiv.ofBijective q hqb)).unitsSMul fun i => cond i ε 1
  have hz0 : z false = q (Finsupp.single b 1) := by
    rw [Module.Basis.unitsSMul_apply, Module.Basis.map_apply, Module.Basis.reindex_apply]
    simp
  have hz1 : z true = q (Finsupp.single a (ε : F)) := by
    rw [Module.Basis.unitsSMul_apply, Module.Basis.map_apply, Module.Basis.reindex_apply]
    simp [Units.smul_def, ← map_smul]
  refine ⟨z, ?_, ?_, ?_⟩
  · exact hz0 ▸ hdb ▸ hz b 1
  · exact hz1 ▸ hda ▸ hz a ε
  · rw [hz0, hz1, ← hdot]
    exact (hcX _ (by rw [hd]; rfl)).2.symm

/-- **The cohomology of one circle**: that of the nested matching of two points with itself. -/
theorem exists_basis_dottedClass (F : Type) [Field F]
    (hC : IsNestedMatchingLagrangian 1 (symmetricPoints 1) C.carrier) :
    ∃ z : Module.Basis Bool F (dottedClass F (C.toClass le_rfl) (C.toClass le_rfl)).carrier,
      z false ∈ (dottedClass F (C.toClass le_rfl) (C.toClass le_rfl)).part (-1) ∧
      z true ∈ (dottedClass F (C.toClass le_rfl) (C.toClass le_rfl)).part 1 ∧
      (dottedClass F (C.toClass le_rfl) (C.toClass le_rfl)).dot 0 (z false) = z true := by
  obtain ⟨M, _, _, _, _, ι, hι, hr⟩ :=
    exists_isKahlerEmbedding_fibre le_rfl (injective_symmetricPoints 1)
  obtain ⟨A, B, h, hA, hB⟩ :=
    exists_isLensPair (GradedSubmanifold.eq_of_isNested le_rfl hC).1
  have hP := h.isSpherePair hι hr
  obtain ⟨W, hW⟩ := hP.exists_hasDots_marked
    (v := rootValue (fun k => (symmetricPoints 1 k : ℂ)) ∘ ι)
    (fun k i j => ((contDiff_tuple_entry k i j).comp
      (contDiff_const.rootValue contDiff_id)).contMDiff.comp hι.1.contMDiff)
    (fun x k => rootValue_mem (injective_symmetricPoints 1) (hr ▸ mem_range_self x) k) F
  have key := (isSame_dottedClass le_rfl (.mk hr (areJoined_self B.isExactPath B.isGrading) hP)
    hW).symm
  rw [← (toClass_eq_iff le_rfl).2 hA, ← (toClass_eq_iff le_rfl).2 hB] at key
  obtain ⟨hv, hW⟩ := hW
  obtain ⟨z, h0, h2, hz⟩ := h.exists_basis hι hr hv hW
  obtain ⟨e, he, he'⟩ := key
  refine ⟨z.map e, ?_, ?_, ?_⟩
  · exact he _ _ h0
  · exact he _ _ h2
  · rw [Module.Basis.map_apply, Module.Basis.map_apply, ← he', hz]

end SeidelSmith
