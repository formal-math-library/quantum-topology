/-
The template triangle of two steps and the cores.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.RegionMultiplicity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurn
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductRegions
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepFamilies

/-!
# The template of two steps

Over the core of a tunnel two waves and the axis bound the triangle with its vertices at their
three tops; read from the axis it is the region of a small translate.  With a region of a
translate at the meridian these give a class of triangles of index zero of the three families at
the tops and the vertices of that region, one in the regions and zero out of them.

## Main definitions

* `KnotFloer.SurgeryFormula.IsTemplate`: regions of translates at all indices over the three tops.

## Main results

* `KnotFloer.SurgeryFormula.IsMovePair.exists_templateRegions`: they exist.
* `KnotFloer.SurgeryFormula.IsTemplate.exists_class`: the class and its multiplicities.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.HS HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave periodic_wave abs_wave_le waveArg waveNorm topPoint)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : WindingFrame S (t + 1)} {va vb : ℝ × ℝ} {γa γb : Circle → S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Two independent waves of size a quarter are less than a half apart. -/
theorem waveNorm_lt_half (ha : |va.1| + |va.2| ≤ 1 / 4) (hb : |vb.1| + |vb.2| ≤ 1 / 4)
    (hind : va.1 * vb.2 - va.2 * vb.1 ≠ 0) : waveNorm va vb < 1 / 2 := by
  have h1 := abs_sub vb.1 va.1
  have h2 := abs_sub vb.2 va.2
  set a := |vb.1 - va.1|
  set b := |vb.2 - va.2|
  have hsq : a ^ 2 + b ^ 2 < 1 / 4 := by
    by_contra hc
    rw [not_lt] at hc
    have hab : a + b ≤ 1 / 2 := by linarith
    have h0 : a * b = 0 := le_antisymm
      (by nlinarith [abs_nonneg (vb.1 - va.1), abs_nonneg (vb.2 - va.2)])
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    rcases mul_eq_zero.1 h0 with e | e
    · have hb2 : 1 / 2 ≤ b := by nlinarith [abs_nonneg (vb.2 - va.2)]
      have e1 : |va.1| = 0 := by linarith [abs_nonneg va.1, abs_nonneg vb.1]
      have e2 : |vb.1| = 0 := by linarith [abs_nonneg va.1, abs_nonneg vb.1]
      rw [abs_eq_zero] at e1 e2
      exact hind (by rw [e1, e2]; ring)
    · have ha2 : 1 / 2 ≤ a := by nlinarith [abs_nonneg (vb.1 - va.1)]
      have e1 : |va.2| = 0 := by linarith [abs_nonneg va.2, abs_nonneg vb.2]
      have e2 : |vb.2| = 0 := by linarith [abs_nonneg va.2, abs_nonneg vb.2]
      rw [abs_eq_zero] at e1 e2
      exact hind (by rw [e1, e2]; ring)
  have hpos : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine lt_of_pow_lt_pow_left₀ 2 hpos ?_
  rw [waveNorm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Prod.fst_sub, Prod.snd_sub, a, b, sq_abs] at hsq ⊢
  nlinarith

/-- *A template*: for every index a region of a translate read from the cores, at a tunnel in the
middle half of its band between the waves with the vertices at the three tops, reaching its
frontier off the cores with either family of waves. -/
structure IsTemplate (F : WindingFrame S (t + 1)) (va vb : ℝ × ℝ) (γa γb : Circle → S)
    (R : MoveRegions F.core (waveFamily F va γa) (waveFamily F vb γb)) : Prop where
  /-- Off the first family and the cores a region reaches its frontier. -/
  reach_a : ∀ k, ReachesFrontier (circleSet (waveFamily F va γa) ∪ circleSet F.core) (R.K k)
  /-- Off the second family and the cores a region reaches its frontier. -/
  reach_b : ∀ k, ReachesFrontier (circleSet (waveFamily F vb γb) ∪ circleSet F.core) (R.K k)
  /-- At a tunnel it lies between the waves. -/
  subset : ∀ k, k ≠ F.μ → R.K k ⊆ F.band k '' {p | |p.2| ≤ 1 / 4 ∧
    p.2 ∈ uIcc (wave va p.1) (wave vb p.1) ∧ p.2 ∈ uIcc (wave vb p.1) (wave 0 p.1)}
  /-- The region at the meridian is out of the middle halves of the tunnels. -/
  notMem : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → F.band k p ∉ R.K F.μ
  /-- The top of the two waves. -/
  top_ab : ∀ k, k ≠ F.μ → R.Ψ k (-1) = topPoint F.band va vb k
  /-- The top of the second wave and the axis. -/
  top_bc : ∀ k, k ≠ F.μ → R.Ψ k Complex.I = topPoint F.band vb 0 k
  /-- The top of the first wave and the axis. -/
  top_ac : ∀ k, k ≠ F.μ → R.Ψ k (-Complex.I) = topPoint F.band va 0 k

omit [RiemannSurface S] in
/-- The core of a tunnel is the graph of the wave zero. -/
theorem core_eq_graphCircle {k : Fin (t + 1)} (hk : k ≠ F.μ) :
    F.core k = graphCircle (F.band k) (wave 0) := by
  conv_lhs => rw [← waveFamily_core (F := F)]
  exact waveFamily_of_ne _ _ hk

omit [RiemannSurface S] in
/-- Out of the middle halves of the tunnels only the curves at the meridian enter a set. -/
theorem IsMovePair.mem_meridian_of_notMem (h : IsMovePair F va vb γa γb) {K₀ : Set S}
    (hK : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → F.band k p ∉ K₀) {p : S} (hp : p ∈ K₀) :
    (p ∈ circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb) →
      p ∈ range γa ∪ range γb) ∧
    (p ∈ circleSet F.core → p ∈ range (F.core F.μ)) := by
  constructor
  · rintro (h' | h') <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h' <;>
      rcases eq_or_ne i F.μ with rfl | hi
    · exact Or.inl ⟨u, by rw [waveFamily_self]⟩
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [waveFamily_exp _ _ hi] at hp
      exact absurd hp (hK i hi _ ((abs_wave_le va s).trans (h.small.trans (by norm_num))))
    · exact Or.inr ⟨u, by rw [waveFamily_self]⟩
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [waveFamily_exp _ _ hi] at hp
      exact absurd hp (hK i hi _ ((abs_wave_le vb s).trans (h.small'.trans (by norm_num))))
  · intro hmem
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hmem
    rcases eq_or_ne i F.μ with rfl | hi
    · exact ⟨u, rfl⟩
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [F.core_exp] at hp
      exact absurd hp (hK i hi _ (by norm_num))

/-- **A region that the cores meet only in its short side** reaches its frontier off them with
either family. -/
theorem IsMovePair.reachesFrontier_of_region (h : IsMovePair F va vb γa γb)
    (hCA : Crosses F.core (waveFamily F va γa)) (hCB : Crosses F.core (waveFamily F vb γb))
    {k : Fin (t + 1)} {K E : Set S} {Φ : S → ℂ} {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ}
    (hreg : IsTranslateRegion (circleSet F.core) (F.core k) (waveFamily F va γa k)
      (waveFamily F vb γb k) K E Φ Ψ φ)
    (hside : ∀ p ∈ K, p ∈ circleSet F.core → p ∈ E)
    (hother : ∀ p ∈ K, p ∈ circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb) →
      p ∈ range (waveFamily F va γa k) ∪ range (waveFamily F vb γb k)) :
    ReachesFrontier (circleSet (waveFamily F va γa) ∪ circleSet F.core) K ∧
      ReachesFrontier (circleSet (waveFamily F vb γb) ∪ circleSet F.core) K := by
  have : T2Space S := F.isOfType.t2Space
  have hab := finite_curves_inter h.isCurveFamily h.isCurveFamily' h.crosses_families
  have hca := finite_curves_inter F.isCurveFamily_core h.isCurveFamily hCA
  have hcb := finite_curves_inter F.isCurveFamily_core h.isCurveFamily' hCB
  refine ⟨hreg.reachesFrontier (fun q hq hP => hP.elim (fun e => Or.inr (hother q hq (Or.inl e)))
      fun e => Or.inl (hside q hq e)) (hreg.exists_notMem_edge (Or.inr ?_)),
    hreg.reachesFrontier (fun q hq hP => hP.elim (fun e => Or.inr (hother q hq (Or.inr e)))
      fun e => Or.inl (hside q hq e)) (hreg.exists_notMem_edge (Or.inl ?_))⟩
  · refine (hab.union hcb).subset ?_
    rintro q ⟨hq, h' | h'⟩
    exacts [Or.inl ⟨h', mem_iUnion.2 ⟨k, hq⟩⟩, Or.inr ⟨h', mem_iUnion.2 ⟨k, hq⟩⟩]
  · refine (hab.union hca).subset ?_
    rintro q ⟨hq, h' | h'⟩
    exacts [Or.inl ⟨mem_iUnion.2 ⟨k, hq⟩, h'⟩, Or.inr ⟨h', mem_iUnion.2 ⟨k, hq⟩⟩]

/-- **At the meridian** a region out of the tunnels whose short side holds its points of the core
reaches its frontier. -/
theorem IsMovePair.reachesFrontier_meridian (h : IsMovePair F va vb γa γb)
    (hCA : Crosses F.core (waveFamily F va γa)) (hCB : Crosses F.core (waveFamily F vb γb))
    {K₀ E₀ : Set S} {Φ₀ : S → ℂ} {Ψ₀ : ℂ → S} {φ₀ : OpenPartialHomeomorph S ℂ}
    (hreg : IsTranslateRegion (circleSet F.core) (F.core F.μ) γa γb K₀ E₀ Φ₀ Ψ₀ φ₀)
    (hK : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → F.band k p ∉ K₀)
    (hside : ∀ p ∈ K₀, p ∈ range (F.core F.μ) → p ∈ E₀) :
    ReachesFrontier (circleSet (waveFamily F va γa) ∪ circleSet F.core) K₀ ∧
      ReachesFrontier (circleSet (waveFamily F vb γb) ∪ circleSet F.core) K₀ := by
  refine h.reachesFrontier_of_region hCA hCB (k := F.μ)
    (by simpa only [waveFamily_self] using hreg)
    (fun p hp hc => hside p hp ((h.mem_meridian_of_notMem hK hp).2 hc)) fun p hp hc => ?_
  simpa only [waveFamily_self] using (h.mem_meridian_of_notMem hK hp).1 hc

/-- **The template** from a region of a translate at the meridian. -/
theorem IsMovePair.exists_templateRegions [PreconnectedSpace S]
    (h : IsMovePair F va vb γa γb) (hind : va.1 * vb.2 - va.2 * vb.1 ≠ 0)
    {K₀ E₀ : Set S} {Φ₀ : S → ℂ} {Ψ₀ : ℂ → S} {φ₀ : OpenPartialHomeomorph S ℂ}
    (hreg : IsTranslateRegion (circleSet F.core) (F.core F.μ) γa γb K₀ E₀ Φ₀ Ψ₀ φ₀)
    (hK : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → F.band k p ∉ K₀)
    (hCA : Crosses F.core (waveFamily F va γa)) (hCB : Crosses F.core (waveFamily F vb γb))
    (hreach₀ : ReachesFrontier (circleSet (waveFamily F va γa) ∪ circleSet F.core) K₀ ∧
      ReachesFrontier (circleSet (waveFamily F vb γb) ∪ circleSet F.core) K₀) :
    ∃ R : MoveRegions F.core (waveFamily F va γa) (waveFamily F vb γb),
      IsTemplate F va vb γa γb R ∧ R.K F.μ = K₀ ∧ R.E F.μ = E₀ ∧ R.Ψ F.μ = Ψ₀ := by
  classical
  have : T2Space S := F.isOfType.t2Space
  have htop : ∀ k v v', topPoint F.band v v' k = F.band k (waveArg v v', wave v (waveArg v v')) :=
    fun k v v' => by simp [topPoint, Isotopy.topAngle, F.isPositiveAt_band k]
  have hzero : |((0 : ℝ × ℝ)).1| + |((0 : ℝ × ℝ)).2| ≤ 1 / 4 := by norm_num
  have hcore : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → F.band k p ∈ circleSet F.core →
      F.band k p ∈ range (F.core k) ∧ p.2 = 0 := fun k hk p hp hmem => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    have hi' := hi
    rw [← waveFamily_core (F := F)] at hi'
    obtain ⟨rfl, e⟩ := eq_wave_of_mem_waveFamily (by norm_num) (missesTunnels_core F) hk hp hi'
    exact ⟨hi, by simpa [wave] using e⟩
  choose K Φ Ψ φ σa σb σc La Lb Lc hT hφ hsrc hedge hsub hm h1 hI honly using
    fun k : {k // k ≠ F.μ} => exists_waveEdgeRegion (F.isBand k) (F.isPositiveAt_band k)
      h.small h.small' (waveNorm_lt_half h.small h.small' hind) (vc := (0 : ℝ × ℝ))
      (by
        have := h.small
        simp only [zero_sub, Prod.fst_neg, Prod.snd_neg, abs_neg]
        linarith)
      (by simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
          exact fun e => hind (by linear_combination e))
  have hrot : ∀ k : {k // k ≠ F.μ}, IsTranslateRegion (circleSet F.core) (F.core k.1)
      (waveFamily F va γa k.1) (waveFamily F vb γb k.1) (K k) (range (F.core k.1) ∩ K k)
      (vertexShiftFun ∘ vertexShiftFun ∘ Φ k) (Ψ k ∘ vertexShiftFun) (φ k) := fun k => by
    rw [waveFamily_of_ne _ _ k.2, waveFamily_of_ne _ _ k.2, core_eq_graphCircle k.2]
    refine .of_edgeTurns_rotated (hT k) (hφ k) (hsrc k)
      ((F.isBand k.1).isSmoothEmbedding_graph (Isotopy.contDiff_wave 0) (periodic_wave 0)
        fun s => by simp [wave]).isEmbedding.continuous (fun p hp => ?_) (hedge k) (honly k)
    obtain ⟨x, hx, rfl⟩ := hsub k hp.2
    rw [← core_eq_graphCircle k.2]
    exact (hcore _ k.2 x (hx.1.trans (by norm_num)) hp.1).1
  set K' : Fin (t + 1) → Set S := fun k => if h : k ≠ F.μ then K ⟨k, h⟩ else K₀
  have hband : ∀ k, k ≠ F.μ → ∀ p ∈ K' k, ∃ x : ℝ × ℝ, |x.2| ≤ 1 / 4 ∧ F.band k x = p :=
    fun k hk p hp => by
      simp only [K', dif_pos hk] at hp
      exact image_mono (fun _ h => h.1) (hsub _ hp)
  have hother : ∀ k, ∀ p ∈ K' k,
      p ∈ circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb) →
      p ∈ range (waveFamily F va γa k) ∪ range (waveFamily F vb γb k) := fun k p hp hmem => by
    rcases eq_or_ne k F.μ with rfl | hk
    · simpa only [waveFamily_self] using
        (h.mem_meridian_of_notMem hK (p := p) (by simpa [K'] using hp)).1 hmem
    · obtain ⟨x, hx', rfl⟩ := hband k hk p hp
      rcases hmem with h' | h' <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      · obtain ⟨rfl, -⟩ := eq_wave_of_mem_waveFamily (h.small.trans (by norm_num)) h.misses hk
          (hx'.trans (by norm_num)) hi
        exact Or.inl hi
      · obtain ⟨rfl, -⟩ := eq_wave_of_mem_waveFamily (h.small'.trans (by norm_num)) h.misses' hk
          (hx'.trans (by norm_num)) hi
        exact Or.inr hi
  have hreach : ∀ k, ReachesFrontier (circleSet (waveFamily F va γa) ∪ circleSet F.core) (K' k) ∧
      ReachesFrontier (circleSet (waveFamily F vb γb) ∪ circleSet F.core) (K' k) := fun k => by
    rcases eq_or_ne k F.μ with rfl | hk
    · simpa [K'] using hreach₀
    refine h.reachesFrontier_of_region hCA hCB (k := k) (E := range (F.core k) ∩ K ⟨k, hk⟩)
      (by simp only [K', dif_pos hk]; exact hrot ⟨k, hk⟩) (fun p hp hmem => ?_) (hother k)
    obtain ⟨x, hx', rfl⟩ := hband k hk p hp
    simp only [K', dif_pos hk] at hp
    exact ⟨(hcore k hk x (hx'.trans (by norm_num)) hmem).1, hp⟩
  refine ⟨{
    K := K'
    E := fun k => if h : k ≠ F.μ then range (F.core k) ∩ K ⟨k, h⟩ else E₀
    Φ := fun k => if h : k ≠ F.μ then vertexShiftFun ∘ vertexShiftFun ∘ Φ ⟨k, h⟩ else Φ₀
    Ψ := fun k => if h : k ≠ F.μ then Ψ ⟨k, h⟩ ∘ vertexShiftFun else Ψ₀
    φ := fun k => if h : k ≠ F.μ then φ ⟨k, h⟩ else φ₀
    region := fun k => ?_
    disjoint := fun i j hij => ?_
    other := hother },
    ⟨fun k => (hreach k).1, fun k => (hreach k).2, fun k hk => ?_, fun k hk p hp => ?_,
      fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩, by simp [K'], by simp, by simp⟩
  · rcases eq_or_ne k F.μ with rfl | hk
    · simpa [K', waveFamily_self] using hreg
    · simp only [K', dif_pos hk]
      exact hrot ⟨k, hk⟩
  · refine disjoint_left.2 fun p hp hp' => ?_
    rcases eq_or_ne i F.μ with rfl | hi
    · obtain ⟨x, hx', rfl⟩ := hband j (Ne.symm hij) p hp'
      exact hK j (Ne.symm hij) x (hx'.trans (by norm_num)) (by simpa [K'] using hp)
    obtain ⟨x, hx', rfl⟩ := hband i hi p hp
    rcases eq_or_ne j F.μ with rfl | hj
    · exact hK i hi x (hx'.trans (by norm_num)) (by simpa [K'] using hp')
    obtain ⟨y, hy', e⟩ := hband j hj _ hp'
    exact hij (F.band_disjoint j i y x (hy'.trans_lt (by norm_num)) (hx'.trans_lt (by norm_num))
      e).symm
  · simp only [K', dif_pos hk]
    exact hsub _
  · simpa [K'] using hK k hk p hp
  · simp only [dif_pos hk, comp_apply, vertexShiftFun_vertices.2.1, hm, htop]
  · simp only [dif_pos hk, comp_apply, vertexShiftFun_vertices.1, h1, htop]
  · simp only [dif_pos hk, comp_apply, vertexShiftFun_vertices.2.2, hI, htop]

namespace IsTemplate

variable {R : MoveRegions F.core (waveFamily F va γa) (waveFamily F vb γb)}

/-- **The three vertices are generators.** -/
theorem exists_generators (hT : IsTemplate F va vb γa γb R) :
    ∃ (x : Gen (waveFamily F va γa) (waveFamily F vb γb))
      (y : Gen (waveFamily F vb γb) F.core) (z₀ : Gen (waveFamily F va γa) F.core),
      x.1 = SymmetricProductSpace.mk (fun k => R.Ψ k (-1)) ∧
      y.1 = SymmetricProductSpace.mk (fun k => R.Ψ k Complex.I) ∧
      z₀.1 = SymmetricProductSpace.mk (fun k => R.Ψ k (-Complex.I)) ∧
      (∀ k, k ≠ F.μ → topPoint F.band va vb k ∈ SymmetricProductSpace.points x.1) ∧
      (∀ k, k ≠ F.μ → topPoint F.band vb 0 k ∈ SymmetricProductSpace.points y.1) ∧
      ∀ k, k ≠ F.μ → topPoint F.band va 0 k ∈ SymmetricProductSpace.points z₀.1 := by
  choose σa σb σc La Lb Lc e1 e2 e3 _ _ _ _ _ _ _ _ _ using fun k => (R.region k).hasTurns
  have hπ := Real.pi_pos
  have eI : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have eN : Complex.exp (((-(π / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [← Complex.exp_neg_pi_div_two_mul_I]
    congr 1
    push_cast
    ring
  have eQ : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [show ((3 * π / 2 : ℝ) : ℂ) * Complex.I = ((-(π / 2) : ℝ) : ℂ) * Complex.I +
      2 * π * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, eN]
  have hA : ∀ k, R.Ψ k (-1) ∈ range (waveFamily F va γa k) ∧
      R.Ψ k (-Complex.I) ∈ range (waveFamily F va γa k) := fun k =>
    ⟨⟨_, (e3 k π ⟨le_rfl, by linarith⟩).trans (congrArg (R.Ψ k) Complex.exp_pi_mul_I)⟩,
      ⟨_, (e3 k _ ⟨by linarith, le_rfl⟩).trans (congrArg (R.Ψ k) eQ)⟩⟩
  have hB : ∀ k, R.Ψ k (-1) ∈ range (waveFamily F vb γb k) ∧
      R.Ψ k Complex.I ∈ range (waveFamily F vb γb k) := fun k =>
    ⟨⟨_, (e2 k π ⟨by linarith, le_rfl⟩).trans (congrArg (R.Ψ k) Complex.exp_pi_mul_I)⟩,
      ⟨_, (e2 k _ ⟨le_rfl, by linarith⟩).trans (congrArg (R.Ψ k) eI)⟩⟩
  have hC : ∀ k, R.Ψ k Complex.I ∈ range (F.core k) ∧ R.Ψ k (-Complex.I) ∈ range (F.core k) :=
    fun k => ⟨⟨_, (e1 k _ ⟨by linarith, le_rfl⟩).trans (congrArg (R.Ψ k) eI)⟩,
      ⟨_, (e1 k _ ⟨le_rfl, by linarith⟩).trans (congrArg (R.Ψ k) eN)⟩⟩
  refine ⟨⟨_, ⟨_, fun k => (hA k).1, rfl⟩, ⟨_, fun k => (hB k).1, rfl⟩⟩,
    ⟨_, ⟨_, fun k => (hB k).2, rfl⟩, ⟨_, fun k => (hC k).1, rfl⟩⟩,
    ⟨_, ⟨_, fun k => (hA k).2, rfl⟩, ⟨_, fun k => (hC k).2, rfl⟩⟩, rfl, rfl, rfl,
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · exact SymmetricProductSpace.mem_points_mk.2 ⟨k, hT.top_ab k hk⟩
  · exact SymmetricProductSpace.mem_points_mk.2 ⟨k, hT.top_bc k hk⟩
  · exact SymmetricProductSpace.mem_points_mk.2 ⟨k, hT.top_ac k hk⟩

omit [RiemannSurface S] in
/-- **Out of the triangles a tunnel misses the regions.** -/
theorem band_notMem (hT : IsTemplate F va vb γa γb R) {k : Fin (t + 1)} (hk : k ≠ F.μ) {s r : ℝ}
    (hr : |r| ≤ 1 / 2)
    (ho : r ∉ uIcc (wave va s) (wave vb s) ∨ r ∉ uIcc (wave vb s) (wave 0 s)) (i : Fin (t + 1)) :
    F.band k (s, r) ∉ R.K i := by
  intro hmem
  rcases eq_or_ne i F.μ with rfl | hi
  · exact hT.notMem k hk _ hr hmem
  obtain ⟨⟨s', r'⟩, ⟨hr', hab, hbc⟩, e⟩ := hT.subset i hi hmem
  have h1 : |r'| < 1 := hr'.trans_lt (by norm_num)
  have h2 : |r| < 1 := hr.trans_lt (by norm_num)
  obtain rfl := F.band_disjoint i k (s', r') (s, r) h1 h2 e
  obtain ⟨h3, m, hm⟩ := (F.isBand i).injective (s', r') (s, r) h1 h2 e
  simp only at h3 hm hab hbc
  subst h3
  have hw : ∀ v : ℝ × ℝ, wave v s' = wave v s := fun v => by
    have := (periodic_wave v).int_mul (-m) s'
    rw [show s' + ((-m : ℤ) : ℝ) * (2 * π) = s by push_cast; linarith] at this
    exact this.symm
  rw [hw, hw] at hab
  rw [hw, hw] at hbc
  exact ho.elim (fun e => e hab) fun e => e hbc

variable [Nonempty S]

/-- **The class of the template**: of index zero, with multiplicities that are one in the
regions and vanish out of them. -/
theorem exists_class (hT : IsTemplate F va vb γa γb R) (hp : IsMovePair F va vb γa γb)
    (hCA : Crosses F.core (waveFamily F va γa)) (hCB : Crosses F.core (waveFamily F vb γb))
    {x : Gen (waveFamily F va γa) (waveFamily F vb γb)} {y : Gen (waveFamily F vb γb) F.core}
    {z₀ : Gen (waveFamily F va γa) F.core}
    (hx : x.1 = SymmetricProductSpace.mk fun k => R.Ψ k (-1))
    (hy : y.1 = SymmetricProductSpace.mk fun k => R.Ψ k Complex.I)
    (hz : z₀.1 = SymmetricProductSpace.mk fun k => R.Ψ k (-Complex.I))
    (hdense : Dense (circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb) ∪
      circleSet F.core)ᶜ) :
    ∃ (ψ₀ : TriangleClass (torus (range ∘ waveFamily F va γa))
        (torus (range ∘ waveFamily F vb γb)) (torus (range ∘ F.core)) x.1 y.1 z₀.1) (f₀ : S → ℤ),
      IsTriangleIndex (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) (range ∘ F.core)
        ψ₀ 0 ∧
      HS.IsTriangleMultiplicities (waveFamily F va γa) (waveFamily F vb γb) F.core ψ₀ f₀ ∧
      (∀ p, (∀ k, p ∉ R.K k) → f₀ p = 0) ∧
      (∀ p ∉ circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb) ∪ circleSet F.core,
        ∀ k, p ∈ R.K k → f₀ p = 1) ∧
      ∀ k, k ≠ F.μ → ∀ s r, |r| < 1 / 2 → r ≠ wave va s → r ≠ wave vb s → r ≠ wave 0 s →
        (r ∉ uIcc (wave va s) (wave vb s) ∨ r ∉ uIcc (wave vb s) (wave 0 s)) →
          f₀ (F.band k (s, r)) = 0 := by
  classical
  set U : Set S :=
    circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb) ∪ circleSet F.core with hU
  set D : Set S := {p | p ∉ U ∧ ∀ k, p ∉ R.K k}
  have hKc : ∀ k, IsClosed (R.K k) := fun k => by
    have := F.isOfType.t2Space
    exact ((R.region k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (R.region k).region.inv_continuousOn).isClosed
  have hD : (⋃ k, R.K k)ᶜ ⊆ closure D :=
    (hdense.open_subset_closure_inter (isClosed_iUnion_of_finite hKc).isOpen_compl).trans
      (closure_mono fun p hp => ⟨hp.2, fun k hk => hp.1 (mem_iUnion.2 ⟨k, hk⟩)⟩)
  obtain ⟨u, h, hu, hμ, hm, -⟩ := exists_rotatedTranslateTriangle hp.isCurveFamily hp.isCurveFamily'
    F.isCurveFamily_core hp.crosses_families hCB (fun i j v w e hne =>
      hp.crosses_families j i w v e.symm <| by
        rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hne ⊢
        linarith) hCA R.region R.disjoint R.other hx hy hz hD (fun p hp => hp.1) fun p hp => hp.2
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities (a := waveFamily F va γa)
    (b := waveFamily F vb γb) (c := F.core)
    (Quot.mk _ ⟨u, h⟩)
  have hzero : ∀ p, (∀ k, p ∉ R.K k) →
      (if p ∈ U then 0 else f p) = 0 := fun p hp' => by
    split_ifs with hc
    · rfl
    have hc' := hc
    simp only [hU, mem_union, mem_iUnion, circleSet, not_or, not_exists] at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    exact (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique (hf p h₁ h₂ h₃) (hm p ⟨hc', hp'⟩)
  refine ⟨_, fun p => if p ∈ U then 0 else f p, hμ,
    fun w h₁ h₂ h₃ => ?_, hzero, fun p hp' k hk => ?_,
    fun k hk s r hr _ _ _ ho => hzero _ (hT.band_notMem hk hr.le ho)⟩
  rotate_left
  · show (if p ∈ U then 0 else f p) = 1
    rw [if_neg hp']
    simp only [hU, mem_union, not_or] at hp'
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hp'
    exact (existsUnique_isTriangleMultiplicity (fun j e => h₁ (mem_iUnion.2 ⟨j, e⟩))
      (fun j e => h₂ (mem_iUnion.2 ⟨j, e⟩)) (fun j e => h₃ (mem_iUnion.2 ⟨j, e⟩)) _).unique
      (hf p (fun j e => h₁ (mem_iUnion.2 ⟨j, e⟩)) (fun j e => h₂ (mem_iUnion.2 ⟨j, e⟩))
        (fun j e => h₃ (mem_iUnion.2 ⟨j, e⟩)))
      (isTriangleMultiplicity_rotatedRegion R.region R.disjoint h hu hk h₁ h₂ h₃)
  have hw : w ∉ U := by
    rw [hU]
    rintro ((e | e) | e) <;> obtain ⟨j, hj⟩ := mem_iUnion.1 e
    exacts [h₁ j hj, h₂ j hj, h₃ j hj]
  simpa only [if_neg hw] using hf w h₁ h₂ h₃

end IsTemplate

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ}
  {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r : ℤ}
  {l₁ h₁ l₂ h₂ : ℝ}

/-- The test points of a template: off the four families and out of its regions. -/
def IsStepSystem.templateTest (_D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r
    l₁ h₁ l₂ h₂) (R : MoveRegions F.core (waveFamily F v' γ') (waveFamily F v γ)) : Set S :=
  {p | (∀ i, p ∉ circleSet (stepFamilies F v' v γ' γ i)) ∧ ∀ k, p ∉ R.K k}

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
