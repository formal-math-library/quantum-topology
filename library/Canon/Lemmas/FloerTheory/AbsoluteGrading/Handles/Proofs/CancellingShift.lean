/-
The number of a class of triangles of a triple with one cancelling component.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.PointedHandle
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.Discs
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.Reparametrisation
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry

/-!
# Discs of translates and a cancelling component

In bands whose cores and waves have the points of some circles of two systems, there are discs of
index zero off the basepoint with all jumps across these circles.  When these are all circles of
the second system but one, `c l`, and some circle of the first system meets `c l` and no other
circle algebraically, every periodic domain avoids `c l`; so all intersection numbers and Chern
values vanish and the number of a class of triangles of one component is `-1/2`.

## Main results

* `FloerTheory.AbsoluteGrading.exists_disc_of_bands`: the discs.
* `FloerTheory.AbsoluteGrading.hasTriangleShift_neg_half`: the number.
* `FloerTheory.AbsoluteGrading.hasTriangleShift_neg_half_of_bands`: both for a pointed diagram.
* `FloerTheory.AbsoluteGrading.IsTranslateBand.algebraicIntersection_eq_zero`: the circles of the
  band of a one-handle.
* `FloerTheory.AbsoluteGrading.IsTranslateBand.hasTriangleShift_neg_half`: the number when the
  third system has a circle across the band and translates of the other circles.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.CurveBalance FloerTheory.MirrorDegree
open FloerAnalysis.Isotopy (IsBand IsBandFamily bandCurve wave)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The jumps across two circles with the same points** agree up to one sign. -/
theorem exists_sign_hasJump_of_range_eq {γ γ' : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hγ' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ') (hr : range γ' = range γ) :
    ∃ ε : ℤ, ε * ε = 1 ∧ ∀ (f : S → ℤ) (n : ℤ) (t : ℝ), ∃ s : ℝ,
      γ' (Circle.exp t) = γ (Circle.exp s) ∧ (HasJump f γ s n → HasJump f γ' t (ε * n)) := by
  obtain ⟨ε, hε, hv⟩ := exists_sign_velocity hγ hγ' hr
  refine ⟨ε, by cases ε <;> simp at hε ⊢, fun f n t => ?_⟩
  obtain ⟨u, r, hu, hr', hw⟩ := hv (Circle.exp t)
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  have hr0 : r ≠ 0 := fun h0 => hε (by rw [← hr', h0, sign_zero])
  refine ⟨s, hu, fun hj => ?_⟩
  have h := eventually_sides_smul (P := f) hr0 (k := n) (p := γ (Circle.exp s))
    (v := velocity γ (Circle.exp s)) (by
      filter_upwards [hj] with x hx
      simpa only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hx)
  rw [hr'] at h
  filter_upwards [h] with x hx
  simpa only [sidePoint, hu, hw, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hx

variable {d : ℕ} {a b c : Fin d → Circle → S} {z : S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The ranges of the circles with some replaced by band curves of the same points. -/
theorem range_comp_extend_bandCurve {ι : Type*} {G : ι → ℝ × ℝ → S} {v : ℝ × ℝ} {e : ι → Fin d}
    (he : Injective e) (hbe : ∀ i, range (b (e i)) = range (bandCurve G v i)) :
    range ∘ Function.extend e (bandCurve G v) b = range ∘ b := funext fun k => by
  by_cases hk : k ∈ range e
  · obtain ⟨i, rfl⟩ := hk
    simp [he.extend_apply, hbe]
  · simp [Function.extend_apply' _ _ _ hk]

variable [Nonempty S]

/-- **The discs of translates.**  Circles of two transverse systems with the points of two waves
in bands off the basepoint, which the other circles miss, have discs of index zero that miss the
basepoint and jump as prescribed across the circles of the second system. -/
theorem exists_disc_of_bands {ι : Type*} [Finite ι] {K : Set S} {G : ι → ℝ × ℝ → S}
    (hG : IsBandFamily K G) (hzK : z ∈ K) {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v') (hb : IsAttachingFamily b z)
    (hc : IsAttachingFamily c z) (hbc : IsTransversePair b c) {e : ι → Fin d} (he : Injective e)
    (hbe : ∀ i, range (b (e i)) = range (bandCurve G v i))
    (hce : ∀ i, range (c (e i)) = range (bandCurve G v' i))
    (hoff : ∀ k ∉ range e, ∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ∉ range (b k) ∪ range (c k))
    {y : SymmetricProductSpace S d} (hy : y ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (n : Fin d → ℤ) (hn : ∀ k ∉ range e, n k = 0) :
    ∃ (φT : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) y y) (fT : S → ℤ)
      (nb : Fin d → ℤ), IsDomain (range ∘ b) (range ∘ c) φT fT ∧
      IsMaslovIndex (range ∘ b) (range ∘ c) φT 0 ∧ fT z = 0 ∧
      (∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump fT (b k) t (nb k)) ∧
      ∀ k t, (∀ j, c k (Circle.exp t) ∉ range (b j)) → HasJump fT (c k) t (n k) := by
  classical
  set b' := Function.extend e (bandCurve G v) b with hb'def
  set c' := Function.extend e (bandCurve G v') c with hc'def
  have hbr : range ∘ b' = range ∘ b := range_comp_extend_bandCurve he hbe
  have hcr : range ∘ c' = range ∘ c := range_comp_extend_bandCurve he hce
  have hbk : ∀ k, range (b' k) = range (b k) := congrFun hbr
  have hck : ∀ k, range (c' k) = range (c k) := congrFun hcr
  have hemb : ∀ {w : ℝ × ℝ}, |w.1| + |w.2| < 1 → ∀ {g : Fin d → Circle → S},
      IsAttachingFamily g z → ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
        (Function.extend e (bandCurve G w) g k) := fun hw g hg k => by
    by_cases hk : k ∈ range e
    · obtain ⟨i, rfl⟩ := hk
      rw [he.extend_apply]
      exact (hG.isCircleSystem_waveGraph hw).isSmoothEmbedding_circleDescent i
    · rw [Function.extend_apply' _ _ _ hk]
      exact hg.1 k
  have hb'f : IsCurveFamily b' := Diag.isCurveFamily_of_isSmoothEmbedding (hemb hv hb)
    fun i j hij => by simpa only [hbk, Function.onFun, comp_apply] using hb.2.1 hij
  have hc'f : IsCurveFamily c' := Diag.isCurveFamily_of_isSmoothEmbedding (hemb hv' hc)
    fun i j hij => by simpa only [hck, Function.onFun, comp_apply] using hc.2.1 hij
  have hcross : Crosses b' c' := by
    intro k l s t hst
    by_cases hk : k ∈ range e <;> by_cases hl : l ∈ range e
    · obtain ⟨i, rfl⟩ := hk
      obtain ⟨j, rfl⟩ := hl
      simp only [hb'def, hc'def, he.extend_apply] at hst ⊢
      exact (hG.isTransverse_waveGraph hv hv' hne).velocity_circleDescent
        (hG.isCircleSystem_waveGraph hv) (hG.isCircleSystem_waveGraph hv') i j s t hst
    · obtain ⟨i, rfl⟩ := hk
      obtain ⟨r, rfl⟩ := Circle.exp_surjective s
      simp only [hb'def, hc'def, he.extend_apply, Function.extend_apply' _ _ _ hl] at hst
      rw [hG.bandCurve_exp hv] at hst
      exact absurd (Or.inr ⟨t, hst.symm⟩)
        (hoff l hl i _ ((Isotopy.abs_wave_le v r).trans_lt hv))
    · obtain ⟨j, rfl⟩ := hl
      obtain ⟨r, rfl⟩ := Circle.exp_surjective t
      simp only [hb'def, hc'def, he.extend_apply, Function.extend_apply' _ _ _ hk] at hst
      rw [hG.bandCurve_exp hv'] at hst
      exact absurd (Or.inl ⟨s, hst⟩)
        (hoff k hk j _ ((Isotopy.abs_wave_le v' r).trans_lt hv'))
    · simp only [hb'def, hc'def, Function.extend_apply' _ _ _ hk,
        Function.extend_apply' _ _ _ hl] at hst ⊢
      exact hbc.crosses k l s t hst
  choose εb hεb hjb using fun k =>
    exists_sign_hasJump_of_range_eq (hemb hv hb k) (hb.1 k) (hbk k).symm
  choose εc hεc hjc using fun k =>
    exists_sign_hasJump_of_range_eq (hemb hv' hc k) (hc.1 k) (hck k).symm
  have hoff' : ∀ k ∉ range e, ∀ i q, |(q : ℝ × ℝ).2| < 1 →
      G i q ∉ range (b' k) ∪ range (c' k) := fun k hk i q hq => by
    rw [hbk, hck]
    exact hoff k hk i q hq
  obtain ⟨φ, f, hf, hμ, hout, hb₁, hc₁⟩ := hG.exists_periodicClass_of_bands hv hv' hb'f hc'f
    hcross he (fun i => he.extend_apply _ _ i) (fun i => he.extend_apply _ _ i) hoff'
    (x := y) (by rw [hbr]; exact hy.1) (by rw [hcr]; exact hy.2) (fun k => -(εc k * n k))
    fun k hk => by simp [hn k hk]
  have hz : f z = 0 := hout z (fun h => by
    rcases h with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    · exact hb.2.2.2 (mem_iUnion.2 ⟨k, hbk k ▸ hk⟩)
    · exact hc.2.2.2 (mem_iUnion.2 ⟨k, hck k ▸ hk⟩)) fun i q hq e' => hG.notMem i q hq (e' ▸ hzK)
  have key : ∀ {A B A' B' : Fin d → Set S}, A = A' → B = B' →
      ∀ (φ : WhitneyClass (torus A) (torus B) y y), IsDomain A B φ f → IsMaslovIndex A B φ 0 →
        ∃ φ' : WhitneyClass (torus A') (torus B') y y,
          IsDomain A' B' φ' f ∧ IsMaslovIndex A' B' φ' 0 := by
    rintro _ _ _ _ rfl rfl φ h h'
    exact ⟨φ, h, h'⟩
  obtain ⟨φT, hfT, hμT⟩ := key hbr hcr φ hf hμ
  refine ⟨φT, f, fun k => εb k * -(εc k * n k), hfT, hμT, hz, fun k t ht => ?_,
    fun k t ht => ?_⟩
  · obtain ⟨s, hs, h⟩ := hjb k f (-(εc k * n k)) t
    exact h (hb₁ k s fun j hj => ht j (hs ▸ hck j ▸ hj))
  · obtain ⟨s, hs, h⟩ := hjc k f (εc k * n k) t
    have hj := h (by simpa using hc₁ k s fun j hj => ht j (hs ▸ hbk j ▸ hj))
    rwa [← mul_assoc, hεc, one_mul] at hj

/-- **The number of a cancelling component.**  A circle `a i₀` has intersection number zero with
all circles of `b` and of `c` but `c l`; discs of index zero off the basepoint have all jumps
across the other circles of `c`; and the periodic discs at the first corner have index twice
their multiplicity at the basepoint.  Then the number is `-1/2`. -/
theorem hasTriangleShift_neg_half (hT : IsTwoHandleTriple a b c z 1) {i₀ l : Fin d}
    (hab0 : ∀ i, algebraicIntersection (a i₀) (b i) = 0)
    (hac0 : ∀ j, j ≠ l → algebraicIntersection (a i₀) (c j) = 0)
    (hal : algebraicIntersection (a i₀) (c l) ≠ 0)
    {x y v : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (hdisc : ∀ n : Fin d → ℤ, n l = 0 →
      ∃ (φT : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) y y) (fT : S → ℤ)
        (nb : Fin d → ℤ), IsDomain (range ∘ b) (range ∘ c) φT fT ∧
        IsMaslovIndex (range ∘ b) (range ∘ c) φT 0 ∧ fT z = 0 ∧
        (∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump fT (b k) t (nb k)) ∧
        ∀ k t, (∀ j, c k (Circle.exp t) ∉ range (b j)) → HasJump fT (c k) t (n k))
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    HasTriangleShift z 1 ψ (-1 / 2) := by
  classical
  have := hT.1.1.compactSpace
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, htri⟩ := id hT.1
  have hA := ha.isCurveFamily
  have hB := hb.isCurveFamily
  have hC := hc.isCurveFamily
  have hd : 0 < d := i₀.pos
  -- no domain has a jump across `c l`
  have hl : ∀ {P : S → ℤ} {ja jb jc : Fin d → ℤ}, HasPeriodicBoundary a b c z P ja jb jc →
      jc l = 0 := fun {P ja jb jc} ⟨hcon, _, _, hjb, hjc⟩ => by
    have h := boundary_balance hA hB hC hab.crosses hac.crosses htri hcon hjb hjc i₀
    simp only [hab0, mul_zero, Finset.sum_const_zero, zero_add] at h
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun j _ hj => by
      rw [hac0 j hj, mul_zero]] at h
    exact (mul_eq_zero.1 h).resolve_right hal
  -- the other circles of `c` have intersection number zero with those of `b`
  have hbc0 : ∀ i j, j ≠ l → algebraicIntersection (b i) (c j) = 0 := by
    intro i j hj
    obtain ⟨φT, fT, nb, hfT, -, hzT, hjb, hjc⟩ := hdisc (Pi.single j 1) (by simp [Ne.symm hj])
    obtain ⟨hcon, -, hA', -, hC'⟩ :=
      hasPeriodicBoundary_of_isDomain (a := a) hB hC hfT hzT hjb hjc
    have e₁ : offTriple b a c = offTriple a b c := by
      simp only [offTriple, union_comm (Manifold3.circleSet b) (Manifold3.circleSet a)]
    have h := boundary_balance hB hA hC (MOV.crosses_symm hab.crosses) hbc.crosses
      (by rw [inter_comm (Manifold3.circleSet b)]; exact htri) (e₁ ▸ hcon) hA'
      (fun k => by rw [union_comm (Manifold3.circleSet b)]; exact hC' k) i
    simpa [Pi.single_apply, ite_mul] using h
  suffices h : HasTriangleShift z 1 ψ (-((1 : ℕ) : ℚ) / 2) by simpa using h
  refine hasTriangleShift_of_pairing_zero hT (fun P P' ja jb jc ja' jb' jc' _ hP' =>
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_) fun P hP => ?_
  · rcases eq_or_ne j l with rfl | hj
    · rw [hl hP']; ring
    · rw [hbc0 i j hj, mul_zero]
  · obtain ⟨ja, jb, jc, hP⟩ := hP
    exact hasTriangleChernPairing_zero_of_discs hT.1 hd hx h0 ψ hP fun n hn => hdisc n (by
      rcases hn with rfl | rfl <;> simp [hl hP])


/-- **The number of a cancelling component on a pointed diagram**, from bands of the other
circles. -/
theorem hasTriangleShift_neg_half_of_bands {E : PointedDiagram}
    {c : Fin E.d → Circle → E.Surface} {m : Fin E.k} (hk : E.k = 1)
    (hT : IsTwoHandleTriple E.lower E.upper c (E.w m) 1) {i₀ l : Fin E.d}
    (hab0 : ∀ i, algebraicIntersection (E.lower i₀) (E.upper i) = 0)
    (hac0 : ∀ j, j ≠ l → algebraicIntersection (E.lower i₀) (c j) = 0)
    (hal : algebraicIntersection (E.lower i₀) (c l) ≠ 0) {x : E.Generator}
    (hx : IsTorsionAt E x) {ι : Type*} [Finite ι] {K : Set E.Surface}
    {G : ι → ℝ × ℝ → E.Surface} (hG : IsBandFamily K G) (hzK : E.w m ∈ K) {v v' : ℝ × ℝ}
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v') {e : ι → Fin E.d}
    (he : Injective e) (hel : ∀ k, k ≠ l → k ∈ range e)
    (hbe : ∀ i, range (E.upper (e i)) = range (bandCurve G v i))
    (hce : ∀ i, range (c (e i)) = range (bandCurve G v' i))
    (hoff : ∀ k ∉ range e, ∀ i q, |(q : ℝ × ℝ).2| < 1 →
      G i q ∉ range (E.upper k) ∪ range (c k))
    {θ v₀ : SymmetricProductSpace E.Surface E.d}
    (hθ : θ ∈ torus (range ∘ E.upper) ∩ torus (range ∘ c))
    (ψ : TriangleClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) (torus (range ∘ c))
      x.1 θ v₀) :
    HasTriangleShift (E.w m) 1 ψ (-1 / 2) := by
  have : Subsingleton (Fin E.k) := hk ▸ inferInstance
  refine hasTriangleShift_neg_half hT hab0 hac0 hal x.2 (fun γ μ n hμ hn => ?_)
    (fun n hn => exists_disc_of_bands hG hzK hv hv' hne hT.1.2.2.1 hT.1.2.2.2.1
      hT.1.2.2.2.2.2.2.1 he hbe hce hoff hθ n fun k hk => by
        rw [not_imp_comm.1 (hel k) hk, hn]) ψ
  have h := hx (μ - 2 * n) ⟨γ, μ, fun _ => n, hμ, fun i => by
    rwa [Subsingleton.elim i m], by simp [maslovDifference, hk]⟩
  omega

/-- **The circles of the band of a one-handle have intersection number zero.** -/
theorem IsTranslateBand.algebraicIntersection_eq_zero {E : PointedDiagram} {a b : Fin E.d}
    {G : ℝ × ℝ → E.Surface} (h : IsTranslateBand E a b G) :
    algebraicIntersection (E.lower a) (E.upper b) = 0 := by
  have hF : IsBandFamily ∅ fun _ : Fin 1 => G :=
    ⟨fun _ => h.isBand, fun i j _ _ _ _ _ => Subsingleton.elim i j, fun _ _ _ => notMem_empty _⟩
  set w : ℝ × ℝ := (1 / 4, 0) with hwdef
  have hw : |w.1| + |w.2| < 1 := by norm_num [hwdef]
  have h0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  set γ := bandCurve (fun _ : Fin 1 => G) 0 0 with hγ
  set δ := bandCurve (fun _ : Fin 1 => G) w 0 with hδ
  have hγs : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ :=
    (hF.isCircleSystem_waveGraph h0).isSmoothEmbedding_circleDescent 0
  have hδs : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ :=
    (hF.isCircleSystem_waveGraph hw).isSmoothEmbedding_circleDescent 0
  have hra : range (E.lower a) = range γ := by
    rw [hγ, hF.range_bandCurve, h.range_core]
    simp [wave]
  have hrb : range (E.upper b) = range δ := by rw [hδ, hF.range_bandCurve, h.range_wave]
  obtain ⟨σ, -, hσ⟩ := exists_sign_velocity hγs (E.lower_isSmoothEmbedding a) hra
  obtain ⟨τ, -, hτ⟩ := exists_sign_velocity hδs (E.upper_isSmoothEmbedding b) hrb
  have hγe : ∀ r, γ (Circle.exp r) = G (r, 0) := fun r => by
    rw [hγ, hF.bandCurve_exp h0]; simp [wave]
  have hδe : ∀ r, δ (Circle.exp r) = G (r, wave w r) := fun r => hF.bandCurve_exp hw 0 r
  -- where they meet
  have hmeet : ∀ r r', γ (Circle.exp r) = δ (Circle.exp r') → Circle.exp r = Circle.exp r' ∧
      (Circle.exp r = Circle.exp 0 ∨ Circle.exp r = Circle.exp π) := fun r r' e => by
    rw [hγe, hδe] at e
    obtain ⟨h2, k, hk⟩ := h.isBand.injective (r, 0) (r', wave w r') (by simp)
      ((Isotopy.abs_wave_le w r').trans_lt hw) e
    have hsin : Real.sin r' = 0 := by simpa [hwdef, wave] using h2.symm
    have hrr : Circle.exp r = Circle.exp r' := Circle.exp_eq_exp.2 ⟨k, by simp at hk; linarith⟩
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hsin
    refine ⟨hrr, ?_⟩
    rcases Int.even_or_odd m with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl (hrr.trans (Circle.exp_eq_exp.2 ⟨i, by push_cast at hm; linarith⟩))
    · exact Or.inr (hrr.trans (Circle.exp_eq_exp.2 ⟨i, by push_cast at hm; linarith⟩))
  have hon : ∀ r, Real.sin r = 0 → ∃ s u, E.lower a s = γ (Circle.exp r) ∧
      E.upper b u = γ (Circle.exp r) := fun r hr => by
    obtain ⟨s, hs⟩ : γ (Circle.exp r) ∈ range (E.lower a) := hra ▸ mem_range_self _
    obtain ⟨u, hu⟩ : γ (Circle.exp r) ∈ range (E.upper b) := by
      rw [hrb, hγe]
      exact ⟨Circle.exp r, by rw [hδe]; simp [hwdef, wave, hr]⟩
    exact ⟨s, u, hs, hu⟩
  -- the sign at a common point
  have hsign : ∀ {r : ℝ} {s u : Circle}, Real.sin r = 0 → E.lower a s = γ (Circle.exp r) →
      E.upper b u = γ (Circle.exp r) → crossingSign (E.lower a) (E.upper b) s u =
        σ * (τ * (SignType.sign (Real.cos r) * SignType.sign (signedArea
          (Isotopy.bandDeriv G (r, 0) ((1 : ℝ), (0 : ℝ)))
          (Isotopy.bandDeriv G (r, 0) ((0 : ℝ), (1 : ℝ)))) : SignType) : SignType) := by
    intro r s u hr hs hu
    obtain ⟨s', p, hs', hp, hvs⟩ := hσ s
    obtain ⟨u', q, hu', hq, hvu⟩ := hτ u
    obtain rfl : s' = Circle.exp r := hγs.isEmbedding.injective (hs'.symm.trans hs)
    obtain rfl : u' = Circle.exp r := hδs.isEmbedding.injective (hu'.symm.trans (hu.trans (by
      rw [hγe, hδe]; simp [hwdef, wave, hr])))
    have hwr : wave w r = 0 := by simp [hwdef, wave, hr]
    have hvγ : velocity γ (Circle.exp r) = Isotopy.bandDeriv G (r, 0) ((1 : ℝ), (0 : ℝ)) := by
      rw [hγ, SmallTranslate.velocity_bandCurve hF h0]
      simp [wave]
    have hvδ : velocity δ (Circle.exp r) =
        Isotopy.bandDeriv G (r, 0) ((1 : ℝ), Real.cos r / 4) := by
      rw [hδ, SmallTranslate.velocity_bandCurve hF hw, hwr]
      congr 2
      simp [hwdef, wave]
      ring
    rw [crossingSign, hvs, hvu, hvγ, hvδ,
      show ∀ (x y : ℂ), ((starRingEnd ℂ) ((p : ℂ) * x) * ((q : ℂ) * y)).im =
        p * (q * signedArea x y) from fun x y => by simp [signedArea]; ring,
      Isotopy.signedArea_map]
    simp [div_eq_mul_inv, sign_mul, hp, hq, sign_pos (show (0 : ℝ) < 4⁻¹ by norm_num)]
  obtain ⟨s₀, u₀, hs₀, hu₀⟩ := hon 0 Real.sin_zero
  obtain ⟨s₁, u₁, hs₁, hu₁⟩ := hon π Real.sin_pi
  have hne : (s₀, u₀) ≠ (s₁, u₁) := fun e => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hγs.isEmbedding.injective
      (hs₀.symm.trans ((congrArg (E.lower a) (congrArg Prod.fst e)).trans hs₁)))
    have h1 : ((2 * k : ℤ) : ℝ) * π = (-1 : ℤ) * π := by push_cast; linarith
    have h2 : (2 * k : ℤ) = -1 := Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero h1)
    omega
  have hset : {p : Circle × Circle | E.lower a p.1 = E.upper b p.2} = {(s₀, u₀), (s₁, u₁)} := by
    refine Subset.antisymm ?_ ?_
    · rintro ⟨s, u⟩ (e : E.lower a s = E.upper b u)
      obtain ⟨r, hr⟩ : E.lower a s ∈ range γ := hra ▸ mem_range_self s
      obtain ⟨r', hr'⟩ : E.upper b u ∈ range δ := hrb ▸ mem_range_self u
      obtain ⟨r, rfl⟩ := Circle.exp_surjective r
      obtain ⟨r', rfl⟩ := Circle.exp_surjective r'
      obtain ⟨-, hr0 | hr0⟩ := hmeet r r' (hr.trans (e.trans hr'.symm))
      · rw [hr0] at hr
        exact Or.inl (Prod.ext ((E.lower_isSmoothEmbedding a).isEmbedding.injective
          (hr.symm.trans hs₀.symm)) ((E.upper_isSmoothEmbedding b).isEmbedding.injective
          (e.symm.trans (hr.symm.trans hu₀.symm))))
      · rw [hr0] at hr
        exact Or.inr (Prod.ext ((E.lower_isSmoothEmbedding a).isEmbedding.injective
          (hr.symm.trans hs₁.symm)) ((E.upper_isSmoothEmbedding b).isEmbedding.injective
          (e.symm.trans (hr.symm.trans hu₁.symm))))
    · rintro _ (rfl | rfl)
      exacts [hs₀.trans hu₀.symm, hs₁.trans hu₁.symm]
  rw [algebraicIntersection, hset, finsum_mem_pair hne,
    hsign Real.sin_zero hs₀ hu₀, hsign Real.sin_pi hs₁ hu₁, Real.cos_zero, Real.cos_pi]
  rcases Surgery.forall_pos_or_forall_neg h.isBand with hp | hp
  · rw [sign_pos (hp _ (by simp)), sign_pos (hp _ (by simp))]
    cases σ <;> cases τ <;> simp
  · rw [sign_neg (hp _ (by simp)), sign_neg (hp _ (by simp))]
    cases σ <;> cases τ <;> simp

/-- **The number of the triple that cancels a one-handle.**  The circle `c b` meets the core
once, and the other circles of `c` miss it and have, with the upper ones, the points of waves in
bands off the basepoint, the core and the circle `c b`.  At a generator with torsion the number is
`-1/2`. -/
theorem IsTranslateBand.hasTriangleShift_neg_half {E : PointedDiagram} {a b : Fin E.d}
    {G : ℝ × ℝ → E.Surface} (h : IsTranslateBand E a b G) {c : Fin E.d → Circle → E.Surface}
    {m : Fin E.k} (hk : E.k = 1) (hT : IsTwoHandleTriple E.lower E.upper c (E.w m) 1)
    (honce : (range (E.lower a) ∩ range (c b)).ncard = 1)
    (hmiss : ∀ j, j ≠ b → Disjoint (range (E.lower a)) (range (c j))) {x : E.Generator}
    (hx : IsTorsionAt E x) {K : Set E.Surface} {H : {j // j ≠ b} → ℝ × ℝ → E.Surface}
    (hH : IsBandFamily K H) (hwK : E.w m ∈ K) {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')
    (hbe : ∀ i, range (E.upper i.1) = range (bandCurve H v i))
    (hce : ∀ i, range (c i.1) = range (bandCurve H v' i))
    (hoff : ∀ i q, |(q : ℝ × ℝ).2| < 1 → H i q ∉ range (E.upper b) ∪ range (c b))
    {θ v₀ : SymmetricProductSpace E.Surface E.d}
    (hθ : θ ∈ torus (range ∘ E.upper) ∩ torus (range ∘ c))
    (ψ : TriangleClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) (torus (range ∘ c))
      x.1 θ v₀) :
    HasTriangleShift (E.w m) 1 ψ (-1 / 2) := by
  refine hasTriangleShift_neg_half_of_bands hk hT (i₀ := a) (l := b) (fun i => ?_)
    (fun j hj => algebraicIntersection_eq_zero_of_disjoint (hmiss j hj)) ?_ hx hH hwK hv hv' hne
    (e := fun i : {j // j ≠ b} => i.1) Subtype.val_injective (fun k hk' => ⟨⟨k, hk'⟩, rfl⟩)
    hbe hce (fun k hk' i q hq => ?_) hθ ψ
  · rcases eq_or_ne i b with rfl | hi
    · exact h.algebraicIntersection_eq_zero
    refine algebraicIntersection_eq_zero_of_disjoint (disjoint_left.2 fun p hp hp' => ?_)
    rw [h.range_core] at hp
    obtain ⟨s, rfl⟩ := hp
    exact h.notMem (s, 0) (by simp) (Or.inr (Or.inr (Or.inr (mem_biUnion hi hp'))))
  · obtain ⟨p, hp⟩ := ncard_eq_one.1 honce
    intro h0
    have h1 := algebraicIntersection_mul_self_of_meet_once
      (E.lower_isSmoothEmbedding a).isEmbedding.injective (hT.1.2.2.2.1.1 b).isEmbedding.injective
      hp fun s t hst => hT.1.2.2.2.2.2.1 a b s t hst
    simp [h0] at h1
  · obtain rfl : k = b := by_contra fun h' => hk' ⟨⟨k, h'⟩, rfl⟩
    exact hoff i q hq

end FloerTheory.AbsoluteGrading

end
