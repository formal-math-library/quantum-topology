/-
The periodic domains of a pair of systems from the kernel of its intersection matrix.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DegreeRelation
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.CLS.NoJumpConstant
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.SURG.CircleLabel
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Potential

/-!
# Periodic domains and the intersection matrix

For two transverse systems of attaching circles the kernel of the matrix of intersection numbers
is the lattice of boundary coefficients of periodic domains on the second system (Ozsváth and
Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Proposition
2.15).  So when the columns at some circles vanish and the kernel is spanned by these coordinates,
the domains that jump by one on one of these circles and not on the others are a basis.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_hasJump_of_isSplit`: a split function has one jump along
  each circle.
* `FloerTheory.TorsionNonvanishing.exists_periodicBasis`: the basis.
-/

open Set Function Filter Topology Bruschlinsky
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.GenusDetection
  FloerTheory.GradingAgreement Manifold3

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}

/-- A split function has one jump along each circle of the first family. -/
theorem exists_hasJump_of_isSplit {a b : Fin g → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {f : S → ℤ}
    (hf : IsSplit (⋃ k, range (a k)) (⋃ k, range (b k)) f) (i : Fin g) :
    ∃ n, ∀ θ, a i (Circle.exp θ) ∉ ⋃ k, range (b k) → HasJump f (a i) θ n := by
  classical
  set P : Set ℝ := {θ | a i (Circle.exp θ) ∈ ⋃ k, range (b k)} with hP
  set J : ℝ → ℤ := fun θ => if h : ∃ n, HasJump f (a i) θ n then h.choose else 0 with hJdef
  have hJ : ∀ {θ : ℝ} {n : ℤ}, HasJump f (a i) θ n → J θ = n := fun {θ n} h => by
    have he : ∃ n, HasJump f (a i) θ n := ⟨n, h⟩
    simp only [hJdef, dif_pos he]
    exact he.choose_spec.unique h
  have hloc : ∀ θ, ∃ n, (∀ᶠ t in 𝓝[≠] θ, J t = n) ∧
      (θ ∉ P → J θ = n ∧ HasJump f (a i) θ n) := by
    intro θ
    set x := a i (Circle.exp θ) with hx
    obtain ⟨W, hW, hxW, fA, fB, hfA, hfB, hsum⟩ := hf x
    have hother : ∀ᶠ y in 𝓝 x, ∀ k, k ≠ i → y ∉ range (a k) := by
      refine eventually_all.2 fun k => eventually_imp_distrib_left.2 fun hki => ?_
      exact (isCompact_range (ha.continuous k)).isClosed.isOpen_compl.mem_nhds
        (disjoint_left.1 (ha.disjoint hki.symm) (mem_range_self _))
    have hA : ∀ᶠ y in 𝓝 x, y ∉ range (a i) → ∀ᶠ w in 𝓝 y, fA w = fA y := by
      filter_upwards [hW.mem_nhds hxW, hother] with y hyW hy hyi
      have hyA : y ∉ ⋃ k, range (a k) := by
        simp only [mem_iUnion, not_exists]
        exact fun k => (eq_or_ne k i).elim (fun e => e ▸ hyi) (hy k)
      have := (hfA y ⟨hyW, hyA⟩).eventually_mem (IsOpen.mem_nhds (isOpen_discrete {fA y}) rfl)
      rw [nhdsWithin_eq_nhds.2] at this
      · exact this
      · exact (hW.sdiff (isClosed_iUnion_of_finite fun k =>
          (isCompact_range (ha.continuous k)).isClosed)).mem_nhds ⟨hyW, hyA⟩
    obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (ha.injective i) (ha.contMDiff i)
      (ha.velocity_ne_zero i) (mem_chart_source ℂ x) hA
    -- off the second family the jump of the function is that of the first summand
    have hcont : Continuous fun t : ℝ => a i (Circle.exp t) :=
      (ha.continuous i).comp Circle.exp.continuous
    have hgood : ∀ᶠ t in 𝓝 θ, t ∉ P → HasJump f (a i) t n := by
      filter_upwards [hn, hcont.continuousAt.preimage_mem_nhds (hW.mem_nhds hxW),
        hcont.continuousAt.eventually hother.eventually_nhds] with t ht htW htA htP
      set y := a i (Circle.exp t) with hy
      have hBo : IsOpen (W \ ⋃ k, range (b k)) := hW.sdiff (isClosed_iUnion_of_finite fun k =>
        (isCompact_range (hb.continuous k)).isClosed)
      have hev : ∀ᶠ w in 𝓝 y, (w ∉ range (a i) → f w = fA w + fB w) ∧ fB w = fB y := by
        refine Eventually.and ?_ ?_
        · filter_upwards [hBo.mem_nhds ⟨htW, htP⟩, htA] with w hw hwA hwi
          refine hsum w ⟨hw.1, ?_⟩
          rintro (h | h)
          · obtain ⟨k, hk⟩ := mem_iUnion.1 h
            exact (eq_or_ne k i).elim (fun e => hwi (e ▸ hk)) fun e => hwA k e hk
          · exact hw.2 h
        · have h0 := (hfB y ⟨htW, htP⟩).eventually_mem
            (IsOpen.mem_nhds (isOpen_discrete {fB y}) rfl)
          rw [nhdsWithin_eq_nhds.2 (hBo.mem_nhds ⟨htW, htP⟩)] at h0
          exact h0
      have hs : Tendsto (sidePoint (a i) t) (𝓝[>] 0) (𝓝 y) :=
        (tendsto_sidePoint _ t).mono_left nhdsWithin_le_nhds
      have hs' : Tendsto (fun ε => sidePoint (a i) t (-ε)) (𝓝[>] 0) (𝓝 y) :=
        (tendsto_sidePoint (a i) t).comp (((continuous_neg.tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds).trans_eq (by rw [neg_zero]))
      obtain ⟨L, R, hLR⟩ := exists_sides (ha.injective i) (ha.contMDiff i)
        (ha.velocity_ne_zero i) (mem_chart_source ℂ y) (f := fun _ : S => (0 : ℤ))
        (Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl)
      obtain ⟨hy', hσ⟩ := hLR.self_of_nhds
      have h0 : sidePoint (a i) t 0 = y := by
        simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
        exact (chartAt ℂ _).left_inv (mem_chart_source ℂ _)
      have hvI : 0 < (conj (coordVelocity (a i) y (Circle.exp t)) *
          (Complex.I * coordVelocity (a i) y (Circle.exp t))).im := by
        rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
        exact Complex.normSq_pos.2 (coordVelocity_ne_zero (ha.velocity_ne_zero i _) hy')
      have hoff := hσ (sidePoint (a i) t) h0 (by
        rw [ContinuousAt, h0]; exact tendsto_sidePoint _ _) _
        (hasDerivAt_chartAt_sidePoint hy') hvI
      filter_upwards [ht.1, hoff, hs.eventually hev, hs'.eventually hev]
        with ε hA' ho h1 h2
      rw [h1.1 ho.1, h2.1 ho.2.1, h1.2, h2.2]
      omega
    refine ⟨n, ?_, fun hθ => ⟨hJ (hgood.self_of_nhds hθ), hgood.self_of_nhds hθ⟩⟩
    -- the crossings are isolated
    have hfin : {s : Circle | a i s ∈ ⋃ k, range (b k)}.Finite := by
      refine ((finite_iUnion fun k : Fin g =>
        (finite_crossings ha hb hab i k).image Prod.fst)).subset ?_
      intro s hs
      obtain ⟨k, u, hu⟩ := mem_iUnion.1 (mem_ofPred_eq ▸ hs)
      exact mem_iUnion.2 ⟨k, ⟨(s, u), hu.symm, rfl⟩⟩
    have hiso : ∀ᶠ t in 𝓝[≠] θ, t ∉ P := by
      have hloc : ∀ᶠ t in 𝓝[≠] θ, Circle.exp t ≠ Circle.exp θ := by
        filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show θ - π < θ by linarith [Real.pi_pos])
          (show θ < θ + π by linarith [Real.pi_pos])), self_mem_nhdsWithin] with t ht htne he
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
        obtain ⟨h1, h2⟩ := ht
        have hm0 : m = 0 := by
          by_contra h
          have h3 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h
          rcases le_abs'.1 h3 with h4 | h4 <;> nlinarith [Real.pi_pos]
        exact htne (by simpa [hm0] using hm)
      have hF : (Circle.exp ⁻¹' ({s : Circle | a i s ∈ ⋃ k, range (b k)} \ {Circle.exp θ})ᶜ) ∈
          𝓝 θ := Circle.exp.continuous.continuousAt.preimage_mem_nhds
        ((hfin.sdiff).isClosed.isOpen_compl.mem_nhds (by simp))
      filter_upwards [hloc, nhdsWithin_le_nhds hF] with t h1 h2 h3
      exact h2 ⟨h3, h1⟩
    filter_upwards [hiso, nhdsWithin_le_nhds hgood] with t h1 h2
    exact hJ (h2 h1)
  obtain ⟨n, hn⟩ := DomainBoundary.exists_eq_of_eventually_punctured (P := P) (g := J) fun θ =>
    (hloc θ).imp fun m hm => ⟨hm.1, fun h => (hm.2 h).1⟩
  refine ⟨n, fun θ hθ => ?_⟩
  obtain ⟨m, -, hm⟩ := hloc θ
  obtain ⟨h1, h2⟩ := hm hθ
  rwa [show n = m from (hn θ hθ).symm.trans h1]

variable [CompactSpace S] {a b : Fin g → Circle → S} {z : S}

/-- **The basis of periodic domains.**  If the matrix of intersection numbers of two systems has
zero columns at the circles `idx` and a kernel spanned by these coordinates, then the periodic
domains have a basis which jumps by the identity matrix along these circles of the second. -/
theorem exists_periodicBasis (hS : _root_.Surface.IsOfType S g 0 0) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hab : IsTransversePair a b) {k : ℕ} (idx : Fin k ↪ Fin g)
    (hcol : ∀ i p, intersectionMatrix a b i (idx p) = 0)
    (hker : ∀ v, Matrix.mulVec (intersectionMatrix a b) v = 0 →
      ∀ j, j ∉ range idx → v j = 0) :
    ∃ P : Fin k → S → ℤ,
      (∀ q, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} (P q)) ∧
      (∀ p q θ, b (idx p) (Circle.exp θ) ∉ circleSet a →
        HasJump (P q) (b (idx p)) θ (if p = q then 1 else 0)) ∧
      ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} f →
        ∃ c : Fin k → ℤ, ∀ x ∉ circleSet a ∪ circleSet b, f x = ∑ q, c q * P q x := by
  classical
  have := hS.connectedSpace
  have := ChartedSpace.locallyConnectedSpace ℂ S
  have fa := ha.isCurveFamily
  have fb := hb.isCurveFamily
  obtain ⟨η, hη, hd⟩ := exists_dual_system hS ha
  choose ua hua using fun l => exists_isDualMap (ha.1 l)
  have hε : ∀ l, algebraicIntersection (a l) (η l) * algebraicIntersection (a l) (η l) = 1 :=
    hd.algebraicIntersection_mul_self (fun i => (ha.1 i).isEmbedding.injective)
      fun i => (hη.1 i).isEmbedding.injective
  have hua' : ∀ l i, Circle.degree ((ua l).comp ⟨η i, (hη.1 i).isEmbedding.continuous⟩) =
      if i = l then algebraicIntersection (a l) (η l) else 0 := fun l i => by
    rw [degree_eq_algebraicIntersection (ha.1 l) (hη.1 i) (hd.transverse l i) (hua l)]
    split_ifs with e
    · rw [e]
    · exact algebraicIntersection_of_disjoint (hd.disjoint l i (Ne.symm e))
  have hub : ∀ l j, Circle.degree ((ua l).comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩) =
      intersectionMatrix a b l j := fun l j => by
    rw [intersectionMatrix_apply]
    exact degree_eq_algebraicIntersection (ha.1 l) (hb.1 j) (hab l j) (hua l)
  -- the relation of one column
  have hrel : ∀ q, ∃ n : Fin g ⊕ Fin g → ℤ, (∀ j, n (Sum.inr j) = if j = idx q then 1 else 0) ∧
      ∀ u : C(S, Circle), ∑ i, n i * Circle.degree (u.comp ⟨Sum.elim a b i,
        (Sum.rec (motive := fun i => Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Sum.elim a b i))
          ha.1 hb.1 i).isEmbedding.continuous⟩) = 0 := fun q => by
    obtain ⟨N, M, hNM⟩ := hd.exists_degree_eq_sum hS ha hη
      ⟨b (idx q), (hb.1 _).isEmbedding.continuous⟩
    have hM : ∀ l, M l = 0 := fun l => by
      have h := hNM (ua l)
      rw [hub, hcol] at h
      simp only [degree_eq_zero_of_isAttachingFamily ha (hua l), hua', mul_zero, mul_ite,
        Finset.sum_const_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      have := hε l
      calc M l = M l * algebraicIntersection (a l) (η l) * algebraicIntersection (a l) (η l) := by
            rw [mul_assoc, this, mul_one]
        _ = 0 := by rw [← h, zero_mul]
    refine ⟨Sum.elim (-N) fun j => if j = idx q then 1 else 0, fun j => rfl, fun u => ?_⟩
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_neg_distrib]
    rw [hNM u]
    simp [hM]
  choose n hn hnull using hrel
  have hemb : ∀ i : Fin g ⊕ Fin g,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Sum.elim a b i) :=
    Sum.rec ha.1 hb.1
  choose P hPz hPsplit hPjump using fun q =>
    exists_potential hS ha (c := Sum.elim a b) hemb (n := n q) (hnull q)
  have hA : ∀ (T : Finset (Fin g ⊕ Fin g)) (c : Fin g → Circle → S) (e : Fin g → Fin g ⊕ Fin g),
      (∀ i, i ∈ T ↔ ∃ j, e j = i) → (∀ j, Sum.elim a b (e j) = c j) →
      (⋃ i ∈ T, range (Sum.elim a b i)) = circleSet c := by
    intro T c e hT he
    ext x
    simp only [mem_iUnion, circleSet, hT]
    exact ⟨fun ⟨i, ⟨j, hj⟩, h⟩ => ⟨j, by rwa [← he j, hj]⟩,
      fun ⟨j, h⟩ => ⟨e j, ⟨j, rfl⟩, by rwa [he]⟩⟩
  have hsplit : ∀ q, IsSplit (circleSet a) (circleSet b) (P q) := fun q => by
    have h := hPsplit q (Finset.univ.filter fun i => i.isLeft)
    rw [hA _ a Sum.inl (fun i => by cases i <;> simp) (fun j => rfl)] at h
    have hB : (⋃ i ∉ Finset.univ.filter (fun i : Fin g ⊕ Fin g => i.isLeft),
        range (Sum.elim a b i)) = circleSet b := by
      rw [← hA (Finset.univ.filter fun i => i.isRight) b Sum.inr
        (fun i => by cases i <;> simp) (fun j => rfl)]
      refine iUnion_congr fun i => ?_
      cases i <;> simp
    rwa [hB] at h
  have hjump : ∀ q j θ, b j (Circle.exp θ) ∉ circleSet a →
      HasJump (P q) (b j) θ (if j = idx q then 1 else 0) := fun q j θ hθ => by
    have h := hPjump q (Sum.inr j) θ fun i hi => by
      rcases i with i | i
      · exact fun h => hθ (mem_iUnion.2 ⟨i, h⟩)
      · exact fun h => disjoint_left.1 (hb.2.1 fun e => hi (congrArg Sum.inr e.symm))
          (mem_range_self _) h
    simpa [hn] using h
  refine ⟨P, fun q => isPeriodicDomain_of_isSplit (hsplit q) (by simpa using hPz q),
    fun p q θ hθ => by simpa using hjump q (idx p) θ hθ, fun f hf => ?_⟩
  -- the jumps of a periodic domain
  have hcl : ∀ {c : Fin g → Circle → S}, IsCurveFamily c → IsClosed (circleSet c) := fun hc =>
    isClosed_iUnion_of_finite fun i => (isCompact_range (hc.continuous i)).isClosed
  have hcross : ∀ p ∈ circleSet a ∩ circleSet b,
      ∃ c, IsCrossingChart univ (circleSet a) (circleSet b) p c := by
    rintro p ⟨h1, h2⟩
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h1
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 h2
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective w
    obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing
      (n := 1) one_ne_zero fa fb hab.crosses fa.contMDiff fb.contMDiff hw.symm (U := univ)
      Filter.univ_mem
    exact ⟨_, CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax⟩
  have hfs : IsSplit (circleSet a) (circleSet b) f :=
    isSplit_of_isPeriodicDomain (hcl fa) (hcl fb) hcross hf
  have hsum : ∀ c : Fin k → ℤ, IsSplit (circleSet a) (circleSet b)
      (fun x => f x - ∑ q, c q * P q x) := fun c p => by
    obtain ⟨U, hU, hpU, F, G, hF, hG, hFG⟩ := hfs p
    choose V hV hpV F' G' hF' hG' hFG' using fun q => hsplit q p
    refine ⟨U ∩ ⋂ q, V q, hU.inter (isOpen_iInter_of_finite hV), ⟨hpU, mem_iInter.2 hpV⟩,
      fun x => F x - ∑ q, c q * F' q x, fun x => G x - ∑ q, c q * G' q x, ?_, ?_, fun x hx => ?_⟩
    · exact (hF.mono (by intro x hx; exact ⟨hx.1.1, hx.2⟩)).sub (continuousOn_finsetSum _
        fun q _ => continuousOn_const.mul
          ((hF' q).mono fun x hx => ⟨mem_iInter.1 hx.1.2 q, hx.2⟩))
    · exact (hG.mono (by intro x hx; exact ⟨hx.1.1, hx.2⟩)).sub (continuousOn_finsetSum _
        fun q _ => continuousOn_const.mul
          ((hG' q).mono fun x hx => ⟨mem_iInter.1 hx.1.2 q, hx.2⟩))
    · simp only [hFG x ⟨hx.1.1, hx.2⟩, Finset.sum_congr rfl fun q _ =>
        congrArg (c q * ·) (hFG' q x ⟨mem_iInter.1 hx.1.2 q, hx.2⟩), mul_add,
        Finset.sum_add_distrib]
      ring
  choose J hJ using exists_hasJump_of_isSplit fb fa (isTransversePair_comm hab).crosses
    (f := f) fun p => by
      obtain ⟨U, hU, hpU, F, G, hF, hG, hFG⟩ := hfs p
      exact ⟨U, hU, hpU, G, F, hG, hF, fun x hx => (hFG x ⟨hx.1, fun h => hx.2
        (h.elim Or.inr Or.inl)⟩).trans (add_comm _ _)⟩
  set h : S → ℤ := fun x => f x - ∑ q, J (idx q) * P q x with hh
  have hhs : IsSplit (circleSet a) (circleSet b) h := hsum _
  choose A hA' using exists_hasJump_of_isSplit fa fb hab.crosses (f := h) hhs
  choose B hB' using exists_hasJump_of_isSplit fb fa (isTransversePair_comm hab).crosses
    (f := h) fun p => by
      obtain ⟨U, hU, hpU, F, G, hF, hG, hFG⟩ := hhs p
      exact ⟨U, hU, hpU, G, F, hG, hF, fun x hx => (hFG x ⟨hx.1, fun e => hx.2
        (e.elim Or.inr Or.inl)⟩).trans (add_comm _ _)⟩
  -- no jumps remain on the chosen circles
  have hBidx : ∀ p, B (idx p) = 0 := fun p => by
    obtain ⟨θ, hθ⟩ : ∃ θ, b (idx p) (Circle.exp θ) ∉ circleSet a := by
      by_contra! hall
      have hfin := finite_iUnion fun l : Fin g =>
        (finite_crossings fb fa (isTransversePair_comm hab).crosses (idx p) l).image Prod.fst
      refine ((Set.Ioc_infinite Real.two_pi_pos).image
        (Circle.exp_injOn_Ioc (a := (0 : ℝ)) (sub_zero (2 * π)).le))
          (hfin.subset fun s hs => ?_)
      obtain ⟨θ, -, rfl⟩ := hs
      obtain ⟨l, w, hw⟩ := mem_iUnion.1 (hall θ)
      exact mem_iUnion.2 ⟨l, ⟨(Circle.exp θ, w), hw.symm, rfl⟩⟩
    refine (hB' (idx p) θ hθ).unique ?_
    have h1 := hJ (idx p) θ hθ
    filter_upwards [h1, eventually_all.2 fun q => hjump q (idx p) θ hθ] with ε e1 e2
    rw [hh]
    have e3 : ∑ q, J (idx q) * P q (sidePoint (b (idx p)) θ ε) -
        ∑ q, J (idx q) * P q (sidePoint (b (idx p)) θ (-ε)) = J (idx p) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]
      · rw [← mul_sub, e2 p, if_pos rfl, mul_one]
      · intro q _ hq
        rw [← mul_sub, e2 q, if_neg fun e => hq (idx.injective e).symm, mul_zero]
      · exact fun h => absurd (Finset.mem_univ p) h
    simp only
    omega
  -- the degree relation
  have hloc : ∀ p ∉ circleSet a ∪ circleSet b, ∀ᶠ w in 𝓝 p, h w = h p := fun p hp => by
    have h0 := (hhs.continuousOn p hp).eventually_mem
      (IsOpen.mem_nhds (isOpen_discrete {h p}) rfl)
    rwa [nhdsWithin_eq_nhds.2 (((hcl fa).union (hcl fb)).isOpen_compl.mem_nhds hp)] at h0
  have hdeg : ∀ u : C(S, Circle),
      ∑ l, A l * Circle.degree (u.comp ⟨a l, fa.continuous l⟩) +
        ∑ j, B j * Circle.degree (u.comp ⟨b j, fb.continuous j⟩) = 0 := fun u => by
    set C : Fin 2 → Fin g → Circle → S := ![a, b] with hC
    have hCf : ∀ i, IsCurveFamily (C i) := fun i => by fin_cases i <;> assumption
    choose H hH using fun i l => Surgery.exists_isCircleLift u ((hCf i).continuous l)
    have key := sum_jump_mul_degree_eq_zero hCf (f := h) (A := ![A, B]) (u := u) (H := H)
      (fun i j hij l m => ?_) (fun p hp => hloc p fun h' => hp ?_) (fun i l θ hθ => ?_) hH
      (n := fun i l => Circle.degree (u.comp ⟨C i l, (hCf i).continuous l⟩))
      (fun i l θ => Circle.lift_add_two_pi (f := u.comp ⟨C i l, (hCf i).continuous l⟩) (hH i l).1
        (hH i l).2 θ)
    · rw [Fin.sum_univ_two] at key
      simpa [hC] using key
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact ((finite_crossings fa fb hab.crosses l m).image fun e => a l e.1).subset
            (fun x hx => by
              obtain ⟨⟨s, rfl⟩, t, ht⟩ := hx
              exact ⟨(s, t), ht.symm, rfl⟩)
        | exact ((finite_crossings fb fa (isTransversePair_comm hab).crosses l m).image
            fun e => b l e.1).subset (fun x hx => by
              obtain ⟨⟨s, rfl⟩, t, ht⟩ := hx
              exact ⟨(s, t), ht.symm, rfl⟩)
    · rcases h' with h' | h' <;> obtain ⟨l, hl⟩ := mem_iUnion.1 h'
      exacts [mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨l, hl⟩⟩, mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨l, hl⟩⟩]
    · fin_cases i
      · exact hA' l θ fun e => hθ (mem_iUnion₂.2 ⟨1, by decide, e⟩)
      · exact hB' l θ fun e => hθ (mem_iUnion₂.2 ⟨0, by decide, e⟩)
  have hB0 : ∀ j, B j = 0 := fun j => by
    by_cases hj : j ∈ range idx
    · obtain ⟨p, rfl⟩ := hj
      exact hBidx p
    · refine hker B (funext fun l => ?_) j hj
      have e := hdeg (ua l)
      simp only [degree_eq_zero_of_isAttachingFamily ha (hua l), hub, mul_zero,
        Finset.sum_const_zero, zero_add] at e
      simpa [Matrix.mulVec, dotProduct, mul_comm] using e
  have hA0 : ∀ l, A l = 0 := fun l => by
    obtain ⟨u, hu⟩ : ∃ u : C(S, Circle), ∀ i,
        Circle.degree (u.comp ⟨a i, fa.continuous i⟩) = if i = l then 1 else 0 := by
      obtain ⟨v, hva, -⟩ := hd.exists_dual_classes ha hη
      obtain ⟨u, hu⟩ := cls_surjective (v l)
      exact ⟨u, fun i => by rw [← hva i l, ← hu, degree_cls]⟩
    simpa [hu, hB0] using hdeg u
  have hz : z ∈ offCurves (range ∘ a) (range ∘ b) := fun h => h.elim ha.2.2.2 hb.2.2.2
  refine ⟨fun q => J (idx q), fun x hx => ?_⟩
  have hx' : x ∈ offCurves (range ∘ a) (range ∘ b) := hx
  have e := eq_of_forall_hasJump_zero fa fb hab.crosses (f := h)
    (fun p hp => hloc p hp)
    (fun i θ hθ => hA0 i ▸ hA' i θ fun e => let ⟨j, hj⟩ := mem_iUnion.1 e; hθ j hj)
    (fun i θ hθ => hB0 i ▸ hB' i θ fun e => let ⟨j, hj⟩ := mem_iUnion.1 e; hθ j hj) hx' hz
  have hzv : ∀ q, P q z = 0 := hPz
  simp only [hh, hzv, mul_zero, Finset.sum_const_zero, hf.2.1 z (mem_singleton z), sub_zero] at e
  linarith

end FloerTheory.TorsionNonvanishing
