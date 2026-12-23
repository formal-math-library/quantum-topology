/-
Regular paths of equations by finitely many further perturbations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.OpenAllowed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.FiniteTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.RegularDetour

/-!
# Regular paths

A path of Seiberg-Witten equations joins two regular equations.  A sequence of perturbations is
given which detects the cokernel of the linearised equations at all monopoles.  If the path is
regular to the dimension `k - 1`, where `k ≤ 1`, then small multiples of finitely many of these
perturbations make it regular to the dimension `k`.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds.exists_regular_path`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module Function MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [Fintype κ] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Families which agree with families that keep the allowed pairs do so. -/
private theorem Family.keepsAllowed_of_agreesAt {Λ Λ' : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {P : S.Family Λ}
    {P' : S.Family Λ'} (h : ∀ l, ∃ l', P.AgreesAt l P' l' ∧
      (P'.comp (f := fun _ : Unit => l') contDiff_const).KeepsAllowed W) : P.KeepsAllowed W := by
  intro l v x hv
  obtain ⟨l', h1, h2⟩ := h l
  refine h2 () v x ⟨hv.isField, ?_, rfl⟩
  rw [← hv.equation_eq_zero]
  funext y
  exact congrArg₂ (fun m t => S.theory.equation m v y + t v y) h1.1.symm h1.2.symm

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
/-- A map which fixes the parameters near `l` does not change the family near `l`. -/
private theorem Family.agreesNear_comp {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (P : S.Family Λ) {g : Λ → Λ} (hg : ContDiff ℝ ∞ g) {l : Λ} (h : ∀ᶠ p in 𝓝 l, g p = p) :
    ((P.comp hg).problem fun _ _ => ()).AgreesNear (P.problem fun _ _ => ()) l :=
  h.mono fun _ hp => ⟨congrArg P.metric hp, congrArg P.term hp, rfl⟩

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
/-- Parameters which depend on others in two steps. -/
private theorem Family.comp_comp {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
    (P : S.Family Λ) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) {g : Λ'' → Λ'} (hg : ContDiff ℝ ∞ g)
    {h : Λ'' → Λ} (hh : ContDiff ℝ ∞ h) (e : ∀ p, f (g p) = h p) :
    (P.comp hf).comp hg = P.comp hh := by
  obtain rfl : f ∘ g = h := funext e
  rfl

/-- **Regular paths.**  The path `P` joins the regular equations `F (-1)` and `F 1`.  If it is
regular to the dimension `k - 1`, then small multiples of finitely many of the given perturbations
make it regular to the dimension `k`. -/
theorem Family.HasRegularEnds.exists_regular_path (hE : finrank ℝ E = 4)
    {P : S.Family (Unit × ℝ)} (hP : P.HasRegularEnds W fun _ _ => ())
    (hN : ∀ k, HasFlatConnection (N k).isLocalFrameOn (N k).field) {o : ∀ k, (N k).Signs}
    {n : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℤ} (hn : ∀ k, (N k).IsCount (o k) (n k))
    (hP1 : ∀ l, P.metric l = 1) {R : ℕ → S.NeckTerm} (hR : ∀ j, HasCompactSupport (R j).weight)
    {η : ℕ → M → PairSpace} (hη : ∀ j, S.IsForm (η j))
    (hQ : ∀ n, (P.withTerms hP1 hR hη n).HasRegularSlices W fun _ _ => ())
    (hdetect : ∀ x l, ∀ u ∈ withLimits W.toEnd x, P.IsCentre u →
      (P.problem fun _ _ => ()).IsSolution (l, u) → ∀ L : (Unit × ℝ) × S.pairs.jets →L[ℝ] _,
        (P.problem fun _ _ => ()).IsLinearization (l, u) L → ∀ p : Lp PairSpace 2 T.volume,
          (∀ J, ⟪p, (L (0, J)).1⟫ = 0) →
            (∀ j, ∫ x, ⟪p x, η j x + (R j).term (R j).weight u x⟫ ∂T.volume = 0) → p = 0)
    {F : ℤˣ → S.Family Unit} (hF : ∀ i, (F i).HasRegularSlices W fun _ _ => ())
    (hPF : ∀ (i : ℤˣ) (s : ℝ), 1 ≤ (i : ℤ) * s → ∀ᶠ t in 𝓝 s, P.AgreesAt ((), t) (F i) ())
    (hr : ∀ i x, ((F i).problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0)
    {k b : ℤ} (hk : k ≤ 1)
    (hb : ∀ n x d, ∀ z ∈ ((P.withTerms hP1 hR hη n).problem fun _ _ => ()).solutions
      (W.ofDimension ((P.withTerms hP1 hR hη n).problem fun _ _ => ()) x d), n + b ≤ d)
    (hPk : ∀ x, (P.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ withLimits W.toEnd x ∧ z.1.2 ∈ Icc (-1) 1} (k - 1)) :
    ∃ n : ℕ, ∀ r > 0, ∃ (e : Unit × ℝ → Fin n → ℝ) (he : ContDiff ℝ ∞ e), (∀ p, ‖e p‖ ≤ r) ∧
      (∀ s : ℝ, 1 ≤ s ^ 2 → ∀ᶠ t in 𝓝 s, e ((), t) = 0) ∧
      let Q := (P.withTerms hP1 hR hη n).comp (contDiff_fst.prodMk (contDiff_snd.prodMk he))
      Q.HasRegularEnds W (fun _ _ => ()) ∧ ∀ x, (Q.problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ withLimits W.toEnd x ∧ z.1.2 ∈ Icc (-1) 1} k := by
  have (j : κ) := (hP.isRegular j).finite_criticalClass
  -- monopoles of smaller dimension on the path
  have h1 {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (x v d) (hv : (((), s), v) ∈
      (P.problem fun _ _ => ()).solutions (W.ofDimension (P.problem fun _ _ => ()) x d))
      (hd : d < k) :
      d = k - 1 ∧ Surjective ((P.problem fun _ _ => ()).linearization (((), s), v)) := by
    have h2 := (hPk x).nonneg ⟨hv.1, hv.2.1, hs⟩ hv.2.2 (by linarith)
    obtain ⟨A, hA, hAF, hAi⟩ := hv.2.2
    exact ⟨by linarith, hA.linearization_eq ▸ hPk x _ ⟨hv.1, hv.2.1, hs⟩ A hA hAF (by linarith)⟩
  -- finitely many perturbations are enough
  have h2 (x) := hP.toHasRegularSlices.exists_surjective_withTerms_of_set hP1 hR hη (x := x) hE hQ
    (K := {z | z.1.2 ∈ Icc (-1) 1 ∧ ¬ Surjective ((P.problem fun _ _ => ()).linearization z)})
    (d := k)
    (fun z hz => by
      obtain ⟨s, hs, φ, hφ, hl⟩ := isCompact_Icc.tendsto_subseq fun n => (hz n).2.1
      obtain ⟨ψ, hψ, v, hv, h2⟩ := hP.exists_tendsToPair hE hn (l := ((), s))
        (fun x v d hv hd => h1 hs x v d hv hd) (fun n => (hz (φ n)).1)
        (tendsto_const_nhds.prodMk_nhds hl) fun n => (hz (φ n)).2.2
      exact ⟨_, hv, φ ∘ ψ, hφ.comp hψ, h2⟩) (hdetect x)
  choose m hm using h2
  obtain ⟨n, hmn⟩ := (finite_range m).bddAbove
  set Q := P.withTerms hP1 hR hη n with hQn
  have hd (d : ℤ) :
      (n + d : ℤ) - finrank ℝ (Unit × ℝ × (Fin n → ℝ)) = d - finrank ℝ (Unit × ℝ) := by
    simp [finrank_zero_of_subsingleton (M := Unit)]
    ring
  have h3 {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (x v d) (hv : (((), s, 0), v) ∈
      (Q.problem fun _ _ => ()).solutions (W.ofDimension (Q.problem fun _ _ => ()) x (n + d)))
      (hdk : d ≤ k) : k ≤ d + 1 ∧
        Surjective ((Q.problem fun _ _ => ()).linearization (((), s, 0), v)) := by
    have hv' := Ends.mem_solutions_of_agreesAt (hQ n) hP.toHasRegularSlices
      (agreesAt_withTerms hP1 hR hη n ((), s)) hv (hd d)
    by_cases h4 : Surjective ((P.problem fun _ _ => ()).linearization (((), s), v))
    · refine ⟨?_, surjective_withTerms hP.toHasRegularSlices hQ hv'.1 h4 n⟩
      rcases hdk.lt_or_eq with h | rfl
      · linarith [(h1 hs x v d hv' h).1]
      · linarith
    · obtain rfl : d = k := hdk.eq_of_not_lt fun h => h4 (h1 hs x v d hv' h).2
      refine ⟨by linarith, surjective_withTerms_mono hP.toHasRegularSlices hQ hv'.1
        (hmn (mem_range_self x)) (hm x _ (Ends.mem_solutions_of_agreesAt hP.toHasRegularSlices
          (hQ (m x)) (agreesAt_withTerms hP1 hR hη (m x) ((), s)).symm hv' ?_) rfl ⟨hs, h4⟩)⟩
      simp [finrank_zero_of_subsingleton (M := Unit)]
      ring
  refine ⟨n, fun r hr₀ => ?_⟩
  -- small perturbations keep the allowed pairs
  obtain ⟨ρ', hρ', h4⟩ := exists_forall_of_tendsto (Z := ℝ × (Fin n → ℝ)) (A := univ)
    (s := Prod.fst) (l := Prod.snd) (g := fun _ => 0) continuous_const
    (p := fun p => (Q.comp (f := fun _ : Unit => ((), p.1, p.2)) contDiff_const).KeepsAllowed W)
    fun z _ s hs _ hl hl' => ((tendsto_const_nhds.prodMk_nhds (hl.prodMk_nhds hl')).eventually
      (Family.eventually_keepsAllowed (hQ n).toIsCylindrical hP.isRegular hN (l := ((), s, 0))
        (Family.keepsAllowed_of_agreesAt fun _ => ⟨((), s), agreesAt_withTerms hP1 hR hη n ((), s),
          fun _ v x hv => hP.keepsAllowed ((), s) v x ⟨hv.1, hv.2, hv.3⟩⟩))).exists
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > 0, ρ ≤ min r ρ' := ⟨_, lt_min hr₀ hρ', le_rfl⟩
  have h5 (s : ℝ) (e : Fin n → ℝ) : ∃ s' ∈ Icc (-1 : ℝ) 1, Q.AgreesAt ((), s, e) Q ((), s', e) := by
    have h6 (i : ℤˣ) (hs : 1 ≤ (i : ℤ) * s) : Q.AgreesAt ((), s, e) Q ((), (i : ℤ), e) := by
      have h7 := (hPF i s hs).self_of_nhds.trans (hPF i (i : ℤ) (by
        rcases Int.units_eq_one_or i with rfl | rfl <;> norm_num)).self_of_nhds.symm
      refine ⟨h7.1, funext₂ fun v y => ?_⟩
      rw [withTerms_term, withTerms_term]
      exact congrArg (· + _) (congrFun₂ h7.2 v y)
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · exact ⟨s, hs, rfl, rfl⟩
    · rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · exact ⟨-1, by norm_num, by simpa using h6 (-1) (by norm_num; linarith)⟩
      · exact ⟨1, by norm_num, by simpa using h6 1 (by norm_num; linarith)⟩
  let χ : ContDiffBump (0 : Fin n → ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let g (p : Unit × ℝ × (Fin n → ℝ)) : Unit × ℝ × (Fin n → ℝ) := (p.1, p.2.1, χ p.2.2 • p.2.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((χ.contDiff.comp (contDiff_snd.comp contDiff_snd)).smul (contDiff_snd.comp contDiff_snd)))
  have hg0 (t : ℝ) : g ((), t, 0) = ((), t, 0) := by simp [g]
  have hgρ (p) : ‖(g p).2.2‖ ≤ ρ := by
    by_cases hp : ‖p.2.2‖ < ρ
    · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans hp.le
    · have h6 : χ p.2.2 = 0 := χ.zero_of_le_dist (by simpa [χ] using hp)
      simp [g, h6, hρ.le]
  have hQg : (Q.comp hg).HasRegularEnds W fun _ _ => () :=
    { toHasRegularSlices := (hQ n).comp hg ((hQ n).isCondition.precomp hg)
      keepsAllowed := Family.keepsAllowed_of_agreesAt fun p => by
        obtain ⟨s, hs, h6⟩ := h5 p.2.1 (g p).2.2
        exact ⟨_, (Q.agreesAt_comp hg p).trans h6, h4 (s, (g p).2.2) trivial hs hρ'.le
          ((hgρ p).trans (hρr.trans (min_le_right _ _)))⟩ }
  obtain ⟨δ, hδ, l, hl⟩ := hQg.exists_regular_detour hE hn hk (b := n + b)
    (fun x d z hz => hb n x d _ (Ends.mem_solutions_of_agreesAt hQg.toHasRegularSlices (hQ n)
      (Q.agreesAt_comp hg z.1) hz rfl)) (fun x d z hz hs he hdk => by
        obtain ⟨⟨⟨⟩, s, e⟩, v⟩ := z
        obtain rfl : e = 0 := he
        rw [finrank_fin_fun] at hdk ⊢
        have hgs : ∀ᶠ p in 𝓝 (((), s, 0) : Unit × ℝ × (Fin n → ℝ)), g p = p := by
          have h6 : Tendsto (fun p : Unit × ℝ × (Fin n → ℝ) => p.2.2) (𝓝 ((), s, 0)) (𝓝 0) :=
            (continuous_snd.comp continuous_snd).tendsto _
          filter_upwards [h6.eventually χ.eventuallyEq_one] with p hp
          simp only [g, hp, Pi.one_apply, one_smul]
        have h6 : ((Q.comp hg).problem fun _ _ => ()).AgreesNear (Q.problem fun _ _ => ())
            ((), s, 0) := Q.agreesNear_comp hg hgs
        have hv := Ends.mem_solutions_of_agreesAt hQg.toHasRegularSlices (hQ n)
          ((Q.agreesAt_comp hg ((), s, 0)).trans
            ⟨congrArg Q.metric (hg0 s), congrArg Q.term (hg0 s)⟩) hz rfl
        obtain ⟨h7, h8⟩ := h3 hs x v (d - n) (by rwa [add_sub_cancel]) (by linarith)
        obtain ⟨A, hA, -⟩ := hz.2.2
        rw [(h6.isLinearization hA).linearization_eq] at h8
        exact ⟨by linarith, hA.linearization_eq ▸ h8⟩) fun x d z hz hs he hdk => by
        obtain ⟨⟨⟨⟩, s, e⟩, v⟩ := z
        obtain rfl : e = 0 := he
        rw [finrank_fin_fun] at hdk ⊢
        obtain ⟨i, rfl⟩ : ∃ i : ℤˣ, ((i : ℤ) : ℝ) = s := by
          have h1 : s ^ 2 = 1 := hs
          rw [sq, mul_self_eq_one_iff] at h1
          rcases h1 with rfl | rfl
          exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩]
        have hi := hPF i (i : ℤ) (by rcases Int.units_eq_one_or i with rfl | rfl <;> norm_num)
        have h6 : (Q.comp hg).AgreesAt ((), (i : ℤ), 0) (F i) () :=
          (Q.agreesAt_comp hg _).trans ((Family.AgreesAt.trans ⟨congrArg Q.metric (hg0 _),
            congrArg Q.term (hg0 _)⟩ (agreesAt_withTerms hP1 hR hη n ((), ((i : ℤ) : ℝ)))).trans
              hi.self_of_nhds)
        have h7 := Ends.mem_solutions_of_agreesAt hQg.toHasRegularSlices (hF i) h6 hz
          (d' := d - (n + 1)) (by
            simp [finrank_zero_of_subsingleton (M := Unit)]
            ring)
        have h8 := (hr i x).nonneg ⟨h7.1, h7.2.1⟩ h7.2.2 (by linarith)
        have h9 : d - (n + 1) = 0 := by linarith
        have h10 := (hr i x).isRegular ⟨h7.1, h7.2.1⟩ (h9 ▸ h7.2.2) le_rfl
        rw [← Ends.comp_problem h6] at h10
        exact ⟨by linarith, h10⟩
  have h6 := hg.comp (contDiff_detour δ l)
  refine ⟨fun p => (g (detour δ l p)).2.2, h6.snd.snd, fun p =>
    (hgρ _).trans (hρr.trans (min_le_left _ _)), fun s hs => (eventually_detour_eq hδ hs).mono
      fun t ht => congrArg (fun p => p.2.2) ((congrArg g ht).trans (hg0 t)), ?_⟩
  rw [← hQn, ← Q.comp_comp hg (contDiff_detour δ l) (h := fun p => (p.1, p.2, _)) _
    fun _ => rfl]
  exact ⟨hQg.comp (contDiff_detour δ l) (hQg.isCondition.precomp (contDiff_detour δ l)),
    fun x z hz A hA hF hi =>
      hA.linearization_eq ▸ hl x _ z ⟨hz.1, hz.2.1, A, hA, hF, rfl⟩ hz.2.2 hi⟩

end FurtherProofs.MonopoleKnot.SpincBundle
