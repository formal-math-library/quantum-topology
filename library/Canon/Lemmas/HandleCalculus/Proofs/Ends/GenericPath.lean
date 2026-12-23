/-
Generic paths of tame functions on manifolds with standard ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Family
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Joined
import Canon.Lemmas.Manifold.CubicPerturbation

/-!
# Generic paths of tame functions

Two tame Morse functions are joined by a family of tame functions, uniformly increasing along the
standard field outside a compact set, which is Morse except at finitely many times, at each of
which it has one birth or death.  The family is the convex combination of the two functions
outside a compact set, and is perturbed only there: a small perturbation makes no critical point
where the two functions increase along the field.

## Main results

* `Canon.BirthJet.exists_mem_forall_not_isBadJet_of_span`: the parameters without bad points are
  dense;
* `HandleCalculus.Ends.exists_path_isBirthPoint`, `HandleCalculus.Ends.exists_generic_path`.
-/

noncomputable section

open Set Filter Function Module Canon Canon.BirthJet
open scoped Manifold ContDiff Topology

namespace Canon.BirthJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- An affine family containing the cubic polynomials moving linearly in time on each of finitely
many pieces has parameters without bad points in every non-empty open set. -/
theorem exists_mem_forall_not_isBadJet_of_span {ι : Type*} [Finite ι] {b : ℝ → ℝ}
    {V : ι → Set (ℝ × E)} {B : ι → ℝ × E → ℝ} {Λ : ι → P →ₗ[ℝ] ℝ × E → ℝ}
    (hV : ∀ i, IsOpen (V i)) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (V i))
    (hΛ : ∀ i p, ContDiffOn ℝ ∞ (Λ i p) (V i)) (hb : ContDiff ℝ ∞ b)
    (hb0 : ∀ i, ∀ z ∈ V i, b z.1 ≠ 0)
    (hspan : ∀ i, ∀ z ∈ V i, ∀ q q' : Cubic E, ∃ p : P,
      Λ i p =ᶠ[𝓝 z] fun y => b y.1 * (q.eval y.2 + y.1 * q'.eval y.2))
    {O : Set P} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ p ∈ O, ∀ i, ∀ z ∈ V i, ¬IsBadJet (B i + Λ i p) z := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨hne.some, hne.some_mem, fun i => isEmptyElim i⟩
  rcases Nat.eq_zero_or_pos (finrank ℝ P) with hP | hP
  · -- without parameters the pieces are empty or the space has dimension zero
    have := Module.finrank_zero_iff.1 hP
    refine ⟨hne.some, hne.some_mem, fun i z hz ⟨v, ⟨hv, _⟩, _⟩ => ?_⟩
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →L[ℝ] ℝ, ℓ v = 1 := SeparatingDual.exists_eq_one hv
    obtain ⟨p₁, h₁⟩ := exists_badEquations_eq (Λ := Λ i) false hb (hspan i) (hb0 i) hz hv (ℓ, 0, 0)
    obtain ⟨p₀, h₀⟩ := exists_badEquations_eq (Λ := Λ i) false hb (hspan i) (hb0 i) hz hv 0
    rw [Subsingleton.elim p₁ p₀, h₀] at h₁
    simpa [hℓ] using (DFunLike.congr_fun (congrArg Prod.fst h₁) v).symm
  set bad : ι → Set P := fun i => {p | ∃ z ∈ V i, IsBadJet (B i + Λ i p) z}
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => dimH (bad i))
  have hlt : dimH (⋃ i, bad i) < finrank ℝ P := by
    rw [dimH_iUnion, ← hi]
    exact dimH_setOf_exists_isBadJet_lt (hV i) (hB i) (hΛ i) hb (hb0 i) (hspan i) hP
  obtain ⟨p, hpO, hp⟩ := (dense_compl_of_dimH_lt_finrank hlt).exists_mem_open hO hne
  exact ⟨p, hp, fun i z hz hbad => hpO (mem_iUnion.2 ⟨i, z, hz, hbad⟩)⟩

end Canon.BirthJet

namespace HandleCalculus.Ends

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {E : Ends n M} {f₀ f₁ : M → ℝ}

omit [IsManifold (𝓡 n) ∞ M] in
/-- The differential of a linear combination. -/
theorem differential_combination {f g : M → ℝ} {x : M} (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) g x) (a c : ℝ) :
    differential (𝓡 n) 𝓘(ℝ, ℝ) (fun y => a * f y + c * g y) x =
      a • differential (𝓡 n) 𝓘(ℝ, ℝ) f x + c • differential (𝓡 n) 𝓘(ℝ, ℝ) g x :=
  ((hf.hasMFDerivAt.const_smul a).add (hg.hasMFDerivAt.const_smul c)).mfderiv

/-- A convex combination of two tame functions is tame. -/
theorem IsTame.convexComb (h₀ : E.IsTame f₀) (h₁ : E.IsTame f₁)
    (hd₀ : MDifferentiable (𝓡 n) 𝓘(ℝ, ℝ) f₀) (hd₁ : MDifferentiable (𝓡 n) 𝓘(ℝ, ℝ) f₁)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : E.IsTame fun x => (1 - u) * f₀ x + u * f₁ x where
  tendsto_top := tendsto_atTop.2 fun c => by
    filter_upwards [h₀.tendsto_top.eventually_ge_atTop c, h₁.tendsto_top.eventually_ge_atTop c]
      with x h h'
    nlinarith [hu.1, hu.2]
  tendsto_bot := tendsto_atBot.2 fun c => by
    filter_upwards [h₀.tendsto_bot.eventually_le_atBot c, h₁.tendsto_bot.eventually_le_atBot c]
      with x h h'
    nlinarith [hu.1, hu.2]
  pos := by
    filter_upwards [h₀.pos, h₁.pos] with x h h'
    rw [differential_combination (hd₀ x) (hd₁ x), add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul]
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · simpa using h
    · nlinarith [hu.2]

/-- A family plus a linear family which spans the cubic polynomials moving linearly in time on
finitely many charted pieces has, for some parameter, no bad point on the pieces and no degenerate
point at all in a compact set where the family alone has none. -/
theorem exists_parameter {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {ι : Type*} [Finite ι]
    {e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {W : ι → Set M} (hW : ∀ i, IsOpen (W i))
    (hWs : ∀ i, W i ⊆ (e i).source) {B : ℝ → M → ℝ}
    (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => B q.1 q.2)
    (L : P →ₗ[ℝ] ℝ → M → ℝ) (hL : ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      fun q : (P × ℝ) × M => L q.1.1 q.1.2 q.2)
    (hspan : ∀ i, ∀ q q' : Cubic (EuclideanSpace ℝ (Fin n)), ∃ p : P, ∀ t, ∀ x ∈ W i,
      L p t x = t * (1 - t) * (q.eval (e i x) + t * q'.eval (e i x)))
    {Q : Set M} (hQ : IsCompact Q)
    (hQ0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Q, ¬IsCriticalPoint (𝓡 n) (B t) x) :
    ∃ p : P, (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Q,
        IsCriticalPoint (𝓡 n) (fun x => B t x + L p t x) x →
          IsNondegenerateCriticalPoint (𝓡 n) (fun x => B t x + L p t x) x) ∧
      ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ W i, ¬IsBadJet
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
          B q.1 ((e i).symm q.2) + L p q.1 ((e i).symm q.2)) (t, e i x) := by
  set G : P × ℝ → M → ℝ := fun r x => B r.2 x + L r.1 r.2 x
  have hG : ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : (P × ℝ) × M => G q.1 q.2 :=
    (hB.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).add hL
  have hsmall : ∀ᶠ p in 𝓝 (0 : P), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Q,
      IsCriticalPoint (𝓡 n) (G (p, q.1)) q.2 →
        IsNondegenerateCriticalPoint (𝓡 n) (G (p, q.1)) q.2 := by
    refine (isCompact_Icc.prod hQ).eventually_forall_of_forall_eventually fun q hq => ?_
    have h0 : G (0, q.1) = B q.1 := funext fun x => by simp [G]
    have := (isOpen_setOf_critical_imp_nondegenerate hG).mem_nhds (x := ((0, q.1), q.2)) (by
      show IsCriticalPoint (𝓡 n) (G (0, q.1)) q.2 → _
      rw [h0]
      exact fun hc => absurd hc (hQ0 _ hq.1 _ hq.2))
    exact (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)).tendsto ((0 : P), q)).eventually this
  set U : ι → Set (ℝ × EuclideanSpace ℝ (Fin n)) := fun i => Ioo (0 : ℝ) 1 ×ˢ (e i '' W i)
  have hU : ∀ i, IsOpen (U i) := fun i =>
    isOpen_Ioo.prod ((e i).isOpen_image_of_subset_source (hW i) (hWs i))
  have hsub : ∀ i, U i ⊆ univ ×ˢ (e i).target := fun i q hq => by
    obtain ⟨x, hx, hxq⟩ := hq.2
    exact ⟨trivial, hxq ▸ (e i).map_source (hWs i hx)⟩
  let Λ : ι → P →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n) → ℝ) := fun i =>
    LinearMap.pi fun q => (LinearMap.proj ((e i).symm q.2)).comp ((LinearMap.proj q.1).comp L)
  obtain ⟨O, hOsub, hO, hO0⟩ := _root_.mem_nhds_iff.1 hsmall
  obtain ⟨p, hpO, hp⟩ := exists_mem_forall_not_isBadJet_of_span (b := fun t => t * (1 - t))
    (B := fun i q => B q.1 ((e i).symm q.2)) (Λ := Λ) hU
    (fun i => (contDiffOn_familyInChart hB (he i)).mono (hsub i))
    (fun i p => (contDiffOn_familyInChart (K := L p) (hL.comp
      (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
        (he i)).mono (hsub i))
    (by fun_prop) (fun i z hz => mul_ne_zero hz.1.1.ne' (sub_pos.2 hz.1.2).ne')
    (fun i z hz q q' => by
      obtain ⟨p, hp⟩ := hspan i q q'
      refine ⟨p, ((hU i).eventually_mem hz).mono fun y hy => ?_⟩
      obtain ⟨x, hx, hxy⟩ := hy.2
      show L p y.1 ((e i).symm y.2) = y.1 * (1 - y.1) * (q.eval y.2 + y.1 * q'.eval y.2)
      rw [← hxy, (e i).left_inv (hWs i hx)]
      exact hp y.1 x hx) hO ⟨0, hO0⟩
  exact ⟨p, fun t ht x hx => hOsub hpO (t, x) ⟨ht, hx⟩,
    fun i t ht x hx => hp i (t, e i x) ⟨ht, mem_image_of_mem _ hx⟩⟩

/-- Two tame Morse functions are joined by a family of tame functions, uniformly increasing along
the standard field near the ends, whose degenerate critical points lie in one compact set and are
births and deaths inside the interval. -/
theorem exists_path_isBirthPoint [T2Space M] [NeZero n] (h₀ : E.IsMorse f₀) (h₁ : E.IsMorse f₁) :
    ∃ (F : ℝ → M → ℝ) (C : Set M),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) ∧
      F 0 = f₀ ∧ F 1 = f₁ ∧ IsCompact C ∧ (∀ t, E.IsTame (F t)) ∧
      (∀ t, ∀ x ∉ C, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (F t) x (E.field x)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 n) (F t) x →
        ¬IsNondegenerateCriticalPoint (𝓡 n) (F t) x →
          x ∈ C ∧ t ∈ Ioo (0 : ℝ) 1 ∧ IsBirthPoint n F t x := by
  classical
  set V := EuclideanSpace ℝ (Fin n)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  have hd₀ := h₀.isMorse.1.mdifferentiable (by simp)
  have hd₁ := h₁.isMorse.1.mdifferentiable (by simp)
  obtain ⟨C₀, hC₀, hout⟩ := mem_cocompact.1 (h₀.isTame.pos.and h₁.isTame.pos)
  -- finitely many bumps whose plateaus cover the compact set
  choose b hb using fun x : M =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := x)).mem_iff.1 univ_mem
  set W : M → Set M := fun x => interior {y | b x y = 1}
  obtain ⟨s, -, hs⟩ := hC₀.elim_nhds_subcover W fun x _ =>
    interior_mem_nhds.2 (b x).eventuallyEq_one
  set e : M → OpenPartialHomeomorph M V := fun c => chartAt V c
  set ψ : M → M → V := fun c x => b c x • e c x
  have hψ : ∀ c, ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ (ψ c) := fun c =>
    (b c).contMDiff_smul contMDiffOn_chart
  set K : Set M := C₀ ∪ ⋃ c ∈ s, tsupport (b c)
  have hK : IsCompact K := hC₀.union (s.isCompact_biUnion fun c _ => (b c).hasCompactSupport)
  have hW : ∀ c, W c ⊆ (e c).source := fun c x hx => by
    have : b c x = 1 := (interior_subset hx : x ∈ {y | b c y = 1})
    exact (b c).support_subset_source (by simp [this])
  -- the family
  set σ := Real.smoothTransition
  set B : ℝ → M → ℝ := fun t x => (1 - σ t) * f₀ x + σ t * f₁ x
  have hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hBs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => B q.1 q.2 := by
    have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => σ q.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact ((contMDiff_const.sub hs).mul (h₀.isMorse.1.comp contMDiff_snd)).add
      (hs.mul (h₁.isMorse.1.comp contMDiff_snd))
  have : Nontrivial V := ⟨EuclideanSpace.single 0 1, 0, fun h => by
    simpa using congrArg (fun v : V => v 0) h⟩
  obtain ⟨κ, _, L, -, hL, hL0, hL1, hLψ, hspan⟩ :=
    exists_cubicPerturbation (ψ := fun c : s => ψ c) fun c => hψ c
  set G : (κ → ℝ) × ℝ → M → ℝ := fun r x => B r.2 x + L r.1 r.2 x
  have hGout : ∀ p t, ∀ x ∉ K, G (p, t) =ᶠ[𝓝 x] B t := fun p t x hx => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    have : ∀ j : s, ψ j y = 0 := fun j => by
      have : b (j : M) y = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hy (.inr (mem_biUnion j.2 h))
      simp [ψ, this]
    simp [G, hLψ p t y this]
  have hBpos : ∀ t, ∀ x ∉ C₀, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (B t) x (E.field x) := by
    intro t x hx
    obtain ⟨h, h'⟩ := hout hx
    rw [differential_combination (hd₀ x) (hd₁ x), add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul]
    rcases eq_or_lt_of_le (hσ t).1 with he | hpos
    · simpa [← he] using h
    · nlinarith [(hσ t).2]
  have hBncrit : ∀ t, ∀ x ∉ C₀, ¬IsCriticalPoint (𝓡 n) (B t) x := fun t x hx hc => by
    have := hBpos t x hx
    simp only [differential, hc.2] at this
    exact lt_irrefl (0 : ℝ) this
  set Q : Set M := K \ ⋃ c ∈ s, W c
  have hQ : IsCompact Q := hK.diff (isOpen_biUnion fun _ _ => isOpen_interior)
  obtain ⟨p, hpQ, hp⟩ := exists_parameter (e := fun i : s => e i)
    (fun i => IsManifold.chart_mem_maximalAtlas _) (W := fun i : s => W i)
    (fun _ => isOpen_interior) (fun i => hW i) hBs L hL
    (fun i q q' => by
      obtain ⟨p, hp⟩ := hspan i q q'
      refine ⟨p, fun t x hx => ?_⟩
      have h1 : b (i : M) x = 1 := (interior_subset hx : x ∈ {w | b (i : M) w = 1})
      rw [hp, show ψ i x = e i x by simp [ψ, h1]]
      rfl)
    hQ (fun t _ x hx => hBncrit t x fun h => hx.2 (hs h))
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => G (p, q.1) q.2 :=
    hBs.add (hL.comp ((((contDiff_const (c := p)).prodMk contDiff_id).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd))
  have hGpos : ∀ t, ∀ x ∉ K, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (G (p, t)) x (E.field x) :=
    fun t x hx => by
      rw [differential, (hGout p t x hx).mfderiv_eq]
      exact hBpos t x fun h => hx (.inl h)
  refine ⟨fun t => G (p, t), K, hF, funext fun x => ?_, funext fun x => ?_, hK,
    fun t => (IsTame.convexComb h₀.isTame h₁.isTame hd₀ hd₁ (hσ t)).congr ?_, hGpos,
    fun t ht x hc hnd => ?_⟩
  · simp [G, B, hL0, σ, Real.smoothTransition.zero_of_nonpos]
  · simp [G, B, hL1, σ, Real.smoothTransition.one_of_one_le]
  · filter_upwards [hK.compl_mem_cocompact] with x hx using (hGout p t x hx).self_of_nhds
  have hxK : x ∈ K := by_contra fun h => by
    have := hGpos t x h
    simp only [differential, hc.2] at this
    exact lt_irrefl (0 : ℝ) this
  have hxW : x ∈ ⋃ c ∈ s, W c := by_contra fun h => hnd (hpQ t ht x ⟨hxK, h⟩ hc)
  have htI : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨ht.1.lt_of_ne fun h => hnd ?_, ht.2.lt_of_ne fun h => hnd ?_⟩ <;> subst h
    · have e0 : G (p, 0) = f₀ :=
        funext fun x => by simp [G, B, hL0, σ, Real.smoothTransition.zero_of_nonpos]
      simp only [e0] at hc ⊢
      exact h₀.isMorse.2 x hc
    · have e1 : G (p, 1) = f₁ :=
        funext fun x => by simp [G, B, hL1, σ, Real.smoothTransition.one_of_one_le]
      simp only [e1] at hc ⊢
      exact h₁.isMorse.2 x hc
  obtain ⟨c, hcs, hxc⟩ := mem_iUnion₂.1 hxW
  refine ⟨hxK, htI, e c, IsManifold.chart_mem_maximalAtlas _, hW c hxc, ?_,
    hp ⟨c, hcs⟩ t htI x hxc⟩
  exact (exists_isDegenerateJet_iff (F := fun t => G (p, t)) hF
    (IsManifold.chart_mem_maximalAtlas _) (hW c hxc)).2 ⟨hc, hnd⟩

/-- Two tame Morse functions are joined by a tame family which is Morse except at finitely many
times of one birth or death each. -/
theorem exists_generic_path [T2Space M] [NeZero n] (h₀ : E.IsMorse f₀) (h₁ : E.IsMorse f₁) :
    ∃ F : ℝ → M → ℝ, E.IsTameFamily F ∧ F 0 = f₀ ∧ F 1 = f₁ ∧
      ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Ioo 0 1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, t ∉ T → E.IsMorse (F t)) ∧
        ∀ t ∈ T, ∃ z, IsBirthPoint n F t z ∧ ∀ x, x ≠ z → IsCriticalPoint (𝓡 n) (F t) x →
          IsNondegenerateCriticalPoint (𝓡 n) (F t) x := by
  classical
  obtain ⟨F, C, hF, hF0, hF1, hC, htame, hpos, hdeg⟩ := exists_path_isBirthPoint h₀ h₁
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  set D : Set (ℝ × M) := Icc (0 : ℝ) 1 ×ˢ C ∩ {q : ℝ × M | IsCriticalPoint (𝓡 n) (F q.1) q.2 ∧
      ¬IsNondegenerateCriticalPoint (𝓡 n) (F q.1) q.2}
  have hbad : IsClosed {q : ℝ × M | IsCriticalPoint (𝓡 n) (F q.1) q.2 ∧
      ¬IsNondegenerateCriticalPoint (𝓡 n) (F q.1) q.2} := by
    rw [← isOpen_compl_iff]
    convert isOpen_setOf_critical_imp_nondegenerate hF using 1
    ext q
    simp [imp_iff_not_or]
  have hDc : IsCompact D := (isCompact_Icc.prod hC).inter_right hbad
  have hD : ∀ q ∈ D, q.1 ∈ Ioo (0 : ℝ) 1 ∧ IsBirthPoint n F q.1 q.2 := fun q hq =>
    (hdeg q.1 hq.1.1 q.2 hq.2.1 hq.2.2).2
  have hfin : D.Finite := by
    refine hDc.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun q hq => ?_)
    obtain ⟨e, he, hqe, hb⟩ := (hD q hq).2
    have hev := hb.eventually_eq (isOpen_univ.prod e.open_target)
      (contDiffOn_familyInChart hF he) ⟨trivial, e.map_source hqe⟩
    have hmap : Tendsto (fun r : ℝ × M => (r.1, e r.2)) (𝓝 q) (𝓝 (q.1, e q.2)) :=
      continuousAt_fst.prodMk ((e.continuousAt hqe).comp continuousAt_snd)
    obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 ((hmap.eventually hev).and
      (continuousAt_snd.eventually (e.open_source.mem_nhds hqe)))
    refine ⟨O, hOo, Subset.antisymm (fun r hr => ?_) (singleton_subset_iff.2 ⟨hqO, hq⟩)⟩
    obtain ⟨v, hv⟩ := (exists_isDegenerateJet_iff hF he (hO r hr.1).2).2 hr.2.2
    have h := (hO r hr.1).1 v hv
    exact Prod.ext (congrArg Prod.fst h :) (e.injOn (hO r hr.1).2 hqe (congrArg Prod.snd h :))
  set Z : Finset M := (hfin.image Prod.snd).toFinset
  have hZ : ∀ q ∈ D, q.2 ∈ Z := fun q hq => (Set.Finite.mem_toFinset _).2 (mem_image_of_mem _ hq)
  -- separate the times of the degenerate points by a function with compact support
  obtain ⟨V, hV, hVd⟩ := Z.finite_toSet.t2_separation
  choose b hb using fun z : M =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := z)).mem_iff.1
      ((hV z).2.mem_nhds (hV z).1)
  set c : Z → ℝ := fun z => ((Fintype.equivFin Z z : ℕ) : ℝ)
  set ψ : M → ℝ := fun x => ∑ z : Z, c z * b z.1 x
  have hψs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ :=
    ContMDiff.sum fun z _ => contMDiff_const.mul (b z.1).contMDiff
  have hψ : ∀ z : Z, ψ =ᶠ[𝓝 (z : M)] fun _ => c z := fun z => by
    filter_upwards [(hV z.1).2.mem_nhds (hV z.1).1, (b z.1).eventuallyEq_one] with x hx hx1
    show ∑ w : Z, c w * b w.1 x = c z
    rw [Finset.sum_eq_single z (fun w _ hw => ?_) (by simp), hx1, Pi.one_apply, mul_one]
    rw [image_eq_zero_of_notMem_tsupport (fun h => disjoint_left.1
      (hVd w.2 z.2 fun e => hw (Subtype.ext e)) ((hb w.1).2 h) hx), mul_zero]
  set K : Set M := C ∪ ⋃ z ∈ Z, tsupport (b z)
  have hK : IsCompact K := hC.union (Z.isCompact_biUnion fun z _ => (b z).hasCompactSupport)
  have hψK : ∀ x ∉ K, ψ =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact Finset.sum_eq_zero fun z _ => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hy (.inr (mem_biUnion z.2 h)), mul_zero]
  obtain ⟨r, hr, hrD⟩ : ∃ r > (0 : ℝ), ∀ q ∈ D, 2 * r < q.1 ∧ q.1 + 2 * r < 1 := by
    have : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ D, 2 * r < q.1 ∧ q.1 + 2 * r < 1 :=
      hfin.eventually_all.2 fun q hq => by
        have h := (hD q hq).1
        refine ((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
          (by simpa using h.1)).and ?_
        exact (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_lt
          continuousAt_const (by simpa using h.2)
    obtain ⟨r, hr, hr0⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, hr0, hr⟩
  set γ : ℝ → ℝ := fun t => Real.smoothTransition (t / r) * Real.smoothTransition ((1 - t) / r)
  have hγ : ContDiff ℝ ∞ γ := by
    have := Real.smoothTransition.contDiff (n := ⊤)
    fun_prop
  have hγ1 : ∀ t ∈ Icc r (1 - r), γ t = 1 := fun t ht => by
    simp only [γ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hr).2 ht.1),
      Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith [ht.2])), one_mul]
  set H : ℝ × ℝ → M → ℝ := fun q x => F (q.2 + q.1 * γ q.2 * ψ x) x
  have hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      fun q : (ℝ × ℝ) × M => H q.1 q.2 := by
    refine hF.comp (ContMDiff.prodMk ?_ contMDiff_snd)
    have h1 := (contDiff_fst (E := ℝ) (F := ℝ) (𝕜 := ℝ) (n := ∞)).mul (hγ.comp contDiff_snd)
    exact ((contDiff_snd (E := ℝ) (F := ℝ) (𝕜 := ℝ)).contMDiff.comp contMDiff_fst).add
      ((h1.contMDiff.comp contMDiff_fst).mul (hψs.comp contMDiff_snd))
  have hHK : ∀ q : ℝ × ℝ, ∀ x ∉ K, H q =ᶠ[𝓝 x] F q.2 := fun q x hx => by
    filter_upwards [hψK x hx] with y hy
    simp only [H, hy, mul_zero, add_zero]
  have hHpos : ∀ q : ℝ × ℝ, ∀ x ∉ K,
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (H q) x (E.field x) := fun q x hx => by
    rw [differential, (hHK q x hx).mfderiv_eq]
    exact hpos q.2 x fun h => hx (.inl h)
  set O : Set (ℝ × M) := Ioo r (1 - r) ×ˢ ⋃ z : Z, interior (V z.1 ∩ {x | ψ x = c z})
  have hO : IsOpen O := isOpen_Ioo.prod (isOpen_iUnion fun _ => isOpen_interior)
  have hDO : D ⊆ O := fun q hq => ⟨⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩,
    mem_iUnion.2 ⟨⟨q.2, hZ q hq⟩, mem_interior_iff_mem_nhds.2 (Filter.inter_mem
      ((hV q.2).2.mem_nhds (hV q.2).1) (hψ ⟨q.2, hZ q hq⟩))⟩⟩
  have hdegF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 n) (F t) x →
      ¬IsNondegenerateCriticalPoint (𝓡 n) (F t) x → (t, x) ∈ D := fun t ht x hc hn =>
    ⟨⟨ht, (hdeg t ht x hc hn).1⟩, hc, hn⟩
  have hout : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ K) \ O,
      IsCriticalPoint (𝓡 n) (H (ε, q.1)) q.2 →
        IsNondegenerateCriticalPoint (𝓡 n) (H (ε, q.1)) q.2 := by
    refine ((isCompact_Icc.prod hK).diff hO).eventually_forall_of_forall_eventually
      fun q hq => ?_
    have h0 : H (0, q.1) = F q.1 := funext fun x => by simp [H]
    have := (isOpen_setOf_critical_imp_nondegenerate hH).mem_nhds (x := ((0, q.1), q.2)) (by
      show IsCriticalPoint (𝓡 n) (H (0, q.1)) q.2 → _
      rw [h0]
      exact fun hc => by_contra fun hn => hq.2 (hDO (hdegF _ hq.1.1 _ hc hn)))
    exact (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)).tendsto ((0 : ℝ), q)).eventually this
  have hsmallε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ z : Z, |ε * c z| < r) ∧
      ∀ q ∈ D, ∀ q' ∈ D, q ≠ q' → ∀ z z' : Z, (z : M) = q.2 → (z' : M) = q'.2 →
        q.1 - ε * c z ≠ q'.1 - ε * c z' := by
    refine ((eventually_all.2 fun z => ?_).filter_mono nhdsWithin_le_nhds).and
      (hfin.eventually_all.2 fun q hq => hfin.eventually_all.2 fun q' hq' => ?_)
    · exact (continuous_abs.comp (continuous_id.mul continuous_const)).continuousAt.eventually
        (eventually_lt_nhds (by simpa using hr))
    · by_cases hqq : q = q'
      · exact Eventually.of_forall fun _ h => absurd hqq h
      by_cases ht : q.1 = q'.1
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) _ z z' hz hz' heq
        have : c z = c z' := by
          rw [ht] at heq
          exact mul_left_cancel₀ hε.ne' (by linarith)
        simp only [c, Nat.cast_inj, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq] at this
        exact hqq (Prod.ext ht (by rw [← hz, ← hz', this]))
      · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
        refine (eventually_all.2 fun z => eventually_all.2 fun z' => ?_).mono
          fun ε hε _ z z' _ _ => hε z z'
        have hcont : Continuous fun ε : ℝ => (q.1 - ε * c z) - (q'.1 - ε * c z') := by fun_prop
        refine (hcont.continuousAt.eventually_ne (x := 0) (y := 0)
          (by simpa [sub_eq_zero] using ht)).mono fun ε h e => h (sub_eq_zero.2 e)
  obtain ⟨ε, ⟨hε1, hε2⟩, hε3⟩ := (hsmallε.and (hout.filter_mono nhdsWithin_le_nhds)).exists
  set G : ℝ → M → ℝ := fun t => H (ε, t)
  set T : Finset ℝ := (hfin.image fun q : ℝ × M => q.1 - ε * ψ q.2).toFinset
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => G q.1 q.2 :=
    hH.comp (((contDiff_const (c := ε)).prodMk contDiff_id).contMDiff.comp contMDiff_fst
      |>.prodMk contMDiff_snd)
  have hψz : ∀ z : Z, ψ z = c z := fun z => (hψ z).self_of_nhds
  have htameG : ∀ t, E.IsTame (G t) := fun t => (htame t).congr <| by
    filter_upwards [hK.compl_mem_cocompact] with x hx using (hHK (ε, t) x hx).self_of_nhds
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 n) (G t) x →
      ¬IsNondegenerateCriticalPoint (𝓡 n) (G t) x →
        ∃ z : Z, x = z ∧ (t + ε * c z, x) ∈ D ∧ t ∈ T := by
    intro t ht x hc hn
    have hxK : x ∈ K := by_contra fun h => by
      have := hHpos (ε, t) x h
      simp only [differential, show mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (H (ε, t)) x = 0 from hc.2] at this
      exact lt_irrefl (0 : ℝ) this
    have hxO : (t, x) ∈ O := by_contra fun h => hn (hε3 (t, x) ⟨⟨ht, hxK⟩, h⟩ hc)
    obtain ⟨htr, hxU⟩ := hxO
    obtain ⟨z, hxz⟩ := mem_iUnion.1 hxU
    have hex : G t =ᶠ[𝓝 x] F (t + ε * c z) := by
      filter_upwards [isOpen_interior.mem_nhds hxz] with y hy
      simp only [G, H, hγ1 t ⟨htr.1.le, htr.2.le⟩, show ψ y = c z from (interior_subset hy).2,
        mul_one]
    have hmem : (t + ε * c z, x) ∈ D := by
      have := abs_lt.1 (hε1 z)
      exact hdegF _ ⟨by linarith [htr.1], by linarith [htr.2]⟩ x
        ((isCriticalPoint_iff_of_eventuallyEq hex).1 hc)
        fun h => hn (IsNondegenerateCriticalPoint.congr_of_eventuallyEq h hex)
    have hxz' : x = z := by_contra fun hne => disjoint_left.1 (hVd (hZ _ hmem) z.2 hne) (hV x).1
      (interior_subset hxz).1
    refine ⟨z, hxz', hmem, (Set.Finite.mem_toFinset _).2 ⟨_, hmem, ?_⟩⟩
    show t + ε * c z - ε * ψ x = t
    rw [hxz', hψz, add_sub_cancel_right]
  refine ⟨G, ⟨hGs, htameG, fun t => (tendsto_snd.eventually hK.compl_mem_cocompact).mono
      fun q hq => hHpos (ε, q.1) q.2 hq⟩, funext fun x => by simp [G, H, γ, hF0],
    funext fun x => by simp [G, H, γ, hF1], T, fun t ht => ?_,
    fun t ht hT => ⟨⟨contMDiff_familyMember hGs t, fun x hc => by_contra fun hn => hT ?_⟩,
      htameG t⟩, fun t ht => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := (Set.Finite.mem_toFinset _).1 (Finset.mem_coe.1 ht)
    have := abs_lt.1 (hε1 ⟨q.2, hZ q hq⟩)
    simp only [show ψ q.2 = _ from hψz ⟨q.2, hZ q hq⟩]
    exact ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
  · exact (key t ht x hc hn).choose_spec.2.2
  obtain ⟨q, hq, rfl⟩ := (Set.Finite.mem_toFinset _).1 ht
  set z : Z := ⟨q.2, hZ q hq⟩
  have hb' := abs_lt.1 (hε1 z)
  have hI : q.1 - ε * c z ∈ Ioo r (1 - r) :=
    ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
  simp only [show ψ q.2 = c z from hψz z]
  refine ⟨q.2, ?_, fun x hx hc => by_contra fun hn => ?_⟩
  · obtain ⟨e, he, hqe, hbj⟩ := (hD q hq).2
    refine ⟨e, he, hqe, isBirthJet_congr ?_ (IsBirthJet.comp_add (ε * c z)
      (by rwa [sub_add_cancel]))⟩
    have hsym : Tendsto (fun w : ℝ × EuclideanSpace ℝ (Fin n) => (w.1, e.symm w.2))
        (𝓝 (q.1 - ε * c z, e q.2)) (𝓝 (q.1 - ε * c z, q.2)) := by
      have := continuousAt_fst.prodMk ((e.continuousAt_symm (e.map_source hqe)).comp
        (x := (q.1 - ε * c z, e q.2)) (f := Prod.snd) continuousAt_snd)
      simpa [ContinuousAt, e.left_inv hqe] using this
    filter_upwards [hsym.eventually (prod_mem_nhds (isOpen_Ioo.mem_nhds hI) (hψ z))] with w hw
    simp only [G, H, hγ1 w.1 ⟨hw.1.1.le, hw.1.2.le⟩, show ψ (e.symm w.2) = c z from hw.2, mul_one]
  · have hI' : q.1 - ε * c z ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
    obtain ⟨z', hz', hmem, -⟩ := key _ hI' x hc hn
    refine hε2 q hq _ hmem (fun h => hx (congrArg Prod.snd h).symm) z z' rfl hz'.symm ?_
    show q.1 - ε * c z = q.1 - ε * c z + ε * c z' - ε * c z'
    ring

end HandleCalculus.Ends

end
