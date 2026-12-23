/-
Horizontal homotopies of maps into the universal total space.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.TotalSpace

/-!
# Horizontal homotopies

A homotopy of maps into the total space of the universal bundle is horizontal if the universal
connection vanishes on its velocity. Any two smooth maps of a manifold of dimension at most three
are joined by a horizontal homotopy: the connections that they induce on the trivial bundle are
joined by a segment.

## Main results

* `FurtherTheory.exists_horizontal_trans`: concatenation.
* `FurtherTheory.exists_horizontal_homotopy`: existence.
* `FurtherTheory.exists_homotopy_kernel`: existence, with the directions in which both maps are
  horizontal.
-/

open Bundle MulOpposite Manifold ChernSimons
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory

section Trans

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {V : Type*} [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]
  {Θ : ∀ n : N, TangentSpace J n →L[ℝ] V}

/-- The derivative of a homotopy after a change of the parameter. -/
theorem mfderiv_reparam {K : ℝ × M → N} (hK : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ K) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (q : ℝ × M) (τ : ℝ) (v : E) :
    mfderiv (𝓘(ℝ, ℝ).prod I) J (fun q : ℝ × M => K (a q.1, q.2)) q (τ, v) =
      mfderiv (𝓘(ℝ, ℝ).prod I) J K (a q.1, q.2) (τ * deriv a q.1, v) := by
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (Prod.map a (id : M → M)) q :=
    ((ha.contMDiff.prodMap contMDiff_id).mdifferentiable (by simp)) q
  refine (mfderiv_comp_apply_of_eq (g := K) (f := Prod.map a (id : M → M)) q
    (hK.mdifferentiableAt (by simp)) hd rfl (τ, v)).trans ?_
  rw [mfderiv_prodMap (ha.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id]
  refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod I) J K (a q.1, q.2)) (Prod.ext ?_ ?_)
  · show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a q.1 τ = τ * deriv a q.1
    rw [mfderiv_eq_fderiv]
    exact fderiv_eq_smul_deriv τ
  · show mfderiv I I (id : M → M) q.2 v = v
    rw [mfderiv_id]
    rfl

/-- The derivative of a homotopy after a map of the other factor. -/
theorem mfderiv_comp_right {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {K : ℝ × M → N} (hK : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ K) {s : M₁ → M}
    (hs : ContMDiff I₁ I ∞ s) (q : ℝ × M₁) (τ : ℝ) (v : E₁) :
    mfderiv (𝓘(ℝ, ℝ).prod I₁) J (fun q : ℝ × M₁ => K (q.1, s q.2)) q (τ, v) =
      mfderiv (𝓘(ℝ, ℝ).prod I) J K (q.1, s q.2) (τ, mfderiv I₁ I s q.2 v) := by
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I₁) (𝓘(ℝ, ℝ).prod I) (Prod.map (id : ℝ → ℝ) s) q :=
    ((contMDiff_id.prodMap hs).mdifferentiable (by simp)) q
  refine (mfderiv_comp_apply_of_eq (g := K) (f := Prod.map (id : ℝ → ℝ) s) q
    (hK.mdifferentiableAt (by simp)) hd rfl (τ, v)).trans ?_
  rw [mfderiv_prodMap mdifferentiableAt_id (hs.mdifferentiableAt (by simp))]
  refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod I) J K (q.1, s q.2)) (Prod.ext ?_ rfl)
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) q.1 τ = τ
  rw [mfderiv_id]
  rfl

/-- A one-form that vanishes on the velocity of a homotopy vanishes on its multiples. -/
theorem horizontal_smul {K : ℝ × M → N} {q : ℝ × M}
    (h : Θ (K q) (mfderiv (𝓘(ℝ, ℝ).prod I) J K q ((1 : ℝ), (0 : E))) = 0) (τ : ℝ) :
    Θ (K q) (mfderiv (𝓘(ℝ, ℝ).prod I) J K q (τ, (0 : E))) = 0 := by
  have e : ((τ, 0) : ℝ × E) = τ • ((1, 0) : ℝ × E) := by simp
  rw [e]
  exact ((congrArg (Θ (K q)) (map_smul (mfderiv (𝓘(ℝ, ℝ).prod I) J K q) τ
    ((1, 0) : ℝ × E))).trans (map_smul (Θ (K q)) τ _)).trans
      ((congrArg (τ • ·) h).trans (smul_zero τ))

/-- A change of the parameter keeps the velocity in the kernel of a one-form. -/
theorem horizontal_reparam {K : ℝ × M → N} (hK : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ K)
    (h : ∀ q, Θ (K q) (mfderiv (𝓘(ℝ, ℝ).prod I) J K q ((1 : ℝ), (0 : E))) = 0) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (q : ℝ × M) :
    Θ (K (a q.1, q.2))
      (mfderiv (𝓘(ℝ, ℝ).prod I) J (fun q : ℝ × M => K (a q.1, q.2)) q ((1 : ℝ), (0 : E))) = 0 := by
  rw [mfderiv_reparam hK ha]
  exact horizontal_smul (h _) _

/-- The composite with a map of the other factor keeps the velocity in the kernel of a one-form. -/
theorem horizontal_comp {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {K : ℝ × M → N} (hK : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ K)
    (h : ∀ q, Θ (K q) (mfderiv (𝓘(ℝ, ℝ).prod I) J K q ((1 : ℝ), (0 : E))) = 0) {s : M₁ → M}
    (hs : ContMDiff I₁ I ∞ s) (q : ℝ × M₁) :
    Θ (K (q.1, s q.2)) (mfderiv (𝓘(ℝ, ℝ).prod I₁) J (fun q : ℝ × M₁ => K (q.1, s q.2)) q
      ((1 : ℝ), (0 : E₁))) = 0 := by
  rw [mfderiv_comp_right hK hs]
  refine Eq.trans ?_ (h (q.1, s q.2))
  exact congrArg (fun w : E => Θ (K (q.1, s q.2)) (mfderiv (𝓘(ℝ, ℝ).prod I) J K (q.1, s q.2)
    ((1 : ℝ), w))) (map_zero (mfderiv I₁ I s q.2))

/-- Homotopies are concatenated to one; the vectors of the other factor that, with any velocity,
are in the kernel of a one-form along both are so along this one. -/
theorem exists_trans_kernel {K L : ℝ × M → N} (hK : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ K)
    (hL : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ L) (h : ∀ m, K (1, m) = L (0, m)) :
    ∃ F : ℝ × M → N, ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ F ∧ (∀ m, F (0, m) = K (0, m)) ∧
      (∀ m, F (1, m) = L (1, m)) ∧ ∀ m (v : E),
        (∀ t τ : ℝ, Θ (K (t, m)) (mfderiv (𝓘(ℝ, ℝ).prod I) J K (t, m) (τ, v)) = 0) →
        (∀ t τ : ℝ, Θ (L (t, m)) (mfderiv (𝓘(ℝ, ℝ).prod I) J L (t, m) (τ, v)) = 0) →
        ∀ t τ : ℝ, Θ (F (t, m)) (mfderiv (𝓘(ℝ, ℝ).prod I) J F (t, m) (τ, v)) = 0 := by
  let a : ℝ → ℝ := fun t => Real.smoothTransition (3 * t)
  let b : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 2)
  have ha : ContDiff ℝ ∞ a :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hb : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hKa : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ fun q : ℝ × M => K (a q.1, q.2) :=
    hK.comp ((ha.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hLb : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ fun q : ℝ × M => L (b q.1, q.2) :=
    hL.comp ((hb.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  let F : ℝ × M → N := fun q => if q.1 ≤ 1 / 2 then K (a q.1, q.2) else L (b q.1, q.2)
  have hF : ∀ q, (F =ᶠ[𝓝 q] fun q : ℝ × M => K (a q.1, q.2)) ∨
      F =ᶠ[𝓝 q] fun q : ℝ × M => L (b q.1, q.2) := by
    intro q
    by_cases hq : q.1 < 2 / 3
    · refine Or.inl ?_
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hq] with r hr
      show (if r.1 ≤ 1 / 2 then K (a r.1, r.2) else L (b r.1, r.2)) = _
      split_ifs with h'
      · rfl
      · have h1 : a r.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have h2 : b r.1 = 0 := Real.smoothTransition.zero_of_nonpos (by
          have : r.1 < 2 / 3 := hr
          linarith)
        rw [h1, h2, h]
    · refine Or.inr ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
        (show 1 / 2 < q.1 by linarith [not_lt.1 hq])] with r hr
      exact if_neg (not_le.2 hr)
  refine ⟨F, fun q => ?_, fun m => ?_, fun m => ?_, fun m v hKv hLv t τ => ?_⟩
  · rcases hF q with h' | h'
    exacts [(hKa q).congr_of_eventuallyEq h', (hLb q).congr_of_eventuallyEq h']
  · simp [F, a, Real.smoothTransition.zero]
  · norm_num [F, b, Real.smoothTransition.one]
  · have hcongr : ∀ {F' : ℝ × M → N}, F =ᶠ[𝓝 (t, m)] F' →
        Θ (F' (t, m)) (mfderiv (𝓘(ℝ, ℝ).prod I) J F' (t, m) (τ, v)) = 0 →
        Θ (F (t, m)) (mfderiv (𝓘(ℝ, ℝ).prod I) J F (t, m) (τ, v)) = 0 := fun {F'} e h0 => by
      have h1 : ∀ {n n' : N} (_ : n = n') (v : E'), Θ n v = Θ n' v := by
        rintro n _ rfl v
        rfl
      rw [e.mfderiv_eq]
      exact (h1 e.self_of_nhds _).trans h0
    rcases hF (t, m) with h' | h'
    · refine hcongr h' ?_
      rw [mfderiv_reparam hK ha]
      exact hKv _ _
    · refine hcongr h' ?_
      rw [mfderiv_reparam hL hb]
      exact hLv _ _

/-- Homotopies with velocities in the kernel of a one-form are concatenated to one. -/
theorem exists_horizontal_trans {K L : ℝ × M → N} (hK : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ K)
    (hL : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ L) (h : ∀ m, K (1, m) = L (0, m))
    (hKΘ : ∀ q, Θ (K q) (mfderiv (𝓘(ℝ, ℝ).prod I) J K q ((1 : ℝ), (0 : E))) = 0)
    (hLΘ : ∀ q, Θ (L q) (mfderiv (𝓘(ℝ, ℝ).prod I) J L q ((1 : ℝ), (0 : E))) = 0) :
    ∃ F : ℝ × M → N, ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ F ∧ (∀ m, F (0, m) = K (0, m)) ∧
      (∀ m, F (1, m) = L (1, m)) ∧
      ∀ q, Θ (F q) (mfderiv (𝓘(ℝ, ℝ).prod I) J F q ((1 : ℝ), (0 : E))) = 0 := by
  obtain ⟨F, hF, h0, h1, hFΘ⟩ := exists_trans_kernel (Θ := Θ) hK hL h
  exact ⟨F, hF, h0, h1, fun q => hFΘ q.2 0 (fun _ => horizontal_smul (hKΘ _))
    (fun _ => horizontal_smul (hLΘ _)) q.1 1⟩

end Trans

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]

/-- Two smooth maps of a manifold of dimension at most three into the universal total space are
joined by a homotopy along which the universal connection vanishes, with any velocity, on the
vectors on which it vanishes along both maps. -/
theorem exists_homotopy_kernel (hdim : Module.finrank ℝ EM ≤ 3) {g g' : M → D.bundle.E}
    (hg : ContMDiff IM D.IP ∞ g) (hg' : ContMDiff IM D.IP ∞ g') :
    ∃ K : ℝ × M → D.bundle.E, ContMDiff (𝓘(ℝ, ℝ).prod IM) D.IP ∞ K ∧
      (∀ m, K (0, m) = g m) ∧ (∀ m, K (1, m) = g' m) ∧ ∀ m (v : EM),
        D.connection (g m) (mfderiv IM D.IP g m v) = 0 →
        D.connection (g' m) (mfderiv IM D.IP g' m v) = 0 → ∀ t τ : ℝ,
          D.connection (K (t, m)) (mfderiv (𝓘(ℝ, ℝ).prod IM) D.IP K (t, m) (τ, v)) = 0 := by
  let _ := PrincipalBundle.trivialChartedSpace (HB := HM) (H := H) M G
  have := PrincipalBundle.isManifold_trivial IM I M G
  have hP := PrincipalBundle.isSmooth_trivial IM I M G
  let P := PrincipalBundle.trivial M G
  have hs : ContMDiff IM (IM.prod I) ∞ fun m : M => ((m, 1) : M × G) :=
    contMDiff_id.prodMk contMDiff_const
  -- the classifying map of the trivial bundle, and the connection that it induces
  have hcls : ∀ (f : M → D.bundle.E), ContMDiff IM D.IP ∞ f →
      ContMDiff (IM.prod I) D.IP ∞
        (fun p : P.E => op (show M × G from p).2 • f (show M × G from p).1) ∧
      (∀ (a : G) (p : P.E), op (show M × G from op a • p).2 • f (show M × G from op a • p).1 =
        op a • op (show M × G from p).2 • f (show M × G from p).1) := by
    refine fun f hf => ⟨D.isSmooth.contMDiff_smul.comp
      ((hf.comp contMDiff_fst).prodMk contMDiff_snd), fun a p => ?_⟩
    show op ((show M × G from p).2 * a) • f _ = _
    rw [op_mul, mul_smul]
    rfl
  obtain ⟨hF, hFg⟩ := hcls g hg
  obtain ⟨hF₀, hF₀g⟩ := hcls g' hg'
  have hA := PrincipalBundle.isConnection_comp_mfderiv (Q' := P) hP hF hFg D.isConnection
  have hA₀ := PrincipalBundle.isConnection_comp_mfderiv (Q' := P) hP hF₀ hF₀g D.isConnection
  set F : P.E → D.bundle.E := fun p => op (show M × G from p).2 • g (show M × G from p).1
  set F₀ : P.E → D.bundle.E := fun p => op (show M × G from p).2 • g' (show M × G from p).1
  set A : ∀ p : P.E, TangentSpace (IM.prod I) p →L[ℝ] GroupLieAlgebra I G := fun p =>
    D.connection (F p) ∘L mfderiv (IM.prod I) D.IP F p
  set A₀ : ∀ p : P.E, TangentSpace (IM.prod I) p →L[ℝ] GroupLieAlgebra I G := fun p =>
    D.connection (F₀ p) ∘L mfderiv (IM.prod I) D.IP F₀ p
  have hvanish : ∀ {f : M → D.bundle.E} {Φ : M × G → D.bundle.E}
      (_ : ContMDiff (IM.prod I) D.IP ∞ Φ) (_ : ∀ m : M, Φ (m, 1) = f m) (m : M) (v : EM),
      D.connection (f m) (mfderiv IM D.IP f m v) = 0 →
        D.connection (Φ (m, 1)) (mfderiv (IM.prod I) D.IP Φ (m, 1) ((v, 0) : EM × E)) = 0 := by
    intro f Φ hΦ hΦf m v hv
    have h := mfderiv_comp_apply_of_eq (g := Φ) (f := fun m : M => ((m, 1) : M × G)) m
      (hΦ.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) rfl v
    rw [show (Φ ∘ fun m : M => ((m, 1) : M × G)) = f from funext hΦf, mfderiv_prod_left] at h
    refine Eq.trans ?_ hv
    rw [h]
    exact PrincipalBundle.form_apply_congr D.connection (hΦf m) _
  have hex : ∃ K : ℝ × P.E → D.bundle.E,
      ContMDiff (𝓘(ℝ, ℝ).prod (IM.prod I)) D.IP ∞ K ∧
      (∀ (a : G) t p, K (t, op a • p) = op a • K (t, p)) ∧
      ∀ q v, D.connection (K q) (mfderiv (𝓘(ℝ, ℝ).prod (IM.prod I)) D.IP K q v) =
        LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨A, AffineSubspace.mem_top _ _ _⟩
          ⟨A₀, AffineSubspace.mem_top _ _ _⟩ q v := by
    let _ := P.prodTotalChartedSpace (H' := ModelProd HM H) (HX := ℝ) ℝ
    have := P.isManifold_prodTotal (IM.prod I) 𝓘(ℝ, ℝ) ℝ
    obtain ⟨K, hK⟩ := D.exists_connectionMap (𝓘(ℝ, ℝ).prod IM)
      (show Module.finrank ℝ (ℝ × EM) ≤ 4 by rw [Module.finrank_prod, Module.finrank_self]; omega)
      (𝓘(ℝ, ℝ).prod (IM.prod I)) (P.prod ℝ (Homeomorph.refl (ℝ × M))) (hP.prod 𝓘(ℝ, ℝ) ℝ) _
      (PrincipalBundle.isConnection_universalConnectionSegment hA hA₀)
    exact ⟨K, hK.1, fun a t p => hK.2.1 a (t, p), fun q v => DFunLike.congr_fun (hK.2.2 q) v⟩
  obtain ⟨K, hK, hKg, hKA⟩ := hex
  obtain ⟨J₀, hJ₀, hJ₀0, hJ₀1⟩ := D.exists_homotopy IM hdim (IM.prod I) P hP A hA
    F ⟨hF, hFg, fun _ => rfl⟩ _ (D.slice_mem_connectionMaps hK hKg hKA 0 (B := A)
      fun p v => by simp)
  obtain ⟨J₁, hJ₁, hJ₁0, hJ₁1⟩ := D.exists_homotopy IM hdim (IM.prod I) P hP A₀ hA₀
    _ (D.slice_mem_connectionMaps hK hKg hKA 1 (B := A₀) fun p v => by simp)
    F₀ ⟨hF₀, hF₀g, fun _ => rfl⟩
  have hslice : ∀ {J : ℝ × (M × G) → D.bundle.E}
      (_ : ContMDiff (𝓘(ℝ, ℝ).prod (IM.prod I)) D.IP ∞ J) (m : M) (v : EM) (t τ : ℝ),
      D.connection (J (t, (m, 1))) (mfderiv (𝓘(ℝ, ℝ).prod (IM.prod I)) D.IP J (t, (m, 1))
        (τ, ((v, 0) : EM × E))) = 0 →
      D.connection (J (t, (m, 1))) (mfderiv (𝓘(ℝ, ℝ).prod IM) D.IP
        (fun q : ℝ × M => J (q.1, (q.2, 1))) (t, m) (τ, v)) = 0 := by
    intro J hJ m v t τ h
    rw [mfderiv_comp_right hJ hs, mfderiv_prod_left]
    exact h
  have hJv : ∀ {B : ∀ p : P.E, TangentSpace (IM.prod I) p →L[ℝ] GroupLieAlgebra I G}
      {J : ℝ × P.E → D.bundle.E} (_ : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection B J)
      (m : M) (v : EM), B (show M × G from (m, 1)) ((v, 0) : EM × E) = 0 → ∀ t τ : ℝ,
        D.connection (J (t, (m, 1))) (mfderiv (𝓘(ℝ, ℝ).prod IM) D.IP
          (fun q : ℝ × M => J (q.1, (q.2, 1))) (t, m) (τ, v)) = 0 := by
    intro B J hJ m v hv t τ
    refine hslice hJ.1 m v t τ ((DFunLike.congr_fun (hJ.2.2 (t, (show M × G from (m, 1))))
      (τ, ((v, 0) : EM × E))).trans (Eq.trans ?_ hv))
    show B _ (mfderiv (𝓘(ℝ, ℝ).prod (IM.prod I)) (IM.prod I) Prod.snd _ _) = _
    rw [mfderiv_snd]
    rfl
  have hKv : ∀ (m : M) (v : EM), A (show M × G from (m, 1)) ((v, 0) : EM × E) = 0 →
      A₀ (show M × G from (m, 1)) ((v, 0) : EM × E) = 0 → ∀ t τ : ℝ,
        D.connection (K (t, (m, 1))) (mfderiv (𝓘(ℝ, ℝ).prod IM) D.IP
          (fun q : ℝ × M => K (q.1, (q.2, 1))) (t, m) (τ, v)) = 0 := by
    intro m v hv hv₀ t τ
    refine hslice hK m v t τ ((hKA _ _).trans ?_)
    show (AffineMap.lineMap A A₀ t : ∀ p : P.E, TangentSpace (IM.prod I) p →L[ℝ]
      GroupLieAlgebra I G) (show M × G from (m, 1)) ((v, 0) : EM × E) = 0
    rw [AffineMap.lineMap_apply_module]
    refine (congrArg₂ (fun x y : GroupLieAlgebra I G => (1 - t) • x + t • y) hv hv₀).trans ?_
    simp
  have hΔ : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IM.prod I)) ∞
      fun q : ℝ × M => ((q.1, (q.2, 1)) : ℝ × (M × G)) :=
    contMDiff_fst.prodMk (contMDiff_snd.prodMk contMDiff_const)
  obtain ⟨L, hL, hL0, hL1, hLv⟩ := exists_trans_kernel (Θ := D.connection) (hJ₀.1.comp hΔ)
    (hK.comp hΔ) (fun m => hJ₀1 (m, 1))
  obtain ⟨T, hT, hT0, hT1, hTv⟩ := exists_trans_kernel (Θ := D.connection) hL (hJ₁.1.comp hΔ)
    (fun m => (hL1 m).trans (hJ₁0 (m, 1)).symm)
  refine ⟨T, hT, fun m => ?_, fun m => ?_, fun m v hv hv' => ?_⟩
  · refine ((hT0 m).trans (hL0 m)).trans ((hJ₀0 (m, 1)).trans ?_)
    simp [F]
  · refine (hT1 m).trans ((hJ₁1 (m, 1)).trans ?_)
    simp [F₀]
  · have h := hvanish (f := g) hF (fun m => by simp [F]) m v hv
    have h' := hvanish (f := g') hF₀ (fun m => by simp [F₀]) m v hv'
    exact hTv m v (hLv m v (hJv hJ₀ m v h) (hKv m v h h')) (hJv hJ₁ m v h')

/-- Two smooth maps of a manifold of dimension at most three into the universal total space are
joined by a homotopy on whose velocity the universal connection vanishes. -/
theorem exists_horizontal_homotopy (hdim : Module.finrank ℝ EM ≤ 3) {g g' : M → D.bundle.E}
    (hg : ContMDiff IM D.IP ∞ g) (hg' : ContMDiff IM D.IP ∞ g') :
    ∃ K : ℝ × M → D.bundle.E, ContMDiff (𝓘(ℝ, ℝ).prod IM) D.IP ∞ K ∧
      (∀ m, K (0, m) = g m) ∧ (∀ m, K (1, m) = g' m) ∧
      ∀ q, D.connection (K q)
        (mfderiv (𝓘(ℝ, ℝ).prod IM) D.IP K q ((1 : ℝ), (0 : EM))) = 0 := by
  obtain ⟨K, hK, h0, h1, h⟩ := exists_homotopy_kernel D hdim hg hg'
  have hz : ∀ (f : M → D.bundle.E) (m : M), D.connection (f m) (mfderiv IM D.IP f m 0) = 0 :=
    fun f m => (congrArg (D.connection (f m)) (map_zero (mfderiv IM D.IP f m))).trans (map_zero _)
  exact ⟨K, hK, h0, h1, fun q => h q.2 0 (hz g _) (hz g' _) q.1 1⟩

end FurtherTheory
