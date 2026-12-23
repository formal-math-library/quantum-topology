/-
Tubes about the binding of the open book of a Lefschetz function.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Exit
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.TubeComparison
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.ZeroFibre

/-!
# Tubes about the binding

A Lefschetz function `F` on a Stein domain `{ρ ≤ c}` gives an open book on the boundary, whose
binding is the boundary of the zero fibre.  The binding has a tube whose points turn with the discs
of a given product structure about the zero fibre: turning the disc coordinate of a point of the
tube turns the point on its disc.

The centre of the disc through a point of the tube at the distance `r` from the binding lies at the
depth `r² / 2` in a collar of the boundary of the zero fibre.

## Main results

* `FurtherProofs.ContactClass.exists_flow_of_isCompact`: the flow of a dual field near a compact
  set.
* `FurtherProofs.ContactClass.IsLefschetzFunction.exists_collar`: the collar.
* `FurtherProofs.ContactClass.ZeroFibreTube.exists_tube`: the tube.
-/

open scoped Manifold ContDiff Topology ComplexConjugate ComplexOrder
open Set Manifold3

noncomputable section

namespace FurtherProofs.ContactClass

/-- **The flow of a dual field near a compact set.**  If the differentials of the functions `f l`
are jointly onto at the points of the compact set `K`, there is a flow that for short times moves
`f i` at unit speed from the points of `K` and keeps the other functions. -/
theorem exists_flow_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {V : Type*} [TopologicalSpace V] [T2Space V] [ChartedSpace H V] [IsManifold I ∞ V]
    [BoundarylessManifold I V] {j : ℕ} {f : Fin j → V → ℝ}
    (hf : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f l)) {K : Set V} (hK : IsCompact K)
    (hreg : ∀ x ∈ K, ∀ w : Fin j → ℝ,
      ∃ v : TangentSpace I x, ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x v = w l) (i : Fin j) :
    ∃ (δ : ℝ) (Θ : ℝ → V → V), 0 < δ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × V => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
        (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧ ∀ x ∈ K, ∀ s, |s| < δ → ∀ l,
          f l (Θ s x) = f l x + s * (Pi.single i 1 : Fin j → ℝ) l := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := V) I
  obtain ⟨K', hK', hKK', hK'R⟩ :=
    exists_compact_between hK (Manifold.isOpen_setOf_surjective_mfderiv hf) hreg
  obtain ⟨X, hX, ⟨C, hC, hXC⟩, hXK⟩ := exists_field_of_isCompact hK'
    (t := fun x => {v : TangentSpace I x | ∀ l,
      mfderiv I 𝓘(ℝ, ℝ) (f l) x v = (Pi.single i 1 : Fin j → ℝ) l})
    (fun x _ v hv u hu a b _ _ hab l => by
      rw [map_add, map_smul, map_smul, hv l, hu l]
      exact Convex.combo_self hab _)
    (fun x hx => by
      obtain ⟨U, hU, hZ⟩ := Manifold.exists_local_fields_mfderiv_eq_single hf (hK'R hx)
      obtain ⟨Z, hZ, hZ'⟩ := hZ i
      exact ⟨U, hU, Z, hZ, fun y hy => hZ' y hy.1⟩)
  obtain ⟨Θ, hΘ, hΘ0, hΘX, hadd, -⟩ := Manifold.exists_contMDiff_flow hX hC
    (fun x _ => BoundarylessManifold.isInteriorPoint) hXC
  obtain ⟨u, v, hu, -, hu0, hKv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hK
    (isOpen_interior.preimage hΘ.continuous : IsOpen {p : ℝ × V | Θ p.1 p.2 ∈ interior K'}) (by
      rintro ⟨s, x⟩ ⟨rfl, hx⟩
      change Θ 0 x ∈ interior K'
      rw [hΘ0]
      exact hKK' hx)
  obtain ⟨δ, hδ, hδu⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
  refine ⟨δ, Θ, hδ, hΘ, hΘ0, hadd, fun x hx s hs l => ?_⟩
  have h := apply_eq_add_mul_of_isMIntegralCurve (hf l) (hΘX x) (t := s) fun r hr =>
    hXK _ (interior_subset (huv (mk_mem_prod (hδu (mem_ball_zero_iff.2
      ((by simpa using abs_sub_left_of_mem_uIcc hr : |r| ≤ |s|).trans_lt hs))) (hKv hx)))) l
  rwa [hΘ0] at h

/-- The plane is mapped onto a disc of any radius by a radial diffeomorphism. -/
theorem exists_radial_embedding {r : ℝ} (hr : 0 < r) : ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧
    Function.Injective g ∧ (∀ w, Function.Injective (fderiv ℝ g w)) ∧ (∀ w, ‖g w‖ < r) ∧
      (∀ w, ∃ a : ℝ, 0 < a ∧ g w = a * w) ∧ ∀ (a : Circle) w, g (a * w) = a * g w := by
  let U : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  have hU (w : ℂ) : U w ∈ Metric.ball (0 : ℂ) 1 := U.map_source (mem_univ w)
  have hUi (w : ℂ) : U.symm (r⁻¹ • r • U w) = w := by
    rw [inv_smul_smul₀ hr.ne', U.left_inv (mem_univ w)]
  have hUs : ContDiff ℝ ∞ U := OpenPartialHomeomorph.contDiff_univUnitBall
  refine ⟨fun w => r • U w, hUs.const_smul r,
    Function.LeftInverse.injective (g := fun z => U.symm (r⁻¹ • z)) hUi, fun w => ?_,
    fun w => ?_, fun w => ⟨r * (√(1 + ‖w‖ ^ 2))⁻¹, by positivity, ?_⟩, fun a w => ?_⟩
  · have h1 : DifferentiableAt ℝ U.symm (r⁻¹ • r • U w) := by
      rw [inv_smul_smul₀ hr.ne']
      exact (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
        (Metric.isOpen_ball.mem_nhds (hU w))).differentiableAt (n := ∞) (by simp)
    have h2 := (h1.hasFDerivAt.comp (r • U w) ((hasFDerivAt_id _).const_smul r⁻¹)).comp w
      ((hUs.const_smul r).differentiable (by simp) w).hasFDerivAt
    have h3 := h2.unique ((hasFDerivAt_id w).congr_of_eventuallyEq (.of_forall hUi))
    exact .of_comp (f := fderiv ℝ U.symm _ ∘L (r⁻¹ • ContinuousLinearMap.id ℝ ℂ)) fun v v' h =>
      (DFunLike.congr_fun h3 v).symm.trans (h.trans (DFunLike.congr_fun h3 v'))
  · rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 (hU w))
  · simp [U, OpenPartialHomeomorph.univUnitBall_apply, mul_assoc]
  · simp only [U, OpenPartialHomeomorph.univUnitBall_apply, norm_mul, Circle.norm_coe, one_mul,
      mul_smul_comm]

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ} {F : V → ℂ}
  {C : Finset V}

/-- At a boundary point of the zero fibre the differentials of `F` and `ρ` are jointly onto. -/
theorem IsLefschetzFunction.exists_apply_eq (hF : IsLefschetzFunction ρ c F C) {x : V}
    (h0 : F x = 0) (hx : ρ x = c) (z : ℂ) (r : ℝ) : ∃ v : ℂ × ℂ,
      (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x : ℂ × ℂ →L[ℝ] ℂ) v = z ∧
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x : ℂ × ℂ →L[ℝ] ℝ) v = r := by
  let A : ℂ × ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x
  let R : ℂ × ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x
  obtain ⟨v, hv⟩ : ∃ v, A v = z := hF.surjective x (fun h => (hF.lt x h).ne hx) hx.le z
  obtain ⟨u, hu, hu'⟩ : ∃ u, A u = F x ∧ 0 < R u := hF.outward x hx
  refine ⟨v + ((r - R v) / R u) • u, ?_, ?_⟩
  · change A _ = z
    rw [map_add, map_smul, hu, h0, smul_zero, add_zero, hv]
  · change R _ = r
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu'.ne', add_sub_cancel]

/-- On the boundary `F` is a submersion at its zeros. -/
theorem IsLefschetzFunction.surjective_mfderiv_comp (hF : IsLefschetzFunction ρ c F C)
    (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ι : M → V} (hι : IsLevelMap ρ c ι) {y : M}
    (hy : F (ι y) = 0) : Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (F ∘ ι) y) := by
  have hιy := ((hι.contMDiff y).mdifferentiableAt (by simp)).hasMFDerivAt
  let A : ℂ × ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F (ι y)
  let R : ℂ × ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ (ι y)
  let J : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y
  have hJ : Function.Injective J := hι.injective_mfderiv y
  have hRJ : R ∘L J = 0 := by
    have h := ((hρ (ι y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y hιy
    rw [show ρ ∘ ι = fun _ => c from funext hι.apply_eq] at h
    exact h.mfderiv.symm.trans mfderiv_const
  have hR : Function.Surjective R := fun r =>
    (hF.exists_apply_eq hy (hι.apply_eq y) 0 r).imp fun _ h => h.2
  have hker : J.range = R.ker := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact DFunLike.congr_fun hRJ u
    · have h1 := R.toLinearMap.finrank_range_add_finrank_ker
      have h2 : Module.finrank ℝ (ℂ × ℂ) = 4 := by simp
      have h3 : Module.finrank ℝ J.range = 3 :=
        (LinearMap.finrank_range_of_inj hJ).trans finrank_euclideanSpace_fin
      rw [LinearMap.range_eq_top.2 hR, finrank_top, Module.finrank_self, h2] at h1
      exact h3.trans (by omega)
  intro z
  obtain ⟨v, hv, hv'⟩ := hF.exists_apply_eq hy (hι.apply_eq y) z 0
  obtain ⟨u, hu⟩ : v ∈ J.range := hker ▸ hv'
  have h := ((hF.contMDiff (ι y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y hιy
  rw [h.mfderiv]
  exact ⟨u, (congrArg A hu).trans hv⟩

variable [T2Space V] [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V]

/-- The zero fibre has a collar of its boundary, on which `ρ` is the coordinate. -/
theorem IsLefschetzFunction.exists_collar (hF : IsLefschetzFunction ρ c F C)
    (hρ : IsSteinFillable.IsSteinDomain ρ c) : ∃ (δ : ℝ) (S : ℝ → V → V), 0 < δ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ (fun p : ℝ × V => S p.1 p.2) ∧
        (∀ x, S 0 x = x) ∧ (∀ s t x, S (s + t) x = S s (S t x)) ∧
          ∀ x, F x = 0 → ρ x = c → ∀ s, |s| < δ → F (S s x) = 0 ∧ ρ (S s x) = c + s := by
  obtain ⟨hρs, hK, -⟩ := hρ
  let f : Fin 3 → V → ℝ := ![fun x => Complex.reCLM (F x), fun x => Complex.imCLM (F x), ρ]
  have hf : ∀ l, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (f l) := by
    intro l
    fin_cases l
    exacts [Complex.reCLM.contMDiff.comp hF.contMDiff, Complex.imCLM.contMDiff.comp hF.contMDiff,
      hρs]
  obtain ⟨δ, S, hδ, hS, h0, hadd, hSf⟩ := exists_flow_of_isCompact hf
    (K := {x | F x = 0 ∧ ρ x = c})
    (hK.of_isClosed_subset ((isClosed_eq hF.contMDiff.continuous continuous_const).inter
      (isClosed_eq hρs.continuous continuous_const)) fun x hx => hx.2.le)
    (fun x hx w => by
      obtain ⟨v, hv, hv'⟩ := hF.exists_apply_eq hx.1 hx.2 ⟨w 0, w 1⟩ (w 2)
      refine ⟨v, fun l => ?_⟩
      fin_cases l
      · exact (mfderiv_clm_comp hF.contMDiff Complex.reCLM x v).trans (congrArg Complex.re hv)
      · exact (mfderiv_clm_comp hF.contMDiff Complex.imCLM x v).trans (congrArg Complex.im hv)
      · exact hv') 2
  refine ⟨δ, S, hδ, hS, h0, hadd, fun x hx hxc s hs => ⟨Complex.ext ?_ ?_, ?_⟩⟩
  · simpa [f, hx] using hSf x ⟨hx, hxc⟩ s hs 0
  · simpa [f, hx] using hSf x ⟨hx, hxc⟩ s hs 1
  · simpa [f, hxc] using hSf x ⟨hx, hxc⟩ s hs 2

/-- **Tubes about the binding that turn with the discs about the zero fibre.** -/
theorem ZeroFibreTube.exists_tube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (Z : ZeroFibreTube ρ c F) {ι : M → V}
    (hι : IsLevelMap ρ c ι) {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
    (hπ : ∀ x, π x = F (ι x) / (‖F (ι x)‖ : ℂ)) (hL : L.carrier = {x | F (ι x) = 0})
    (hbook : IsSupportingOpenBook.IsOpenBook o L π) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Knot.Tube L, T.PreservesOrientation o ∧
      (∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) ∧
        ∀ i (q : ℝ × ℂ), ι (T i q) ∈ Z.domain ∧ ‖F (ι (T i q))‖ < ε ∧
          ∀ u : ℝ, ι (T i (q.1, (Circle.exp u : ℂ) * q.2)) =
            Z (Z.centre (ι (T i q)), (Circle.exp u : ℂ) * F (ι (T i q))) := by
  have hL0 (i : Fin n) (t : ℝ) : F (ι (L i t)) = 0 := by
    have h : L i t ∈ L.carrier := mem_iUnion.2 ⟨i, t, rfl⟩
    rwa [hL] at h
  have hLd (i : Fin n) (t : ℝ) : ι (L i t) ∈ Z.domain :=
    Z.mem_domain _ (hL0 i t) (hι.apply_eq _).le
  -- the centres of the points of the core
  let k (i : Fin n) (t : ℝ) : V := Z.centre (ι (L i t))
  have hk (i : Fin n) (t : ℝ) : k i t ∈ Z.domain := Z.centre_mem _ (hLd i t)
  have hk0 (i : Fin n) (t : ℝ) : F (k i t) = 0 := Z.apply_centre _ (hLd i t)
  have hkL (i : Fin n) (t : ℝ) : Z (k i t, 0) = ι (L i t) := by
    simpa [hL0] using Z.toFun_centre _ (hLd i t)
  have hkρ (i : Fin n) (t : ℝ) : ρ (k i t) = c := by
    have h1 := hι.apply_eq (L i t)
    rw [← hkL] at h1
    rcases lt_or_ge (c - Z.depth) (ρ (k i t)) with h | h
    · rw [Z.level_toFun _ (hk i t) (hk0 i t) h 0 (by simpa using Z.radius_pos)] at h1
      simpa using h1
    · exact absurd h1
        (Z.level_toFun_lt _ (hk i t) (hk0 i t) h 0 (by simpa using Z.radius_pos)).ne
  obtain ⟨δ, S, hδ, hS, hS0, hSadd, hSρ⟩ := hF.exists_collar hρ
  obtain ⟨e, he, heε, her, heδ, hed⟩ : ∃ e > 0, e ≤ ε ∧ e ≤ Z.radius ∧ e ^ 2 / 2 ≤ δ ∧
      e ^ 2 / 2 ≤ Z.depth := by
    have h1 : Filter.Tendsto (fun e : ℝ => e ^ 2 / 2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).div_const 2).tendsto (0 : ℝ)
    obtain ⟨e, h, he⟩ := ((((eventually_le_nhds hε).and ((eventually_le_nhds Z.radius_pos).and
      ((h1.eventually_le_const hδ).and (h1.eventually_le_const Z.depth_pos)))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨e, he, h⟩
  obtain ⟨g, hg, hgi, hgd, hge, hgr, hgc⟩ := exists_radial_embedding he
  have hg0 : g 0 = 0 := by
    obtain ⟨a, -, ha⟩ := hgr 0
    rw [ha, mul_zero]
  have hsq (w : ℂ) : ‖g w‖ ^ 2 / 2 < e ^ 2 / 2 := by
    have := hge w
    gcongr
  -- the centres of the points of the tube
  let P (i : Fin n) (q : ℝ × ℂ) : V := S (-(‖g q.2‖ ^ 2 / 2)) (k i q.1)
  have hP (i : Fin n) (q : ℝ × ℂ) : F (P i q) = 0 ∧ ρ (P i q) = c + -(‖g q.2‖ ^ 2 / 2) := by
    refine hSρ _ (hk0 i q.1) (hkρ i q.1) _ ?_
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact (hsq q.2).trans_le heδ
  have hPd (i : Fin n) (q : ℝ × ℂ) : P i q ∈ Z.domain :=
    Z.mem_domain _ (hP i q).1 ((hP i q).2.trans_le (by linarith [sq_nonneg ‖g q.2‖]))
  have hgr' (w : ℂ) : ‖g w‖ < Z.radius := (hge w).trans_le her
  have hex (i : Fin n) (q : ℝ × ℂ) : ∃ y, ι y = Z (P i q, g q.2) := by
    have h1 : Z (P i q, g q.2) ∈ range ι := by
      rw [hι.range_eq]
      refine (Z.level_toFun _ (hPd i q) (hP i q).1 ?_ _ (hgr' q.2)).trans ?_
      · rw [(hP i q).2]
        linarith [hsq q.2]
      · rw [(hP i q).2]
        exact neg_add_cancel_right _ _
    exact h1
  choose T hT using hex
  have hFT (i : Fin n) (q : ℝ × ℂ) : F (ι (T i q)) = g q.2 := by
    rw [hT, Z.apply_toFun _ (hPd i q) (hP i q).1 _ (hgr' q.2)]
  have hcT (i : Fin n) (q : ℝ × ℂ) : Z.centre (ι (T i q)) = P i q := by
    rw [hT, Z.centre_toFun _ (hPd i q) (hP i q).1 _ (hgr' q.2)]
  -- the coordinates of a point of the tube
  let Q (x : V) : V × ℂ := (Z (S (‖F x‖ ^ 2 / 2) (Z.centre x), 0), F x)
  have hQ (i : Fin n) (q : ℝ × ℂ) : Q (ι (T i q)) = (ι (L i q.1), g q.2) := by
    simp only [Q, hFT, hcT, P, ← hSadd, add_neg_cancel, hS0, hkL]
  have hQs : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) ∞ Q :=
    (Z.contMDiff_toFun.comp ((hS.comp ((((contDiff_norm_sq ℝ).div_const
      2).contMDiff.comp hF.contMDiff).prodMk Z.contMDiff_centre)).prodMk contMDiff_const)).prodMk
        hF.contMDiff
  have hTs (i : Fin n) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i) := fun q => by
    refine Manifold.contMDiffAt_of_immersion_comp hι.contMDiff hι.isEmbedding.isInducing
      (hι.injective_mfderiv _) ?_
    rw [show ι ∘ T i = fun q => Z (P i q, g q.2) from funext (hT i)]
    exact (Z.contMDiff_toFun.comp ((hS.comp (((((contDiff_norm_sq ℝ).comp hg).div_const
      2).neg.contMDiff.comp contMDiff_snd).prodMk (Z.contMDiff_centre.comp (hι.contMDiff.comp
        ((L.contMDiff i).comp contMDiff_fst))))).prodMk (hg.contMDiff.comp contMDiff_snd))) q
  let T' : Knot.Tube L :=
    { toFun := T
      contMDiff' := hTs
      periodic' i t w := hι.isEmbedding.injective (by
        simp only [hT, P, k, L.periodic i t])
      mfderiv_injective' i q := by
        let A : ℝ →L[ℝ] ℂ × ℂ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) (fun t => ι (L i t)) q.1
        let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g q.2
        let W : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℂ × ℂ) × ℂ :=
          mfderiv (𝓡 3) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) (Q ∘ ι) (T i q)
        let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) q
        have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ))
            ((Q ∘ ι) ∘ T i) q (W ∘L D) :=
          ((hQs.comp hι.contMDiff).mdifferentiable (by simp) _).hasMFDerivAt.comp q
            ((hTs i).mdifferentiable (by simp) q).hasMFDerivAt
        have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ))
            (Prod.map (fun t => ι (L i t)) g) q (A.prodMap B) :=
          ((hι.contMDiff.comp (L.contMDiff i)).mdifferentiable (by simp) q.1).hasMFDerivAt.prodMap
            (hg.contMDiff.mdifferentiable (by simp) q.2).hasMFDerivAt
        rw [show (Q ∘ ι) ∘ T i = Prod.map (fun t => ι (L i t)) g from funext (hQ i)] at h1
        have h3 : W ∘L D = A.prodMap B := h1.mfderiv.symm.trans h2.mfderiv
        have hA : Function.Injective A := by
          refine (injective_iff_map_eq_zero A).2 fun r hr => ?_
          rw [← mul_one r, ← smul_eq_mul, map_smul] at hr
          exact (smul_eq_zero.1 hr).resolve_right fun h => L.mfderiv_comp_left_ne_zero
            hι.contMDiff hι.injective_mfderiv i q.1 (ContinuousLinearMap.ext_ring h)
        have hB : Function.Injective B := by simpa only [B, mfderiv_eq_fderiv] using hgd q.2
        refine .of_comp (f := W) (g := D) ?_
        rw [← ContinuousLinearMap.coe_comp, h3]
        exact hA.prodMap hB
      injective' i j s t w w' h := by
        have h1 := (hQ i (s, w)).symm.trans ((congrArg (Q ∘ ι) h).trans (hQ j (t, w')))
        rw [Prod.mk.injEq] at h1
        have h2 := L.injective (hι.isEmbedding.injective h1.1)
        exact ⟨h2.1, hgi h1.2, h2.2⟩
      core' i t := hι.isEmbedding.injective (by
        simp [hT, P, hg0, hS0, hkL]) }
  obtain ⟨-, -, T₀, hT₀, hπ₀⟩ := hbook
  refine ⟨T', preservesOrientation_of_nonneg hT₀ (G := F ∘ ι)
    ((hF.contMDiff.comp hι.contMDiff).mdifferentiable (by simp))
    (fun i t => hF.surjective_mfderiv_comp hρ.1 hι (hL0 i t)) hL0 (fun i w => ?_) fun i w => ?_,
    fun i t w hw => ?_, fun i q => ⟨?_, ?_, fun u => ?_⟩⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have h1 := (hπ _).symm.trans (hπ₀ i 0 w hw)
      have h2 : F (ι (T₀ i (0, w))) = ‖F (ι (T₀ i (0, w)))‖ * (w / ‖w‖) := by
        rw [← h1]
        exact (mul_div_cancel_of_imp' fun h => by simpa using h).symm
      rw [Function.comp_apply, h2, mul_assoc, div_mul_eq_mul_div, Complex.mul_conj]
      exact_mod_cast mul_nonneg (norm_nonneg _)
        (div_nonneg (Complex.normSq_nonneg w) (norm_nonneg w))
  · obtain ⟨a, ha, haw⟩ := hgr w
    change 0 ≤ F (ι (T i (0, w))) * conj w
    rw [hFT, haw, mul_assoc, Complex.mul_conj]
    exact_mod_cast mul_nonneg ha.le (Complex.normSq_nonneg w)
  · obtain ⟨a, ha, haw⟩ := hgr w
    change π (T i (t, w)) = _
    rw [hπ, hFT, haw, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 ha.ne')]
  · change ι (T i q) ∈ Z.domain
    rw [hT]
    exact Z.toFun_mem _ (hPd i q) (hP i q).1 _ (hgr' q.2)
  · change ‖F (ι (T i q))‖ < ε
    rw [hFT]
    exact (hge _).trans_le heε
  · change ι (T i _) = Z (Z.centre (ι (T i q)), _ * F (ι (T i q)))
    rw [hT, hcT, hFT]
    simp only [P, hgc, norm_mul, Circle.norm_coe, one_mul]

end FurtherProofs.ContactClass
