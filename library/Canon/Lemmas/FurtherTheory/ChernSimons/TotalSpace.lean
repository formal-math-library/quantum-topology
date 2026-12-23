/-
The Chern–Simons form of the universal connection and the cochain of the universal data.
-/
import Canon.Lemmas.Bordism.FlatDifferential
import Canon.Lemmas.ChernSimons.SectionFormula
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Geometry.Manifold.LowDimensionalCycles
import Canon.Lemmas.Geometry.Manifold.SmoothHomotopyTrans

/-!
# The universal Chern–Simons form as the pullback of the cochain

For universal data `D` the projection of a smooth three-cycle of the universal total space to the
universal base has as value of the cochain, modulo the integers, the integral over the cycle of
the Chern–Simons form of the universal connection.

## Main results

* `PrincipalBundle.pullback_chernSimonsForm_congr`: the pullback of a Chern–Simons three-form by a
  map to the total space depends only on the pullback of the connection.
* `ChernSimons.UniversalData.cochain_pushChain_proj_eq_chernSimonsForm`: the formula on the total
  space.
* `ChernSimons.UniversalData.exists_nullHomotopy`: maps of manifolds of dimension at most three
  into the universal total space are smoothly null-homotopic.
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]

section Congr

variable [FiniteDimensional ℝ E]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]

omit [IsManifold IX ∞ X] [IsManifold IP ∞ P.E] [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- The segment from the diagonal connection read on the cylinder over a map `s` to the total
space is `t` times the pullback of the connection by `s`. -/
theorem segment_cylinder_apply (hs' : ContMDiff (IP.prod I) IP ∞ fun r : P.E × G => op r.2 • r.1)
    (A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G) {s : M → P.E}
    (hs : ContMDiff IM IP ∞ s) (q : ℝ × M) (v : ℝ × EM) :
    LieGroup.universalConnectionSegment (𝒜 := ⊤)
        ⟨P.diagonalConnection I IP, AffineSubspace.mem_top _ _ _⟩
        ⟨pullbackConnection A, AffineSubspace.mem_top _ _ _⟩ (q.1, (s q.2, (1 : G)))
        (mfderiv (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IP.prod I))
          (fun q : ℝ × M => (q.1, (s q.2, (1 : G)))) q v) =
      q.1 • A (s q.2) (mfderiv IM IP s q.2 v.2) := by
  rw [mfderiv_cylinderSection hs q v]
  show (AffineMap.lineMap (P.diagonalConnection I IP) (pullbackConnection A) q.1 :
      ∀ r : P.E × G, TangentSpace (IP.prod I) r →L[ℝ] GroupLieAlgebra I G) (s q.2, 1)
      ((mfderiv IM IP s q.2 v.2, 0) : EP × E) = _
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply]
  have h0 : P.diagonalConnection I IP (s q.2, 1) ((mfderiv IM IP s q.2 v.2, 0) : EP × E) = 0 :=
    map_zero (mfderiv I I (fun g : G => (1 : G)⁻¹ * g) 1 : E →L[ℝ] E)
  have h1 := mfderiv_comp_apply_of_eq (g := fun r : P.E × G => op r.2 • r.1)
    (f := fun p : P.E => (p, (1 : G))) (s q.2) (hs'.mdifferentiableAt (by simp))
    ((contMDiff_id.prodMk contMDiff_const).mdifferentiableAt (n := ∞) (by simp)) rfl
    (mfderiv IM IP s q.2 v.2)
  rw [show ((fun r : P.E × G => op r.2 • r.1) ∘ fun p : P.E => (p, (1 : G))) = id from
    funext fun p => by simp, mfderiv_id, mfderiv_prod_left] at h1
  refine Eq.trans (congrArg₂ (· + ·) (congrArg ((1 - q.1) • ·) h0) (congrArg (q.1 • ·)
    (((congrArg (A (s q.2)) h1).trans (form_apply_congr A (by simp) _).symm).symm))) ?_
  exact (congrArg (· + _) (smul_zero (1 - q.1))).trans (zero_add _)

variable
  {EX' : Type} [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] {HX' : Type} [TopologicalSpace HX']
  {IX' : ModelWithCorners ℝ EX' HX'} {X' : Type} [TopologicalSpace X'] [ChartedSpace HX' X']
  [IsManifold IX' ∞ X']
  {EP' : Type} [NormedAddCommGroup EP'] [NormedSpace ℝ EP'] {HP' : Type} [TopologicalSpace HP']
  {IP' : ModelWithCorners ℝ EP' HP'} {P' : PrincipalBundle.{0} G X'} [ChartedSpace HP' P'.E]
  [IsManifold IP' ∞ P'.E]

/-- The pullback of the Chern–Simons three-form of a connection by a map to the total space depends
only on the pullback of the connection by this map. -/
theorem pullback_chernSimonsForm_congr [IsTopologicalGroup G] [IsManifold IM ∞ M]
    {hP : P.IsSmooth IX I IP} {hP' : P'.IsSmooth IX' I IP'}
    (pol : LieGroup.invariantForms I G (1 + 1)) (Θ : P.connections I IP hP)
    (Θ' : P'.connections I IP' hP') {s : M → P.E} (hs : ContMDiff IM IP ∞ s) {s' : M → P'.E}
    (hs' : ContMDiff IM IP' ∞ s')
    (h : ∀ m v, Θ.1 (s m) (mfderiv IM IP s m v) = Θ'.1 (s' m) (mfderiv IM IP' s' m v)) :
    pullback IM IP s (P.chernSimonsForm I IP (k := 1) pol Θ) =
      pullback IM IP' s' (P'.chernSimonsForm I IP' (k := 1) pol Θ') := by
  have hW : pullback (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IP.prod I))
      (fun q : ℝ × M => (q.1, (s q.2, (1 : G))))
      (LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod (IP.prod I)) pol
        (LieGroup.universalConnectionSegment (𝒜 := ⊤)
          ⟨P.diagonalConnection I IP, AffineSubspace.mem_top _ _ _⟩
          ⟨pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩)) =
    pullback (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IP'.prod I))
      (fun q : ℝ × M => (q.1, (s' q.2, (1 : G))))
      (LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod (IP'.prod I)) pol
        (LieGroup.universalConnectionSegment (𝒜 := ⊤)
          ⟨P'.diagonalConnection I IP', AffineSubspace.mem_top _ _ _⟩
          ⟨pullbackConnection Θ'.1, AffineSubspace.mem_top _ _ _⟩)) := by
    have hΔ : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IP.prod I)) ∞
        fun q : ℝ × M => (q.1, (s q.2, (1 : G))) :=
      contMDiff_fst.prodMk ((hs.comp contMDiff_snd).prodMk contMDiff_const)
    have hΔ' : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IP'.prod I)) ∞
        fun q : ℝ × M => (q.1, (s' q.2, (1 : G))) :=
      contMDiff_fst.prodMk ((hs'.comp contMDiff_snd).prodMk contMDiff_const)
    rw [← LieGroup.chernWeilForm_comp_mfderiv hΔ pol
        (fun r => LieGroup.differentiableWithinAt_formInChart
          (contMDiff_diagonalSegment Θ) r),
      ← LieGroup.chernWeilForm_comp_mfderiv hΔ' pol
        (fun r => LieGroup.differentiableWithinAt_formInChart
          (contMDiff_diagonalSegment Θ') r)]
    congr 1
    funext q
    refine ContinuousLinearMap.ext fun v => ?_
    refine (segment_cylinder_apply hP.contMDiff_smul Θ.1 hs q v).trans ?_
    refine Eq.trans ?_ (segment_cylinder_apply hP'.contMDiff_smul Θ'.1 hs' q v).symm
    exact congrArg (q.1 • ·) (h q.2 v.2)
  funext m
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (pullback_chernSimonsForm_eq_integral pol Θ hs m
    (intervalIntegrable_diagonalSegment pol Θ (s m)) v).trans ?_
  rw [hW]
  exact (pullback_chernSimonsForm_eq_integral pol Θ' hs' m
    (intervalIntegrable_diagonalSegment pol Θ' (s' m)) v).symm

end Congr

end PrincipalBundle

namespace ChernSimons.UniversalData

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

/-- The defect of the formula: the value of the cochain on the projection of a chain of the total
space less the integral of the universal Chern–Simons form over it, modulo the integers. -/
def totalDefect : (SmoothSimplex D.IP D.bundle.E 3 →₀ ℤ) →+ AddCircle (1 : ℝ) :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
    (D.cochain.comp (pushChain D.isSmooth.contMDiff_proj 3).toAddMonoidHom -
      (chainIntegral D.IP (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
        ⟨D.connection, D.isConnection⟩)).toAddMonoidHom)

/-- The defect of a chain. -/
theorem totalDefect_apply (c : SmoothSimplex D.IP D.bundle.E 3 →₀ ℤ) :
    D.totalDefect c = (D.cochain (pushChain D.isSmooth.contMDiff_proj 3 c) : AddCircle (1 : ℝ)) -
      (chainIntegral D.IP (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
        ⟨D.connection, D.isConnection⟩) c : AddCircle (1 : ℝ)) :=
  rfl

/-- The defect vanishes on the image of a cycle of a manifold of dimension at most three. -/
theorem totalDefect_pushChain_eq_zero (hdim : Module.finrank ℝ EM ≤ 3) {g : M → D.bundle.E}
    (hg : ContMDiff IM D.IP ∞ g) {x : SmoothSimplex IM M 3 →₀ ℤ} (hx : chainBoundary 2 x = 0) :
    D.totalDefect (pushChain hg 3 x) = 0 := by
  let _ := PrincipalBundle.trivialChartedSpace (HB := HM) (H := H) M G
  have := PrincipalBundle.isManifold_trivial IM I M G
  have hP := PrincipalBundle.isSmooth_trivial IM I M G
  let F : (PrincipalBundle.trivial M G).E → D.bundle.E := fun p =>
    op (show M × G from p).2 • g (show M × G from p).1
  have hF : ContMDiff (IM.prod I) D.IP ∞ F :=
    D.isSmooth.contMDiff_smul.comp ((hg.comp contMDiff_fst).prodMk contMDiff_snd)
  have hFg : ∀ (a : G) p, F (op a • p) = op a • F p := fun a p => by
    show op ((show M × G from p).2 * a) • g _ = op a • op (show M × G from p).2 • g _
    rw [op_mul, mul_smul]
    rfl
  have hA := PrincipalBundle.isConnection_comp_mfderiv (Q' := PrincipalBundle.trivial M G) hP
    (φ := F) hF hFg D.isConnection
  let s : M → (PrincipalBundle.trivial M G).E := fun m => (show M × G from (m, 1))
  have hs : ContMDiff IM (IM.prod I) ∞ s := contMDiff_id.prodMk contMDiff_const
  have hFs : ∀ m, F (s m) = g m := fun m => by simp [F, s]
  have key := D.cochain_pushChain_eq_chernSimonsForm hA hdim ⟨F, hF, hFg, fun _ => rfl⟩
    (f := D.bundle.proj ∘ g) (D.isSmooth.contMDiff_proj.comp hg)
    (fun p => ((D.bundle.proj_smul _ _).trans rfl).symm) hs (fun _ => rfl) hx
  rw [totalDefect_apply, pushChain_pushChain, chainIntegral_pushChain, key, sub_eq_zero]
  refine congrArg (fun β => ((chainIntegral IM β x : ℝ) : AddCircle (1 : ℝ))) ?_
  refine PrincipalBundle.pullback_chernSimonsForm_congr D.form _ _ hs hg fun m v => ?_
  show D.connection (F (s m)) (mfderiv (IM.prod I) D.IP F (s m) (mfderiv IM (IM.prod I) s m v)) = _
  have h := mfderiv_comp_apply_of_eq (g := F) (f := s) m (hF.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)) rfl v
  rw [show F ∘ s = g from funext hFs] at h
  rw [← h]
  exact PrincipalBundle.form_apply_congr D.connection (hFs m) _

/-- A smooth map of a manifold of dimension at most three into the universal total space is
smoothly homotopic to every constant map. -/
theorem exists_nullHomotopy (hdim : Module.finrank ℝ EM ≤ 3) {g : M → D.bundle.E}
    (hg : ContMDiff IM D.IP ∞ g) (e₀ : D.bundle.E) :
    ∃ K : ℝ × M → D.bundle.E, ContMDiff (𝓘(ℝ, ℝ).prod IM) D.IP ∞ K ∧
      (∀ m, K (0, m) = g m) ∧ ∀ m, K (1, m) = e₀ := by
  let _ := PrincipalBundle.trivialChartedSpace (HB := HM) (H := H) M G
  have := PrincipalBundle.isManifold_trivial IM I M G
  have hP := PrincipalBundle.isSmooth_trivial IM I M G
  let P := PrincipalBundle.trivial M G
  have hcls : ∀ (f : M → D.bundle.E), ContMDiff IM D.IP ∞ f →
      ContMDiff (IM.prod I) D.IP ∞
        (fun p : P.E => op (show M × G from p).2 • f (show M × G from p).1) ∧
      ∀ (a : G) (p : P.E), op (show M × G from op a • p).2 • f (show M × G from op a • p).1 =
        op a • op (show M × G from p).2 • f (show M × G from p).1 := by
    refine fun f hf => ⟨D.isSmooth.contMDiff_smul.comp
      ((hf.comp contMDiff_fst).prodMk contMDiff_snd), fun a p => ?_⟩
    show op ((show M × G from p).2 * a) • f _ = _
    rw [op_mul, mul_smul]
    rfl
  obtain ⟨hF, hFg⟩ := hcls g hg
  obtain ⟨hF₀, hF₀g⟩ := hcls (fun _ => e₀) contMDiff_const
  have hA := PrincipalBundle.isConnection_comp_mfderiv (Q' := P) hP hF hFg D.isConnection
  have hA₀ := PrincipalBundle.isConnection_comp_mfderiv (Q' := P) hP hF₀ hF₀g D.isConnection
  set F : P.E → D.bundle.E := fun p => op (show M × G from p).2 • g (show M × G from p).1
  set F₀ : P.E → D.bundle.E := fun p => op (show M × G from p).2 • e₀
  set A : ∀ p : P.E, TangentSpace (IM.prod I) p →L[ℝ] GroupLieAlgebra I G := fun p =>
    D.connection (F p) ∘L mfderiv (IM.prod I) D.IP F p
  set A₀ : ∀ p : P.E, TangentSpace (IM.prod I) p →L[ℝ] GroupLieAlgebra I G := fun p =>
    D.connection (F₀ p) ∘L mfderiv (IM.prod I) D.IP F₀ p
  have hex : ∃ K : ℝ × P.E → D.bundle.E,
      ContMDiff (𝓘(ℝ, ℝ).prod (IM.prod I)) D.IP ∞ K ∧
      (∀ (a : G) t p, K (t, op a • p) = op a • K (t, p)) ∧
      ∀ q v, D.connection (K q) (mfderiv (𝓘(ℝ, ℝ).prod (IM.prod I)) D.IP K q v) =
        LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨A₀, AffineSubspace.mem_top _ _ _⟩
          ⟨A, AffineSubspace.mem_top _ _ _⟩ q v := by
    let _ := P.prodTotalChartedSpace (H' := ModelProd HM H) (HX := ℝ) ℝ
    have := P.isManifold_prodTotal (IM.prod I) 𝓘(ℝ, ℝ) ℝ
    obtain ⟨K, hK⟩ := D.exists_connectionMap (𝓘(ℝ, ℝ).prod IM)
      (show Module.finrank ℝ (ℝ × EM) ≤ 4 by rw [Module.finrank_prod, Module.finrank_self]; omega)
      (𝓘(ℝ, ℝ).prod (IM.prod I)) (P.prod ℝ (Homeomorph.refl (ℝ × M))) (hP.prod 𝓘(ℝ, ℝ) ℝ) _
      (PrincipalBundle.isConnection_universalConnectionSegment hA₀ hA)
    exact ⟨K, hK.1, fun a t p => hK.2.1 a (t, p), fun q v => DFunLike.congr_fun (hK.2.2 q) v⟩
  obtain ⟨K, hK, hKg, hKA⟩ := hex
  obtain ⟨J₁, hJ₁, hJ₁0, hJ₁1⟩ := D.exists_homotopy IM hdim (IM.prod I) P hP A hA
    F ⟨hF, hFg, fun _ => rfl⟩ _ (D.slice_mem_connectionMaps hK hKg hKA 1 (B := A)
      fun p v => by simp)
  obtain ⟨J₀, hJ₀, hJ₀0, hJ₀1⟩ := D.exists_homotopy IM hdim (IM.prod I) P hP A₀ hA₀
    _ (D.slice_mem_connectionMaps hK hKg hKA 0 (B := A₀) fun p v => by simp)
    F₀ ⟨hF₀, hF₀g, fun _ => rfl⟩
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IM.prod I)) ∞
      fun q : ℝ × M => ((q.1, (q.2, 1)) : ℝ × (M × G)) :=
    contMDiff_fst.prodMk (contMDiff_snd.prodMk contMDiff_const)
  have hr : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod IM) ∞
      fun q : ℝ × M => (1 - q.1, q.2) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  obtain ⟨L, hL, hL0, hL1⟩ := Manifold.exists_contMDiff_homotopy_trans (hJ₁.1.comp hs)
    ((hK.comp hs).comp hr) fun m =>
      (hJ₁1 (m, 1)).trans (congrArg (fun t : ℝ => K (t, (m, 1))) (sub_zero (1 : ℝ)).symm)
  obtain ⟨T, hT, hT0, hT1⟩ := Manifold.exists_contMDiff_homotopy_trans hL (hJ₀.1.comp hs)
    fun m => (hL1 m).trans ((congrArg (fun t : ℝ => K (t, (m, 1))) (sub_self (1 : ℝ))).trans
      (hJ₀0 (m, 1)).symm)
  refine ⟨T, hT, fun m => ?_, fun m => ?_⟩
  · refine ((hT0 m).trans (hL0 m)).trans ((hJ₁0 (m, 1)).trans ?_)
    simp [F]
  · refine (hT1 m).trans ((hJ₀1 (m, 1)).trans ?_)
    simp [F₀]

/-- A map that is smooth on an open subset of a normed space of dimension at most three agrees on a
compact subset of it with a map that is smooth everywhere. -/
theorem exists_extension {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hdim : Module.finrank ℝ X ≤ 3) {W K : Set X} (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W) {g : X → D.bundle.E}
    (hg : ContMDiffOn 𝓘(ℝ, X) D.IP ∞ g W) :
    ∃ f : X → D.bundle.E, ContMDiff 𝓘(ℝ, X) D.IP ∞ f ∧ ∀ x ∈ K, f x = g x := by
  classical
  let U : TopologicalSpace.Opens X := ⟨W, hW⟩
  obtain ⟨H', hH, hH0, hH1⟩ := D.exists_nullHomotopy (IM := 𝓘(ℝ, X)) hdim
    (g := fun x : U => g x) (hg.comp_contMDiff contMDiff_subtype_val fun x => x.2) (g 0)
  obtain ⟨V, hV, hKV, hVW⟩ := hK.exists_isOpen_closure_subset (hW.mem_nhdsSet.2 hKW)
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, X) (n := ⊤)
    hK.isClosed hV.isClosed_compl (Set.disjoint_left.2 fun x hx hx' => hx' (hKV hx))
  refine ⟨fun x => if h : x ∈ W then H' (ρ x, ⟨x, h⟩) else g 0, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ W
    · refine (contMDiffAt_subtype_iff (U := U) (x := ⟨x, hx⟩)).1 ?_
      have h : ContMDiff 𝓘(ℝ, X) D.IP ∞ fun y : U => H' (ρ y, y) :=
        hH.comp ((ρ.contMDiff.comp contMDiff_subtype_val).prodMk contMDiff_id)
      exact (h _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => dif_pos y.2)
    · refine contMDiffAt_const (c := g 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hx (hVW h)] with y hy
      split_ifs with h
      · rw [hρ1 (fun h' => hy (subset_closure h'))]
        exact hH1 _
      · rfl
  · show (if h : x ∈ W then H' (ρ x, ⟨x, h⟩) else g 0) = g x
    rw [dif_pos (hKW hx), hρ0 hx]
    exact hH0 ⟨x, hKW hx⟩

/-- **The universal Chern–Simons form computes the cochain**: for a three-cycle `c` of the
universal total space the value of the cochain on its projection is the integral over `c` of the
Chern–Simons form of the universal connection, modulo the integers. -/
theorem cochain_pushChain_proj_eq_chernSimonsForm {c : SmoothSimplex D.IP D.bundle.E 3 →₀ ℤ}
    (hc : chainBoundary 2 c = 0) :
    (D.cochain (pushChain D.isSmooth.contMDiff_proj 3 c) : AddCircle (1 : ℝ)) =
      (chainIntegral D.IP (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
        ⟨D.connection, D.isConnection⟩) c : AddCircle (1 : ℝ)) := by
  rcases isEmpty_or_nonempty D.bundle.E with hE | ⟨⟨e₀⟩⟩
  · simp [smoothChain_eq_zero c]
  refine sub_eq_zero.1 ((D.totalDefect_apply c).symm.trans ?_)
  refine Manifold.eq_zero_of_chainBoundary_eq_zero (fun X _ _ _ hX W K hW hK hKW g hg =>
    D.exists_extension hX hW hK hKW hg) D.totalDefect
    (fun g hg x hx => D.totalDefect_pushChain_eq_zero (by simp) hg hx)
    (fun g hg x hx => ?_) e₀ hc
  exact D.totalDefect_pushChain_eq_zero (by simp) hg hx

end ChernSimons.UniversalData
