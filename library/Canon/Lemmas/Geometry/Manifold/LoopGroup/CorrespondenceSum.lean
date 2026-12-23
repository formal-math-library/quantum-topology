/-
The loop group space over a compact quasi-Hamiltonian space with parts of several dimensions.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Shift
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceObjects
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Lemmas.Manifold.SigmaManifold

/-!
# Sums of loop group spaces

For a nontrivial group the loop group space of a compact quasi-Hamiltonian space is modelled on
the connections, whatever the dimension of that space, as the connections absorb finite
dimensions.  Hence a finite family of compact quasi-Hamiltonian spaces of several dimensions is the
holonomy manifold of one loop group space with proper moment map.

## Main results

* `LieGroup.HamiltonianLoopSpace.IsFibreProduct.nonempty_model_equiv`: the model.
* `LieGroup.HamiltonianLoopSpace.exists_sum`: disjoint unions over one model.
* `LieGroup.QuasiHamiltonianSpace.exists_forall_isHolonomyManifoldOf`: the converse construction
  for parts of several dimensions.
-/

open Set Filter Function TopologicalSpace Topology Module
open scoped Manifold ContDiff

universe v

noncomputable section

namespace LieGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [Fact (1 / 2 < s)] {m : OrthogonalStructure 𝓘(ℝ, E) G}

namespace HamiltonianLoopSpace

/-- **The model of a fibre product is the space of connections.** -/
theorem IsFibreProduct.nonempty_model_equiv [ConnectedSpace G] (hE : 0 < finrank ℝ E) {d : ℕ}
    {N : HamiltonianLoopSpace.{v} m s} {M : QuasiHamiltonianSpace.{v} m d}
    {q : N.carrier → M.carrier} (h : N.IsFibreProduct M q) (x : N.carrier) :
    Nonempty (N.Model ≃L[ℝ] LoopConnection E s) := by
  let := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
  obtain ⟨U, sec, g, hcov⟩ := SobolevLoop.exists_gaugeCover (E := E) (G := G) (s := s)
  have hsurj :=
    hcov.surjective_mfderiv_hol SobolevLoop.contMDiff_uncurry_gaugeAction (N.momentMap x)
  obtain ⟨i⟩ := SobolevCircle.Vec.nonempty_prod_equiv hE (s - 1) (EuclideanSpace ℝ (Fin d))
  obtain ⟨j⟩ := SobolevCircle.Vec.nonempty_prod_equiv hE (s - 1) E
  let k : (E × LoopConnection E s) ≃L[ℝ] (EuclideanSpace ℝ (Fin d) × LoopConnection E s) :=
    j.trans i.symm
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] E := mfderiv (𝓡 d) 𝓘(ℝ, E) M.momentMap (q x)
  let B : LoopConnection E s →L[ℝ] E := mfderiv 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
    (fun a : LoopConnection E s => (loopHolonomy a 1 : G)) (N.momentMap x)
  let Q : N.Model →L[ℝ] EuclideanSpace ℝ (Fin d) := mfderiv 𝓘(ℝ, N.Model) (𝓡 d) q x
  let P : N.Model →L[ℝ] LoopConnection E s :=
    mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x
  let L : EuclideanSpace ℝ (Fin d) × LoopConnection E s →L[ℝ] E :=
    A.comp (ContinuousLinearMap.fst ℝ _ _) - B.comp (ContinuousLinearMap.snd ℝ _ _)
  let L' : E × LoopConnection E s →L[ℝ] E :=
    L.comp (k : E × LoopConnection E s →L[ℝ] EuclideanSpace ℝ (Fin d) × LoopConnection E s)
  have hL' : Surjective L' := fun w => by
    obtain ⟨α, hα⟩ := hsurj (-w)
    refine ⟨k.symm (0, α), ?_⟩
    show L (k (k.symm (0, α))) = w
    rw [k.apply_symm_apply]
    show A 0 - B α = w
    rw [map_zero, show B α = -w from hα, zero_sub, neg_neg]
  obtain ⟨f⟩ := L'.nonempty_ker_equiv hL'
  have key : ∀ v α, (∃! u, Q u = v ∧ P u = α) ↔ A v = B α := fun v α => h.2.2.2 x v α
  have hinj : ∀ u, Q u = 0 → P u = 0 → u = 0 := fun u h1 h2 => by
    obtain ⟨u₀, -, huniq⟩ := (key 0 0).2 (by rw [map_zero, map_zero])
    rw [huniq u ⟨h1, h2⟩, huniq 0 ⟨map_zero Q, map_zero P⟩]
  let T : N.Model →L[ℝ] (LinearMap.ker L'.toLinearMap : Submodule ℝ (E × LoopConnection E s)) :=
    ((k.symm : EuclideanSpace ℝ (Fin d) × LoopConnection E s →L[ℝ] E × LoopConnection E s).comp
      (Q.prod P)).codRestrict _ fun u => by
      show L (k (k.symm (Q u, P u))) = 0
      rw [k.apply_symm_apply]
      refine sub_eq_zero.2 ((key _ _).1 ⟨u, ⟨rfl, rfl⟩, fun u' hu' =>
        sub_eq_zero.1 (hinj (u' - u) ?_ ?_)⟩)
      · exact (map_sub Q u' u).trans (sub_eq_zero.2 hu'.1)
      · exact (map_sub P u' u).trans (sub_eq_zero.2 hu'.2)
  have : CompleteSpace (LinearMap.ker L'.toLinearMap : Submodule ℝ (E × LoopConnection E s)) :=
    (ContinuousLinearMap.isClosed_ker L').completeSpace_coe
  refine ⟨(ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2
    ((injective_iff_map_eq_zero T).2 fun u hu => ?_))
    (LinearMap.range_eq_top.2 fun p => ?_)).trans f⟩
  · have hu' : (Q u, P u) = 0 := k.symm.map_eq_zero_iff.1 (congrArg Subtype.val hu)
    exact hinj u (congrArg Prod.fst hu') (congrArg Prod.snd hu')
  · have hp : L (k p.1) = 0 := p.2
    obtain ⟨u, hu, -⟩ := (key (k p.1).1 (k p.1).2).2 (sub_eq_zero.1 hp)
    exact ⟨u, Subtype.ext (k.symm_apply_eq.2 (Prod.ext hu.1 hu.2))⟩

/-- **Disjoint unions.** Loop group spaces with isomorphic models are the parts of one. -/
theorem exists_sum (N : ℕ → HamiltonianLoopSpace.{v} m s) (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (e : ∀ d, Nonempty (N d).carrier → ((N d).Model ≃L[ℝ] F)) :
    ∃ (K : HamiltonianLoopSpace.{v} m s) (V : ℕ → Opens K.carrier)
      (hV : ∀ (d : ℕ) (γ : SobolevLoop E G s), ∀ x ∈ V d, γ • x ∈ V d),
      Pairwise (Function.onFun Disjoint V) ∧ (⨆ d, V d) = ⊤ ∧
      ({d | Nonempty (N d).carrier}.Finite → (∀ d, IsProperMap (N d).momentMap) →
        IsProperMap K.momentMap) ∧
      ∀ d, (N d).IsIsomorphic (K.restrict (V d) (hV d)) := by
  classical
  let Y := Σ d, (N d).carrier
  obtain ⟨cs, mf, hmk⟩ :=
    Manifold.exists_sigma (fun d => (N d).carrier) (fun d => (N d).Model) F e
  choose g hg hgi using fun d => (hmk d).2
  let mk : ∀ d, (N d).carrier → Y := fun d x => ⟨d, x⟩
  have hmks : ∀ d, ContMDiff 𝓘(ℝ, (N d).Model) 𝓘(ℝ, F) ∞ (mk d) := fun d => (hmk d).1
  have hmkd : ∀ d, MDifferentiable 𝓘(ℝ, (N d).Model) 𝓘(ℝ, F) (mk d) := fun d =>
    (hmks d).mdifferentiable (by simp)
  have hgd : ∀ d x, MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, (N d).Model) (g d x) (mk d x) := fun d x =>
    (hg d x).mdifferentiableAt (by simp)
  have hnear : ∀ (d : ℕ) (x : (N d).carrier), ∀ᶠ p : Y in 𝓝 (mk d x), p ∈ range (mk d) :=
    fun d x => isOpen_range_sigmaMk.mem_nhds (mem_range_self x)
  have hgY : ∀ d x z, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, (N d).Model) ∞ (g d x) (mk d z) := fun d x z => by
    refine (hg d z).congr_of_eventuallyEq ?_
    filter_upwards [hnear d z] with p ⟨y, hy⟩
    subst hy
    exact (hgi d x y).trans (hgi d z y).symm
  -- the differentials
  have hl : ∀ d x a, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, (N d).Model) (g d x) (mk d x)
      (mfderiv 𝓘(ℝ, (N d).Model) 𝓘(ℝ, F) (mk d) x a) = a := fun d x a => by
    have h := mfderiv_comp_apply x (hgd d x) (hmkd d x) a
    rw [show g d x ∘ mk d = id from funext (hgi d x), mfderiv_id] at h
    exact h.symm
  have hr : ∀ d x w, mfderiv 𝓘(ℝ, (N d).Model) 𝓘(ℝ, F) (mk d) x
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, (N d).Model) (g d x) (mk d x) w) = w := fun d x w => by
    have h := mfderiv_comp_apply_of_eq (g := mk d) (f := g d x) (mk d x) (hmkd d x) (hgd d x)
      (hgi d x x) w
    have he : mk d ∘ g d x =ᶠ[𝓝 (mk d x)] id := by
      filter_upwards [hnear d x] with p ⟨y, hy⟩
      subst hy
      exact congrArg (mk d) (hgi d x y)
    rw [he.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  let act : MulAction (SobolevLoop E G s) Y :=
    { smul := fun γ p => ⟨p.1, γ • p.2⟩
      one_smul := fun p => congrArg (mk p.1) (one_smul _ p.2)
      mul_smul := fun γ δ p => congrArg (mk p.1) (mul_smul γ δ p.2) }
  let σ : (p : Y) → TangentSpace 𝓘(ℝ, F) p [⋀^Fin 2]→L[ℝ] ℝ := fun p =>
    ((N p.1).form p.2).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, (N p.1).Model) (g p.1 p.2) p :
        F →L[ℝ] (N p.1).Model)
  let Ψ : Y → LoopConnection E s := fun p => (N p.1).momentMap p.2
  have hσ : ∀ d, Manifold.pullback 𝓘(ℝ, (N d).Model) 𝓘(ℝ, F) (mk d) σ = (N d).form := fun d =>
    funext fun x => by
      ext a
      rw [Manifold.pullback_apply]
      exact congrArg ((N d).form x) (funext fun i => hl d x (a i))
  have hext : ∀ {k : ℕ} (η η' : (p : Y) → TangentSpace 𝓘(ℝ, F) p [⋀^Fin k]→L[ℝ] ℝ),
      (∀ d, Manifold.pullback 𝓘(ℝ, (N d).Model) 𝓘(ℝ, F) (mk d) η =
        Manifold.pullback 𝓘(ℝ, (N d).Model) 𝓘(ℝ, F) (mk d) η') → η = η' := by
    refine fun {k} η η' h => funext fun p => ?_
    obtain ⟨d, x⟩ := p
    ext w
    exact (congrArg (η (mk d x)) (funext fun i => (hr d x (w i)).symm)).trans
      ((DFunLike.congr_fun (congrFun (h d) x) (fun i =>
          mfderiv 𝓘(ℝ, F) 𝓘(ℝ, (N d).Model) (g d x) (mk d x) (w i) : Fin k → (N d).Model)).trans
        (congrArg (η' (mk d x)) (funext fun i => hr d x (w i))))
  have hsmul : ContMDiffSMul 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, F) ∞ (SobolevLoop E G s) Y := by
    refine ⟨?_⟩
    rintro ⟨γ, d, x⟩
    have := (N d).isHamiltonian.contMDiffSMul
    have h1 : ContMDiffAt (𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, F))
        (𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, (N d).Model)) ∞
        (fun z : SobolevLoop E G s × Y => (z.1, g d x z.2)) (γ, mk d x) :=
      contMDiffAt_fst.prodMk ((hg d x).comp (γ, mk d x) contMDiffAt_snd)
    refine (((hmks d _).comp (γ, g d x (mk d x)) (ContMDiffSMul.contMDiff_smul
      (I := 𝓘(ℝ, LoopAlgebra E s)) (I' := 𝓘(ℝ, (N d).Model)) (G := SobolevLoop E G s)
      (M := (N d).carrier) (n := ∞) _)).comp (γ, mk d x) h1).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (hnear d x)] with ⟨γ', p⟩ ⟨y, hy⟩
    subst hy
    exact congrArg (fun a => mk d (γ' • a)) (hgi d x y).symm
  have hΨ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) ∞ Ψ := by
    rintro ⟨d, x⟩
    refine (((N d).isHamiltonian.contMDiff_momentMap _).comp (mk d x)
      (hg d x)).congr_of_eventuallyEq ?_
    filter_upwards [hnear d x] with p ⟨y, hy⟩
    subst hy
    exact congrArg (N d).momentMap (hgi d x y).symm
  have hΨd : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) Ψ := hΨ.mdifferentiable (by simp)
  let V : ℕ → Opens Y := fun d => ⟨range (mk d), isOpen_range_sigmaMk⟩
  have hsmooth : Manifold.IsSmoothForm 𝓘(ℝ, F) σ := by
    refine Manifold.isSmoothForm_iff_forall_restrict.2 fun ⟨d, x⟩ => ⟨V d, mem_range_self x, ?_⟩
    let π : (N d).carrier → V d := fun y => ⟨mk d y, mem_range_self y⟩
    have hπ : ContMDiff 𝓘(ℝ, (N d).Model) 𝓘(ℝ, F) ∞ π := fun y =>
      (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 (hmks d y)
    refine Manifold.isSmoothForm_of_pullback_section (π := π)
      (fun y => (hπ y).mdifferentiableAt (by simp)) (fun p => ?_) ?_
    · obtain ⟨_, y, rfl⟩ := p
      refine ⟨fun p' => g d y p'.1, Eventually.of_forall fun p' => ?_,
        Eventually.of_forall fun p' => ?_⟩
      · obtain ⟨_, z, rfl⟩ := p'
        exact (hgY d y z).comp (⟨mk d z, mem_range_self z⟩ : V d) contMDiff_subtype_val.contMDiffAt
      · obtain ⟨_, z, rfl⟩ := p'
        exact Subtype.ext (congrArg (mk d) (hgi d y z))
    · rw [← Manifold.pullback_comp_form (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
        (hπ.mdifferentiable (by simp)), show Subtype.val ∘ π = mk d from rfl, hσ]
      exact (N d).isHamiltonian.isSmoothForm
  have hsd : ∀ (γ : SobolevLoop E G s), MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) fun p : Y => γ • p :=
    fun γ => (hsmul.contMDiff_smul.comp
      ((contMDiff_const (c := γ)).prodMk contMDiff_id)).mdifferentiable (by simp)
  have hK : IsHamiltonianLoopSpace 𝓘(ℝ, F) m σ Ψ :=
  { completeSpace := inferInstance
    boundarylessManifold := inferInstance
    contMDiffSMul := hsmul
    isSmoothForm := hsmooth
    contMDiff_momentMap := hΨ
    momentMap_smul := fun γ p => (N p.1).isHamiltonian.momentMap_smul γ p.2
    pullback_smul := fun γ => hext _ _ fun d => by
      have := (N d).isHamiltonian.contMDiffSMul
      refine (Manifold.pullback_comp_form (hsd γ) (hmkd d) σ).symm.trans ?_
      show Manifold.pullback _ _ (mk d ∘ fun y => γ • y) σ = _
      rw [Manifold.pullback_comp_form (hmkd d)
          (fun y => mdifferentiableAt_const_smul 𝓘(ℝ, LoopAlgebra E s) γ y),
        hσ, (N d).isHamiltonian.pullback_smul]
    extDeriv_eq_zero := hext _ _ fun d => by
      rw [← Manifold.extDeriv_pullback hsmooth (hmks d), hσ,
        (N d).isHamiltonian.extDeriv_eq_zero, Manifold.pullback_zero]
    apply_generatingVectorField := fun ξ p v => by
      obtain ⟨d, x⟩ := p
      have := (N d).isHamiltonian.contMDiffSMul
      have hgen : generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, F) ξ (mk d x) =
          mfderiv 𝓘(ℝ, (N d).Model) 𝓘(ℝ, F) (mk d) x
            (generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, (N d).Model) ξ x) :=
        mfderiv_comp_apply_of_eq (g := mk d) (f := fun γ : SobolevLoop E G s => γ • x) 1
          (hmkd d x) (mdifferentiableAt_orbitMap x 1) (one_smul _ x) ξ
      have h := (N d).isHamiltonian.apply_generatingVectorField ξ x
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, (N d).Model) (g d x) (mk d x) v)
      rw [← hσ d, Manifold.pullback_apply] at h
      have h2 := mfderiv_comp_apply x (hΨd (mk d x)) (hmkd d x)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, (N d).Model) (g d x) (mk d x) v)
      rw [hr, show Ψ ∘ mk d = (N d).momentMap from rfl] at h2
      rw [hgen]
      refine Eq.trans (congrArg (σ (mk d x)) (funext fun i => ?_)) (h.trans ?_)
      · fin_cases i
        · rfl
        · exact (hr d x v).symm
      · exact congrArg (fun a => loopPairing m a (SobolevLoop.velocity ξ)) h2
    eq_zero_of_forall := fun p v hv => by
      obtain ⟨d, x⟩ := p
      have h0 := (N d).isHamiltonian.eq_zero_of_forall x
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, (N d).Model) (g d x) (mk d x) v) fun b => by
          rw [← hσ d, Manifold.pullback_apply]
          refine Eq.trans (congrArg (σ (mk d x)) (funext fun i => ?_))
            (hv (mfderiv 𝓘(ℝ, (N d).Model) 𝓘(ℝ, F) (mk d) x b))
          fin_cases i
          · exact hr d x v
          · rfl
      rw [← hr d x v, h0, map_zero] }
  let K : HamiltonianLoopSpace.{v} m s := ⟨F, Y, σ, Ψ, hK⟩
  have hV : ∀ (d : ℕ) (γ : SobolevLoop E G s), ∀ p ∈ V d, γ • p ∈ V d := by
    rintro d γ _ ⟨y, rfl⟩
    exact ⟨γ • y, rfl⟩
  refine ⟨K, V, hV, fun i j hij => ?_, ?_, fun hfin hp => ?_, fun d => ?_⟩
  · refine disjoint_iff_inf_le.2 fun p ⟨⟨a, ha⟩, b, hb⟩ => hij ?_
    exact (congrArg Sigma.fst (ha.trans hb.symm))
  · exact eq_top_iff.2 fun ⟨d, x⟩ _ => Opens.mem_iSup.2 ⟨d, mem_range_self x⟩
  · refine isProperMap_iff_ultrafilter.2 ⟨hΨ.continuous, fun {𝒰 y} hy => ?_⟩
    obtain ⟨d, -, hd⟩ := (Ultrafilter.finite_biUnion_mem_iff hfin (f := 𝒰)
      (s := fun d => range (mk d))).1 (mem_of_superset univ_mem fun ⟨d, x⟩ _ =>
        mem_iUnion₂.2 ⟨d, ⟨x⟩, mem_range_self x⟩)
    let 𝒱 := 𝒰.comap sigma_mk_injective hd
    have h𝒱 : Ultrafilter.map (mk d) 𝒱 = 𝒰 := Ultrafilter.coe_injective
      (Filter.map_comap_of_mem hd)
    obtain ⟨x, hx, hle⟩ := (isProperMap_iff_ultrafilter.1 (hp d)).2 (𝒰 := 𝒱) (y := y) (by
      have : Tendsto (Ψ ∘ mk d) 𝒱 (𝓝 y) := hy.comp (map_le_iff_le_comap.2 le_rfl)
      exact this)
    refine ⟨mk d x, hx, ?_⟩
    rw [← h𝒱]
    exact (Filter.map_mono hle).trans continuous_sigmaMk.continuousAt
  · have hinv : ∀ p : V d, ∃ x, mk d x = p.1 := fun p => p.2
    choose inv hinv using hinv
    have hfwd : ContMDiff 𝓘(ℝ, (N d).Model) 𝓘(ℝ, F) ∞
        fun y => (⟨mk d y, mem_range_self y⟩ : V d) := fun y =>
      (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 (hmks d y)
    let f : (N d).carrier ≃ₘ⟮𝓘(ℝ, (N d).Model), 𝓘(ℝ, F)⟯ V d :=
      { toFun := fun y => ⟨mk d y, mem_range_self y⟩
        invFun := inv
        left_inv := fun y => sigma_mk_injective (i := d) (hinv ⟨mk d y, mem_range_self y⟩)
        right_inv := fun p => Subtype.ext (hinv p)
        contMDiff_toFun := hfwd
        contMDiff_invFun := by
          rintro ⟨_, x, rfl⟩
          refine ((hg d x).comp (⟨mk d x, mem_range_self x⟩ : V d)
            contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq
            (Eventually.of_forall fun p => ?_)
          exact ((congrArg (g d x) (hinv p)).symm.trans (hgi d x (inv p))).symm }
    refine ⟨f, fun _ _ => rfl, ?_, fun _ => rfl⟩
    show Manifold.pullback _ _ f (Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, F) Subtype.val σ) = _
    rw [← Manifold.pullback_comp_form (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
      (f.mdifferentiable (by simp))]
    exact hσ d

end HamiltonianLoopSpace

/-- A holonomy manifold is one of every isomorphic space. -/
theorem QuasiHamiltonianSpace.IsHolonomyManifoldOf.exists_of_isIsomorphic {d : ℕ}
    {M : QuasiHamiltonianSpace.{v} m d} {N N' : HamiltonianLoopSpace.{v} m s}
    {q : N.carrier → M.carrier} (h : M.IsHolonomyManifoldOf N q) (he : N.IsIsomorphic N') :
    ∃ q' : N'.carrier → M.carrier, M.IsHolonomyManifoldOf N' q' := by
  obtain ⟨f, hs, hform, hΨ⟩ := he
  have hsymm : ∀ (γ : SobolevLoop E G s) y, f.symm (γ • y) = γ • f.symm y := fun γ y =>
    f.toEquiv.injective (show f (f.symm (γ • y)) = f (γ • f.symm y) by
      rw [hs, f.apply_symm_apply, f.apply_symm_apply])
  have hΨ' : ∀ y, N.momentMap (f.symm y) = N'.momentMap y := fun y => by
    rw [← hΨ, f.apply_symm_apply]
  have hfd : MDifferentiable 𝓘(ℝ, N.Model) 𝓘(ℝ, N'.Model) f := f.mdifferentiable (by simp)
  have hfs : MDifferentiable 𝓘(ℝ, N'.Model) 𝓘(ℝ, N.Model) f.symm :=
    f.symm.mdifferentiable (by simp)
  refine ⟨q ∘ f.symm,
    { isHamiltonian := N'.isHamiltonian
      surjective := h.1.surjective.comp f.symm.surjective
      contMDiff := h.1.contMDiff.comp f.symm.contMDiff
      surjective_mfderiv := fun y w => ?_
      eq_iff := fun x y => ?_
      map_smul := fun γ y => ?_
      momentMap_eq := fun y => ?_ }, ?_⟩
  · obtain ⟨a, ha⟩ := h.1.surjective_mfderiv (f.symm y) w
    refine ⟨mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N'.Model) f (f.symm y) a, ?_⟩
    have h1 := mfderiv_comp_apply_of_eq (g := q ∘ f.symm) (f := f) (f.symm y)
      (((h.1.contMDiff.comp f.symm.contMDiff) y).mdifferentiableAt (by simp)) (hfd _)
      (f.apply_symm_apply y) a
    rw [show (q ∘ f.symm) ∘ f = q from funext fun z => congrArg q (f.symm_apply_apply z)] at h1
    exact h1.symm.trans ha
  · refine (h.1.eq_iff _ _).trans (exists_congr fun γ => and_congr_right fun _ => ?_)
    rw [← hsymm]
    exact f.symm.toEquiv.injective.eq_iff
  · show q (f.symm (γ • y)) = γ (0 : AddCircle (1 : ℝ)) • q (f.symm y)
    rw [hsymm]
    exact h.1.map_smul γ _
  · show M.momentMap (q (f.symm y)) = loopHolonomy (N'.momentMap y) 1
    rw [← hΨ']
    exact h.1.momentMap_eq _
  · have hΨd : MDifferentiable 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap :=
      N.isHamiltonian.contMDiff_momentMap.mdifferentiable (by simp)
    rw [Manifold.pullback_comp_form (h.1.contMDiff.mdifferentiable (by simp)) hfs, h.2,
      Manifold.pullback_add, ← Manifold.pullback_comp_form hΨd hfs,
      show N.momentMap ∘ f.symm = N'.momentMap from funext hΨ', ← hform,
      ← Manifold.pullback_comp_form hfd hfs,
      show ⇑f ∘ ⇑f.symm = id from funext f.apply_symm_apply, Manifold.pullback_id]

/-- **The converse construction for parts of several dimensions.** For a nontrivial group a family
of compact quasi-Hamiltonian spaces, finitely many nonempty, is the family of holonomy manifolds
of the parts of one loop group space with proper moment map. -/
theorem QuasiHamiltonianSpace.exists_forall_isHolonomyManifoldOf [ConnectedSpace G]
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (hE : 0 < finrank ℝ E)
    (M : (d : ℕ) → QuasiHamiltonianSpace.{v} m d) (hc : ∀ d, CompactSpace (M d).carrier)
    (hfin : {d | Nonempty (M d).carrier}.Finite) :
    ∃ (N : HamiltonianLoopSpace.{v} m s) (V : ℕ → Opens N.carrier)
      (hV : ∀ (d : ℕ) (γ : SobolevLoop E G s), ∀ x ∈ V d, γ • x ∈ V d)
      (q : ∀ d, (N.restrict (V d) (hV d)).carrier → (M d).carrier),
      Pairwise (Function.onFun Disjoint V) ∧ (⨆ d, V d) = ⊤ ∧ IsProperMap N.momentMap ∧
        ∀ d, (M d).IsHolonomyManifoldOf (N.restrict (V d) (hV d)) (q d) := by
  choose N q hF hH hp using fun d =>
    haveI := hc d
    (M d).exists_isFibreProduct (s := s) hm
  obtain ⟨K, V, hV, hd, hcov, hprop, hiso⟩ := HamiltonianLoopSpace.exists_sum N (LoopConnection E s)
    fun d h => ((hF d).nonempty_model_equiv hE h.some).some
  choose q' hq' using fun d => (hH d).exists_of_isIsomorphic (hiso d)
  exact ⟨K, V, hV, q', hd, hcov,
    hprop (hfin.subset fun d ⟨x⟩ => ⟨q d x⟩) hp, hq'⟩

end LieGroup

end
