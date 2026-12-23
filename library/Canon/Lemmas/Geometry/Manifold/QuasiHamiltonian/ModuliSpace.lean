/-
The fusion product of fused doubles and conjugacy classes.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ConjugacyClassSpace
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Double
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.FusionSpace

/-!
# The quasi-Hamiltonian space of flat connections

For conjugacy classes of `κ j` the product of `g` fused doubles and the classes is a manifold
with Euclidean charts, and the fusion product of their forms makes it quasi-Hamiltonian, with
moment map `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ`.

## Main results

* `LieGroup.doubleTwoForm_eq_fusedDoubleForm`.
* `LieGroup.exists_moduliSpace`.
-/

open Set Function
open scoped Manifold ContDiff commutatorElement

universe u

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (m : OrthogonalStructure I G)

/-- The fused double as the fusion of fusions. -/
theorem doubleTwoForm_eq_fusedDoubleForm : m.doubleTwoForm = m.fusedDoubleForm := by
  have h₁ : ∀ x : G × G, MDifferentiableAt (I.prod I) I (Prod.fst : G × G → G) x :=
    fun x => mdifferentiableAt_fst
  have h₂ : ∀ x : G × G, MDifferentiableAt (I.prod I) I (Prod.snd : G × G → G) x :=
    fun x => mdifferentiableAt_snd
  refine eq_of_toBilin_eq fun x u w => ?_
  rw [OrthogonalStructure.doubleTwoForm, OrthogonalStructure.fusedDoubleForm, fusionForm_toBilin,
    fusionForm_toBilin (σ := m.doubleForm), fusionForm_toBilin, fusionForm_toBilin]
  refine congrArg (· + _) ?_
  have hI : ∀ z : E, (adjointEquiv I x.2⁻¹) z = (adjointEquiv I x.2).symm z := fun z => rfl
  simp only [momentDeriv_inv (h₁ x), momentDeriv_inv (h₂ x), hI, map_neg,
    LinearEquiv.symm_apply_apply, LinearMap.neg_apply, neg_neg]
  show (0 : ℝ) + _ + _ = m.doubleForm x ![u, w]
  simp only [OrthogonalStructure.doubleForm, Pi.smul_apply, Pi.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_one, OrthogonalStructure.formCLM_apply,
    pullback_leftMaurerCartan_eq_momentDeriv, pullback_rightMaurerCartan_eq_adjointEquiv,
    smul_eq_mul]
  ring

variable [I.Boundaryless] [T2Space G] [CompactSpace G]

/-- The product of `g` fused doubles and the conjugacy classes of `κ j` is a quasi-Hamiltonian
space by fusion. Its tangent vectors are the tuples of tangent vectors of the factors. -/
theorem exists_moduliSpace (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {g r : ℕ} (κ : Fin r → G) :
    let P := (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))
    letI : MulAction G P := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
    let Φ : P → G := fun p =>
      (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod * (List.ofFn fun j => (p.2 j).1).prod
    ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) P) (_ : IsManifold (𝓡 k) ∞ P)
      (τ : Fin r → (p : P) → TangentSpace (𝓡 k) p [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ i, ContMDiff (𝓡 k) (I.prod I) ∞ fun p : P => p.1 i) ∧
      (∀ j, ContMDiff (𝓡 k) I ∞ fun p : P => (p.2 j).1) ∧
      (∀ p (v : TangentSpace (𝓡 k) p),
        (∀ i, mfderiv (𝓡 k) (I.prod I) (fun q : P => q.1 i) p v = 0) →
        (∀ j, mfderiv (𝓡 k) I (fun q : P => (q.2 j).1) p v = 0) → v = 0) ∧
      (∀ (p : P) (X : Fin g → E × E) (ξ : Fin r → E), ∃ v : TangentSpace (𝓡 k) p,
        (∀ i, mfderiv (𝓡 k) (I.prod I) (fun q : P => q.1 i) p v = X i) ∧
        ∀ j, mfderiv (𝓡 k) I (fun q : P => (q.2 j).1) p v =
          mfderiv I I (fun h : G => h * (p.2 j).1 * h⁻¹) 1 (ξ j)) ∧
      (∀ (p : P) (v : TangentSpace (𝓡 k) p) j, ∃ ξ : E,
        mfderiv (𝓡 k) I (fun q : P => (q.2 j).1) p v =
          mfderiv I I (fun h : G => h * (p.2 j).1 * h⁻¹) 1 ξ) ∧
      (∀ j, m.IsConjugacyClassForm (𝓡 k) (fun p : P => (p.2 j).1) (τ j)) ∧
      IsQuasiHamiltonian (𝓡 k) m (m.fusionProductForm (𝓡 k) ((List.ofFn fun i =>
        (Manifold.pullback (𝓡 k) (I.prod I) (fun p : P => p.1 i) m.fusedDoubleForm,
          fun p : P => ⁅(p.1 i).1, (p.1 i).2⁆)) ++
        List.ofFn fun j => (τ j, fun p : P => (p.2 j).1))) Φ := by
  intro P
  let actP : MulAction G P := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
  intro Φ
  -- the conjugacy classes
  let C : Fin r → Type u := fun j => ↥(MulAction.orbit (ConjAct G) (κ j))
  let actC : ∀ j, MulAction G (C j) := fun j =>
    MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
  have hC := fun j => exists_isQuasiHamiltonian_conjugacyClass m hm (κ j)
  choose dim csC hmC hemb hsurj σC hval _ hqC using hC
  let _ : ∀ j, ChartedSpace (EuclideanSpace ℝ (Fin (dim j))) (C j) := csC
  have : ∀ j, IsManifold (𝓡 (dim j)) ∞ (C j) := hmC
  -- a point
  let _ : MulAction G PUnit.{u + 1} :=
    { smul := fun _ _ => PUnit.unit, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let e₀ : PUnit.{u + 1} ≃ₜ EuclideanSpace ℝ (Fin 0) := Homeomorph.homeomorphOfUnique _ _
  let _ := e₀.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 0))
  have : IsManifold (𝓡 0) ∞ PUnit.{u + 1} := e₀.isManifold_pullback (I := 𝓡 0) ∞
  obtain ⟨D₁, cs₁, hD₁, hev₁, hsnd₁, himm₁, hsur₁, hq₁⟩ := exists_fusionSpace m hm r C σC
    (fun j x => x.1) hqC (d := 0) (N := PUnit.{u + 1}) []
    (by simp) (isQuasiHamiltonian_point (m := m) (𝓡 0))
  -- the doubles
  obtain ⟨d₂, csG, hmG, hid, hid'⟩ :=
    (Homeomorph.refl (G × G)).exists_euclidean_chartedSpace (I.prod I)
  let actD : MulAction G (G × G) := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
  have hqG := (isQuasiHamiltonian_double m hm).comap hid hid' (fun _ => rfl) (fun _ => rfl)
    fun _ _ => rfl
  set L₁ := (List.ofFn fun j => (Manifold.pullback (𝓡 D₁) (𝓡 (dim j))
      (fun p : (∀ j, C j) × PUnit.{u + 1} => p.1 j) (σC j),
      fun p : (∀ j, C j) × PUnit.{u + 1} => (p.1 j).1)) with hL₁
  have hL₁' : IsQuasiHamiltonian (𝓡 D₁) m (m.fusionProductForm (𝓡 D₁) L₁)
      (L₁.map Prod.snd).prod := by
    convert hq₁ using 2
    · simp [hL₁]
    · simp [hL₁, Pi.list_prod_apply, List.map_ofFn, Function.comp_def]
  obtain ⟨D₂, cs₂, hD₂, hev₂, hsnd₂, himm₂, hsur₂, hq₂⟩ := exists_fusionSpace m hm g
    (fun _ : Fin g => G × G) (fun _ => _) (fun _ => _) (fun _ => hqG) L₁ (by
      simp only [hL₁, List.mem_ofFn]
      rintro _ ⟨j, rfl⟩
      exact (hemb j).contMDiff.comp (hev₁ j)) hL₁'
  -- the space itself
  let e : P ≃ₜ (Fin g → G × G) × ((∀ j, C j) × PUnit.{u + 1}) :=
    { toFun := fun p => (p.1, (p.2, PUnit.unit))
      invFun := fun q => (q.1, q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
      continuous_invFun := continuous_fst.prodMk continuous_snd.fst }
  obtain ⟨k, cs, hk, hf, hf'⟩ := e.exists_euclidean_chartedSpace (𝓡 D₂)
  have hfd := hf.mdifferentiable (n := ∞) (by simp)
  have he₁ : ∀ i, ContMDiff (𝓡 k) (𝓡 d₂) ∞ fun p : P => p.1 i := fun i => (hev₂ i).comp hf
  have he₁' : ∀ i, ContMDiff (𝓡 k) (I.prod I) ∞ fun p : P => p.1 i := fun i => hid.comp (he₁ i)
  have he₂ : ∀ j, ContMDiff (𝓡 k) (𝓡 (dim j)) ∞ fun p : P => p.2 j := fun j =>
    (hev₁ j).comp (hsnd₂.comp hf)
  have he₂' : ∀ j, ContMDiff (𝓡 k) I ∞ fun p : P => (p.2 j).1 := fun j =>
    (hemb j).contMDiff.comp (he₂ j)
  refine ⟨k, cs, hk, fun j => Manifold.pullback (𝓡 k) (𝓡 (dim j)) (fun p : P => p.2 j) (σC j),
    he₁', he₂', fun p v hv₁ hv₂ => ?_, fun p X ξ => ?_, fun p v j => ?_,
    fun j p v w ξ η hv hw => ?_, ?_⟩
  · have h₁ : mfderiv (𝓡 k) (𝓡 D₂) e p v = 0 := by
      refine himm₂ _ _ (fun i => ?_) ?_
      · refine ((mfderiv_comp_apply (I'' := 𝓡 d₂) p ((hev₂ i).mdifferentiable (by simp) _)
          (hfd p) v).symm.trans ?_)
        have c := mfderiv_comp_apply (I'' := 𝓡 d₂) (g := (Homeomorph.refl (G × G)).symm)
          (f := fun q : P => q.1 i) p (hid'.mdifferentiable (by simp) _)
          ((he₁' i).mdifferentiable (by simp) p) v
        exact c.trans ((congrArg (mfderiv (I.prod I) (𝓡 d₂) (Homeomorph.refl (G × G)).symm (p.1 i))
          (hv₁ i)).trans (map_zero _))
      · refine himm₁ _ _ (fun j => ?_) (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
        refine (hemb j).injective_mfderiv _ ?_
        rw [map_zero]
        have c₁ := mfderiv_comp_apply (I'' := I) p ((hemb j).contMDiff.mdifferentiable (by simp) _)
          ((he₂ j).mdifferentiable (by simp) p) v
        refine Eq.trans ?_ (hv₂ j)
        refine Eq.trans ?_ c₁.symm
        refine congrArg (mfderiv (𝓡 (dim j)) I Subtype.val (p.2 j)) ?_
        have c₂ := mfderiv_comp_apply (I'' := 𝓡 (dim j)) p
          (((hev₁ j).comp hsnd₂).mdifferentiable (by simp) _) (hfd p) v
        refine Eq.trans ?_ c₂.symm
        exact (mfderiv_comp_apply (I'' := 𝓡 (dim j)) (e p) ((hev₁ j).mdifferentiable (by simp) _)
          (hsnd₂.mdifferentiable (by simp) _) _).symm
    have c := mfderiv_comp_apply (I'' := 𝓡 k) (g := e.symm) (f := e) p
      (hf'.mdifferentiable (by simp) _) (hfd p) v
    rw [show (e.symm ∘ e : _ → _) = id from funext e.symm_apply_apply, mfderiv_id] at c
    exact c.trans ((congrArg (mfderiv (𝓡 D₂) (𝓡 k) e.symm (e p)) h₁).trans (map_zero _))
  · obtain ⟨w₁, hw₁, -⟩ := hsur₁ (p.2, PUnit.unit) (fun j =>
      generatingVectorField (G := G) (M := C j) I (𝓡 (dim j)) (ξ j) (p.2 j))
      (0 : EuclideanSpace ℝ (Fin 0))
    obtain ⟨w₂, hw₂, hw₂'⟩ := hsur₂ (e p) (fun i =>
      mfderiv (I.prod I) (𝓡 d₂) (Homeomorph.refl (G × G)).symm (p.1 i) (X i)) w₁
    let v := mfderiv (𝓡 D₂) (𝓡 k) e.symm (e p) w₂
    have hv : mfderiv (𝓡 k) (𝓡 D₂) e p v = w₂ := by
      have c := mfderiv_comp_apply_of_eq (I'' := 𝓡 D₂) (g := e) (f := e.symm) (e p) (hfd p)
        (hf'.mdifferentiable (by simp) _) (e.symm_apply_apply p) w₂
      rw [show (e ∘ e.symm : _ → _) = id from funext e.apply_symm_apply, mfderiv_id] at c
      exact c.symm
    refine ⟨v, fun i => ?_, fun j => ?_⟩
    · have c₁ := mfderiv_comp_apply (I'' := 𝓡 d₂) p ((hev₂ i).mdifferentiable (by simp) _)
        (hfd p) v
      have c₂ := mfderiv_comp_apply (I'' := I.prod I) p (hid.mdifferentiable (by simp) _)
        ((he₁ i).mdifferentiable (by simp) p) v
      refine c₂.trans ?_
      refine (congrArg (mfderiv (𝓡 d₂) (I.prod I) (Homeomorph.refl (G × G)) (p.1 i))
        (c₁.trans ((congrArg (mfderiv (𝓡 D₂) (𝓡 d₂) _ (e p)) hv).trans (hw₂ i)))).trans ?_
      have c₃ := mfderiv_comp_apply_of_eq (I'' := I.prod I) (g := Homeomorph.refl (G × G))
        (f := (Homeomorph.refl (G × G)).symm) (p.1 i) (hid.mdifferentiable (by simp) _)
        (hid'.mdifferentiable (by simp) _) rfl (X i)
      rw [show (Homeomorph.refl (G × G) ∘ (Homeomorph.refl (G × G)).symm : _ → _) = id from rfl,
        mfderiv_id] at c₃
      exact c₃.symm
    · have := (hqC j).contMDiffSMul
      have hcd := (hemb j).contMDiff.mdifferentiable (n := ∞) (by simp) (p.2 j)
      have c₁ := mfderiv_comp_apply (I'' := 𝓡 (dim j)) (e p) ((hev₁ j).mdifferentiable (by simp) _)
        (hsnd₂.mdifferentiable (by simp) _) w₂
      have c₂ := mfderiv_comp_apply (I'' := 𝓡 (dim j)) p
        (((hev₁ j).comp hsnd₂).mdifferentiable (by simp) _) (hfd p) v
      have c₃ := mfderiv_comp_apply (I'' := I) p hcd ((he₂ j).mdifferentiable (by simp) p) v
      refine c₃.trans ?_
      refine (congrArg (mfderiv (𝓡 (dim j)) I Subtype.val (p.2 j)) (c₂.trans
        ((congrArg (mfderiv (𝓡 D₂) (𝓡 (dim j)) _ (e p)) hv).trans (c₁.trans
          ((congrArg (mfderiv (𝓡 D₁) (𝓡 (dim j)) _ _) hw₂').trans (hw₁ j)))))).trans ?_
      exact (mfderiv_comp_apply_of_eq (I'' := I) (g := (Subtype.val : C j → G))
        (f := fun h : G => h • p.2 j) 1 hcd (mdifferentiableAt_orbitMap (p.2 j) 1)
        (one_smul G _) (ξ j)).symm
  · have := (hqC j).contMDiffSMul
    have hcd := (hemb j).contMDiff.mdifferentiable (n := ∞) (by simp) (p.2 j)
    obtain ⟨ξ, hξ⟩ := hsurj j (p.2 j) (mfderiv (𝓡 k) (𝓡 (dim j)) (fun q : P => q.2 j) p v)
    refine ⟨ξ, (mfderiv_comp_apply (I'' := I) p hcd ((he₂ j).mdifferentiable (by simp) p) v).trans
      ((congrArg (mfderiv (𝓡 (dim j)) I Subtype.val (p.2 j)) hξ.symm).trans ?_)⟩
    exact (mfderiv_comp_apply_of_eq (I'' := I) (g := (Subtype.val : C j → G))
      (f := fun h : G => h • p.2 j) 1 hcd (mdifferentiableAt_orbitMap (p.2 j) 1)
      (one_smul G _) ξ).symm
  · have hd := (he₂ j).mdifferentiable (n := ∞) (by simp) p
    have hcd := (hemb j).contMDiff.mdifferentiable (n := ∞) (by simp) (p.2 j)
    have := (hqC j).contMDiffSMul
    have hgen : ∀ ζ : GroupLieAlgebra I G, mfderiv (𝓡 (dim j)) I Subtype.val (p.2 j)
        (generatingVectorField I (𝓡 (dim j)) ζ (p.2 j)) =
        mfderiv I I (fun h : G => h * (p.2 j).1 * h⁻¹) 1 ζ := fun ζ => by
      have c := mfderiv_comp_apply_of_eq (I'' := I) (g := (Subtype.val : C j → G))
        (f := fun h : G => h • p.2 j) 1 hcd (mdifferentiableAt_orbitMap (p.2 j) 1)
        (one_smul G _) ζ
      exact c.symm
    have hsplit : ∀ (z : TangentSpace (𝓡 k) p) (ζ : GroupLieAlgebra I G),
        mfderiv (𝓡 k) I (fun q : P => (q.2 j).1) p z =
          mfderiv I I (fun h : G => h * (p.2 j).1 * h⁻¹) 1 ζ →
        mfderiv (𝓡 k) (𝓡 (dim j)) (fun q : P => q.2 j) p z =
          generatingVectorField I (𝓡 (dim j)) ζ (p.2 j) := fun z ζ hz => by
      refine (hemb j).injective_mfderiv _ ?_
      rw [hgen, ← hz]
      exact (mfderiv_comp_apply (I'' := I) p hcd hd z).symm
    rw [Manifold.pullback_apply,
      show (fun i => mfderiv (𝓡 k) (𝓡 (dim j)) (fun q : P => q.2 j) p (![v, w] i)) =
        ![generatingVectorField I (𝓡 (dim j)) ξ (p.2 j),
          generatingVectorField I (𝓡 (dim j)) η (p.2 j)] from funext fun i => by
          fin_cases i
          exacts [hsplit v ξ hv, hsplit w η hw]]
    exact hval j (p.2 j) ξ η
  · have hq := hq₂.comap hf hf' e.symm_apply_apply e.apply_symm_apply fun _ _ => rfl
    rw [pullback_fusionProductForm m hfd] at hq
    swap
    · simp only [hL₁, List.mem_append, List.mem_ofFn, List.mem_map]
      rintro _ (⟨i, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
      · exact (hqG.contMDiff_momentMap.comp (hev₂ i)).mdifferentiable (by simp)
      · exact ((hemb j).contMDiff.comp ((hev₁ j).comp hsnd₂)).mdifferentiable (by simp)
    convert hq using 2
    · simp only [hL₁, List.map_append, List.map_ofFn]
      refine congrArg₂ (· ++ ·) (List.ofFn_inj.2 (funext fun i => Prod.ext ?_ ?_))
        (List.ofFn_inj.2 (funext fun j => Prod.ext ?_ rfl))
      · simp only [Function.comp_apply]
        rw [← doubleTwoForm_eq_fusedDoubleForm,
          ← Manifold.pullback_comp_form ((hev₂ i).mdifferentiable (by simp)) hfd,
          ← Manifold.pullback_comp_form (hid.mdifferentiable (by simp))
            (((hev₂ i).comp hf).mdifferentiable (by simp))]
        rfl
      · funext p
        simp [e, commutatorElement_def]
      · simp only [Function.comp_apply]
        rw [← Manifold.pullback_comp_form ((hev₁ j).mdifferentiable (by simp))
            (hsnd₂.mdifferentiable (by simp)),
          ← Manifold.pullback_comp_form (((hev₁ j).comp hsnd₂).mdifferentiable (by simp)) hfd]
        rfl
    · simp [Φ, e, hL₁, Pi.list_prod_apply, List.map_ofFn, Function.comp_def, commutatorElement_def]

end LieGroup

end
