/-
Quasi-Hamiltonian spaces pulled back along diffeomorphisms.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.FusionProduct
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.CartanForm
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Fusion

/-!
# Pullbacks of quasi-Hamiltonian spaces and of fusion products

## Main results

* `LieGroup.pullback_fusionForm`, `LieGroup.pullback_fusionProductForm`: fusion commutes with
  pullbacks.
* `LieGroup.IsQuasiHamiltonian.comap`: transport along an equivariant diffeomorphism.
* `LieGroup.isQuasiHamiltonian_point`: the point, with moment map `1`.
-/

open Set Function
open scoped Manifold ContDiff

universe u v w v' w'

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  {F' K' : Type w'} {N : Type v'} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace K']
  {J' : ModelWithCorners ℝ F' K'} [TopologicalSpace N] [ChartedSpace K' N] [IsManifold J' ∞ N]
  (m : OrthogonalStructure I G)

omit [LieGroup I ∞ G] in
/-- Fusion commutes with pullbacks. -/
theorem pullback_fusionForm {f : M → N} (hf : MDifferentiable J J' f)
    (σ : (y : N) → TangentSpace J' y [⋀^Fin 2]→L[ℝ] ℝ) {Φ₁ Φ₂ : N → G}
    (h₁ : MDifferentiable J' I Φ₁) (h₂ : MDifferentiable J' I Φ₂) :
    Manifold.pullback J J' f (m.fusionForm J' σ Φ₁ Φ₂) =
      m.fusionForm J (Manifold.pullback J J' f σ) (Φ₁ ∘ f) (Φ₂ ∘ f) := by
  rw [OrthogonalStructure.fusionForm, OrthogonalStructure.fusionForm, Manifold.pullback_add,
    Manifold.pullback_smul, Manifold.pullback_wedgeOne, ← Manifold.pullback_comp_form h₁ hf,
    ← Manifold.pullback_comp_form h₂ hf]

omit [FiniteDimensional ℝ E] [IsManifold J' ∞ N] in
/-- A product of differentiable maps to the group is differentiable. -/
theorem mdifferentiable_list_prod {T : List (N → G)} (hT : ∀ f ∈ T, MDifferentiable J' I f) :
    MDifferentiable J' I T.prod := by
  induction T with
  | nil =>
    rw [List.prod_nil]
    exact mdifferentiable_const
  | cons f T ih =>
    rw [List.prod_cons]
    exact ((contMDiff_mul I ∞).mdifferentiable (by simp)).comp
      ((hT f (by simp)).prodMk (ih fun g hg => hT g (List.mem_cons_of_mem _ hg)))

/-- The fusion product commutes with pullbacks. -/
theorem pullback_fusionProductForm {f : M → N} (hf : MDifferentiable J J' f)
    (T : List (((y : N) → TangentSpace J' y [⋀^Fin 2]→L[ℝ] ℝ) × (N → G)))
    (hT : ∀ q ∈ T, MDifferentiable J' I q.2) :
    Manifold.pullback J J' f (m.fusionProductForm J' T) =
      m.fusionProductForm J (T.map fun q => (Manifold.pullback J J' f q.1, q.2 ∘ f)) := by
  induction T with
  | nil =>
    simp only [List.map_nil, OrthogonalStructure.fusionProductForm]
    exact Manifold.pullback_zero _
  | cons q T ih =>
    have hT' : ∀ q ∈ T, MDifferentiable J' I q.2 := fun q hq => hT q (List.mem_cons_of_mem _ hq)
    have hprod : (T.map Prod.snd).prod ∘ f = ((T.map fun q => (Manifold.pullback J J' f q.1,
        q.2 ∘ f)).map Prod.snd).prod := by
      funext x
      simp [Pi.list_prod_apply, List.map_map, Function.comp_def]
    simp only [List.map_cons, OrthogonalStructure.fusionProductForm]
    rw [pullback_fusionForm m hf _ (hT q (by simp)) (mdifferentiable_list_prod fun g hg => by
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hg
        exact hT' q' hq'),
      Manifold.pullback_add, ih hT', hprod]

variable {m} [MulAction G M] [MulAction G N]

/-- A quasi-Hamiltonian space pulls back along an equivariant diffeomorphism. -/
theorem IsQuasiHamiltonian.comap {σ : (y : N) → TangentSpace J' y [⋀^Fin 2]→L[ℝ] ℝ} {Φ : N → G}
    (h : IsQuasiHamiltonian J' m σ Φ) {f : M → N} {g : N → M} (hf : ContMDiff J J' ∞ f)
    (hg : ContMDiff J' J ∞ g) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    (heq : ∀ (k : G) (x : M), f (k • x) = k • f x) :
    IsQuasiHamiltonian J m (Manifold.pullback J J' f σ) (Φ ∘ f) := by
  have := h.contMDiffSMul
  have hsm : ContMDiffSMul I J ∞ G M := by
    refine ⟨?_⟩
    have e : (fun p : G × M => p.1 • p.2) = fun p : G × M => g (p.1 • f p.2) :=
      funext fun p => by rw [← heq, hgf]
    rw [e]
    exact hg.comp (contMDiff_fst.smul (hf.comp contMDiff_snd))
  have hfd := hf.mdifferentiable (by simp)
  have hgd := hg.mdifferentiable (by simp)
  have hΦd := h.contMDiff_momentMap.mdifferentiable (by simp)
  have hsurj : ∀ x, Surjective (mfderiv J J' f x) := fun x w => by
    refine ⟨mfderiv J' J g (f x) w, ?_⟩
    have e := mfderiv_comp_apply_of_eq (I'' := J') (g := f) (f := g) (f x) (hfd x) (hgd (f x))
      (hgf x) w
    rw [show f ∘ g = id from funext hfg, mfderiv_id] at e
    exact e.symm
  have hinj : ∀ x, Injective (mfderiv J J' f x) := fun x => by
    refine LeftInverse.injective (g := mfderiv J' J g (f x)) fun v => ?_
    have e := mfderiv_comp_apply (I'' := J) (g := g) (f := f) x (hgd (f x)) (hfd x) v
    rw [show g ∘ f = id from funext hgf, mfderiv_id] at e
    exact e.symm
  have hgen : ∀ (ξ : GroupLieAlgebra I G) (x : M),
      mfderiv J J' f x (generatingVectorField I J ξ x) = generatingVectorField I J' ξ (f x) :=
    fun ξ x => by
      have e := mfderiv_comp_apply_of_eq (I'' := J') (g := f) (f := fun k : G => k • x) 1 (hfd x)
        (mdifferentiableAt_orbitMap x 1) (one_smul G x) ξ
      rw [show f ∘ (fun k : G => k • x) = fun k : G => k • f x from funext fun k => heq k x] at e
      exact e.symm
  have hpair : ∀ (x : M) (u w : TangentSpace J x), (fun i => mfderiv J J' f x (![u, w] i)) =
      ![mfderiv J J' f x u, mfderiv J J' f x w] :=
    fun x u w => funext fun i => by fin_cases i <;> rfl
  constructor
  · exact hsm
  · exact h.isSmoothForm.pullback hf
  · exact h.contMDiff_momentMap.comp hf
  · exact fun k x => by simp only [comp_apply, heq, h.momentMap_smul]
  · intro k
    have hk : MDifferentiable J J fun x : M => k • x := mdifferentiableAt_const_smul I k
    have hk' : MDifferentiable J' J' fun y : N => k • y := mdifferentiableAt_const_smul I k
    rw [← Manifold.pullback_comp_form hfd hk,
      show f ∘ (fun x : M => k • x) = (fun y : N => k • y) ∘ f from funext fun x => heq k x,
      Manifold.pullback_comp_form hk' hfd, h.pullback_smul]
  · rw [Manifold.extDeriv_pullback h.isSmoothForm hf, h.extDeriv_eq,
      Manifold.pullback_comp_form hΦd hfd, ← neg_one_smul ℝ, Manifold.pullback_smul, neg_one_smul]
  · intro ξ x v
    rw [Manifold.pullback_apply, hpair, hgen, h.apply_generatingVectorField,
      Manifold.pullback_comp_form hΦd hfd]
    have h1 : (fun i => mfderiv J J' f x (![v] i)) = ![mfderiv J J' f x v] :=
      funext fun i => by fin_cases i; rfl
    rw [Manifold.pullback_apply f _ x ![v], h1]
  · intro x v
    constructor
    · intro hv
      obtain ⟨ξ, hξ, he⟩ := (h.kernel_eq (f x) (mfderiv J J' f x v)).1 fun w => by
        obtain ⟨w, rfl⟩ := hsurj x w
        rw [← hpair]
        exact hv w
      exact ⟨ξ, hξ, hinj x ((hgen ξ x).trans he)⟩
    · rintro ⟨ξ, hξ, rfl⟩ w
      rw [Manifold.pullback_apply, hpair, hgen]
      exact (h.kernel_eq (f x) _).2 ⟨ξ, hξ, rfl⟩ _

variable (J) in
/-- A point with the trivial moment map is quasi-Hamiltonian. -/
theorem isQuasiHamiltonian_point [Subsingleton F] [Subsingleton M] :
    IsQuasiHamiltonian J m 0 (fun _ : M => (1 : G)) := by
  have h3 : ∀ (x : M) (s : TangentSpace J x [⋀^Fin 3]→L[ℝ] ℝ), s = 0 := fun x s => by
    ext v
    exact s.map_coord_zero 0 (Subsingleton.elim (α := F) _ _)
  constructor
  · exact ⟨(contMDiff_snd (I := I) (J := J) : ContMDiff _ _ ∞ (Prod.snd : G × M → M)).congr
      fun p => Subsingleton.elim _ _⟩
  · exact Manifold.isSmoothForm_zero
  · exact contMDiff_const
  · simp
  · exact fun k => Manifold.pullback_zero _
  · exact funext fun x => (h3 x _).trans (h3 x _).symm
  · intro ξ x v
    rw [show v = 0 from Subsingleton.elim (α := F) _ _]
    have h1 : ∀ s : TangentSpace J x [⋀^Fin 1]→L[ℝ] E, s ![0] = 0 := fun s =>
      s.map_coord_zero 0 rfl
    refine (((0 : TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ).map_coord_zero 1 rfl).trans ?_)
    rw [h1]
    exact ((congrArg (fun z : ℝ => 1 / 2 * z)
      (LinearMap.map_zero₂ m.bilin ξ)).trans (mul_zero _)).symm
  · refine fun x v => iff_of_true (fun w => rfl) ⟨0, ?_, Subsingleton.elim (α := F) _ _⟩
    exact (map_zero _).trans neg_zero.symm

end LieGroup

end
