/-
The cohomology of the trivial connection.
-/
import Canon.Gauge.TwistedCohomology
import Canon.Lemmas.Gauge.TorusCohomology
import Canon.Lemmas.Gauge.TwistedSignature.Basic
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Manifold.DeRham

/-!
# The cohomology of the trivial connection

The covariant derivative of the trivial connection is the exterior derivative of forms with values
in the Lie algebra. In a basis of the Lie algebra such a form is a family of real forms, so the
cohomology of the trivial connection is a power of the de Rham cohomology.

## Main results

* `Gauge.nonempty_twistedCohomology_trivial_equiv`: the isomorphism.
* `Gauge.finrank_twistedCohomology_trivial`: the dimension.
-/

open Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The exterior derivative of a form composed with a linear map of the values. -/
theorem extDeriv_compForm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (hη : Manifold.IsSmoothForm I η) :
    Manifold.extDeriv I (compForm (fun _ : M => L) k η) =
      compForm (fun _ : M => L) (k + 1) (Manifold.extDeriv I η) :=
  funext fun x => Manifold.extDeriv_comp_continuousLinearMap L hη x

/-- A smooth form composed with a linear map of the values is smooth. -/
theorem isSmoothForm_compForm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (hη : Manifold.IsSmoothForm I η) :
    Manifold.IsSmoothForm I (compForm (fun _ : M => L) k η) :=
  Manifold.IsSmoothForm.clm_comp contMDiff_const hη

variable (I M G) in
/-- **The cohomology of the trivial connection** is the de Rham cohomology with coefficients in
the Lie algebra. -/
theorem nonempty_twistedCohomology_trivial_equiv [FiniteDimensional ℝ 𝔸] (q : ℕ) :
    Nonempty ((Connection.trivial I M G).twistedCohomology q ≃ₗ[ℝ]
      (Fin (finrank ℝ (Submodule.span ℝ (lieAlgebra G))) → Manifold.deRhamCohomology I M q)) := by
  set V := Submodule.span ℝ (lieAlgebra G) with hV
  let b := finBasis ℝ V
  -- the coordinates `C i` and the inclusions `B i`
  choose c hc using fun i => (b.coord i).exists_extend
  let C : ∀ _ : Fin (finrank ℝ V), 𝔸 →L[ℝ] ℝ := fun i => (c i).toContinuousLinearMap
  let B : ∀ _ : Fin (finrank ℝ V), ℝ →L[ℝ] 𝔸 := fun i =>
    (ContinuousLinearMap.id ℝ ℝ).smulRight (b i : 𝔸)
  have hC : ∀ i (v : V), C i v = b.repr v i := fun i v => LinearMap.congr_fun (hc i) v
  have hBC : ∀ X ∈ V, ∑ i, B i (C i X) = X := fun X hX => by
    have h := congrArg (Subtype.val : V → 𝔸) (b.sum_repr ⟨X, hX⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at h
    exact (Finset.sum_congr rfl fun i _ => congrArg (· • (b i : 𝔸)) (hC i ⟨X, hX⟩)).trans h
  have hCB : ∀ i j t, C i (B j t) = if i = j then t else 0 := fun i j t => by
    have h : C i (B j t) = t * C i (b j) := map_smul (C i) t (b j : 𝔸)
    rw [h, hC, b.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have hsum : ∀ {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸},
      η ∈ lieAlgebraForms I M G k →
        ∑ i, compForm (fun _ : M => B i) k (compForm (fun _ : M => C i) k η) = η :=
    fun {k η} hη => by
      funext x
      ext1 v
      rw [Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
      exact hBC _ (hη.2 x v)
  have hcomp : ∀ {k : ℕ} (α : Fin (finrank ℝ V) → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) i,
      compForm (fun _ : M => C i) k (∑ j, compForm (fun _ : M => B j) k (α j)) = α i :=
    fun {k} α i => by
      rw [map_sum]
      funext x
      ext1 v
      rw [Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
      exact (Finset.sum_congr rfl fun j _ => hCB i j (α j x v)).trans (by simp)
  have hmem : ∀ {k : ℕ} {α : Fin (finrank ℝ V) → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ},
      (∀ i, Manifold.IsSmoothForm I (α i)) →
        ∑ j, compForm (fun _ : M => B j) k (α j) ∈ lieAlgebraForms I M G k := fun {k α} hα =>
    Submodule.sum_mem _ fun j _ => ⟨isSmoothForm_compForm (B j) (hα j), fun x v =>
      V.smul_mem (α j x v) (b j).2⟩
  have hd : ∀ {k : ℕ} {α : Fin (finrank ℝ V) → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ},
      (∀ i, Manifold.IsSmoothForm I (α i)) →
        Manifold.extDeriv I (∑ j, compForm (fun _ : M => B j) k (α j)) =
          ∑ j, compForm (fun _ : M => B j) (k + 1) (Manifold.extDeriv I (α j)) := fun {k α} hα => by
    have h := map_sum ((Connection.trivial I M G).covariantExtDerivLinear k)
      (fun j => ⟨compForm (fun _ : M => B j) k (α j), isSmoothForm_compForm (B j) (hα j),
        fun x v => V.smul_mem (α j x v) (b j).2⟩) Finset.univ
    refine Eq.trans ?_ (h.trans (Finset.sum_congr rfl fun j _ =>
      (Connection.covariantExtDeriv_trivial _).trans (extDeriv_compForm (B j) (hα j))))
    refine Eq.trans ?_ (Connection.covariantExtDeriv_trivial _).symm
    rw [AddSubmonoidClass.coe_finsetSum]
  -- the classes of the components of a closed form
  let f : LinearMap.ker ((Connection.trivial I M G).covariantExtDerivLinear q) →ₗ[ℝ]
      (Fin (finrank ℝ V) → LinearMap.ker (Manifold.extDerivLinear I M q)) :=
    { toFun := fun η i => ⟨⟨compForm (fun _ : M => C i) q η.1.1,
          isSmoothForm_compForm (C i) η.1.2.1⟩, by
        have h : Manifold.extDeriv I η.1.1 = 0 :=
          (Connection.covariantExtDeriv_trivial (G := G) η.1.1).symm.trans η.2
        refine LinearMap.mem_ker.2 ((extDeriv_compForm (C i) η.1.2.1).trans ?_)
        rw [h, map_zero]⟩
      map_add' := fun _ _ => funext fun _ => Subtype.ext (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ => funext fun _ => Subtype.ext (Subtype.ext (map_smul _ _ _)) }
  let g : LinearMap.ker ((Connection.trivial I M G).covariantExtDerivLinear q) →ₗ[ℝ]
      (Fin (finrank ℝ V) → Manifold.deRhamCohomology I M q) :=
    (Submodule.mkQ _).compLeft (Fin (finrank ℝ V)) ∘ₗ f
  have hg : Function.Surjective g := fun c => by
    choose α hα using fun i => Submodule.Quotient.mk_surjective _ (c i)
    have hαs : ∀ i, Manifold.IsSmoothForm I (α i).1.1 := fun i => (α i).1.2
    have hαd : ∀ i, Manifold.extDeriv I (α i).1.1 = 0 := fun i => (α i).2
    refine ⟨⟨⟨∑ j, compForm (fun _ : M => B j) q (α j).1.1, hmem hαs⟩, ?_⟩, funext fun i => ?_⟩
    · refine LinearMap.mem_ker.2
        ((Connection.covariantExtDeriv_trivial _).trans ((hd hαs).trans ?_))
      exact Finset.sum_eq_zero fun j _ => by rw [hαd, map_zero]
    · refine Eq.trans (congrArg (Submodule.mkQ _) ?_) (hα i)
      exact Subtype.ext (Subtype.ext (hcomp (fun j => (α j).1.1) i))
  have hker : ((Connection.trivial I M G).coboundaries q).comap
      ((lieAlgebraForms I M G q).subtype ∘ₗ
        (LinearMap.ker ((Connection.trivial I M G).covariantExtDerivLinear q)).subtype) =
      LinearMap.ker g := by
    ext η
    have hη : η ∈ LinearMap.ker g ↔
        ∀ i, compForm (fun _ : M => C i) q η.1.1 ∈ Manifold.exactForms I M q :=
      funext_iff.trans (forall_congr' fun i => Submodule.Quotient.mk_eq_zero _)
    rw [hη]
    change η.1.1 ∈ (Connection.trivial I M G).coboundaries q ↔ _
    have hη' := hsum η.1.2
    cases q with
    | zero =>
      refine ⟨fun h i => ?_, fun h => (Submodule.mem_bot ℝ).2 ?_⟩
      · rw [(Submodule.mem_bot ℝ).1 h, map_zero]
        exact zero_mem _
      · rw [← hη']
        exact Finset.sum_eq_zero fun i _ => by rw [(Submodule.mem_bot ℝ).1 (h i), map_zero]
    | succ k =>
      constructor
      · rintro ⟨ζ, hζ⟩ i
        refine ⟨⟨compForm (fun _ : M => C i) k ζ.1, isSmoothForm_compForm (C i) ζ.2.1⟩,
          (extDeriv_compForm (C i) ζ.2.1).trans (congrArg _ ?_)⟩
        exact (Connection.covariantExtDeriv_trivial (G := G) ζ.1).symm.trans hζ
      · intro h
        choose ζ hζ using h
        refine ⟨⟨∑ j, compForm (fun _ : M => B j) k (ζ j).1, hmem fun i => (ζ i).2⟩,
          (Connection.covariantExtDeriv_trivial _).trans ((hd fun i => (ζ i).2).trans ?_)⟩
        rw [← hη']
        exact Finset.sum_congr rfl fun i _ => congrArg _ (hζ i)
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (g.quotKerEquivOfSurjective hg)⟩

variable (I M G) in
/-- The dimension of the cohomology of the trivial connection. -/
theorem finrank_twistedCohomology_trivial [FiniteDimensional ℝ 𝔸] (q : ℕ) :
    finrank ℝ ((Connection.trivial I M G).twistedCohomology q) =
      finrank ℝ (Submodule.span ℝ (lieAlgebra G)) *
        finrank ℝ (Manifold.deRhamCohomology I M q) := by
  obtain ⟨e⟩ := nonempty_twistedCohomology_trivial_equiv I M G q
  rw [e.finrank_eq, finrank, rank_fun_eq_lift_mul, Cardinal.toNat_mul, Cardinal.toNat_natCast,
    Fintype.card_fin, Cardinal.toNat_lift]
  rfl

end Gauge

end
