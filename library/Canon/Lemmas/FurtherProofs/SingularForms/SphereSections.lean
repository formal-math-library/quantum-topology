/-
Smooth pairs on the three-sphere with a cone metric as smooth sections over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Extension
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.SingularForms.OfSection

/-!
# Pairs on the complement of a link as smooth sections

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  A pair of a
function and a one-form on the complement of the link and an arc, on which all iterates of the
extended Hessian are bounded, extends to a smooth section over the orbifold.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isSmooth_toSection`: the smooth section of a pair.
* `FurtherProofs.Orbifold.IsSphere.re_toSection`: its values are imaginary.
* `FurtherProofs.Orbifold.IsSphere.isConnection_toForm`: the configuration space.
-/

open scoped ContDiff Quaternion
open SingularInstanton Set
open FurtherProofs.InstantonKnot (readPair hessianSymbol isParallelSymbol_hessianSymbol
  inner_hessianMap hessianMap_hessianMap)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram}
  {A₀ B : Form} {R : Gram} {r : X → ℍ[ℝ]} {u : Pair} [MeasurableSpace E] [BorelSpace E]
  [I.Boundaryless]

/-- The part over `V` is dense. -/
theorem dense (h : IsSphere V G A₀ R F r) : Dense {y : Cover I X | r (proj y) ∈ V} := by
  have h1 := h.isThin.dense_compl
  rwa [compl_compl] at h1

variable [CompactSpace (Cover I X)]

/-- A pair with bounded iterates of the extended Hessian extends to a smooth section. -/
theorem exists_isSmooth (h : IsSphere V G A₀ R F r) (hu : IsOrbifoldSmooth V G A₀ u) :
    ∃ f, (F.prod F.forms).IsSmooth f ∧ ∀ x, r x ∈ V → f x = readPair R r u x := by
  obtain ⟨h1, h2, -, h3⟩ := hu
  have hS {y : Cover I X} (hy : y ∉ ((r ∘ proj) ⁻¹' V)ᶜ) : (r ∘ proj) y ∈ V := not_not.1 hy
  have h4 (y : Cover I X) (hy : y ∉ ((r ∘ proj) ⁻¹' V)ᶜ) :
      (F.onCover.prod F.onCover.forms).IsSmoothAt (readPair R (r ∘ proj) u) y :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
      ).symm.contDiff.comp_contMDiffAt (ContMDiffAt.prodMk_space
        (h.isReading.isSmoothAt_comp h1 (hS hy)) (h.isReading.isSmoothAt_readForm h2 (hS hy)))
  have h5 (l : ℕ) : ∃ C : ℝ, ∀ y ∉ ((r ∘ proj : Cover I X → _) ⁻¹' V)ᶜ,
      ‖((F.onCover.prod F.onCover.forms).symbolOperator (hessianSymbol ℍ[ℝ]))^[l]
        (readPair R (r ∘ proj) u) y‖ ≤ C := by
    obtain ⟨C, hC⟩ := h3 l
    refine ⟨C, fun y hy => ?_⟩
    rw [h.isReading.iterate_symbolOperator_readPair h.smoothOn h1 h2 l (hS hy),
      h.isReading.norm_readPair _ (hS hy)]
    exact hC _ (hS hy)
  obtain ⟨v, hv, hvu⟩ := h.isThin.exists_isSmooth_of_iterate
    (isParallelSymbol_hessianSymbol F.onCover.toMetricBundle) inner_hessianMap
    hessianMap_hessianMap h4 h5
  have h6 {y : Cover I X} (hy : r (proj y) ∈ V) : v y = readPair R r u (proj y) :=
    hvu y (not_not.2 hy)
  obtain ⟨f, hf, hfv⟩ := MetricBundle.exists_isSmooth_of_dense (F := F.prod F.forms) h.dense hv
    fun y hy z hz => by rw [h6 hy, hz, h6 (hz ▸ hy)]
  refine ⟨f, hf, fun x hx => ?_⟩
  rw [← proj_lift (I := I) x] at hx ⊢
  exact (congrFun hfv _).trans (h6 hx)

theorem isSmooth_toSection (h : IsSphere V G A₀ R F r) (hu : IsOrbifoldSmooth V G A₀ u) :
    (F.prod F.forms).IsSmooth (toSection V R r F u) := by
  rw [toSection, dif_pos (h.exists_isSmooth hu)]
  exact (h.exists_isSmooth hu).choose_spec.1

/-- The values of the section of a smooth pair are imaginary. -/
theorem re_toSection (h : IsSphere V G A₀ R F r) (hu : IsOrbifoldSmooth V G A₀ u) (x : X) :
    (toSection V R r F u x).fst.re = 0 ∧ ∀ i, ((toSection V R r F u x).snd i).re = 0 := by
  obtain ⟨h1, h2⟩ := MetricBundle.isSmooth_prod.1 (h.isSmooth_toSection hu)
  have h0 {q : ℍ[ℝ]} (hq : star q = -q) : q.re = 0 := by
    have := congrArg (fun q : ℍ[ℝ] => q.re) hq
    simp only [Quaternion.re_star, Quaternion.re_neg] at this
    linarith
  have h0' {q : ℍ[ℝ]} (hq : q.re = 0) : star q = -q := by
    ext <;> simp [hq]
  let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul }
  have h3 := h.eq_of_eqOn (f := fun x => WithLp.toLp 2 (star (toSection V R r F u x).fst,
    InstantonKnot.mapForm 3 L (toSection V R r F u x).snd)) (MetricBundle.isSmooth_prod.2
      ⟨F.isParallel_star.isSmooth h1, F.isParallel_star.forms.isSmooth h2⟩)
        (h.isSmooth_toSection hu).neg fun x hx => by
    rw [toSection_apply u hx]
    refine WithLp.ofLp_injective 2 (Prod.ext (h0' (hu.2.2.1 _ hx).1) (PiLp.ext fun i => h0' ?_))
    have h4 := (hu.2.2.1 _ hx).2
    show (∑ a, R (r x) i a • u.2 a (r x)).re = 0
    simp [Fin.sum_univ_three, h4]
  have h4 := congrFun h3 x
  exact ⟨h0 (congrArg WithLp.fst h4), fun i => h0 (congrArg
    (fun p : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) => p.snd i) h4)⟩

/-- **Singular connections** are connections over the orbifold. -/
theorem isConnection_toForm (h : IsSphere V G A₀ R F r) (hB : B ∈ configurationSpace V G A₀) :
    F.IsConnection (toForm V R r F (B - A₀)) :=
  ⟨(MetricBundle.isSmooth_prod.1 (h.isSmooth_toSection hB)).2, fun x => (h.re_toSection hB x).2⟩

end FurtherProofs.Orbifold.IsSphere
