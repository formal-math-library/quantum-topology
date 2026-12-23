/-
Exact forms over a trivial part of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Primitive
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.ThinComplement

/-!
# Exact forms over a trivial part of an orbifold

Let a one-form over an orbifold be the covariant derivative of an imaginary section over a part with
thin complement.  Then it is the covariant derivative of an imaginary section over the orbifold.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_covForm_eq_of_isThin`: any part.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_isTest_covForm_eq`: trivial parts.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace RegularPart

/-- **Forms which are exact over a part with thin complement** are exact. -/
theorem exists_covForm_eq_of_isThin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
    {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {D : Set X}
    (hD : InstantonKnot.IsThin T.cover (proj ⁻¹' D)ᶜ) (hA : F.forms.IsSmooth A)
    (hB : F.forms.IsSmooth B) {f : X → ℍ[ℝ]} (hf : ∀ x ∈ D, F.IsSmoothAt f x)
    (h0 : ∀ x ∈ D, (f x).re = 0) (hd : EqOn (F.covForm A f) B D) :
    ∃ g, F.IsSmooth g ∧ (∀ x, (g x).re = 0) ∧ F.covForm A g = B := by
  have hm {y : Cover I X} (hy : y ∉ (proj ⁻¹' D)ᶜ) : proj y ∈ D := not_not.1 hy
  have hdense : Dense (proj ⁻¹' D : Set (Cover I X)) :=
    compl_compl (proj ⁻¹' D : Set (Cover I X)) ▸ hD.dense_compl
  -- the connection as the reference connection
  let F' := F.recentre hA
  have hf' (x : X) (hx : x ∈ D) : F'.IsSmoothAt f x := hf x hx
  have hd' {x : X} (hx : x ∈ D) : F'.gradient f x = B x :=
    (congrFun (gradient_recentre hA f) x).trans (hd hx)
  -- the section extends over the manifold, and so over the orbifold
  obtain ⟨u, hu, huf⟩ := hD.exists_isSmooth_of_gradient_eq (F := F'.onCover) (b := B ∘ proj)
    (f := f ∘ proj) hB (fun y hy => MetricBundle.isSmoothAt_proj.1 (hf _ (hm hy)))
    (fun y hy => h0 _ (hm hy)) fun y hy => PiLp.ext fun i =>
      ((hf' _ (hm hy)).isDiffAt.deriv_proj i).trans (congrArg (· i) (hd' (hm hy)))
  obtain ⟨v, hv, hvf⟩ := MetricBundle.exists_isSmooth_eqOn (F := F.toMetricBundle) hdense hu
    fun y hy => huf y (not_not.2 hy)
  set g : X → ℍ[ℝ] := fun x => (v x).im
  have hg : F.IsSmooth g := F.isParallel_im.isSmooth hv
  have hgf : EqOn g f D := fun x hx => by
    simp only [g, hvf hx]
    ext <;> simp [h0 x hx]
  refine ⟨g, hg, fun x => Quaternion.re_im _,
    (isOpenQuotientMap_proj I X).surjective.injective_comp_right ?_⟩
  rw [← gradient_recentre hA]
  refine InstantonKnot.MetricBundle.IsSmooth.eq_of_dense (F := F.forms.cover)
    (MetricBundle.isSmooth_gradient (F := F'.toMetricBundle) hg) hB hdense fun y hy => ?_
  have h1 : F'.gradient g (proj y) = F'.gradient f (proj y) :=
    PiLp.ext (MetricBundle.deriv_congr_of_eventuallyEq
      (hgf.eventuallyEq_of_mem ((isOpen_of_isThin hD).mem_nhds hy)))
  exact h1.trans (hd' hy)

/-- **Forms which are exact over a trivial part** of a closed orbifold are exact. -/
theorem IsPart.exists_isTest_covForm_eq {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X]
    [CompactSpace X] {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
    {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T} {A₀ : Form U}
    {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : F.IsPart e A₀) (ha : F.IsConnection a)
    (hb : F.IsConnection b) {ξ : U → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
    (h0 : ∀ x, (ξ x).re = 0)
    (h1 : InstantonFloer.Closed.covDeriv e (A₀ + onPart U a) ξ = onPart U b) :
    ∃ f, F.IsTest f ∧ F.covForm a f = b := by
  set j : U → X := fun x => x.1.1
  have hj : Injective j := Subtype.val_injective.comp Subtype.val_injective
  have hv : (fun x => extend j ξ 0 (j x)) = ξ := funext (hj.extend_apply ξ 0)
  have hs (x : U) : F.IsSmoothAt (extend j ξ 0) (j x) :=
    h.isSmoothAt_iff.2 ((congrArg (ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ · x) hv).mpr (hξ x))
  have hD : InstantonKnot.IsThin T.cover (proj ⁻¹' range j)ᶜ := by
    refine (congrArg (InstantonKnot.IsThin T.cover) (Set.ext fun y => ?_)).mp h.isThin
    refine ⟨fun hy ⟨x, hx⟩ => ?_, fun hy hr hU => hy ⟨⟨below y hr, hU⟩, rfl⟩⟩
    have hr : y ∈ regular := lift_mem_regular_iff.1 (hx ▸ x.1.2)
    exact hy hr ((congrArg (· ∈ U) (Subtype.ext hx : x.1 = below y hr)).mp x.2)
  obtain ⟨f, hf, hf0, hfb⟩ := exists_covForm_eq_of_isThin hD ha.1 hb.1 (forall_mem_range.2 hs)
    (forall_mem_range.2 fun x => (congrArg (·.re) (congrFun hv x)).trans (h0 x))
    (forall_mem_range.2 fun x => PiLp.ext fun i =>
      (h.covForm_apply (hs x) i).trans ((congrArg (InstantonFloer.Closed.covDeriv e
        (A₀ + onPart U a) · i x) hv).trans (congrFun (congrFun h1 i) x)))
  exact ⟨f, ⟨hf, .of_compactSpace f, hf0⟩, hfb⟩

end FurtherProofs.Orbifold.QuaternionBundle
