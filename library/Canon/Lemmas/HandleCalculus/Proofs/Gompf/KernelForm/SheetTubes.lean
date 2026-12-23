/-
The tubes of the curves of a sheet with handles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleTubes
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.CarriedSystem
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.HandleSheet

/-!
# The tubes of the curves of a sheet with handles

The two circles of each handle of a sheet have thin tubes in the source, in which the normal
coordinate of the sheet is a positive multiple of two of the normal coordinates of the circle.

## Main results

* `HandleCalculus.Gompf.IsHandleSheet.eventually_isCurveTube_firstTube`,
  `HandleCalculus.Gompf.IsHandleSheet.eventually_isCurveTube_secondTube`: the tubes.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour CircleModel squash squash_zero squashFactor_pos norm_squash_lt
  isLocalDiffeomorph_squash thinCircle modelOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- What holds near the core of a tube holds in the thin tubes. -/
theorem eventually_forall_squash {P : CircleModel → Prop}
    (h : ∀ θ, ∀ᶠ q in 𝓝 ((0, θ) : CircleModel), P q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p : CircleModel, P (squash r p.1, p.2) := by
  have h1 : ∀ᶠ p in 𝓝ˢ (({0} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ (univ : Set Circle)), P p :=
    eventually_nhdsSet_iff_forall.2 fun p hp => by
      rw [show p = ((0, p.2) : CircleModel) from Prod.ext hp.1 rfl]
      exact h p.2
  rw [isCompact_singleton.nhdsSet_prod_eq isCompact_univ, nhdsSet_singleton, nhdsSet_univ,
    ← principal_univ, eventually_prod_principal_iff] at h1
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr p
  exact h2 (by rw [dist_zero_right]; exact (norm_squash_lt hr.1 _).trans hr.2) p.2 trivial

/-- **Thin tubes about disjoint circles** are disjoint. -/
theorem eventually_disjoint_thinCircle {X : Type*} [TopologicalSpace X] [T2Space X]
    {T T' : CircleModel → X} (hT : ∀ θ, ContinuousAt T (0, θ)) (hT' : ∀ θ, ContinuousAt T' (0, θ))
    (h : ∀ θ θ', T (0, θ) ≠ T' (0, θ')) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Disjoint (range (thinCircle r T)) (range (thinCircle r T')) := by
  have hc : ∀ {S : CircleModel → X}, (∀ θ, ContinuousAt S (0, θ)) →
      IsCompact (range fun θ => S (0, θ)) := fun hS =>
    isCompact_range (continuous_iff_continuousAt.2 fun θ =>
      (hS θ).comp (f := fun θ : Circle => ((0, θ) : CircleModel)) (by fun_prop))
  obtain ⟨U, U', hU, hU', hTU, hTU', hd⟩ := SeparatedNhds.of_isCompact_isCompact (hc hT) (hc hT')
    (disjoint_left.2 (by rintro _ ⟨θ, rfl⟩ ⟨θ', hθ⟩; exact h θ θ' hθ.symm))
  filter_upwards [eventually_forall_squash (P := fun q => T q ∈ U) fun θ =>
      (hT θ).eventually_mem (hU.mem_nhds (hTU ⟨θ, rfl⟩)),
    eventually_forall_squash (P := fun q => T' q ∈ U') fun θ =>
      (hT' θ).eventually_mem (hU'.mem_nhds (hTU' ⟨θ, rfl⟩))] with r h1 h2
  exact hd.mono (range_subset_iff.2 h1) (range_subset_iff.2 h2)

variable {M : ClosedFour} {Y : Type} [TopologicalSpace Y] {g : ℕ} {f : C(M.carrier, Y)} {W : Set Y}
  {φ : CellModel 2 2 → Y} {e : Fin g → HandleModel → M.carrier}

/-- The tube of a sheet with a complex normal coordinate. -/
def complexTube (φ : CellModel 2 2 → Y) (p : EuclideanSpace ℝ (Fin 2) × ℂ) : Y :=
  φ (p.1, !₂[p.2.re, p.2.im])

namespace IsHandleSheet

/-- The tube with a complex normal coordinate is a tube. -/
theorem isOpenEmbedding_complexTube (h : IsHandleSheet f W φ e) :
    IsOpenEmbedding (complexTube φ) := by
  let L := Complex.orthonormalBasisOneI.repr
  have hL (z : ℂ) : L z = !₂[z.re, z.im] := by
    ext i
    fin_cases i <;> simp [L]
  rw [show complexTube φ = φ ∘ Prod.map id L from
    funext fun p => congrArg φ (Prod.ext rfl (hL p.2).symm)]
  exact h.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap L.toHomeomorph.isOpenEmbedding)

/-- The tube with a complex normal coordinate is continuous. -/
theorem continuous_complexTube (h : IsHandleSheet f W φ e) : Continuous (complexTube φ) :=
  h.isOpenEmbedding_complexTube.continuous

/-- The points of the tube over `W`. -/
theorem complexTube_mem_iff (h : IsHandleSheet f W φ e) (p : EuclideanSpace ℝ (Fin 2) × ℂ) :
    complexTube φ p ∈ W ↔ p.2 ≠ 0 := by
  rw [complexTube, h.mem_iff, not_iff_not]
  constructor
  · intro h0
    have h1 := congrFun (congrArg WithLp.ofLp h0)
    exact Complex.ext (h1 0) (h1 1)
  · intro h0
    simp only [h0, Complex.zero_re, Complex.zero_im]
    ext i
    fin_cases i <;> rfl

private theorem eventually_isCurveTube (h : IsHandleSheet f W φ e) (i : Fin g)
    {T : CircleModel → HandleModel} (hT : IsPositive modelOrientation handleOrientation T)
    {c : Circle → Circle × Circle} (hc : ∀ θ, T (0, θ) = (c θ, 0)) (hw : ∀ θ, c θ ∈ wedge)
    (hi : Injective c) (hn : ∀ p, (T p).2 = !₂[p.1 0, p.1 1]) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      IsCurveTube f (complexTube φ) (thinCircle r (e i ∘ T)) := by
  obtain ⟨δ, hδ, hf⟩ := h.exists_normal
  have hd : ∀ θ, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) ∞ (e i) (T (0, θ)) :=
    fun θ => hc θ ▸ h.isLocalDiffeomorphAt i _ (hw θ)
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p : CircleModel, ∃ x, f (e i (T (squash r p.1, p.2))) =
      φ (x, squash δ (T (squash r p.1, p.2)).2) :=
    eventually_forall_squash (P := fun q => ∃ x, f (e i (T q)) = φ (x, squash δ (T q).2)) fun θ =>
      (hT.1 _).contMDiffAt.continuousAt.eventually (hc θ ▸ hf i _ (hw θ))
  filter_upwards [eventually_isCircleTube (T := e i ∘ T) (fun θ => (hT.1 _).comp _ _ (hd θ))
    (fun θ => Manifold.Orientation.PreservesAt.comp (hc θ ▸ h.preservesAt i _ (hw θ)) (hT.2 _)
      ((hd θ).mdifferentiableAt (by simp)) ((hT.1 _).mdifferentiableAt (by simp)))
    (fun θ θ' he => hi (h.injOn i (hw θ) (hw θ') (by simpa [hc] using he))), h1,
    self_mem_nhdsWithin] with r hr hx hr0
  have hr0 : 0 < r := hr0
  have hfr : ∀ p, f (thinCircle r (e i ∘ T) p) ∈ range φ := fun p => by
    obtain ⟨x, hx⟩ := hx p
    exact ⟨_, hx.symm⟩
  let n : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun a => !₂[(squash r a) 0, (squash r a) 1], by
      have := (isLocalDiffeomorph_squash (E := EuclideanSpace ℝ (Fin 3)) hr0).contMDiff.continuous
      fun_prop⟩
  refine ⟨hr, ⟨fun p => (h.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨_, hfr p⟩).1, ?_⟩,
    ⟨fun a => δ / √(1 + ‖n a‖ ^ 2) * (r / √(1 + ‖a‖ ^ 2)), ?_⟩, fun a =>
      mul_pos (squashFactor_pos hδ _) (squashFactor_pos hr0 _), fun p => ?_⟩
  · have := hr.isLocalDiffeomorph.contMDiff.continuous
    fun_prop
  · refine .mul (.div continuous_const (by fun_prop) fun a => ?_)
      (.div continuous_const (by fun_prop) fun a => ?_) <;> positivity
  · obtain ⟨x, hx⟩ := hx p
    have h2 : h.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨_, hfr p⟩ =
        (x, squash δ (T (squash r p.1, p.2)).2) :=
      h.isOpenEmbedding.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext hx)
    refine hx.trans (congrArg φ (Prod.ext (congrArg Prod.fst h2).symm ?_))
    rw [hn]
    ext j
    fin_cases j <;> simp [squash, n, turnPart, mul_assoc]

/-- **The tube of the first curve of a handle** of a sheet. -/
theorem eventually_isCurveTube_firstTube (h : IsHandleSheet f W φ e) (i : Fin g) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCurveTube f (complexTube φ) (thinCircle r (firstTube (e i))) :=
  h.eventually_isCurveTube i isPositive_firstModel (c := fun θ => (θ, 1)) (firstTube_zero id)
    (fun _ => .inr rfl) (fun _ _ h => (Prod.ext_iff.1 h).1) fun _ => rfl

/-- **The tube of the second curve of a handle** of a sheet. -/
theorem eventually_isCurveTube_secondTube (h : IsHandleSheet f W φ e) (i : Fin g) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCurveTube f (complexTube φ) (thinCircle r (secondTube (e i))) :=
  h.eventually_isCurveTube i isPositive_secondModel (c := fun θ => (1, θ)) (secondTube_zero id)
    (fun _ => .inl rfl) (fun _ _ h => (Prod.ext_iff.1 h).2) fun _ => rfl

end IsHandleSheet

end HandleCalculus.Gompf
