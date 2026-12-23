/-
Borders with compact support over a cylinder which is cut in a neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LinePieces
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.Paths
import Canon.Lemmas.FurtherProofs.SingularSigns.MovedApart

/-!
# Borders with compact support are moved to the pieces

If a cylinder is cut in a neck and the neck becomes long, then on each bounded interval the sections
and their pieces agree, up to a translation.  So a border with compact support in time moves to the
pieces.

## Main definition

* `FurtherProofs.Orbifold.AgreesAt`: the first pieces lie at the times `c i`.

## Main results

* `FurtherProofs.Orbifold.agreesAt_laterPieces`,
  `FurtherProofs.Orbifold.agreesAt_laterPieces_swap`: the two pieces of a cylinder.
* `FurtherProofs.Orbifold.AreWeightedPaths.isPlaced`: borders with compact support.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.PropertyP
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (Pieces)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {ι : Type*} {l : Filter ι} {E₂ F₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

variable (F) in
/-- At the times `c i` the sections over a cylinder and their first pieces are the same, in the end
on each bounded interval. -/
structure AgreesAt (l : Filter ι) (P : ι → Pieces F.cylinder.jets (Lp V 2 T.cylinder.volume)
    (F.cylinder.jets × E₂) (Lp V 2 T.cylinder.volume × F₂)) (c : ι → ℝ) : Prop where
  glueF (R : ℝ) : ∀ᶠ i in l, ∀ f : Lp V 2 T.cylinder.volume,
    (∀ᵐ t, R < |t| → F.sliceEquiv f t = 0) →
      F.sliceEquiv ((P i).glueF (f, 0)) =ᵐ[volume] fun t => F.sliceEquiv f (t - c i)
  cut (R : ℝ) : ∀ᶠ i in l, ∀ J, ∀ t ∈ Icc (-R) R,
    F.slicePath ((P i).cut J).1 t = F.slicePath J (t + c i)

/-- Pieces which are cut off by functions of the time. -/
private theorem agreesAt {P : ι → Pieces F.cylinder.jets (Lp V 2 T.cylinder.volume)
      (F.cylinder.jets × E₂) (Lp V 2 T.cylinder.volume × F₂)}
    {j : ι → OpenPartialHomeomorph (ℝ × N) (ℝ × N)} {δ c : ι → ℝ} {χ χ' : ι → ℝ × N → ℝ}
    {θ : ι → ℝ → ℝ} (h : ∀ i, T.cylinder.IsSharedCutoff T.cylinder (j i) (δ i) (χ i) (χ' i))
    (hj : ∀ i, F.cylinder.IsIdentification F.cylinder (j i))
    (hc : ∀ i, ∀ p ∈ (j i).source, j i p = (p.1 + c i, p.2)) (hθ : ∀ i, Continuous (θ i))
    (hθ1 : ∀ i t, |θ i t| ≤ 1) (hχ : ∀ i p, χ i p = θ i p.1)
    (hχ' : ∀ i p, χ' i p = θ i (p.1 - c i)) (h1 : ∀ R, ∀ᶠ i in l, ∀ t ∈ Icc (-R) R, θ i t = 1)
    (hP : ∀ i J, ((P i).cut J).1 = (h i).cutJets (hj i) J)
    (hPF : ∀ i f, (P i).glueF (f, 0) = (h i).symm.cutLp V f) : AgreesAt F l P c where
  glueF R := (h1 R).mono fun i hi f hf => by
    have h2 (p : ℝ × N) (hp : p ∈ (j i).symm.source) : (j i).symm p = (p.1 + -c i, p.2) := by
      have h3 := hc i _ ((j i).map_target hp)
      rw [(j i).right_inv hp] at h3
      exact Prod.ext (eq_add_neg_of_add_eq (congrArg Prod.fst h3).symm) (congrArg Prod.snd h3).symm
    rw [hPF]
    filter_upwards [MetricBundle.coeFn_sliceEquiv_cutLp (h i).symm (hj i).symm h2
        ((hθ i).comp (continuous_sub_right (c i))) (fun _ => hθ1 i _) (hχ' i) f,
      (measurePreserving_sub_right volume (c i)).quasiMeasurePreserving.ae hf] with t h3 h4
    rw [h3, ← sub_eq_add_neg, Function.comp_apply]
    rcases le_or_gt |t - c i| R with h5 | h5
    · rw [hi _ (abs_le.1 h5), one_smul]
    · rw [h4 h5, smul_zero]
  cut R := (h1 R).mono fun i hi J t ht => by
    rw [hP, MetricBundle.slicePath_cutJets (h i) (hj i) (hc i) (hθ i) (hθ1 i) (hχ i), hi t ht,
      one_smul]

section Later

open MetricFrame.End (laterPieces)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace J M] {T' : MetricFrame J M (n + 1)} {Ψ : T'.End I}
  (F : MetricBundle Ψ.frame V)
  (a : ℝ)

/-- The places of the neck move away. -/
private theorem eventually_neckLeft_eq_one (R : ℝ) {σ : ℝ} (hσ : σ * σ = 1) :
    ∀ᶠ i : Ioi (0 : ℝ) in atTop, ∀ t ∈ Icc (-R) R, neckLeft ((σ * t + 2 * a) / i - 1) = 1 := by
  filter_upwards [(map_val_Ioi_atTop (0 : ℝ)).le (eventually_ge_atTop (2 * (R + 2 * |a|)))] with i
    hi t ht
  refine neckLeft_eq_one ?_
  have h1 : |σ * t| = |t| := by rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  have h2 : (σ * t + 2 * a) / i ≤ 1 / 2 := by
    rw [div_le_iff₀ i.2]
    linarith [abs_le.2 ht, show 2 * (R + 2 * |a|) ≤ i from hi, le_abs_self (σ * t), le_abs_self a]
  linarith

/-- **The first piece** of a cylinder which is cut in a neck stays where it is. -/
theorem agreesAt_laterPieces :
    AgreesAt F atTop (laterPieces V F.isIdentification_translate a) fun _ => 0 := by
  refine agreesAt (θ := fun i t => neckLeft ((Ψ.sign * t + 2 * a) / i - 1))
    (fun i : Ioi (0 : ℝ) => (Ψ.laterNeck a i.2).isSharedCutoff)
    (fun i => F.cylinder.isIdentification_ofSet _) (fun i p _ => ?_)
    (fun i => contDiff_neckLeft.continuous.comp (by fun_prop)) (fun _ _ => Real.abs_cos_le_one _)
    (fun _ _ => rfl) (fun i p => congrArg neckLeft ?_)
    (fun R => eventually_neckLeft_eq_one a R Ψ.sign_mul_self) (fun _ _ => rfl) fun i f => ?_
  · rw [add_zero]
    rfl
  · rw [sub_zero, div_sub_one (mem_Ioi.1 i.2).ne']
    rfl
  · exact (congrArg ((Ψ.laterNeck a i.2).isSharedCutoff.symm.cutLp V f + ·)
      (map_zero ((Ψ.laterNeck a i.2).swap.isSharedCutoff.symm.cutLp V))).trans (add_zero _)

/-- **The second piece** of a cylinder which is cut in a neck moves away. -/
theorem agreesAt_laterPieces_swap :
    AgreesAt F atTop (fun i => (laterPieces V F.isIdentification_translate a i).swap)
      fun i => Ψ.sign * (2 * i - 2 * a) := by
  refine agreesAt (θ := fun i t => neckLeft (-Ψ.sign * t / i - 1))
    (fun i : Ioi (0 : ℝ) => (Ψ.laterNeck a i.2).swap.isSharedCutoff)
    (fun i => (F.isIdentification_translate _).restrOpen (isOpen_lt (by fun_prop) continuous_const))
    (fun i p _ => rfl) (fun i => contDiff_neckLeft.continuous.comp (by fun_prop))
    (fun _ _ => Real.abs_cos_le_one _) (fun _ _ => rfl) (fun i p => congrArg neckLeft ?_)
    (fun R => ?_) (fun _ _ => rfl) fun i f => ?_
  · rw [div_sub_one (mem_Ioi.1 i.2).ne']
    refine congrArg (· / (i : ℝ)) ?_
    change -(Ψ.sign * p.1 + 2 * a - i) = _
    linear_combination (2 * a - 2 * i) * Ψ.sign_mul_self
  · simpa using eventually_neckLeft_eq_one 0 R (σ := -Ψ.sign) (by simp [Ψ.sign_mul_self])
  · exact (congrArg (· + (Ψ.laterNeck a i.2).swap.isSharedCutoff.symm.cutLp V f)
      (map_zero ((Ψ.laterNeck a i.2).isSharedCutoff.symm.cutLp V))).trans (zero_add _)

end Later

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ T₀ : Submodule ℝ X} {Q₀ : Set (X → ℝ)}

/-- **Borders with compact support** are moved to the pieces, up to a positive factor. -/
theorem AreWeightedPaths.isPlaced
    {R : Realisation U₀ T₀ Q₀ F.cylinder.jets (Lp V 2 T.cylinder.volume)}
    {p : X → ℝ → Completion (SmoothSection F)} {τ : ℝ → X → X} {ε : ℝ}
    (h : AreWeightedPaths R p τ ε)
    {P : ι → Pieces F.cylinder.jets (Lp V 2 T.cylinder.volume) (F.cylinder.jets × F.cylinder.jets)
      (Lp V 2 T.cylinder.volume × Lp V 2 T.cylinder.volume)} {c : ι → ℝ} (hP : AgreesAt F l P c)
    {b : Border X X} (hb : IsCompactBorder U₀ T₀ Q₀ p b) :
    R.IsPlaced R l P (fun i => τ (c i)) (fun i => τ (-c i)) (fun i => Real.exp (ε * c i)) b := by
  refine .of_eventually_eq (fun _ => Real.exp_pos _) (fun j => ?_) fun k => ?_
  · have h1 := hb.vector_mem j
    obtain ⟨r, hr⟩ := hb.vector j
    filter_upwards [hP.glueF r] with i hi
    refine ⟨h.move_mem (c i) h1, h1, F.sliceEquiv.injective (Lp.ext ?_)⟩
    have h2 := h.sliceEquiv_tgt ⟨b.ψ j, h1⟩
    rw [map_smul]
    filter_upwards [h.sliceEquiv_tgt ⟨τ (c i) (b.ψ j), h.move_mem (c i) h1⟩, h.move (c i) h1,
      hi (R.tgt ⟨b.ψ j, h1⟩) (by
        filter_upwards [h2, hr] with t h3 h4 ht
        rw [h3, h4 ht, smul_zero]),
      (measurePreserving_sub_right volume (c i)).quasiMeasurePreserving.ae h2,
      Lp.coeFn_smul (Real.exp (ε * c i)) (F.sliceEquiv ((P i).glueF (R.tgt ⟨b.ψ j, h1⟩, 0)))]
      with t h3 h4 h5 h6 h7
    rw [h3, h4, h7, Pi.smul_apply, h5, h6, smul_smul, ← Real.exp_add, ← mul_add, add_sub_cancel]
  · obtain ⟨η, hη, hηc, hQ⟩ := hb.form k
    obtain ⟨r, hr⟩ := hηc.isCompact.isBounded.subset_closedBall 0
    filter_upwards [hP.cut r] with i hi u v huv
    have h1 (u : U₀) : ∀ᵐ t, F.slicePath (R.emb u) t = Real.exp (ε * t) • p u t := by
      filter_upwards [MetricBundle.coeFn_sliceEquiv_jetValue (R.emb u),
        h.sliceEquiv_tgt ⟨u, h.le u.2⟩] with t h2 h3
      rw [← h2, h.jetValue_emb, h3]
    rw [hQ _ (h.move_mem' (-c i) u.2), hQ _ v.2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h1 v, h.move (-c i) (h.le u.2),
      (measurePreserving_add_right volume (c i)).quasiMeasurePreserving.ae (h1 u)] with t h2 h3 h4
    by_cases ht : t ∈ tsupport η
    · rw [← real_inner_smul_right, h3, sub_neg_eq_add]
      congr 1
      have h5 := hi (R.emb u) t (by simpa [Real.closedBall_eq_Icc] using hr ht)
      rw [← huv, h2, h4, mul_add, Real.exp_add, mul_smul] at h5
      exact (smul_right_injective _ (Real.exp_ne_zero (ε * t)) h5).symm
    · rw [image_eq_zero_of_notMem_tsupport ht, inner_zero_left, inner_zero_left, mul_zero]

end FurtherProofs.Orbifold
