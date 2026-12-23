/-
Automorphisms over a slice carry the terms of operators over its cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.HyperbolicTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineCongr
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.NormalLines

/-!
# Automorphisms of slices and terms of order zero

An isometry `U` of the sections over a slice, for example a gauge transformation, carries an
operator `D + b` to another operator.  If the two differ by a term of order zero, then `U` acts on
the terms `b`, and the operators over the cylinder are carried along.

## Main definitions

* `FurtherProofs.InstantonKnot.CarriesTerm D U b b'`: the isometry `U` carries `D + b` to
  `D + b'`.
* `FurtherProofs.InstantonKnot.carriedTerm`: a group of isometries acts on the terms.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.lineOperator_eq`: **operators over a cylinder are
  carried along**.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.isLineAction`: so are the signs of such operators.
-/

open scoped Manifold ContDiff BoundedContinuousFunction NNReal
open Set Filter Manifold MeasureTheory UniformSpace Module
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Terms

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {D : End ℝ S}
  {U U' : S ≃ₗᵢ[ℝ] S} {b b' c c' : Completion S →L[ℝ] Completion S}

/-- The isometry `U` carries the operator `D + b` to `D + b'`. -/
def CarriesTerm (D : End ℝ S) (U : S ≃ₗᵢ[ℝ] S) (b b' : Completion S →L[ℝ] Completion S) : Prop :=
  ∀ v : S, b' (U v) + D (U v) = completionCongr U (b v + D v)

namespace CarriesTerm

protected theorem one (b : Completion S →L[ℝ] Completion S) : CarriesTerm D 1 b b := fun v => by
  have h (x : Completion S) : x = completionCongr (1 : S ≃ₗᵢ[ℝ] S) x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq continuous_id (LinearIsometryEquiv.continuous _)
    | ih v => exact (completionCongr_coe (1 : S ≃ₗᵢ[ℝ] S) v).symm
  exact h _

theorem mul (h' : CarriesTerm D U' b' c) (h : CarriesTerm D U b b') :
    CarriesTerm D (U' * U) b c := fun v => by
  refine (h' (U v)).trans ((congrArg _ (h v)).trans ?_)
  generalize b v + (D v : Completion S) = x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v => simp

/-- The difference of two terms is conjugated. -/
theorem sub_apply (h : CarriesTerm D U b b') (h' : CarriesTerm D U c c') (x : Completion S) :
    (b' - c') (completionCongr U x) = completionCongr U ((b - c) x) := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v =>
    rw [completionCongr_coe, _root_.sub_apply, _root_.sub_apply, ← add_sub_add_right_eq_sub, h, h',
      ← map_sub, add_sub_add_right_eq_sub]

/-- Terms which are carried are as close as before. -/
theorem norm_sub_le (h : CarriesTerm D U b b') (h' : CarriesTerm D U c c') :
    ‖b' - c'‖ ≤ ‖b - c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (b - c)) fun x => ?_
  obtain ⟨x, rfl⟩ := (completionCongr U).surjective x
  rw [h.sub_apply h', LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  exact (b - c).le_opNorm x

/-- The term is determined. -/
theorem eq (h : CarriesTerm D U b b') (h' : CarriesTerm D U b c') : b' = c' :=
  sub_eq_zero.1 (norm_le_zero_iff.1 ((h.norm_sub_le h').trans_eq
    ((congrArg norm (sub_self b)).trans norm_zero)))

/-- An isometry which carries one term carries all of them. -/
theorem exists_term (h : CarriesTerm D U c c') (b : Completion S →L[ℝ] Completion S) :
    ∃ b', CarriesTerm D U b b' := by
  refine ⟨(completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap ∘L (b - c) ∘L
    (completionCongr U).symm.toContinuousLinearEquiv.toContinuousLinearMap + c', fun v => ?_⟩
  have h1 : (completionCongr U).symm (U v : Completion S) = v :=
    (completionCongr U).symm_apply_eq.2 (completionCongr_coe U v).symm
  show completionCongr U ((b - c) ((completionCongr U).symm (U v))) + c' (U v) + D (U v) = _
  rw [h1, add_assoc, h, ← map_add, _root_.sub_apply, ← add_assoc, sub_add_cancel]

/-- The operator with a further vector. -/
theorem add_eq (h : CarriesTerm D U b b') (v w : S) :
    ((U w + D (U v) : S) : Completion S) + b' (U v) =
      completionCongr U (((w + D v : S) : Completion S) + b v) := by
  rw [Completion.coe_add, Completion.coe_add, add_assoc, add_assoc,
    add_comm (D (U v) : Completion S), h, ← completionCongr_coe U w, ← map_add, add_comm (b v)]

/-- Terms of complex linear operators are carried to such terms. -/
theorem of_commute {J : S ≃ₗᵢ[ℝ] S} (h : CarriesTerm D U b b') (hJ : CarriesTerm D J b b)
    (hU : Commute U J) : CarriesTerm D J b' b' := by
  obtain ⟨c, hc⟩ := hJ.exists_term b'
  have h1 : CarriesTerm D (U * J) b c := hU.eq ▸ hc.mul h
  exact h1.eq (h.mul hJ) ▸ hc

/-- Terms are carried along in other coordinates, too, and with a weight. -/
protected theorem termCongr {S' : Type*} [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
    {D' : End ℝ S'} {V' : S' ≃ₗᵢ[ℝ] S'} {V : S ≃ₗᵢ[ℝ] S'} (h : CarriesTerm D U b b')
    (hD : ∀ v, D' (V v) = V (D v)) (hV : ∀ v, V' (V v) = V (U v)) (r : ℝ) :
    CarriesTerm D' V' (termCongr V (b - r • .id ℝ _)) (termCongr V (b' - r • .id ℝ _)) := by
  intro w
  obtain ⟨v, rfl⟩ := V.surjective w
  have h1 (x : Completion S) : completionCongr V' (completionCongr V x) =
      completionCongr V (completionCongr U x) := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v => simp only [completionCongr_coe, hV]
  have h2 : (b' - r • .id ℝ _) (U v) + D (U v) =
      completionCongr U ((b - r • .id ℝ _) v + (D v : Completion S)) := by
    rw [_root_.sub_apply, _root_.sub_apply, sub_add_eq_add_sub, sub_add_eq_add_sub, h, map_sub]
    exact congrArg (_ - ·) ((congrArg (r • ·) (completionCongr_coe U v).symm).trans
      (map_smul (completionCongr U) r _).symm)
  rw [hV, hD, hD, ← completionCongr_coe V, ← completionCongr_coe V, ← completionCongr_coe V,
    ← completionCongr_coe V, termCongr_apply, termCongr_apply, ← map_add, ← map_add, h1, h2]

end CarriesTerm

end Terms

section Group

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {D : End ℝ S} {Γ : Type*}
  [Group Γ] {U : Γ →* S ≃ₗᵢ[ℝ] S} (h : ∀ g, ∃ b b', CarriesTerm D (U g) b b')

/-- A group of isometries acts on the terms. -/
def carriedTerm (g : Γ) (b : Completion S →L[ℝ] Completion S) : Completion S →L[ℝ] Completion S :=
  ((h g).choose_spec.choose_spec.exists_term b).choose

theorem carriesTerm_carriedTerm (g : Γ) (b : Completion S →L[ℝ] Completion S) :
    CarriesTerm D (U g) b (carriedTerm h g b) :=
  ((h g).choose_spec.choose_spec.exists_term b).choose_spec

theorem carriedTerm_one (b : Completion S →L[ℝ] Completion S) : carriedTerm h 1 b = b :=
  (carriesTerm_carriedTerm h 1 b).eq (U.map_one.symm ▸ .one b)

theorem carriedTerm_mul (g g' : Γ) (b : Completion S →L[ℝ] Completion S) :
    carriedTerm h (g * g') b = carriedTerm h g (carriedTerm h g' b) :=
  (carriesTerm_carriedTerm h (g * g') b).eq ((U.map_mul g g').symm ▸
    (carriesTerm_carriedTerm h g _).mul (carriesTerm_carriedTerm h g' b))

theorem lipschitzWith_carriedTerm (g : Γ) : LipschitzWith 1 (carriedTerm h g) :=
  .of_dist_le_mul fun b c => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact (carriesTerm_carriedTerm h g b).norm_sub_le (carriesTerm_carriedTerm h g c)

end Group

/-- Fields of automorphisms in other coordinates. -/
private theorem coeFn_conj {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {σ : W ≃L[ℝ] V} {Z : X → V →L[ℝ] V} {B : X → W →L[ℝ] W} (hB : ∀ x p, σ (B x p) = Z x (σ p))
    {b : Lp W 2 μ →L[ℝ] Lp W 2 μ} (hb : ∀ f, b f =ᵐ[μ] fun x => B x (f x)) (f : Lp V 2 μ) :
    ((σ.compLpL μ 2).toContinuousLinearMap ∘L b ∘L
      (σ.compLpL μ 2).symm.toContinuousLinearMap) f =ᵐ[μ] fun x => Z x (f x) := by
  have h1 := σ.coeFn_compLpL μ 2 ((σ.compLpL μ 2).symm f)
  rw [(σ.compLpL μ 2).apply_symm_apply] at h1
  filter_upwards [σ.coeFn_compLpL μ 2 (b ((σ.compLpL μ 2).symm f)),
    hb ((σ.compLpL μ 2).symm f), h1] with x h2 h3 h4
  exact h2.trans ((congrArg σ h3).trans ((hB _ _).trans (congrArg (Z x) h4.symm)))

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {K : F.cylinder.jets} {u : ℝ × N → V}

/-- The slices of an operator of first order at a smooth section. -/
private theorem coeFn_sliceEquiv_diracOperator (hβ : IsParallelSymbol F F β)
    (hK : F.cylinder.IsJet K.1 u) :
    F.sliceEquiv (F.cylinder.diracOperator (cylinderSymbol β) 0 K) =ᵐ[volume] fun t =>
      ((hK.isSmooth.cylinder_deriv_zero.path t + hβ.operator (hK.isSmooth.path t) :
        SmoothSection F) : Completion (SmoothSection F)) := by
  refine (hK.isSmooth.cylinder_deriv_zero.add (hβ.isSmooth_operator_path hK.isSmooth)
    ).coeFn_sliceEquiv ?_
  filter_upwards [hK.coeFn_diracOperator (cylinderSymbol β)] with p hp
  rw [hp, Fin.sum_univ_succ, hβ.operator_apply]
  exact congrArg (F.cylinder.deriv 0 u p + ·) (Finset.sum_congr rfl fun i _ =>
    congrArg (β i) (MetricBundle.cylinder_deriv_succ (hK.isSmooth.isDiffAt p) i))

/-- The slices of an evolution operator at a smooth section. -/
private theorem coeFn_sliceEquiv_evolution (hβ : IsParallelSymbol F F β)
    (c : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (hK : F.cylinder.IsJet K.1 u) :
    F.sliceEquiv (F.evolution β c K) =ᵐ[volume] fun t =>
      ((hK.isSmooth.cylinder_deriv_zero.path t + hβ.operator (hK.isSmooth.path t) :
        SmoothSection F) : Completion (SmoothSection F)) + c t (hK.isSmooth.path t) := by
  have h2 : F.sliceEquiv (F.evolution β c K) = F.sliceEquiv (F.cylinder.diracOperator
    (cylinderSymbol β) 0 K) + F.sliceEquiv (F.sliceTerm c (F.cylinder.jetValue K)) := map_add _ _ _
  rw [h2]
  filter_upwards [Lp.coeFn_add (F.sliceEquiv (F.cylinder.diracOperator (cylinderSymbol β) 0 K))
    (F.sliceEquiv (F.sliceTerm c (F.cylinder.jetValue K))), coeFn_sliceEquiv_diracOperator hβ hK,
    F.coeFn_sliceEquiv_sliceTerm c (F.cylinder.jetValue K),
    hK.isSmooth.coeFn_sliceEquiv hK.fst_ae_eq] with t h3 h4 h5 h6
  rw [h3, Pi.add_apply, h4, h5]
  exact congrArg (_ + c t ·) h6

variable {U : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F} {Z : N → V →L[ℝ] V}

omit [MeasurableSpace N] [BorelSpace N] in
/-- The derivative of the image of a section. -/
private theorem path_image (hU : ∀ v y, U v y = Z y (v y)) (hu : F.cylinder.IsSmooth u)
    (hu' : F.cylinder.IsSmooth fun p => Z p.2 (u p)) (t : ℝ) :
    hu'.cylinder_deriv_zero.path t = U (hu.cylinder_deriv_zero.path t) :=
  DFunLike.ext _ _ fun y => (MetricBundle.hasDerivAt_cylinder (hu'.isDiffAt (t, y))).unique
    ((Z y).hasFDerivAt.comp_hasDerivAt t (MetricBundle.hasDerivAt_cylinder (hu.isDiffAt (t, y))))
      |>.trans (hU (hu.cylinder_deriv_zero.path t) y).symm

/-- The slices of an evolution operator at an image. -/
private theorem sliceEquiv_evolution_image (hβ : IsParallelSymbol F F β)
    {c c' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hc : ∀ t, CarriesTerm hβ.operator U (c t) (c' t)) (hU : ∀ v y, U v y = Z y (v y))
    (hK : F.cylinder.IsJet K.1 u) {K' : F.cylinder.jets} {u' : ℝ × N → V}
    (hK' : F.cylinder.IsJet K'.1 u') (hu : ∀ p, u' p = Z p.2 (u p)) :
    F.sliceEquiv (F.evolution β c' K') =
      (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        (F.sliceEquiv (F.evolution β c K)) := by
  obtain rfl := funext hu
  refine Lp.ext ?_
  filter_upwards [coeFn_sliceEquiv_evolution hβ c hK, coeFn_sliceEquiv_evolution hβ c' hK',
    (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2)
      (F.sliceEquiv (F.evolution β c K))] with t h1 h2 h4
  have h3 : hK'.isSmooth.path t = U (hK.isSmooth.path t) :=
    DFunLike.ext _ _ fun y => (hU (hK.isSmooth.path t) y).symm
  refine h2.trans (Eq.trans ?_ ((congrArg (completionCongr U) h1).symm.trans h4.symm))
  rw [path_image hU hK.isSmooth hK'.isSmooth, h3]
  exact (hc t).add_eq (hK.isSmooth.path t) (hK.isSmooth.cylinder_deriv_zero.path t)

/-- The slices of images of square integrable sections. -/
private theorem sliceEquiv_image (hU : ∀ v y, U v y = Z y (v y))
    {R : Lp V 2 T.cylinder.volume →L[ℝ] Lp V 2 T.cylinder.volume}
    (hR : ∀ f, R f =ᵐ[T.cylinder.volume] fun p => Z p.2 (f p)) {κ : Type*}
    {w : κ → Lp V 2 T.cylinder.volume} (hw : DenseRange w)
    (h : ∀ k, ∃ u, F.cylinder.IsSmooth u ∧ w k =ᵐ[T.cylinder.volume] u ∧
      F.cylinder.IsSmooth fun p => Z p.2 (u p)) (f : Lp V 2 T.cylinder.volume) :
    F.sliceEquiv (R f) = (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
      2 volume (F.sliceEquiv f) := by
  refine hw.induction_on f (isClosed_eq (F.sliceEquiv.continuous.comp R.continuous)
    ((ContinuousLinearMap.continuous _).comp F.sliceEquiv.continuous)) fun k => Lp.ext ?_
  obtain ⟨u, hu, hwu, hu'⟩ := h k
  have h1 : R (w k) =ᵐ[T.cylinder.volume] fun p => Z p.2 (u p) := by
    filter_upwards [hR (w k), hwu] with p h1 h2
    rw [h1, h2]
  filter_upwards [hu'.coeFn_sliceEquiv h1, hu.coeFn_sliceEquiv hwu,
    (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2)
      (F.sliceEquiv (w k))] with t h2 h3 h4
  refine h2.trans (Eq.trans ?_ ((congrArg (completionCongr U) h3).symm.trans h4.symm))
  rw [completionCongr_coe]
  exact congrArg _ (DFunLike.ext _ _ fun y => (hU (hu.path t) y).symm)

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {β : Fin n → V →L[ℝ] V} {ρ : V' ≃L[ℝ] V} {σ : W ≃L[ℝ] V}

/-- **The slices of the images** of square integrable sections in other coordinates. -/
theorem sliceEquiv_compLpL (hρ : IsParallel F' F.cylinder ρ.toContinuousLinearMap)
    {U : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F} {Z : Ψ.Slice → V →L[ℝ] V}
    (hU : ∀ v y, U v y = Z y (v y)) {A : Ψ.Slice → V' →L[ℝ] V'} (hA : ∀ y p, ρ (A y p) = Z y (ρ p))
    {B : Ψ.Slice → W →L[ℝ] W} (hB : ∀ y p, σ (B y p) = Z y (σ p)) {a : F'.jets →L[ℝ] F'.jets}
    (ha : ∀ (K : F'.jets) u, F'.IsJet K.1 u → F'.IsJet (a K).1 fun p => A p.2 (u p))
    {b : Lp W 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    (hb : ∀ f, b f =ᵐ[Ψ.frame.cylinder.volume] fun p => B p.2 (f p))
    (f : Lp W 2 Ψ.frame.cylinder.volume) :
    F.sliceEquiv (σ.compLpL Ψ.frame.cylinder.volume 2 (b f)) =
      (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        (F.sliceEquiv (σ.compLpL Ψ.frame.cylinder.volume 2 f)) := by
  have hw : DenseRange fun k : F'.smoothSections =>
      ρ.compLpL Ψ.frame.cylinder.volume 2 (F'.jetValue (F'.smoothJet k)) :=
    (ρ.compLpL Ψ.frame.cylinder.volume 2).surjective.denseRange.comp
      ((MetricBundle.denseRange_jetValue F').comp MetricBundle.denseRange_smoothJet
        F'.jetValue.continuous) (ρ.compLpL Ψ.frame.cylinder.volume 2).continuous
  have h1 := sliceEquiv_image hU (coeFn_conj (X := ℝ × Ψ.Slice) (Z := fun p => Z p.2)
    (fun p => hB p.2) hb) hw (fun k => ?_) (σ.compLpL Ψ.frame.cylinder.volume 2 f)
  · refine Eq.trans (congrArg F.sliceEquiv ?_) h1
    exact congrArg _ (congrArg b ((σ.compLpL Ψ.frame.cylinder.volume 2).symm_apply_apply f).symm)
  · have hk := MetricBundle.isJet_smoothJet k
    refine ⟨fun p => ρ (k.1 p), hρ.isSmooth hk.isSmooth, ?_, ?_⟩
    · filter_upwards [ρ.coeFn_compLpL Ψ.frame.cylinder.volume 2 (F'.jetValue (F'.smoothJet k)),
        hk.fst_ae_eq] with p h2 h3
      exact h2.trans (congrArg ρ h3)
    · exact (funext fun p : ℝ × Ψ.Slice => hA p.2 (k.1 p)) ▸ hρ.isSmooth (ha _ _ hk).isSmooth

/-- **Operators over a cylinder are carried along** by automorphisms of the fibres which do not
depend on the time, if the operators over the slices are. -/
theorem IsParallelSymbol.lineOperator_eq (hβ : IsParallelSymbol F F β)
    (hρ : IsParallel F' F.cylinder ρ.toContinuousLinearMap)
    (hρ' : IsParallel F.cylinder F' ρ.symm.toContinuousLinearMap)
    (h : ∀ i p, σ (γ i p) = cylinderSymbol β i (ρ p))
    {U : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F} {Z : Ψ.Slice → V →L[ℝ] V}
    (hU : ∀ v y, U v y = Z y (v y)) {A : Ψ.Slice → V' →L[ℝ] V'} (hA : ∀ y p, ρ (A y p) = Z y (ρ p))
    {B : Ψ.Slice → W →L[ℝ] W} (hB : ∀ y p, σ (B y p) = Z y (σ p)) {a : F'.jets →L[ℝ] F'.jets}
    (ha : ∀ (K : F'.jets) u, F'.IsJet K.1 u → F'.IsJet (a K).1 fun p => A p.2 (u p))
    {b : Lp W 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    (hb : ∀ f, b f =ᵐ[Ψ.frame.cylinder.volume] fun p => B p.2 (f p))
    {c c' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hc : ∀ t, CarriesTerm hβ.operator U (c t) (c' t)) (K : F'.jets) :
    F.lineOperator F' γ ρ σ.symm c' (a K) = b (F.lineOperator F' γ ρ σ.symm c K) := by
  obtain ⟨Φ, h1, -, h3⟩ := MetricBundle.exists_evolution_eq hρ hρ' h
  refine MetricBundle.jets_induction (P := fun K => F.lineOperator F' γ ρ σ.symm c' (a K) =
    b (F.lineOperator F' γ ρ σ.symm c K)) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun K u _ hK => ?_) K
  refine (σ.compLpL Ψ.frame.cylinder.volume 2).injective (F.sliceEquiv.injective ?_)
  refine (congrArg F.sliceEquiv (h3 c' (a K)).symm).trans
    ((sliceEquiv_evolution_image hβ hc hU (h1 K u hK) (h1 _ _ (ha K u hK))
      fun p => hA p.2 (u p)).trans ?_)
  refine Eq.trans ?_ (sliceEquiv_compLpL hρ hU hA hB ha hb (F.lineOperator F' γ ρ σ.symm c K)).symm
  exact congrArg _ (congrArg F.sliceEquiv (h3 c K))

/-- **A group of automorphisms** of the fibres which do not depend on the time acts on the operators
over a cylinder, if it acts on their limits. -/
theorem IsParallelSymbol.isLineAction {𝓛 Γ : Type*} [Group Γ] [MulAction Γ 𝓛]
    (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)) (hβ : IsParallelSymbol F F β)
    (hρ : IsParallel F' F.cylinder ρ.toContinuousLinearMap)
    (hρ' : IsParallel F.cylinder F' ρ.symm.toContinuousLinearMap)
    (h : ∀ i p, σ (γ i p) = cylinderSymbol β i (ρ p))
    {U : Γ →* SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F} {Z : Γ → Ψ.Slice → V →L[ℝ] V}
    (hU : ∀ g v y, U g v y = Z g y (v y)) (hk : ∀ g, ∃ b b', CarriesTerm hβ.operator (U g) b b')
    {A : Γ → Ψ.Slice → V' →L[ℝ] V'} (hA : ∀ g y p, ρ (A g y p) = Z g y (ρ p))
    {B : Γ → Ψ.Slice → W →L[ℝ] W} (hB : ∀ g y p, σ (B g y p) = Z g y (σ p))
    {a : Γ →* F'.jets ≃L[ℝ] F'.jets}
    (ha : ∀ g (K : F'.jets) u, F'.IsJet K.1 u → F'.IsJet (a g K).1 fun p => A g p.2 (u p))
    (ha' : ∀ g K, F'.jetValue (a g K) =ᵐ[Ψ.frame.cylinder.volume] fun p =>
      A g p.2 (F'.jetValue K p))
    {b : Γ →* Lp W 2 Ψ.frame.cylinder.volume ≃L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    (hb : ∀ g f, b g f =ᵐ[Ψ.frame.cylinder.volume] fun p => B g p.2 (f p))
    {τ : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hτ : ∀ g s, CarriesTerm hβ.operator (U g) (τ s) (τ (g • s))) :
    IsLineAction atTop (fun r : Ioi (0 : ℝ) => MetricFrame.End.laterPieces W hF' r)
      (fun s t => F.lineOperators F' γ ρ σ.symm (τ s) (τ t)) a b := by
  refine MetricBundle.isLineAction hF' ha' hb (lipschitzWith_carriedTerm hk)
    (fun g s => (hτ g s).eq (carriesTerm_carriedTerm hk g (τ s))) fun g c c' hc u => ?_
  have h1 := hβ.lineOperator_eq hρ hρ' h (hU g) (hA g) (hB g) (a := (a g).toContinuousLinearMap)
    (ha g) (b := (b g).toContinuousLinearMap) (hb g)
    (fun t => (hc t).symm ▸ carriesTerm_carriedTerm hk g (c t)) ((a g).symm u)
  exact h1.symm.trans (congrArg _ ((a g).apply_symm_apply u))

end FurtherProofs.InstantonKnot
