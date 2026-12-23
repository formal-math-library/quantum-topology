/-
Frame charts of bordisms as official parametrisations.
-/
import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen
import Canon.Lemmas.Links2.FramedFunction.Family

/-!
# Frame charts as parametrisations

The proofs on cobordisms of general dimension read framed functions in frame charts of the
bordisms, the official families of framed functions are read in local parametrisations.  A smooth
frame chart is a local parametrisation, and the conditions on typical framed functions are those on
the last time in the frame chart.

## Main definitions

* `Published2.Links.CobordismGeneral.toParametrization`: a frame chart as a parametrisation.

## Main results

* `Published2.Links.CobordismGeneral.isTypicalPoint_toParametrization_iff`: typical framed functions
  in frame charts.
-/

open _root_.CobordismGeneral Canon.Bordism Filter HigherBord
open _root_.CobordismGeneral.Generation (Coord)
open scoped ContDiff Manifold Topology

namespace Published2.Links.CobordismGeneral

open FramedFunction

section Linear

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f : W → ℝ} {j : ℕ}

/-- The frames of a birth–death singularity in other linear coordinates. -/
theorem isFramedBirthDeathPoint_comp_iff [FiniteDimensional ℝ V] (e : V ≃L[ℝ] W)
    (hf : ContDiffAt ℝ ∞ f 0) (v : Fin (j + 1) → V) :
    IsFramedBirthDeathPoint 𝓘(ℝ, V) (f ∘ e) 0 v ↔
      IsFramedBirthDeathPoint 𝓘(ℝ, W) f 0 (e ∘ v) := by
  have h := isFramedBirthDeathPoint_coord_iff (φ := e.toDiffeomorph.toPartialDiffeomorph) (p := 0)
    (f := f ∘ e) (g := f) trivial (fun _ _ => rfl) (show ContDiffAt ℝ ∞ f (e 0) by rwa [map_zero]) v
  have h1 (u : V) : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) e.toDiffeomorph.toPartialDiffeomorph 0 u = e u :=
    DFunLike.congr_fun ((mfderiv_eq_fderiv (f := e)).trans e.fderiv) u
  let P (q : W) : Prop := IsFramedBirthDeathPoint 𝓘(ℝ, W) f q (e ∘ v)
  exact h.trans ((Iff.of_eq (congrArg _ (funext fun i => h1 (v i)))).trans
    (Iff.of_eq (congrArg P (map_zero e))))

/-- The frames of a non-degenerate critical point in other linear coordinates. -/
theorem isFramedMorsePoint_comp_iff [FiniteDimensional ℝ V] (e : V ≃L[ℝ] W)
    (hf : ContDiffAt ℝ ∞ f 0) (v : Fin j → V) :
    IsFramedMorsePoint 𝓘(ℝ, V) (f ∘ e) 0 v ↔ IsFramedMorsePoint 𝓘(ℝ, W) f 0 (e ∘ v) := by
  have h := isFramedMorsePoint_coord_iff (φ := e.toDiffeomorph.toPartialDiffeomorph) (p := 0)
    (f := f ∘ e) (g := f) trivial (fun _ _ => rfl) (show ContDiffAt ℝ ∞ f (e 0) by rwa [map_zero]) v
  have h1 (u : V) : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) e.toDiffeomorph.toPartialDiffeomorph 0 u = e u :=
    DFunLike.congr_fun ((mfderiv_eq_fderiv (f := e)).trans e.fderiv) u
  let P (q : W) : Prop := IsFramedMorsePoint 𝓘(ℝ, W) f q (e ∘ v)
  exact h.trans ((Iff.of_eq (congrArg _ (funext fun i => h1 (v i)))).trans
    (Iff.of_eq (congrArg P (map_zero e))))

end Linear

variable {n r : ℕ} {S : Set (Canon.Bordism.Ambient (n + 1))} {M : Set (Total r (n + 1) 0)}
  {x : Total r (n + 1) 0} {y : Canon.Bordism.Ambient (n + 1)}
  {b : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
  {c : Coord (n + 1) → Canon.Bordism.Ambient (n + 1)}

/-- A frame chart of a bordism in `ℝ^r × ℝ^(n+1)`, as a parametrisation. -/
noncomputable def toParametrization (r : ℕ) (c : Coord (n + 1) → Canon.Bordism.Ambient (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) → (Fin r → ℝ) × (Fin (n + 1) → ℝ) :=
  (fun ξ => projLinear (n + 1) r (c ξ)) ∘ EuclideanSpace.equiv (Fin (n + 1)) ℝ

/-- The differential of the parametrisation that belongs to a frame chart is the frame. -/
theorem fderiv_toParametrization (hc : IsFrameChart S y b c) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (toParametrization r c) 0 u =
      projLinear (n + 1) r (frameMap b (EuclideanSpace.equiv (Fin (n + 1)) ℝ u)) := by
  have h := HasFDerivAt.comp (g := fun ξ => projLinear (n + 1) r (c ξ))
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ((map_zero (EuclideanSpace.equiv (Fin (n + 1)) ℝ)).symm ▸
      hc.hasFDerivAt_projLinear r) (EuclideanSpace.equiv (Fin (n + 1)) ℝ).hasFDerivAt
  rw [toParametrization, h.fderiv]
  simp [frameMap_apply]

/-- The tangent vectors of a bordism in `ℝ^r × ℝ^(n+1)` lie in this space. -/
theorem inclLinear_projLinear_frameMap (hc : IsFrameChart S y b c)
    (hS : ∀ e ∈ S, ∃ y ∈ M, (extendZero r y.1, y.2.1) = e) (u : Coord (n + 1)) :
    inclLinear (n + 1) r (projLinear (n + 1) r (frameMap b u)) = frameMap b u := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases hj : j < r
  · simp [inclLinear, projLinear, hj]
  · have h (i) : (b i).1 j = 0 := by
      have h1 : (fun ξ => (c ξ).1 j) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [hc.eventually_mem] with ξ hξ
        obtain ⟨y, -, hy⟩ := hS _ hξ
        rw [← hy]
        exact dif_neg hj
      have h2 := hc.fderiv_fst j (Pi.single i 1)
      rw [h1.fderiv_eq, fderiv_const_apply] at h2
      simpa [Pi.single_apply] using h2.symm
    simp [inclLinear, hj, frameMap_apply, Prod.fst_sum, h]

/-- The frame of a bordism in `ℝ^r × ℝ^(n+1)` is independent there. -/
theorem injective_projLinear_frameMap (hc : IsFrameChart S y b c)
    (hS : ∀ e ∈ S, ∃ y ∈ M, (extendZero r y.1, y.2.1) = e) (hb : LinearIndependent ℝ b) :
    Function.Injective fun u => projLinear (n + 1) r (frameMap b u) := by
  refine Function.Injective.of_comp (f := inclLinear (n + 1) r) ?_
  simp only [Function.comp_def, inclLinear_projLinear_frameMap hc hS]
  refine (injective_iff_map_eq_zero (frameMap b)).2 fun u hu => ?_
  rw [frameMap_apply] at hu
  exact funext (Fintype.linearIndependent_iff.1 hb _ hu)

/-- A smooth frame chart is a parametrisation of the bordism. -/
theorem isParametrization_toParametrization
    (hc : IsFrameChart S (extendZero r x.1, x.2.1) b c)
    (hS : ∀ e ∈ S, ∃ y ∈ M, (extendZero r y.1, y.2.1) = e) (hb : LinearIndependent ℝ b)
    (hs : ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun η => projLinear (n + 1) r (c η)) ξ) :
    IsParametrization M x (toParametrization r c) := by
  set E := EuclideanSpace.equiv (Fin (n + 1)) ℝ
  have hp (y : Total r (n + 1) 0) : projLinear (n + 1) r (extendZero r y.1, y.2.1) = (y.1, y.2.1) :=
    Prod.ext (funext fun j => by simp [projLinear, extendZero]) rfl
  have h0 : Tendsto E (𝓝 0) (𝓝 0) := E.continuous.tendsto' _ _ (map_zero _)
  refine ⟨?_, ?_, fun u w huw => E.injective ?_, ?_⟩
  · filter_upwards [h0 hs] with y hy
    exact ContDiffAt.comp y hy E.contDiff.contDiffAt
  · simp only [toParametrization, Function.comp_apply, map_zero, hc.apply_zero, hp]
  · rw [fderiv_toParametrization hc, fderiv_toParametrization hc] at huw
    exact injective_projLinear_frameMap hc hS hb huw
  · filter_upwards [h0 hc.eventually_mem] with y hy
    obtain ⟨z, hz, hzy⟩ := hS _ hy
    have hzx : z.2.2 = x.2.2 := Subsingleton.elim _ _
    simp only [toParametrization, Function.comp_apply, ← hzx]
    rwa [← hzy, hp]

/-- **Typical framed functions in frame charts.** If the function is the last time, the conditions
at a point are those on the last time in a frame chart. -/
theorem isTypicalPoint_toParametrization_iff {k : ℤ} {f : Total r (n + 1) 0 → ℝ}
    {v : Total r (n + 1) 0 → ℕ → (Fin r → ℝ) × (Fin (n + 1) → ℝ)} (hc : IsFrameChart S y b c)
    (hp : IsParametrization M x (toParametrization r c))
    (hf : Set.EqOn f (fun y => y.2.1 (Fin.last n)) M) :
    IsTypicalPoint k M f v x (toParametrization r c) ↔ ∃ (j : ℕ) (u : Fin j → Coord (n + 1)),
      (∀ i : Fin j, v x i = projLinear (n + 1) r (frameMap b (u i))) ∧ (∀ i, j ≤ i → v x i = 0) ∧
        ((fderiv ℝ (fun ξ => (c ξ).2 (Fin.last n)) 0 ≠ 0 ∧ j = 0) ∨
          (IsFramedMorsePoint 𝓘(ℝ, Coord (n + 1)) (fun ξ => (c ξ).2 (Fin.last n)) 0 u ∧ j ≤ k) ∨
          ∃ w, IsFramedBirthDeathPoint 𝓘(ℝ, Coord (n + 1)) (fun ξ => (c ξ).2 (Fin.last n)) 0
            (Fin.snoc u w : Fin (j + 1) → Coord (n + 1)) ∧ j < k ∧
              Tendsto (fun y => ‖v y j‖⁻¹ • v y j) (𝓝[{y ∈ M | v y j ≠ 0}] x)
                (𝓝 (‖projLinear (n + 1) r (frameMap b w)‖⁻¹ •
                  projLinear (n + 1) r (frameMap b w)))) := by
  set E := EuclideanSpace.equiv (Fin (n + 1)) ℝ
  set T : Coord (n + 1) → ℝ := fun ξ => (c ξ).2 (Fin.last n)
  have hT : ContDiffAt ℝ ∞ T 0 := contDiffAt_pi.1 hc.contDiffAt_snd _
  have hTE : ContDiffAt ℝ ∞ (T ∘ E) 0 :=
    ContDiffAt.comp 0 (by rwa [map_zero]) E.contDiff.contDiffAt
  have he : inMember f x (toParametrization r c) =ᶠ[𝓝 0] T ∘ E := hp.inMember_eventuallyEq hf
  have hs := hTE.congr_of_eventuallyEq he
  refine exists_congr fun j => (E.surjective.comp_left.exists.trans (exists_congr fun u => ?_)).symm
  refine and_congr (forall_congr' fun i => ?_) (and_congr_right fun h0 => or_congr
    (and_congr_left' (not_congr ?_)) (or_congr (and_congr_left' ?_)
      (E.surjective.exists.trans (exists_congr fun w => and_congr ?_ ?_))))
  · rw [fderiv_toParametrization hc]
    rfl
  · rw [he.fderiv_eq, E.comp_right_fderiv, map_zero]
    exact ⟨fun h => by rw [h, ContinuousLinearMap.zero_comp], fun h => by
      ext u
      simpa using DFunLike.congr_fun h (E.symm u)⟩
  · exact (isFramedMorsePoint_comp_iff E hT u).symm.trans
      ⟨fun h => h.congr he.symm hTE, fun h => h.congr he hs⟩
  · exact (Iff.of_eq (congrArg _ (Fin.comp_snoc _ _ _).symm)).trans
      ((isFramedBirthDeathPoint_comp_iff E hT _).symm.trans
        ⟨fun h => h.congr he.symm hTE, fun h => h.congr he hs⟩)
  · rw [fderiv_toParametrization hc]

end Published2.Links.CobordismGeneral
