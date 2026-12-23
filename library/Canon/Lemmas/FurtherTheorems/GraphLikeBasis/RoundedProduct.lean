/-
The inside of a product of a surface and an interval with its edges rounded.
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.OpenImageInterior
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SuperlevelPush
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Virtual.ThickenedBoundary
import Canon.Skein.Algebra

/-!
# The inside of a rounded product

Let `ρ` be a function on a surface `F` with compact superlevel sets and no critical point where
`ρ ≤ 0`.  The product `{(x, t) | t² ≤ ρ x}` of the surface `ρ ≥ 0` and an interval, with its edges
rounded, has an inside isotopic to the whole of `F × ℝ`.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_push_onto_rounded`: the isotopy.
* `FurtherTheorems.GraphLikeBasis.isInteriorPoint_iff_sq_lt`: the interior points of a 3-manifold
  embedded as a rounded product.
* `FurtherTheorems.GraphLikeBasis.exists_innerMap`: the inside of such a manifold as `F × ℝ`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- For a family of maps `f t` which is jointly `C¹`, preserving orientation at a fixed point `x₀`
is an open condition on the parameter `t`. -/
private theorem Orientation.PreservesAt.eventually_of_param [FiniteDimensional ℝ E]
    {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (h : o.PreservesAt o' (f t₀) x₀) : ∀ᶠ t in 𝓝 t₀, o.PreservesAt o' (f t) x₀ := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  have h3 : ∀ᶠ t in 𝓝 t₀, CarriesOrientation (E := E) (E' := E') (o.toFun x₀)
      (o'.toFun (f t₀ x₀)) (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t) := by
    refine hD.eventually ?_
    rw [hD₀]
    exact CarriesOrientation.eventually h
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t ((LinearEquiv.refl ℝ E) v) =
      B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [LinearEquiv.refl_apply, h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'
    (by rw [_root_.Orientation.map_refl]; rfl) hB'o ht3 hDx

/-- Preserving orientation at a point depends on the map near the point only. -/
private theorem Orientation.PreservesAt.congr_near {o : Orientation I M}
    {o' : Orientation I' M'} {f g : M → M'} {x : M} (h : o.PreservesAt o' f x)
    (he : g =ᶠ[𝓝 x] f) : o.PreservesAt o' g x := by
  have h1 : ∀ y : M', y = f x → CarriesOrientation (E := E) (E' := E') (o.toFun x)
      (o'.toFun y) (mfderiv I I' f x) := by
    rintro _ rfl
    exact h
  have h2 := he.mfderiv_eq (I := I) (I' := I')
  have h3 := congrArg (fun L : E →L[ℝ] E' => CarriesOrientation (E := E) (E' := E') (o.toFun x)
    (o'.toFun (g x)) L) h2
  exact h3.mpr (h1 _ he.eq_of_nhds)

end Manifold

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {ρ : F → ℝ}

/-- The function `ρ - t²` is smooth. -/
theorem contMDiff_sub_sq (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun q : F × ℝ => ρ q.1 - q.2 ^ 2 :=
  (hρ.comp contMDiff_fst).sub ((contDiff_id.pow 2).contMDiff.comp contMDiff_snd)

/-- The function `ρ - t²` has no critical point where it is not positive. -/
theorem mfderiv_sub_sq_ne_zero (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) (q : F × ℝ) (hq : ρ q.1 - q.2 ^ 2 ≤ 0) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : F × ℝ => ρ q.1 - q.2 ^ 2) q ≠ 0 := by
  have h1 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : F × ℝ => ρ q.1) q _ :=
    HasMFDerivAt.comp q ((hρ.mdifferentiable (by simp) q.1).hasMFDerivAt) (hasMFDerivAt_fst q)
  have h2 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : F × ℝ => q.2 ^ 2) q _ :=
    HasMFDerivAt.comp q ((hasDerivAt_pow 2 q.2).hasFDerivAt.hasMFDerivAt) (hasMFDerivAt_snd q)
  intro h
  have h3 : ∀ w : EuclideanSpace ℝ (Fin 2) × ℝ,
      (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ q.1 w.1) = w.2 * (2 * q.2) := fun w => by
    have h4 := DFunLike.congr_fun ((h1.sub h2).mfderiv.symm.trans h) w
    refine (sub_eq_zero.1 (h4 : _ - _ = (0 : ℝ))).trans ?_
    show w.2 * (((2 : ℕ) : ℝ) * q.2 ^ (2 - 1)) = w.2 * (2 * q.2)
    norm_num
  rcases eq_or_ne q.2 0 with h5 | h5
  · exact h0 q.1 (by simpa [h5] using hq) (ContinuousLinearMap.ext fun v =>
      (h3 (v, 0)).trans (zero_mul _))
  · have h6 := (h3 (0, 1)).symm.trans (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ q.1))
    rw [one_mul] at h6
    exact h5 ((mul_eq_zero.1 (h6 : 2 * q.2 = (0 : ℝ))).resolve_left two_ne_zero)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The superlevel sets of `ρ - t²` are compact. -/
theorem isCompact_le_sub_sq (hρ : Continuous ρ) (hc : ∀ c, IsCompact {x | c ≤ ρ x}) (c : ℝ) :
    IsCompact {q : F × ℝ | c ≤ ρ q.1 - q.2 ^ 2} := by
  obtain ⟨R, hR⟩ := ((hc c).image hρ).isBounded.bddAbove
  refine ((hc c).prod (isCompact_Icc (a := -√(R - c)) (b := √(R - c)))).of_isClosed_subset
    (isClosed_le continuous_const ((hρ.comp continuous_fst).sub (continuous_snd.pow 2)))
    fun q hq => ?_
  have h1 : c ≤ ρ q.1 := by
    have : c ≤ ρ q.1 - q.2 ^ 2 := hq
    nlinarith [sq_nonneg q.2]
  have h2 : q.2 ^ 2 ≤ R - c := by
    have h3 : c ≤ ρ q.1 - q.2 ^ 2 := hq
    have h4 : ρ q.1 ≤ R := hR ⟨q.1, h1, rfl⟩
    linarith
  exact ⟨h1, abs_le.1 (Real.abs_le_sqrt h2)⟩

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- **The thickened surface is isotopic to the inside of the rounded product.** -/
theorem exists_push_onto_rounded (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hc : ∀ c, IsCompact {x | c ≤ ρ x})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    ∃ Θ : ℝ → F × ℝ → F × ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × F × ℝ => Θ p.1 p.2) ∧
      (∀ q, Θ 0 q = q) ∧
      (∀ u q, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Θ u) q)) ∧
      (∀ u, Injective (Θ u)) ∧ range (Θ 1) = {q | q.2 ^ 2 < ρ q.1} := by
  have key := @Manifold.exists_push_onto_pos (EuclideanSpace ℝ (Fin 2) × ℝ) _ _ _ (F × ℝ) _
    (inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (F × ℝ)))
  rw [modelWithCornersSelf_prod] at key
  obtain ⟨Θ, h1, h2, h3, h4, h5⟩ := @key
    (inferInstanceAs (IsManifold ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (F × ℝ))) _ inferInstance
    (contMDiff_sub_sq hρ) (isCompact_le_sub_sq hρ.continuous hc) (mfderiv_sub_sq_ne_zero hρ h0)
  exact ⟨Θ, h1, h2, h3, h4, h5.trans (Set.ext fun q => (sub_pos : 0 < ρ q.1 - q.2 ^ 2 ↔ _))⟩

/-- A family of local diffeomorphisms that starts at the identity preserves orientation. -/
private theorem preservesAt_of_isotopy {o : Manifold.Orientation (𝓡 2) F}
    {Θ : ℝ → F × ℝ → F × ℝ}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × F × ℝ => Θ p.1 p.2))
    (hΘ0 : ∀ q, Θ 0 q = q)
    (hΘb : ∀ u q, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Θ u) q))
    (q : F × ℝ) (u : ℝ) :
    (Skein.thickenedOrientation o).PreservesAt (Skein.thickenedOrientation o) (Θ u) q := by
  have hΘu : ∀ u, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (Θ u) := fun u =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  have hev : ∀ t, (Skein.thickenedOrientation o).PreservesAt (Skein.thickenedOrientation o)
      (Θ t) q → ∀ᶠ s in 𝓝 t,
        (Skein.thickenedOrientation o).PreservesAt (Skein.thickenedOrientation o) (Θ s) q :=
    fun t ht => Manifold.Orientation.PreservesAt.eventually_of_param (f := Θ)
      (hΘ.of_le (by simp)).contMDiffAt ht
  have hopen : IsOpen {t | (Skein.thickenedOrientation o).PreservesAt
      (Skein.thickenedOrientation o) (Θ t) q} :=
    isOpen_iff_mem_nhds.2 fun t ht => hev t ht
  have hclosed : IsClosed {t | (Skein.thickenedOrientation o).PreservesAt
      (Skein.thickenedOrientation o) (Θ t) q} := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have hloc : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (Θ t) q :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hΘu t y)
        (hΘb t q)
    -- a local inverse
    obtain ⟨ψ, hψ, hr, hl⟩ : ∃ ψ : F × ℝ → F × ℝ,
        ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ ψ (Θ t q) ∧
        (∀ᶠ y in 𝓝 (Θ t q), Θ t (ψ y) = y) ∧ ∀ᶠ y in 𝓝 q, ψ (Θ t y) = y := by
      obtain ⟨Φ, hq, he⟩ := hloc
      have hp : Θ t q ∈ Φ.target := by
        rw [he hq]
        exact Φ.toPartialEquiv.map_source hq
      exact ⟨Φ.toPartialEquiv.symm,
        Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hp),
        Filter.eventually_of_mem (Φ.open_target.mem_nhds hp) fun y hy =>
          (he (Φ.toPartialEquiv.map_target hy)).trans (Φ.toPartialEquiv.right_inv hy),
        Filter.eventually_of_mem (Φ.open_source.mem_nhds hq) fun y hy =>
          (congrArg Φ.toPartialEquiv.symm (he hy)).trans (Φ.toPartialEquiv.left_inv hy)⟩
    have hin : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ∞
        (fun r : ℝ × F × ℝ => (r.1, ψ r.2)) (t, Θ t q) :=
      contMDiffAt_fst.prodMk
        (ContMDiffAt.comp (g := ψ) (f := Prod.snd) (t, Θ t q) hψ contMDiffAt_snd)
    have h1 := hΘ.contMDiffAt.comp (t, Θ t q) hin
    have h2 : (Skein.thickenedOrientation o).PreservesAt (Skein.thickenedOrientation o)
        (Θ t ∘ ψ) (Θ t q) :=
      Manifold.Orientation.PreservesAt.congr_near
        (Manifold.Orientation.preservesAt_id _ (Θ t q)) hr
    have h3 : ∀ᶠ s in 𝓝 t, (Skein.thickenedOrientation o).PreservesAt
        (Skein.thickenedOrientation o) (Θ s ∘ ψ) (Θ t q) :=
      Manifold.Orientation.PreservesAt.eventually_of_param (f := fun s => Θ s ∘ ψ)
        (h1.of_le (by simp)) h2
    obtain ⟨s, hs, hs3⟩ := ((mem_closure_iff_frequently.1 ht).and_eventually h3).exists
    have hcomp : (Θ s ∘ ψ) ∘ Θ t =ᶠ[𝓝 q] Θ s := hl.mono fun y hy => congrArg (Θ s) hy
    have h4 : (Skein.thickenedOrientation o).PreservesAt (Skein.thickenedOrientation o)
        ((Θ s ∘ ψ) ∘ Θ t) q :=
      Manifold.Orientation.PreservesAt.congr_near hs hcomp
    exact hs3.of_comp_left h4
      (((hΘu s).contMDiffAt.comp (Θ t q) hψ).mdifferentiableAt (by simp))
      ((hΘu t).mdifferentiable (by simp) _)
  have hne : {t | (Skein.thickenedOrientation o).PreservesAt
      (Skein.thickenedOrientation o) (Θ t) q}.Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_setOf_eq, show Θ 0 = id from funext hΘ0]
    exact Manifold.Orientation.preservesAt_id _ q
  exact (IsClopen.eq_univ ⟨hclosed, hopen⟩ hne).superset (mem_univ u)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [CompactSpace X] {κ : X → F × ℝ}

omit [IsManifold (𝓡 2) ∞ F] in
/-- The interior points of a manifold embedded as a rounded product. -/
theorem isInteriorPoint_iff_sq_lt (hκ : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ)
    (hinj : Injective κ)
    (hbij : ∀ y, Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y))
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) (y : X) :
    (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1 := by
  have hle : ∀ y, (κ y).2 ^ 2 ≤ ρ (κ y).1 := fun y => hr.subset (mem_range_self y)
  constructor
  · intro hy
    refine lt_of_le_of_ne (hle y) fun h => ?_
    have h1 : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
        (fun q : F × ℝ => ρ q.1 - q.2 ^ 2) (κ y) :=
      (contMDiff_sub_sq hρ).mdifferentiable (by simp) _
    have h2 : MDifferentiableAt (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y :=
      hκ.mdifferentiable (by simp) _
    have h3 := Manifold.HalfSpace.mfderiv_eq_zero_of_isLocalExtr hy (h1.comp y h2)
      (Or.inl (Filter.Eventually.of_forall fun z => by
        simp only [comp_apply, ← h, sub_self]
        exact sub_nonneg.2 (hle z)))
    refine mfderiv_sub_sq_ne_zero hρ h0 (κ y) (by rw [← h, sub_self])
      (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := (hbij y).2 v
    have h4 := DFunLike.congr_fun ((mfderiv_comp y h1 h2).symm.trans h3) w
    exact h4
  · intro hy
    have hemb := (hκ.continuous.isClosedEmbedding hinj).isEmbedding
    refine Manifold.isInteriorPoint_of_nhds_le_map ((hκ y).of_le (by simp)) (hbij y) ?_
    refine (hemb.isInducing.map_nhds_of_mem y (Filter.mem_of_superset
      ((isOpen_lt (continuous_snd.pow 2) (hρ.continuous.comp continuous_fst)).mem_nhds hy)
      fun q hq => hr.superset (show q.2 ^ 2 ≤ ρ q.1 from le_of_lt hq))).ge

variable [IsManifold (𝓡∂ (2 + 1)) ∞ X]

/-- **The inside of a manifold embedded as a rounded product is the thickened surface**, and the
embedding is isotopic to the identity there. -/
theorem exists_innerMap {o : Manifold.Orientation (𝓡 2) F}
    {oX : Manifold.Orientation (𝓡∂ (2 + 1)) X}
    (hκ : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ) (hinj : Injective κ)
    (hκo : oX.Preserves (Skein.thickenedOrientation o) κ)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hc : ∀ c, IsCompact {x | c ≤ ρ x})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    ∃ (ι : F × ℝ → X) (Θ : ℝ → F × ℝ → F × ℝ),
      (IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι ∧ Injective ι ∧
        (Skein.thickenedOrientation o).Preserves oX ι ∧
        range ι = ((𝓡∂ (2 + 1)).boundary X)ᶜ) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × F × ℝ => Θ p.1 p.2) ∧
      (∀ q, Θ 0 q = q) ∧
      (∀ u q, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Θ u) q)) ∧
      (∀ u, Injective (Θ u)) ∧ ∀ q, κ (ι q) = Θ 1 q := by
  obtain ⟨Θ, hΘ, hΘ0, hΘb, hΘi, hΘr⟩ := exists_push_onto_rounded hρ hc h0
  have hbij : ∀ y, Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y) := fun y => by
    obtain ⟨A, hA, -⟩ := hκo y
    rw [show (⇑(mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y)) = A from
      funext fun v => (hA v).symm]
    exact A.bijective
  have hint := isInteriorPoint_iff_sq_lt hκ hinj hbij hρ hr h0
  have hlt : ∀ q, (Θ 1 q).2 ^ 2 < ρ (Θ 1 q).1 := fun q => hΘr.subset (mem_range_self q)
  have hex : ∀ q, ∃ y, κ y = Θ 1 q := fun q =>
    hr.superset (show (Θ 1 q).2 ^ 2 ≤ ρ (Θ 1 q).1 from (hlt q).le)
  choose ι hι using hex
  have hιint : ∀ q, (𝓡∂ (2 + 1)).IsInteriorPoint (ι q) := fun q => (hint _).2 (by
    rw [hι]
    exact hlt q)
  have hΘu : ∀ u, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (Θ u) := fun u =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  have hcomp : κ ∘ ι = Θ 1 := funext hι
  have hld : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι := fun q => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_left hinj
      ((hκo (ι q)).isLocalDiffeomorphAt (hιint q) (Filter.Eventually.of_forall fun y => hκ y)) ?_
    rw [hcomp]
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hΘu 1 y)
      (hΘb 1 q)
  refine ⟨ι, Θ, ⟨hld, fun q q' h => hΘi 1 (by rw [← hι, ← hι, h]), fun q => ?_, ?_⟩, hΘ, hΘ0, hΘb,
    hΘi, hι⟩
  · refine (hκo (ι q)).of_comp_left ?_ (hκ.mdifferentiable (by simp) _)
      ((hld q).contMDiffAt.mdifferentiableAt (by simp))
    rw [hcomp]
    exact preservesAt_of_isotopy hΘ hΘ0 hΘb q 1
  · ext y
    rw [mem_compl_iff, ← ModelWithCorners.compl_interior, notMem_compl_iff]
    constructor
    · rintro ⟨q, rfl⟩
      exact hιint q
    · intro hy
      obtain ⟨q, hq⟩ := hΘr.superset (show (κ y).2 ^ 2 < ρ (κ y).1 from (hint y).1 hy)
      exact ⟨q, hinj (by rw [hι, hq])⟩

end FurtherTheorems.GraphLikeBasis
