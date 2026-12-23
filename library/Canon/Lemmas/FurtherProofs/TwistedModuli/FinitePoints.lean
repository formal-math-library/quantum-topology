/-
The complex points of a finite birational morphism.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.DensePoints
import Canon.Lemmas.FurtherProofs.TwistedModuli.IrreducibleParts
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# The complex points of a finite birational morphism

Let `ν : X ⟶ S` be a finite morphism of complex schemes, `X` integral, such that the functions on
`X` are locally quotients of functions on `S`. If the complement of the zeros of a function on `S`
is connected near every complex point of the image, then `ν` is injective on complex points: the
values near `p` of a function on `X` that separates two points over `p` would be disconnected.

## Main results

* `TwistedModuli.dense_pointsIn`: the complex points of a Zariski open set are dense.
* `TwistedModuli.exists_map_eq`: complex points of the image are images of complex points.
* `TwistedModuli.injective_map_of_isPreconnected`: the map of complex points is injective.
-/

open CategoryTheory AlgebraicGeometry Set Filter Topology StatementNotions SchemePoints
open Scheme.ValuedPoints FurtherTheory.AnalyticPoints

noncomputable section

namespace TwistedModuli

variable {X S : Over (Spec (CommRingCat.of ℂ))}

/-- **The complex points of a Zariski open set are dense.** -/
theorem dense_pointsIn [LocallyOfFiniteType X.hom] [IsIntegral X.left] {V : X.left.Opens}
    (hV : (V : Set X.left).Nonempty) : Dense (pointsIn V) := fun p => by
  obtain ⟨W, hW, hp, -⟩ := exists_isAffineOpen_mem_and_subset (x := basePoint p) (U := ⊤) trivial
  obtain ⟨y, hyV, hyW⟩ := nonempty_preirreducible_inter V.2 W.2 hV ⟨_, hp⟩
  obtain ⟨g, hgV, hg⟩ := hW.exists_basicOpen_le (V := V) ⟨y, hyV⟩ hyW
  have : Nonempty W := ⟨⟨_, hp⟩⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [Scheme.basicOpen_zero] at hg
    exact hg
  have hpW : p ∈ pointsIn W := mem_pointsIn_iff.2 hp
  obtain ⟨n, π, hπ, hC⟩ := exists_presentation hW
  let _ := (constHom W).toAlgebra
  have : Algebra.FiniteType ℂ Γ(X.left, W) :=
    .of_surjective { π with commutes' := RingHom.congr_fun hC } hπ
  let e (q : Γ(X.left, W) →ₐ[ℂ] ℂ) : pointsIn W :=
    ⟨pointOfHom hW q.toRingHom (RingHom.ext q.commutes), pointOfHom_mem hW _ _⟩
  have he (q) (f : Γ(X.left, W)) : evalHom (e q).1 (e q).2 f = q f :=
    RingHom.congr_fun (evalHom_pointOfHom hW q.toRingHom (RingHom.ext q.commutes) _) f
  obtain ⟨F, hF, hFp⟩ := BundleQuotient.exists_ultrafilter_ne_zero
    ({ evalHom p hpW with commutes' := RingHom.congr_fun (evalHom_comp_constHom p hpW) } :
      Γ(X.left, W) →ₐ[ℂ] ℂ) hg0
  have h1 : Tendsto e F (𝓝 ⟨p, hpW⟩) := by
    refine (chart hW hπ hC).isInducing.tendsto_nhds_iff.2 (tendsto_subtype_rng.2
      (tendsto_pi_nhds.2 fun i => ?_))
    exact (hFp (π (MvPolynomial.X i))).congr fun q => (he q _).symm
  refine mem_closure_of_tendsto ((continuous_subtype_val.tendsto _).comp h1)
    (hF.mono fun q hq => pointsIn_mono hgV ((mem_pointsIn_basicOpen hW g _ (e q).2).2 ?_))
  rwa [he]

/-- **Complex points of the image are images of complex points.** -/
theorem exists_map_eq [LocallyOfFiniteType X.hom] [LocallyOfFiniteType S.hom] (ν : X ⟶ S)
    {p : analyticPoints S} (hp : basePoint p ∈ range ν.left) : ∃ x, map ν x = p := by
  have h (q : analyticPoints S) : toHom q (IsLocalRing.closedPoint ℂ) = basePoint q :=
    congrArg (toHom q) (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
  have hc : IsClosed {basePoint p} := h p ▸ (pointEquivClosedPoint S.hom ⟨toHom p, toHom_comp p⟩).2
  obtain ⟨x, hx⟩ := exists_basePoint_mem (X := X) (hc.preimage ν.left.continuous).isLocallyClosed hp
  exact ⟨x, toHom_injective (ext_of_apply_closedPoint_eq S.hom (toHom_comp _) (toHom_comp _)
    ((h _).trans (Eq.trans hx (h p).symm)))⟩

/-- A regular function is continuous at the points of its open set. -/
theorem continuousAt_evalOrZero {U : X.left.Opens} (f : Γ(X.left, U)) {p : analyticPoints X}
    (hp : p ∈ pointsIn U) : ContinuousAt (evalOrZero f) p := by
  have h : ContinuousOn (evalOrZero f) (pointsIn U) :=
    continuousOn_iff_continuous_domRestrict.2 ((continuous_evalHom f).congr fun q =>
      (evalOrZero_of_mem f q.2).symm)
  exact h.continuousAt ((isOpen_pointsIn U).mem_nhds hp)

/-- The value of a regular function at the image of a point. -/
theorem evalOrZero_map (ν : X ⟶ S) {x : analyticPoints X} {U : S.left.Opens}
    (hx : x ∈ pointsIn (ν.left ⁻¹ᵁ U)) (f : Γ(S.left, U)) :
    evalOrZero f (map ν x) = evalHom x hx (ν.left.app U f) :=
  (evalOrZero_of_mem f (map_mem_pointsIn.2 hx)).trans (evalHom_map ν x _ f)

/-- **The map of complex points of a finite birational morphism is injective** if the complements of
the zeros of functions are connected near every point. -/
theorem injective_map_of_isPreconnected [LocallyOfFiniteType X.hom] [LocallyOfFiniteType S.hom]
    [IsIntegral X.left] (ν : X ⟶ S) [IsFinite ν.left]
    (hν : ∀ {U : S.left.Opens}, IsAffineOpen U → ∀ x, ν.left x ∈ U →
      ∀ b : Γ(X.left, ν.left ⁻¹ᵁ U), ∃ a u : Γ(S.left, U), ν.left.app U u ≠ 0 ∧
        ν.left.app U u * b = ν.left.app U a)
    {M : Type*} [TopologicalSpace M] {Ψ : M → analyticPoints S} (hΨ : IsInducing Ψ)
    (hr : range (map ν) = range Ψ)
    (hc : ∀ (m : M) {U : S.left.Opens} (u : Γ(S.left, U)), IsAffineOpen U → Ψ m ∈ pointsIn U →
      ν.left.app U u ≠ 0 → ∀ N ∈ 𝓝 m, ∃ V ∈ 𝓝 m, V ⊆ N ∧
        IsPreconnected {y ∈ V | evalOrZero u (Ψ y) ≠ 0}) :
    Function.Injective (map ν) := by
  intro x₁ x₂ h
  by_contra hne
  obtain ⟨m, hm⟩ : map ν x₁ ∈ range Ψ := hr.le ⟨x₁, rfl⟩
  obtain ⟨U, hU, hpU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := basePoint (map ν x₁)) (U := ⊤) trivial
  have hW : IsAffineOpen (ν.left ⁻¹ᵁ U) := hU.preimage ν.left
  have h₁ : x₁ ∈ pointsIn (ν.left ⁻¹ᵁ U) := map_mem_pointsIn.1 (mem_pointsIn_iff.2 hpU)
  have h₂ : x₂ ∈ pointsIn (ν.left ⁻¹ᵁ U) := map_mem_pointsIn.1 (h ▸ mem_pointsIn_iff.2 hpU)
  have hmU : Ψ m ∈ pointsIn U := hm ▸ mem_pointsIn_iff.2 hpU
  -- a function with different values
  obtain ⟨b, hb⟩ : ∃ b, evalHom x₁ h₁ b ≠ evalHom x₂ h₂ b := by
    by_contra! hb
    refine hne (toHom_injective ((eq_specMap_evalHom hW x₁ h₁).symm.trans ?_))
    rw [RingHom.ext hb]
    exact eq_specMap_evalHom hW x₂ h₂
  obtain ⟨a, u, hu, hua⟩ := hν hU (basePoint x₁) hpU b
  obtain ⟨P, hP, hPb⟩ := ν.left.isIntegral_app U hU b
  let p (y : M) (w : ℂ) : ℂ :=
    ∑ i ∈ Finset.range (P.natDegree + 1), evalOrZero (P.coeff i) (Ψ y) * w ^ i
  have hpx {x : analyticPoints X} (hx : x ∈ pointsIn (ν.left ⁻¹ᵁ U)) {y : M} (hy : Ψ y = map ν x) :
      p y (evalHom x hx b) = 0 := by
    have h1 := congrArg (evalHom x hx) hPb
    rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hy, evalOrZero_map ν hx]
  obtain ⟨ε, hε, hε', hεp⟩ : ∃ ε, 0 < ε ∧ ε < ‖evalHom x₂ h₂ b - evalHom x₁ h₁ b‖ ∧
      ∀ w ∈ Metric.sphere (evalHom x₁ h₁ b) ε, p m w ≠ 0 := by
    classical
    let Q := P.map (evalHom (Ψ m) hmU)
    have hQ (w : ℂ) : p m w = Q.eval w := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by rw [evalOrZero_of_mem _ hmU]
    obtain ⟨ε, hε, hεQ⟩ :=
      (Ioo_infinite (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hb)))).exists_notMem_finset
        (Q.roots.toFinset.image fun w => dist w (evalHom x₁ h₁ b))
    refine ⟨ε, hε.1, hε.2, fun w hw h0 => hεQ (Finset.mem_image.2 ⟨w, ?_, hw⟩)⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP.map _).ne_zero, Polynomial.IsRoot, ← hQ]
    exact h0
  have hN : ∀ᶠ y in 𝓝 m, Ψ y ∈ pointsIn U ∧
      ∀ w ∈ Metric.sphere (evalHom x₁ h₁ b) ε, p y w ≠ 0 := by
    refine (hΨ.continuous.continuousAt.eventually_mem ((isOpen_pointsIn U).mem_nhds hmU)).and
      ((isCompact_sphere _ ε).eventually_forall_of_forall_eventually fun w hw => ?_)
    have h1 : ContinuousAt (fun q : M × ℂ => p q.1 q.2) (m, w) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      have h2 : ContinuousAt (fun y => evalOrZero (P.coeff i) (Ψ y)) m :=
        (continuousAt_evalOrZero _ hmU).comp hΨ.continuous.continuousAt
      exact (h2.comp (f := Prod.fst) (x := (m, w)) continuousAt_fst).mul (continuousAt_snd.pow i)
    exact h1.eventually_ne (hεp w hw)
  obtain ⟨V, hV, hVN, hVc⟩ := hc m u hU hmU hu _ hN
  let β (y : M) : ℂ := evalOrZero a (Ψ y) / evalOrZero u (Ψ y)
  have hβ : ContinuousOn β {y ∈ V | evalOrZero u (Ψ y) ≠ 0} := fun y hy =>
    (((continuousAt_evalOrZero a (hVN hy.1).1).comp hΨ.continuous.continuousAt).div
      ((continuousAt_evalOrZero u (hVN hy.1).1).comp hΨ.continuous.continuousAt)
        hy.2).continuousWithinAt
  have hβx {x : analyticPoints X} (hx : x ∈ pointsIn (ν.left ⁻¹ᵁ U)) {y : M} (hy : Ψ y = map ν x)
      (hyu : evalOrZero u (Ψ y) ≠ 0) : β y = evalHom x hx b := by
    have h1 := congrArg (evalHom x hx) hua
    rw [map_mul, ← evalOrZero_map ν hx, ← evalOrZero_map ν hx, ← hy] at h1
    exact (div_eq_iff hyu).2 (h1.symm.trans (mul_comm _ _))
  have key {x : analyticPoints X} (hx : x ∈ pointsIn (ν.left ⁻¹ᵁ U)) (hxm : Ψ m = map ν x)
      {O : Set ℂ} (hO : IsOpen O) (hxO : evalHom x hx b ∈ O) :
      ∃ y ∈ {y ∈ V | evalOrZero u (Ψ y) ≠ 0}, β y ∈ O := by
    obtain ⟨N, hN, hNV⟩ := (hΨ.nhds_eq_comap m).ge hV
    have h1 : (X.left.basicOpen (ν.left.app U u) : Set X.left).Nonempty :=
      nonempty_iff_ne_empty.2 fun h0 => hu ((basicOpen_eq_bot_iff _).1
        (TopologicalSpace.Opens.ext h0))
    have h2 : {x' | ∃ h : x' ∈ pointsIn (ν.left ⁻¹ᵁ U), evalHom x' h b ∈ O} ∩ map ν ⁻¹' N ∈ 𝓝 x :=
      inter_mem ((isOpen_setOf_evalHom b hO).mem_nhds ⟨hx, hxO⟩)
        ((continuous_map ν).continuousAt.preimage_mem_nhds (hxm ▸ hN))
    obtain ⟨x', ⟨⟨hx', hx'O⟩, hx'N⟩, hx'u⟩ := mem_closure_iff_nhds.1 (dense_pointsIn h1 x) _ h2
    obtain ⟨y, hy⟩ : map ν x' ∈ range Ψ := hr.le ⟨x', rfl⟩
    have h3 := (mem_pointsIn_basicOpen hW _ x' hx').1 hx'u
    rw [← evalOrZero_map ν hx', ← hy] at h3
    exact ⟨y, ⟨hNV (mem_preimage.2 (hy ▸ hx'N)), h3⟩, (hβx hx' hy h3).symm ▸ hx'O⟩
  obtain ⟨y₁, hy₁, hy₁'⟩ := key h₁ hm (O := Metric.ball (evalHom x₁ h₁ b) ε) Metric.isOpen_ball
    (Metric.mem_ball_self hε)
  obtain ⟨y₂, hy₂, hy₂'⟩ := key h₂ (hm.trans h) (O := (Metric.closedBall (evalHom x₁ h₁ b) ε)ᶜ)
    Metric.isClosed_closedBall.isOpen_compl (by
      rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]
      exact hε')
  obtain ⟨y, hy, hy'⟩ := hVc.intermediate_value hy₁ hy₂
    (f := fun y => dist (β y) (evalHom x₁ h₁ b))
    (continuous_dist.comp_continuousOn (hβ.prodMk continuousOn_const))
    ⟨(Metric.mem_ball.1 hy₁').le, (not_le.1 fun h => hy₂' (Metric.mem_closedBall.2 h)).le⟩
  obtain ⟨x, hx⟩ : Ψ y ∈ range (map ν) := hr.ge ⟨y, rfl⟩
  have hxU : x ∈ pointsIn (ν.left ⁻¹ᵁ U) := map_mem_pointsIn.1 (hx ▸ (hVN hy.1).1)
  refine (hVN hy.1).2 (β y) hy' ?_
  rw [hβx hxU hx.symm hy.2]
  exact hpx hxU hx.symm

end TwistedModuli
