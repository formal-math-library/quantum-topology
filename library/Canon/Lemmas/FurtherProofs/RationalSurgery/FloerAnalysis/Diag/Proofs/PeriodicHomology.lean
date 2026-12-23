/-
Periodic domains against the homology of the manifold and of a knot.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.PeriodicExtension
import Canon.Lemmas.FurtherProofs.RationalSurgery.Topology.BruschlinskySurgery
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.KnotDiagram
import Canon.Manifold3.RationalHomologySphere

/-!
# Periodic domains and first homology

For a diagram with one basepoint a periodic domain gives a map of the manifold to the circle
(`FloerAnalysis.Diag.exists_circleMap_manifold`).  When all such maps have logarithms, the domain
is constant, so it is zero as soon as it vanishes at the basepoint.  For a diagram of a
null-homologous knot the map has a logarithm on the knot, and the discs of the two arcs show that
the domain takes the same value at the two basepoints.  This is the map from periodic domains to
the second homology in Ozsváth–Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Proposition 2.15, in the dual language of maps to the circle.

## Main results

* `FloerAnalysis.Diag.isNull_of_finite_abelianization`,
  `FloerAnalysis.Diag.isNull_of_isRationalHomologySphere`: maps to the circle have logarithms.
* `FloerAnalysis.Diag.eq_zero_of_forall_isNull`,
  `FloerAnalysis.Diag.isAdmissibleDiagram_of_forall_isNull`: periodic domains are then zero.
* `FloerAnalysis.Diag.eq_at_basepoints_of_isNullHomologous`,
  `FloerAnalysis.Diag.isAdmissibleDiagram_of_isNullHomologous`: null-homologous knots.
-/

open Set Function Topology Metric
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Diag

open _root_.Bruschlinsky FurtherProofs.RationalSurgery.Bruschlinsky

/-! ### Spaces with finite first homology -/

/-- On a path connected, locally path connected space whose abelianised fundamental group is
finite every map to the circle has a logarithm. -/
theorem isNull_of_finite_abelianization {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] (x : M) [Finite (Abelianization (FundamentalGroup M x))]
    (u : C(M, Circle)) : IsNull u := by
  refine isNull_of_loopDegree_eq_one x (MonoidHom.ext fun γ => Multiplicative.toAdd.injective ?_)
  have ha : IsOfFinAddOrder (loopDegreeAb x u (Additive.ofMul (Abelianization.of γ))) :=
    (loopDegreeAb x u).isOfFinAddOrder
      (isOfFinAddOrder_ofMul_iff.2 (isOfFinOrder_of_finite _))
  rw [loopDegreeAb_of] at ha
  simpa using (isOfFinAddOrder_iff_eq_zero _).1 ha

/-- Every map of a rational homology sphere to the circle has a logarithm. -/
theorem isNull_of_isRationalHomologySphere {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [LocallyPathConnectedSpace M]
    (h : Manifold3.IsRationalHomologySphere I M) (u : C(M, Circle)) : IsNull u := by
  obtain ⟨-, -, -, -, hc, hfin⟩ := h
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 hc
  obtain ⟨x⟩ := hc.toNonempty
  have : Finite (Additive (Abelianization (FundamentalGroup M x))) :=
    Finite.of_equiv _ (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift ℤ))
      ULift.moduleEquiv x).symm.toEquiv
  have : Finite (Abelianization (FundamentalGroup M x)) :=
    Finite.of_equiv _ Additive.toMul
  exact isNull_of_finite_abelianization x u

/-! ### Diagrams on a manifold whose maps to the circle have logarithms -/

variable {M : Type*} [TopologicalSpace M]

/-- If every map of the manifold to the circle has a logarithm, a periodic domain of a diagram
with one basepoint that vanishes there is zero. -/
theorem eq_zero_of_forall_isNull [T2Space M] (hM : ∀ u : C(M, Circle), IsNull u) {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin (g + 1 - 1) → Circle → M} {w : Fin 1 → M}
    (h : Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) {b : Set M} (hb : w 0 ∈ b)
    {φ : M → ℤ} (hφ : Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α)
      (Manifold3.circleSet β) b φ) :
    ∀ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), φ y = 0 := by
  obtain ⟨N, Θ, F, G, hN, hF, hG, hΘF, hΘG, hFG⟩ := exists_circleMap_manifold h hφ
  obtain ⟨L, hL⟩ := hM Θ
  have hconn : ∀ {C : Set M}, IsConnected ((H₁ ∩ H₂) \ C) →
      IsPreconnected {x : ↥(H₁ ∩ H₂) | (x : M) ∉ C} := fun {C} hC => by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert hC.isPreconnected using 1
    ext y
    constructor
    · rintro ⟨⟨y, hy⟩, hyC, rfl⟩
      exact ⟨hy, hyC⟩
    · exact fun ⟨hy, hyC⟩ => ⟨⟨y, hy⟩, hyC, rfl⟩
  obtain ⟨a, -, ha⟩ := exists_sub_eq_of_isPreconnected (hconn h.isHeegaardDiagram.lower_connected)
    (F := fun x => 2 * π * (N * F x)) (G := fun x => L x) (by fun_prop) (by fun_prop)
    fun x hx => by rw [← hΘF x hx, ← hL]
  obtain ⟨c, -, hc⟩ := exists_sub_eq_of_isPreconnected (hconn h.isHeegaardDiagram.upper_connected)
    (F := fun x => 2 * π * (N * G x)) (G := fun x => L x) (by fun_prop) (by fun_prop)
    fun x hx => by rw [← hΘG x hx, ← hL]
  have hconst : ∀ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β),
      2 * π * (N * (φ y : ℝ)) = a - c := fun y hy => by
    rw [← hFG ⟨y, hy.1⟩ hy.2, ← ha ⟨y, hy.1⟩ fun h' => hy.2 (Or.inl h'),
      ← hc ⟨y, hy.1⟩ fun h' => hy.2 (Or.inr h')]
    ring
  intro y hy
  have h0 := hconst _ (h.basepoint_mem 0)
  rw [hφ.2.1 _ hb, Int.cast_zero, mul_zero, mul_zero] at h0
  have hy0 := hconst y hy
  rw [← h0] at hy0
  simpa [Real.pi_ne_zero, hN] using hy0

/-- If every map of the manifold to the circle has a logarithm, every diagram with one basepoint
is admissible. -/
theorem isAdmissibleDiagram_of_forall_isNull [T2Space M] (hM : ∀ u : C(M, Circle), IsNull u)
    {g : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + 1 - 1) → Circle → M} {w : Fin 1 → M}
    (h : Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) {b : Set M} (hb : w 0 ∈ b) :
    Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β b :=
  fun _ hφ _ => eq_zero_of_forall_isNull hM h hb hφ

/-! ### Null-homologous knots -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- A map to the circle has a logarithm on a null-homologous knot. -/
theorem exists_log_on_carrier [T2Space M] {K : Knot.Link I M 1} (hK : K.IsNullHomologous)
    (Θ : C(M, Circle)) :
    ∃ L : C(↥K.carrier, ℝ), ∀ x : K.carrier, Θ x = Circle.exp (L x) := by
  let k : C(ℝ, M) := ⟨K 0, (K.contMDiff 0).continuous⟩
  obtain ⟨F, hF⟩ := isNull_of_contractibleSpace (Θ.comp k)
  have hdeg : loopDegree (K 0 0) Θ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K.loop)) =
        Multiplicative.ofAdd 0 := by
    rw [← Abelianization.lift_apply_of (loopDegree (K 0 0) Θ), show Abelianization.of _ = 1 from hK,
      map_one]
    rfl
  have h2π : F (2 * π) = F 0 := by
    have h := (Circle.fundamentalGroupEquiv_apply_eq_iff (K.loop.map Θ.continuous)
      ⟨fun t => F (2 * π * t), by fun_prop⟩ (fun t => (hF _).symm) 0).1 hdeg
    simpa using h
  have hper : Function.Periodic F (2 * π) := by
    have hd : ∀ t, Circle.exp (F (t + 2 * π)) = Circle.exp (F t) := fun t => by
      rw [← hF, ← hF]
      exact congrArg Θ (K.periodic 0 t)
    obtain ⟨c, -, hc⟩ := exists_sub_eq_of_isPreconnected (S := (univ : Set ℝ))
      isPreconnected_univ (F := fun t => F (t + 2 * π)) (G := F) (by fun_prop) (by fun_prop)
      fun t _ => hd t
    intro t
    have h0 := hc 0 (mem_univ _)
    have ht := hc t (mem_univ _)
    rw [zero_add, h2π, sub_self] at h0
    rw [← h0] at ht
    exact sub_eq_zero.1 ht
  have hq : IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
  have hfk : FactorsThrough k Circle.exp := fun s t hst => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hst
    show K 0 s = K 0 t
    rw [hm]
    exact (show Function.Periodic (K 0) (2 * π) from K.periodic 0).int_mul m t
  have hfF : FactorsThrough F Circle.exp := fun s t hst => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hst
    rw [hm]
    exact hper.int_mul m t
  let κ : C(Circle, M) := hq.lift k hfk
  have hκ : ∀ t, κ (Circle.exp t) = K 0 t := fun t =>
    DFunLike.congr_fun (hq.lift_comp k hfk) t
  let F' : C(Circle, ℝ) := hq.lift F hfF
  have hF' : ∀ t, F' (Circle.exp t) = F t := fun t =>
    DFunLike.congr_fun (hq.lift_comp F hfF) t
  have hinj : Injective κ := fun u v huv => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    rw [hκ, hκ] at huv
    obtain ⟨-, m, hm⟩ := K.injective huv
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  have hr : range κ = K.carrier := by
    rw [Knot.Link.carrier, show (⋃ i, range (K i)) = range (K 0) from
      ext fun x => by simp [Fin.exists_fin_one]]
    exact Subset.antisymm
      (range_subset_iff.2 fun u => by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective u
        exact ⟨t, (hκ t).symm⟩)
      (range_subset_iff.2 fun t => ⟨Circle.exp t, hκ t⟩)
  let e : Circle ≃ₜ ↥K.carrier :=
    (κ.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  refine ⟨F'.comp (e.symm : C(↥K.carrier, Circle)), fun x => ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective x
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  have he : (e (Circle.exp t) : M) = K 0 t := hκ t
  rw [he]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, e.symm_apply_apply, hF']
  exact hF t

/-- The upper and the lower half of the boundary circle of the closed disc are connected. -/
theorem isPreconnected_halfCircle {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsPreconnected {x : closedBall (0 : ℂ) 1 | ‖(x : ℂ)‖ = 1 ∧ 0 ≤ σ * (x : ℂ).im} := by
  have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let f : Icc (-1 : ℝ) 1 → ℂ := fun t => ⟨t, σ * Real.sqrt (1 - (t : ℝ) ^ 2)⟩
  have hf : ∀ t, ‖f t‖ = 1 := fun t => by
    have ht : (t : ℝ) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
    linear_combination (Real.sqrt (1 - (t : ℝ) ^ 2)) ^ 2 * hsq +
      Real.sq_sqrt (by linarith : 0 ≤ 1 - (t : ℝ) ^ 2)
  have hcont : Continuous f := by
    have : f = fun t : Icc (-1 : ℝ) 1 => ((t : ℝ) : ℂ) +
        (σ * Real.sqrt (1 - (t : ℝ) ^ 2) : ℝ) * Complex.I :=
      funext fun t => Complex.ext (by simp [f]) (by simp [f])
    rw [this]
    fun_prop
  let f' : Icc (-1 : ℝ) 1 → closedBall (0 : ℂ) 1 := fun t =>
    ⟨f t, mem_closedBall_zero_iff.2 (hf t).le⟩
  have hr : range f' = {x : closedBall (0 : ℂ) 1 | ‖(x : ℂ)‖ = 1 ∧ 0 ≤ σ * (x : ℂ).im} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨hf t, ?_⟩
      show 0 ≤ σ * (σ * _)
      rw [← mul_assoc, hsq, one_mul]
      exact Real.sqrt_nonneg _
    · rintro ⟨hx, him⟩
      have hre : |(x : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hx
      refine ⟨⟨(x : ℂ).re, abs_le.1 hre⟩, Subtype.ext (Complex.ext rfl ?_)⟩
      show σ * Real.sqrt (1 - (x : ℂ).re ^ 2) = (x : ℂ).im
      rw [show 1 - (x : ℂ).re ^ 2 = (σ * (x : ℂ).im) ^ 2 from ?_, Real.sqrt_sq him, ← mul_assoc,
        hsq, one_mul]
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at hx
      linear_combination -hx - ((x : ℂ).im) ^ 2 * hsq
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  rw [← hr]
  exact isPreconnected_range (hcont.subtype_mk _)

omit [ChartedSpace H M] in
/-- A disc bounded by an arc of a set `C` and an arc of the surface `S` off the circles `A`, with
a logarithm of the map to the circle on each arc: the logarithms have the same increment. -/
theorem sub_eq_of_arcDisc {S P P' A C : Set M} (hS : ∀ x, x ∈ S ↔ x ∈ P ∧ x ∈ P') {p q : M}
    (hp : p ∈ S) (hq : q ∈ S) (hpC : p ∈ C) (hqC : q ∈ C) (hCS : C ∩ S ⊆ {p, q})
    {D : closedBall (0 : ℂ) 1 → M} (hD : IsEmbedding D) (hr : range D ⊆ P \ A)
    (hP' : ∀ x : closedBall (0 : ℂ) 1, D x ∈ P' ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im)
    (hC : ∀ x : closedBall (0 : ℂ) 1, D x ∈ C ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0)
    (Θ : C(M, Circle)) {F : ↥S → ℝ} (hF : ContinuousOn F {x | (x : M) ∉ A})
    (hΘF : ∀ x : ↥S, (x : M) ∉ A → Θ x = Circle.exp (F x)) (L : C(↥C, ℝ))
    (hL : ∀ x : C, Θ x = Circle.exp (L x)) :
    F ⟨p, hp⟩ - F ⟨q, hq⟩ = L ⟨p, hpC⟩ - L ⟨q, hqC⟩ := by
  classical
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨Λ, hΛ⟩ := isNull_of_contractibleSpace (Θ.comp ⟨D, hD.continuous⟩)
  set Up := {x : closedBall (0 : ℂ) 1 | ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (1 : ℝ) * (x : ℂ).im}
  set Lo := {x : closedBall (0 : ℂ) 1 | ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (-1 : ℝ) * (x : ℂ).im}
  have hUS : ∀ x ∈ Up, D x ∈ S ∧ D x ∉ A := fun x hx =>
    ⟨(hS _).2 ⟨(hr (mem_range_self x)).1, (hP' x).2 ⟨hx.1, one_mul (x : ℂ).im ▸ hx.2⟩⟩,
      (hr (mem_range_self x)).2⟩
  have hLC : ∀ x ∈ Lo, D x ∈ C := fun x hx => (hC x).2 ⟨hx.1, by linarith [hx.2]⟩
  let ξ : closedBall (0 : ℂ) 1 → ↥S := fun x => if h : D x ∈ S then ⟨D x, h⟩ else ⟨p, hp⟩
  let ζ : closedBall (0 : ℂ) 1 → ↥C := fun x => if h : D x ∈ C then ⟨D x, h⟩ else ⟨p, hpC⟩
  have hξ : ∀ x ∈ Up, (ξ x : M) = D x := fun x hx => by simp [ξ, (hUS x hx).1]
  have hζ : ∀ x ∈ Lo, (ζ x : M) = D x := fun x hx => by simp [ζ, hLC x hx]
  have hcξ : ContinuousOn ξ Up :=
    IsInducing.subtypeVal.continuousOn_iff.2 (hD.continuous.continuousOn.congr hξ)
  have hcζ : ContinuousOn ζ Lo :=
    IsInducing.subtypeVal.continuousOn_iff.2 (hD.continuous.continuousOn.congr hζ)
  obtain ⟨a, -, ha⟩ := exists_sub_eq_of_isPreconnected (isPreconnected_halfCircle (Or.inl rfl))
    (F := fun x => F (ξ x)) (G := Λ)
    (hF.comp hcξ fun x hx => by show (ξ x : M) ∉ A; rw [hξ x hx]; exact (hUS x hx).2)
    Λ.continuous.continuousOn fun x hx => by
      rw [← hΘF _ (by rw [hξ x hx]; exact (hUS x hx).2), ← hΛ, hξ x hx]
      rfl
  obtain ⟨c, -, hc⟩ := exists_sub_eq_of_isPreconnected (isPreconnected_halfCircle (Or.inr rfl))
    (F := fun x => L (ζ x)) (G := Λ) (L.continuous.comp_continuousOn hcζ)
    Λ.continuous.continuousOn fun x hx => by
      rw [← hL, ← hΛ, hζ x hx]
      rfl
  -- the two end points of the arcs
  let e₁ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  let e₂ : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  have hU₁ : e₁ ∈ Up := ⟨by simp [e₁], by simp [e₁]⟩
  have hU₂ : e₂ ∈ Up := ⟨by simp [e₂], by simp [e₂]⟩
  have hL₁ : e₁ ∈ Lo := ⟨by simp [e₁], by simp [e₁]⟩
  have hL₂ : e₂ ∈ Lo := ⟨by simp [e₂], by simp [e₂]⟩
  have hne : D e₁ ≠ D e₂ := fun he => by
    have := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ).re) (hD.injective he)
    norm_num [e₁, e₂] at this
  have h₁ : D e₁ = p ∨ D e₁ = q := hCS ⟨hLC _ hL₁, (hUS _ hU₁).1⟩
  have h₂ : D e₂ = p ∨ D e₂ = q := hCS ⟨hLC _ hL₂, (hUS _ hU₂).1⟩
  have hξe : ∀ {x r} (hx : x ∈ Up) (hr : r ∈ S), D x = r → ξ x = ⟨r, hr⟩ :=
    fun hx hr he => Subtype.ext ((hξ _ hx).trans he)
  have hζe : ∀ {x r} (hx : x ∈ Lo) (hr : r ∈ C), D x = r → ζ x = ⟨r, hr⟩ :=
    fun hx hr he => Subtype.ext ((hζ _ hx).trans he)
  have hkey : F (ξ e₁) - F (ξ e₂) = L (ζ e₁) - L (ζ e₂) := by
    linarith [ha _ hU₁, ha _ hU₂, hc _ hL₁, hc _ hL₂]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact absurd (h₁.trans h₂.symm) hne
  · rwa [hξe hU₁ hp h₁, hξe hU₂ hq h₂, hζe hL₁ hpC h₁, hζe hL₂ hqC h₂] at hkey
  · rw [hξe hU₁ hq h₁, hξe hU₂ hp h₂, hζe hL₁ hqC h₁, hζe hL₂ hpC h₂] at hkey
    linarith
  · exact absurd (h₁.trans h₂.symm) hne

/-- A periodic domain of a diagram of a null-homologous knot with one basepoint of each kind
takes the same value at the two basepoints. -/
theorem eq_at_basepoints_of_isNullHomologous [T2Space M] {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + 1 - 1) → Circle → M} {w z : Fin 1 → M} {K : Knot.Link I M 1}
    (h : Manifold3.IsKnotDiagram g 1 H₁ H₂ α β w z K) (hK : K.IsNullHomologous) {b : Set M}
    {φ : M → ℤ} (hφ : Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α)
      (Manifold3.circleSet β) b φ) :
    φ (z 0) = φ (w 0) := by
  obtain ⟨N, Θ, F, G, hN, hF, hG, hΘF, hΘG, hFG⟩ := exists_circleMap_manifold h.isPointed.1 hφ
  obtain ⟨L, hL⟩ := exists_log_on_carrier hK Θ
  have hzS := h.isPointed.2.basepoint_mem 0
  have hwS := h.isPointed.1.basepoint_mem 0
  have hCS : K.carrier ∩ (H₁ ∩ H₂) ⊆ {z 0, w 0} := by
    rw [h.carrier_inter]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> simp [Subsingleton.elim i 0]
  have hmem : ∀ x ∈ range w ∪ range z, x ∈ K.carrier :=
    fun x hx => (h.carrier_inter ▸ hx : x ∈ K.carrier ∩ (H₁ ∩ H₂)).1
  obtain ⟨D, hD, -, hD', hDK, -⟩ := h.lower_arcs
  obtain ⟨D', hE, -, hE', hEK, -⟩ := h.upper_arcs
  have hzK := hmem _ (Or.inr (mem_range_self 0))
  have hwK := hmem _ (Or.inl (mem_range_self 0))
  have e₁ : 2 * π * (N * F ⟨z 0, hzS.1⟩) - 2 * π * (N * F ⟨w 0, hwS.1⟩) =
      L ⟨z 0, hzK⟩ - L ⟨w 0, hwK⟩ :=
    sub_eq_of_arcDisc (fun x => Iff.rfl) hzS.1 hwS.1 hzK hwK hCS (hD 0).1 (hD 0).2 (hD' 0)
      (hDK 0) Θ (F := fun x => 2 * π * (N * F x)) (by fun_prop) hΘF L hL
  have e₂ : 2 * π * (N * G ⟨z 0, hzS.1⟩) - 2 * π * (N * G ⟨w 0, hwS.1⟩) =
      L ⟨z 0, hzK⟩ - L ⟨w 0, hwK⟩ :=
    sub_eq_of_arcDisc (fun x => and_comm) hzS.1 hwS.1 hzK hwK hCS (hE 0).1 (hE 0).2 (hE' 0)
      (hEK 0) Θ (F := fun x => 2 * π * (N * G x)) (by fun_prop) hΘG L hL
  have hd : 2 * π * (N * ((φ (z 0) : ℝ) - φ (w 0))) = 0 := by
    rw [← hFG ⟨z 0, hzS.1⟩ hzS.2, ← hFG ⟨w 0, hwS.1⟩ hwS.2]
    linear_combination e₁ - e₂
  simpa [Real.pi_ne_zero, hN, sub_eq_zero] using hd

/-- A diagram of a null-homologous knot with one basepoint of each kind that is admissible for
both basepoints is admissible for each of them alone. -/
theorem isAdmissibleDiagram_of_isNullHomologous [T2Space M] {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + 1 - 1) → Circle → M} {w z : Fin 1 → M} {K : Knot.Link I M 1}
    (h : Manifold3.IsKnotDiagram g 1 H₁ H₂ α β w z K) (hK : K.IsNullHomologous)
    (ha : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w ∪ range z)) {b : Set M}
    (hb : w 0 ∈ b ∨ z 0 ∈ b) :
    Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β b := by
  intro φ hφ h0
  have he := eq_at_basepoints_of_isNullHomologous h hK hφ
  have hw : φ (w 0) = 0 := hb.elim (hφ.2.1 _) fun hz => he ▸ hφ.2.1 _ hz
  refine ha φ ⟨hφ.1, ?_, hφ.2.2⟩ h0
  rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> rw [Subsingleton.elim i 0]
  exacts [hw, he.trans hw]

end FurtherProofs.RationalSurgery.FloerAnalysis.Diag
