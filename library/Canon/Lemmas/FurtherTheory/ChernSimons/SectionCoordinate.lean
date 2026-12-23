/-
The values of a potential on images of surfaces in the universal total space.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Caps
import Canon.Lemmas.FurtherTheory.ChernSimons.GaugeFormula
import Canon.Lemmas.FurtherTheory.ChernSimons.Transition
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.Manifold.Propagator.AntisymmetricPrimitive

/-!
# Coordinates of the lines of bordered fields

A potential `β` on the universal total space has a value on the image of a surface by a section of
the bundle followed by a classifying map. For a section that extends the given one over the boundary
these values change by the values of transitions, so the section gives a coordinate on the line of
the field. Multiplying the section by a map to the group that is trivial on the boundary changes the
value by the integrals of `⟨A ∧ dΔ Δ⁻¹⟩` and `-⅙ ⟨θ ∧ [θ ∧ θ]⟩`.

## Main results

* `ChernSimons.UniversalData.IsTransition.eq_sub`: the value of a transition.
* `ChernSimons.UniversalData.generator_mul_eq`: the coordinate of a section.
* `ChernSimons.UniversalData.IsPotential.smul_sub_smul`: the potential under a change of gauge.
-/

open Bundle MulOpposite Manifold Manifold.SmoothSimplex FurtherTheory FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {β : (SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ) →+ AddCircle (1 : ℝ)}

variable {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type} [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace HY Y] [IsManifold J ∞ Y]

/-- A potential on the image of a boundary. -/
theorem IsPotential.apply_pushChain_chainBoundary (hβ : D.IsPotential β) {g : Y → D.bundle.E}
    (hg : ContMDiff J D.IP ∞ g) (c : SmoothSimplex J Y 3 →₀ ℤ) :
    β (pushChain hg 2 (chainBoundary 2 c)) =
      D.cochainMod (pushChain (D.isSmooth.contMDiff_proj.comp hg) 3 c) -
        (chainIntegral J (pullback J D.IP g (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
          ⟨D.connection, D.isConnection⟩)) c : AddCircle (1 : ℝ)) := by
  rw [← chainBoundary_pushChain hg, hβ, chainIntegral_pushChain, pushChain_pushChain]
  rfl

/-- The homotopy formula for a potential. -/
theorem IsPotential.sub_eq (hβ : D.IsPotential β) {L : ℝ × Y → D.bundle.E}
    (hL : ContMDiff (𝓘(ℝ, ℝ).prod J) D.IP ∞ L) (y : SmoothSimplex J Y 2 →₀ ℤ) :
    β (pushChain (f := fun x => L (1, x)) (hL.comp (contMDiff_const.prodMk contMDiff_id)) 2 y) -
        β (pushChain (f := fun x => L (0, x)) (hL.comp (contMDiff_const.prodMk contMDiff_id)) 2 y) =
      D.cochainMod (pushChain (D.isSmooth.contMDiff_proj.comp hL) 3
          (crossOne 2 (Finsupp.single unitPath 1) y)) -
        (chainIntegral (𝓘(ℝ, ℝ).prod J) (pullback (𝓘(ℝ, ℝ).prod J) D.IP L
          (D.bundle.chernSimonsForm I D.IP (k := 1) D.form ⟨D.connection, D.isConnection⟩))
          (crossOne 2 (Finsupp.single unitPath 1) y) : AddCircle (1 : ℝ)) +
        β (pushChain hL 2 (crossOne 1 (Finsupp.single unitPath 1) (chainBoundary 1 y))) := by
  have h := congrArg β (chainBoundary_pushChain_crossOne_two_add hL y)
  rw [map_add, map_sub, chainBoundary_pushChain hL, hβ.apply_pushChain_chainBoundary hL] at h
  exact h.symm

/-- The homotopy formula for a homotopy `K` of maps of a surface multiplied by a map `Δ` to the
group that is constant along the homotopy. -/
theorem IsPotential.sub_eq_gauge (hβ : D.IsPotential β) (hdim : Module.finrank ℝ EY = 2)
    {K : ℝ × Y → D.bundle.E} (hK : ContMDiff (𝓘(ℝ, ℝ).prod J) D.IP ∞ K) {Δ : Y → G}
    (hΔ : ContMDiff J I ∞ Δ)
    (hL : ContMDiff (𝓘(ℝ, ℝ).prod J) D.IP ∞ fun p : ℝ × Y => op (Δ p.2) • K p)
    (y : SmoothSimplex J Y 2 →₀ ℤ) :
    β (pushChain (f := fun x => op (Δ x) • K (1, x))
        (hL.comp (contMDiff_const.prodMk contMDiff_id)) 2 y) -
      β (pushChain (f := fun x => op (Δ x) • K (0, x))
        (hL.comp (contMDiff_const.prodMk contMDiff_id)) 2 y) =
      D.cochainMod (pushChain (D.isSmooth.contMDiff_proj.comp hK) 3
          (crossOne 2 (Finsupp.single unitPath 1) y)) -
        ((chainIntegral (𝓘(ℝ, ℝ).prod J) (pullback (𝓘(ℝ, ℝ).prod J) D.IP K
            (D.bundle.chernSimonsForm I D.IP (k := 1) D.form ⟨D.connection, D.isConnection⟩))
            (crossOne 2 (Finsupp.single unitPath 1) y) +
          chainIntegral (𝓘(ℝ, ℝ).prod J) (gaugeForm D.form (LieGroup.oneForm fun p =>
            D.connection (K p) ∘L mfderiv (𝓘(ℝ, ℝ).prod J) D.IP K p) (Δ ∘ Prod.snd))
            (chainBoundary 2 (crossOne 2 (Finsupp.single unitPath 1) y)) : ℝ) :
            AddCircle (1 : ℝ)) +
        β (pushChain hL 2 (crossOne 1 (Finsupp.single unitPath 1) (chainBoundary 1 y))) := by
  have : FiniteDimensional ℝ EY := .of_finrank_pos (by omega)
  have hγ := isSmoothForm_gaugeForm D.form (PrincipalBundle.IsConnection.isSmoothForm_comp_mfderiv
    D.isConnection hK) (hΔ.comp contMDiff_snd)
  have h0 : pullback (𝓘(ℝ, ℝ).prod J) I (Δ ∘ (Prod.snd : ℝ × Y → Y))
      (WessZuminoWitten.form D.form) = 0 := by
    rw [pullback_comp (hΔ.mdifferentiable (by simp))
        (contMDiff_snd.mdifferentiable (n := ∞) (by simp)),
      form_eq_zero_of_finrank_lt (I := J) (by omega) (pullback J I Δ _), pullback_zero]
  have h1 := PrincipalBundle.pullback_smul_chernSimonsForm (IM := 𝓘(ℝ, ℝ).prod J) (M := ℝ × Y)
    D.form ⟨D.connection, D.isConnection⟩ hK (hΔ.comp contMDiff_snd)
  rw [h0, add_zero] at h1
  have h2 : D.bundle.proj ∘ (fun p : ℝ × Y => op (Δ p.2) • K p) = D.bundle.proj ∘ K :=
    funext fun p => D.bundle.proj_smul _ _
  refine (hβ.sub_eq hL y).trans ?_
  rw [← chainIntegral_extDeriv_three hγ, ← chainIntegral_add
    (PrincipalBundle.isSmoothForm_pullback_chernSimonsForm D.form _ hK) hγ.extDeriv, ← h1,
    pushChain_congr (D.isSmooth.contMDiff_proj.comp hL) (D.isSmooth.contMDiff_proj.comp hK)
      (congrFun h2)]
  rfl

/-- The potential on the image of a boundary of the group by an orbit map is minus the integral of
`-⅙ ⟨θ ∧ [θ ∧ θ]⟩`. -/
theorem IsPotential.apply_orbit (hβ : D.IsPotential β) {e : D.bundle.E}
    (he : ContMDiff I D.IP ∞ fun g : G => op g • e) (c : SmoothSimplex I G 3 →₀ ℤ) :
    β (pushChain he 2 (chainBoundary 2 c)) =
      -(chainIntegral I (WessZuminoWitten.form D.form) c : AddCircle (1 : ℝ)) := by
  have h1 := PrincipalBundle.pullback_smul_chernSimonsForm (IM := I) (r := fun _ : G => e)
    (h := id) D.form ⟨D.connection, D.isConnection⟩ contMDiff_const contMDiff_id
  have h3 : pullback I D.IP (fun g : G => op g • e) (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
      ⟨D.connection, D.isConnection⟩) = WessZuminoWitten.form D.form := by
    refine h1.trans ?_
    rw [LieGroup.oneForm_comp_mfderiv_const, gaugeForm, wedgeOne_zero_left,
      CechDeRham.extDeriv_zero, add_zero, pullback_id, pullback_const, zero_add]
  have h4 : ∀ g : G, D.bundle.proj (op g • e) = D.bundle.proj e := fun g => D.bundle.proj_smul _ _
  rw [hβ.apply_pushChain_chainBoundary he, h3,
    pushChain_congr (D.isSmooth.contMDiff_proj.comp he) contMDiff_const h4]
  exact (congrArg (· - _) (D.cochain_pushChain_const _ c)).trans (zero_sub _)

/-- **The potential under a change of gauge.** For a map `f` of a surface to the total space and
maps `Δ₀` and `Δ₁` to the group that agree on the boundary the values of a potential on the images
by `f · Δ₀` and `f · Δ₁` differ by the integrals of `⟨f^*Θ ∧ dΔ Δ⁻¹⟩` and of `-⅙ ⟨θ ∧ [θ ∧ θ]⟩` over
a chain between the images in the group. -/
theorem IsPotential.smul_sub_smul [T2Space Y] [SecondCountableTopology Y] (hβ : D.IsPotential β)
    (hdim : Module.finrank ℝ EY = 2) {f : Y → D.bundle.E} (hf : ContMDiff J D.IP ∞ f)
    {Δ₀ Δ₁ : Y → G} (h₀ : ContMDiff J I ∞ Δ₀) (h₁ : ContMDiff J I ∞ Δ₁)
    (hf₀ : ContMDiff J D.IP ∞ fun y => op (Δ₀ y) • f y)
    (hf₁ : ContMDiff J D.IP ∞ fun y => op (Δ₁ y) • f y)
    {ES HS S : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S]
    {y : SmoothSimplex J Y 2 →₀ ℤ} {i : S → Y} (hi : ContMDiff IS J ∞ i)
    {z : SmoothSimplex IS S 1 →₀ ℤ} (hz : chainBoundary 1 y = pushChain hi 1 z)
    (hΔ : Δ₀ ∘ i = Δ₁ ∘ i) {c : SmoothSimplex I G 3 →₀ ℤ}
    (hc : chainBoundary 2 c = pushChain h₀ 2 y - pushChain h₁ 2 y) :
    β (pushChain hf₀ 2 y) - β (pushChain hf₁ 2 y) =
      -((chainIntegral J (gaugeForm D.form
            (LieGroup.oneForm fun x => D.connection (f x) ∘L mfderiv J D.IP f x) Δ₀) y -
          chainIntegral J (gaugeForm D.form
            (LieGroup.oneForm fun x => D.connection (f x) ∘L mfderiv J D.IP f x) Δ₁) y +
          chainIntegral I (WessZuminoWitten.form D.form) c : ℝ) : AddCircle (1 : ℝ)) := by
  have : FiniteDimensional ℝ EY := .of_finrank_pos (by omega)
  obtain ⟨e⟩ := D.nonempty_total
  obtain ⟨K, hK, hK0, hK1⟩ := D.exists_nullHomotopy (IM := J) (by omega) hf e
  have hL : ∀ {Δ : Y → G}, ContMDiff J I ∞ Δ →
      ContMDiff (𝓘(ℝ, ℝ).prod J) D.IP ∞ fun p : ℝ × Y => op (Δ p.2) • K p := fun hΔ =>
    D.isSmooth.contMDiff_smul.comp (hK.prodMk (hΔ.comp contMDiff_snd))
  have he : ContMDiff I D.IP ∞ fun g : G => op g • e :=
    D.isSmooth.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)
  set A : (p : ℝ × Y) → TangentSpace (𝓘(ℝ, ℝ).prod J) p [⋀^Fin 1]→L[ℝ] E :=
    LieGroup.oneForm fun p => D.connection (K p) ∘L mfderiv (𝓘(ℝ, ℝ).prod J) D.IP K p with hA
  have E₀ := hβ.sub_eq_gauge hdim hK h₀ (hL h₀) y
  have E₁ := hβ.sub_eq_gauge hdim hK h₁ (hL h₁) y
  have hcross : crossOne 1 (Finsupp.single unitPath 1) (pushChain hi 1 z) =
      pushChain ((contMDiff_id (I := 𝓘(ℝ, ℝ))).prodMap hi) 2
        (crossOne 1 (Finsupp.single unitPath 1) z) := by
    have h := pushChain_crossOne_pushChain (contMDiff_id (I := 𝓘(ℝ, ℝ).prod J) (M := ℝ × Y)) hi 1 z
    rwa [pushChain_eq_self _ fun _ => rfl] at h
  have hside : ∀ {Δ : Y → G} (_ : ContMDiff J I ∞ Δ), chainIntegral (𝓘(ℝ, ℝ).prod J)
      (gaugeForm D.form A (Δ ∘ Prod.snd)) (crossOne 1 (Finsupp.single unitPath 1)
        (pushChain hi 1 z)) = chainIntegral (𝓘(ℝ, ℝ).prod IS) (gaugeForm D.form
          (pullback (𝓘(ℝ, ℝ).prod IS) (𝓘(ℝ, ℝ).prod J) (Prod.map id i) A) ((Δ ∘ i) ∘ Prod.snd))
          (crossOne 1 (Finsupp.single unitPath 1) z) := fun hΔ => by
    rw [hcross, chainIntegral_pushChain, pullback_gaugeForm D.form A
      ((hΔ.comp contMDiff_snd).mdifferentiable (by simp))
      ((contMDiff_id.prodMap hi).mdifferentiable (by simp))]
    rfl
  have hslice : ∀ (t : ℝ) {g : Y → D.bundle.E}, (∀ x, K (t, x) = g x) →
      pullback J (𝓘(ℝ, ℝ).prod J) (fun x => (t, x)) A =
        LieGroup.oneForm fun x => D.connection (g x) ∘L mfderiv J D.IP g x := by
    intro t g hKg
    obtain rfl : K ∘ (fun x => (t, x)) = g := funext hKg
    have ht : MDifferentiable J (𝓘(ℝ, ℝ).prod J) fun x : Y => (t, x) :=
      (contMDiff_const.prodMk contMDiff_id).mdifferentiable (n := ∞) (by simp)
    rw [hA, LieGroup.oneForm_comp_mfderiv, LieGroup.oneForm_comp_mfderiv,
      pullback_comp (hK.mdifferentiable (by simp)) ht]
  rw [← hA, chainIntegral_gaugeForm_cylinder D.form A h₀ y, hz, hside h₀, hslice 0 hK0,
    hslice 1 hK1, LieGroup.oneForm_comp_mfderiv_const, gaugeForm, wedgeOne_zero_left,
    chainIntegral_zero] at E₀
  rw [← hA, chainIntegral_gaugeForm_cylinder D.form A h₁ y, hz, hside h₁, hslice 0 hK0,
    hslice 1 hK1, LieGroup.oneForm_comp_mfderiv_const, gaugeForm, wedgeOne_zero_left,
    chainIntegral_zero, ← hΔ] at E₁
  have hend := hβ.apply_orbit he c
  rw [hc, map_sub, map_sub, pushChain_pushChain, pushChain_pushChain] at hend
  have hS : pushChain (hL h₀) 2 (crossOne 1 (Finsupp.single unitPath 1) (pushChain hi 1 z)) =
      pushChain (hL h₁) 2 (crossOne 1 (Finsupp.single unitPath 1) (pushChain hi 1 z)) := by
    rw [hcross, pushChain_pushChain, pushChain_pushChain]
    refine pushChain_congr _ _ (fun p : ℝ × S => ?_) _ _
    exact congrArg (fun g => op g • K (p.1, i p.2)) (congrFun hΔ p.2)
  have h1 : ∀ {Δ : Y → G} (hΔ : ContMDiff J I ∞ Δ), pushChain (f := fun x => op (Δ x) • K (1, x))
      ((hL hΔ).comp (contMDiff_const.prodMk contMDiff_id)) 2 y = pushChain (he.comp hΔ) 2 y :=
    fun {Δ} hΔ => pushChain_congr _ _ (fun x => congrArg (op (Δ x) • ·) (hK1 x)) _ _
  have h0 : ∀ {Δ : Y → G} (hΔ : ContMDiff J I ∞ Δ)
      (hfΔ : ContMDiff J D.IP ∞ fun x => op (Δ x) • f x),
      pushChain (f := fun x => op (Δ x) • K (0, x))
        ((hL hΔ).comp (contMDiff_const.prodMk contMDiff_id)) 2 y = pushChain hfΔ 2 y :=
    fun {Δ} hΔ hfΔ => pushChain_congr _ _ (fun x => congrArg (op (Δ x) • ·) (hK0 x)) _ _
  rw [h1 h₀, h0 h₀ hf₀, hS] at E₀
  rw [h1 h₁, h0 h₁ hf₁] at E₁
  have key : ∀ (u₀ v₀ u₁ v₁ C T : AddCircle (1 : ℝ)) (a t b₀ b₁ w : ℝ),
      u₀ - v₀ = C - ((a + (0 - b₀ - t) : ℝ) : AddCircle (1 : ℝ)) + T →
      u₁ - v₁ = C - ((a + (0 - b₁ - t) : ℝ) : AddCircle (1 : ℝ)) + T →
      u₀ - u₁ = -(w : AddCircle (1 : ℝ)) →
      v₀ - v₁ = -((b₀ - b₁ + w : ℝ) : AddCircle (1 : ℝ)) := by
    intro u₀ v₀ u₁ v₁ C T a t b₀ b₁ w e₀ e₁ e
    rw [show v₀ - v₁ = (u₀ - u₁) - ((u₀ - v₀) - (u₁ - v₁)) by abel, e, e₀, e₁]
    simp only [AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_zero]
    abel
  exact key _ _ _ _ _ _ _ _ _ _ _ E₀ E₁ hend

variable {W : BorderedField I G}

/-- **The value of a transition** is the difference of the values of the potential on the images of
the surface by a section that extends the given one. -/
theorem IsTransition.eq_sub (hβ : D.IsPotential β) {q : W.carrier → W.bundle.E}
    (hq : ContMDiff W.IY W.IQ ∞ q) (hqp : ∀ y, W.bundle.proj (q y) = y)
    (hqi : ∀ x, q (W.incl x) = W.boundarySection x) {a b : D.Point W} {x : AddCircle (1 : ℝ)}
    (h : D.IsTransition β a b x) :
    x = β (pushChain (b.1.2.1.comp hq) 2 b.2.surface.chain) -
      β (pushChain (a.1.2.1.comp hq) 2 a.2.surface.chain) := by
  obtain ⟨K, k, hK, hk, w, v, h0, h1, hkK, hw, hv, rfl⟩ := h
  have hL : ContMDiff (𝓘(ℝ, ℝ).prod W.IY) D.IP ∞ fun p : ℝ × W.carrier => K (p.1, q p.2) :=
    hK.1.comp (contMDiff_id.prodMap hq)
  have hLk : ∀ p : ℝ × W.carrier, D.bundle.proj (K (p.1, q p.2)) = k p := fun p => by
    rw [← hkK, hqp]
  have hL0 := D.pullback_chernSimonsForm_family_eq_zero W.finrank_eq.le hq 𝓘(ℝ, ℝ) K hK
  have hL₁ : ContMDiff W.IY D.IP ∞ fun y => K (1, q y) :=
    hL.comp (contMDiff_const.prodMk contMDiff_id)
  have h0' : Manifold.pullback W.IY D.IP (fun y => K (1, q y)) (D.bundle.chernSimonsForm I D.IP
      (k := 1) D.form ⟨D.connection, D.isConnection⟩) = 0 :=
    form_eq_zero_of_finrank_lt (by rw [W.finrank_eq]; omega) _
  have h2 := hβ.sub_eq hL a.2.surface.chain
  have h3 := hβ.apply_pushChain_chainBoundary hL₁ w
  rw [hL0, chainIntegral_zero, AddCircle.coe_zero, sub_zero, a.2.chainBoundary_surface,
    pushChain_crossOne_pushChain hL W.contMDiff_incl,
    pushChain_congr _ hk hLk] at h2
  rw [h0', chainIntegral_zero, AddCircle.coe_zero, sub_zero, pushChain_congr _
    (hk.comp (contMDiff_const.prodMk contMDiff_id)) fun y => hLk (1, y)] at h3
  have hb : b.2.surface.chain = a.2.surface.chain +
      (chainBoundary 2 w + pushChain W.contMDiff_incl 2 v) := by rw [hw]; abel
  have ha0 : pushChain (a.1.2.1.comp hq) 2 a.2.surface.chain = pushChain (f := fun y => K (0, q y))
      (hL.comp (contMDiff_const.prodMk contMDiff_id)) 2 a.2.surface.chain :=
    pushChain_congr _ _ (fun y => (h0 (q y)).symm) _ _
  have hb1 : ∀ c, pushChain (b.1.2.1.comp hq) 2 c = pushChain hL₁ 2 c :=
    pushChain_congr _ _ (fun y => (h1 (q y)).symm) _
  rw [hb, hb1, ha0, map_add, map_add, map_add, map_add, h3, value,
    pushChain_crossOne_pushChain hK.1 W.contMDiff_boundarySection]
  have e1 : pushChain (hL.comp (contMDiff_id.prodMap W.contMDiff_incl)) 2
      (crossOne 1 (Finsupp.single unitPath 1) a.2.boundary.chain) =
      pushChain (hK.1.comp (contMDiff_id.prodMap W.contMDiff_boundarySection)) 2
        (crossOne 1 (Finsupp.single unitPath 1) a.2.boundary.chain) :=
    pushChain_congr _ _ (fun p : ℝ × _ => congrArg (fun e => K (p.1, e)) (hqi p.2)) _ _
  have e2 : pushChain hL₁ 2 (pushChain W.contMDiff_incl 2 v) =
      pushChain (f := fun q => K (1, q)) (hK.1.comp (contMDiff_const.prodMk contMDiff_id)) 2
        (pushChain W.contMDiff_boundarySection 2 v) := by
    rw [pushChain_pushChain, pushChain_pushChain]
    exact pushChain_congr _ _ (fun p => congrArg (fun e => K (1, e)) (hqi p)) _ _
  rw [e1] at h2
  have key : ∀ p q r s t u : AddCircle (1 : ℝ), p - q = r + s →
      r + s + (t + u) = p + (t + u) - q := fun p q r s t u h => by rw [← h]; abel
  rw [e2]
  exact key _ _ _ _ _ _ h2

/-- **The coordinate of a section.** For a generator `u` of the line of a bordered field and a
section `q` that extends the given one the number `u (F, i) exp (-2πi β ((F ∘ q)_* y))` does not
depend on the classifying map `F` and the relative cycle `i`. -/
theorem generator_mul_eq (hβ : D.IsPotential β) {u : D.Point W → Circle}
    (hu : ∀ a b x, D.IsTransition β a b x → u b = AddCircle.toCircle x * u a)
    {q : W.carrier → W.bundle.E} (hq : ContMDiff W.IY W.IQ ∞ q) (hqp : ∀ y, W.bundle.proj (q y) = y)
    (hqi : ∀ x, q (W.incl x) = W.boundarySection x) (a b : D.Point W) :
    u b * AddCircle.toCircle (-β (pushChain (b.1.2.1.comp hq) 2 b.2.surface.chain)) =
      u a * AddCircle.toCircle (-β (pushChain (a.1.2.1.comp hq) 2 a.2.surface.chain)) := by
  obtain ⟨x, hx⟩ := D.exists_isTransition (β := β) a b
  rw [hu a b x hx, hx.eq_sub hβ hq hqp hqi, mul_right_comm, ← AddCircle.toCircle_add, mul_comm]
  congr 2
  abel

end ChernSimons.UniversalData
