/-
The product of a Thom cocycle and a cocycle at a point of the base.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.ThomCocycle
import Canon.Lemmas.GromovWitten.Orbibundle.Topology
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CentreCocycle
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.SmallSimplex
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Orientation
import Canon.Lemmas.StableMappingClass.Recon.Detection.Cup

/-!
# The value at a zero vector

The product of a Thom cocycle of an orbibundle and of a cocycle of the base at the centre of a
chart is, up to the coboundary of a cochain vanishing off the zero section, a cocycle at one zero
vector, where it has the value one.

## Main results

* `GromovWitten.Orbibundle.exists_zeroCocycle`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass StableMappingClass.Moduli
open ModuliIntersectionData (IsAffineSimplex IsPositiveSimplexAtZero)

noncomputable section

namespace GromovWitten.Orbibundle

variable {D v : ℕ} {B : Type} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin v → ℕ} {E : Orbibundle chart w}

/-- The points of an affine simplex of the ball. -/
theorem coe_toMap_eq_affine {d : ℕ} {p : Fin (2 * d + 1) → (Fin d → ℂ)}
    (hp : IsPositiveSimplexAtZero p)
    {s : (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Fin d → ℂ) 1))) _⦋2 * d⦌}
    (hs : IsAffineSimplex id p s) (t : stdSimplex ℝ (Fin (2 * d + 1))) :
    (SingularSimplex.toMap s t : Fin d → ℂ) = SingularSimplex.affine p t :=
  congrArg Subtype.val (toMap_eq_of_isAffineSimplex hs (fun t => ⟨_, affine_mem_ball hp.1 id t⟩)
    (fun _ => rfl) t)

/-- **The value at a zero vector** of the product, corrected to vanish off the vector. -/
theorem value_eq_one_of_orientation [T2Space B] {m : ℕ} {chart : B → OrbifoldChart (m + 1) B}
    {E : Orbibundle chart w} {τ : singularCochain E.Total ℂ (2 * v)} (hτ : E.IsThomCocycle τ)
    {b : B} {ω : singularCochain B ℂ (2 * (m + 1))}
    (hω : singularCoboundary ℂ B ℂ (2 * (m + 1)) ω = 0)
    (hω0 : IsVanishingOn ω {b}ᶜ) (hω1 : ∀ g, (chart b).orientation g (chart b).centre →
      Finsupp.linearCombination ℤ ω (singularChainPush _ (chart b).map g) = 1)
    {ζ : singularCochain E.Total ℂ (2 * (v + m) + 1)} (hζ₁ : IsVanishingOn ζ (range E.zero)ᶜ)
    (hζ₂ : IsVanishingOn ζ (E.proj ⁻¹' {b}ᶜ)) {T : singularCochain E.Total ℂ (2 * (v + m) + 1 + 1)}
    (hT : cochainCupAux (LinearMap.mul ℂ ℂ) (2 * v) (2 * (m + 1)) (2 * (v + m) + 1 + 1) τ
      (singularCochainMap ℂ ℂ (2 * (m + 1)) E.proj ω) - singularCoboundary ℂ _ ℂ _ ζ = T)
    (hTd : singularCoboundary ℂ _ ℂ (2 * (v + m) + 1 + 1) T = 0)
    (hT0 : IsVanishingOn T {E.zero b}ᶜ)
    {g : singularChain (E.chartAt b).total.source (2 * (v + (m + 1)))}
    (hg : (E.chartAt b).total.orientation g (E.chartAt b).total.centre) :
    Finsupp.linearCombination ℤ T (singularChainPush _ (E.chartAt b).total.map g) = 1 := by
  set c := (E.chartAt b).total
  -- a small ball round the centre
  obtain ⟨r, hr, hr1, hball⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ x ∈ Metric.ball (0 : Fin (v + (m + 1)) → ℂ) 1, r • x ∈ c.source := by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 c.isOpen_source 0 c.zero_mem
    refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun x hx => h ?_⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (le_min hε.le zero_le_one)]
    calc min ε 1 * ‖x‖ < min ε 1 * 1 := by
          gcongr
          exact mem_ball_zero_iff.1 hx
      _ ≤ ε := by rw [mul_one]; exact min_le_left _ _
  have hb : ∀ u ∈ Metric.ball (0 : Fin (m + 1) → ℂ) 1, r • u ∈ (E.chartAt b).source :=
    fun u hu => by
      have h := (hball _ (ballPair v (m + 1) (ballZero v, ⟨u, hu⟩)).2).2
      rwa [show (splitCoord v (m + 1) (r • (ballPair v (m + 1) (ballZero v, ⟨u, hu⟩) : _))).2 =
        r • u from congrArg (fun x => r • Subtype.val x) (ballSnd_ballPair (ballZero v, ⟨u, hu⟩))]
        at h
  -- the maps of the balls
  obtain ⟨β, hβe⟩ : ∃ β : C(Metric.ball (0 : Fin (v + (m + 1)) → ℂ) 1, E.Total),
      ∀ x, β x = c.toFun (r • (x : Fin (v + (m + 1)) → ℂ)) :=
    ⟨c.map.comp ⟨fun x => ⟨r • (x : Fin (v + (m + 1)) → ℂ), hball x x.2⟩, by fun_prop⟩,
      fun _ => rfl⟩
  obtain ⟨β', hβ'e⟩ : ∃ β' : C(Metric.ball (0 : Fin (m + 1) → ℂ) 1, B),
      ∀ u, β' u = (chart b).toFun (r • (u : Fin (m + 1) → ℂ)) :=
    ⟨(chart b).map.comp ⟨fun u => ⟨r • (u : Fin (m + 1) → ℂ),
      (E.chartAt b).source_subset (hb u u.2)⟩, by fun_prop⟩, fun _ => rfl⟩
  have hproj : E.proj.comp β = β'.comp (ballSnd v (m + 1)) := ContinuousMap.ext fun x => by
    change E.proj (β x) = β' _
    rw [hβe, hβ'e]
    exact (E.chartAt b).proj_apply _ (hball x x.2).2 _
  have hβ : ∀ x, β x ∈ range E.zero ↔ ballFst v (m + 1) x = ballZero v := fun x => by
    rw [hβe]
    refine (E.toFun_mem_range_zero (hball x x.2).2).trans ?_
    rw [Subtype.ext_iff]
    exact smul_eq_zero_iff_right hr.ne'
  have hβ' : ∀ u, β' u = b ↔ u = ballZero (m + 1) := fun u => by
    rw [hβ'e]
    refine ⟨fun h => Subtype.ext ?_, fun h => ?_⟩
    · exact (smul_eq_zero_iff_right hr.ne').1 (congrArg Subtype.val ((chart b).eq_centre
        (v := ⟨_, (E.chartAt b).source_subset (hb u u.2)⟩) (h.trans (E.apply_zero b).symm)))
    · rw [h]
      exact (congrArg (chart b).toFun (smul_zero r)).trans (E.apply_zero b)
  have hτβ : IsRelCocycleOn (ballFst v (m + 1) ⁻¹' {ballZero v}) univ
      (singularCochainMap ℂ ℂ (2 * v) β τ) := by
    refine ⟨(hτ.isRelCocycleOn.1.singularCochainMap ℂ β).mono fun x hx => ⟨mem_univ _, fun h =>
      hx.2 ((hβ x).1 h)⟩, ?_⟩
    rw [← singularCochainMap_singularCoboundary]
    exact (hτ.isRelCocycleOn.2.singularCochainMap ℂ β).mono fun x _ => mem_univ _
  have hωβ : IsRelCocycleOn {ballZero (m + 1)} univ
      (singularCochainMap ℂ ℂ (2 * (m + 1)) β' ω) := by
    refine ⟨(hω0.singularCochainMap ℂ β').mono fun x hx h => hx.2 ((hβ' x).1 h), ?_⟩
    rw [← singularCochainMap_singularCoboundary, hω, map_zero]
    exact isVanishingOn_zero _ _
  have hTβ : singularCochainMap ℂ ℂ (2 * (v + m) + 1 + 1) β T =
      cochainCupAux (LinearMap.mul ℂ ℂ) (2 * v) (2 * (m + 1)) (2 * (v + m) + 1 + 1)
        (singularCochainMap ℂ ℂ (2 * v) β τ) (singularCochainMap ℂ ℂ (2 * (m + 1))
          (ballSnd v (m + 1)) (singularCochainMap ℂ ℂ (2 * (m + 1)) β' ω)) -
      singularCoboundary ℂ _ ℂ _ (singularCochainMap ℂ ℂ _ β ζ) := by
    have h := LinearMap.congr_fun (congrArg (singularCochainMap ℂ ℂ (2 * (m + 1))) hproj) ω
    rw [singularCochainMap_comp, singularCochainMap_comp, LinearMap.comp_apply,
      LinearMap.comp_apply] at h
    rw [← hT, map_sub, singularCochainMap_cochainCupAux, singularCochainMap_singularCoboundary, h]
  -- positive simplices of the balls
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero v
  obtain ⟨p', hp'⟩ := exists_isPositiveSimplexAtZero (m + 1)
  obtain ⟨P, hP⟩ := exists_isPositiveSimplexAtZero (v + (m + 1))
  obtain ⟨s, hs⟩ := exists_isAffineSimplex
    (continuous_id (X := Metric.ball (0 : Fin v → ℂ) 1)) hp
  obtain ⟨s', hs'⟩ := exists_isAffineSimplex
    (continuous_id (X := Metric.ball (0 : Fin (m + 1) → ℂ) 1)) hp'
  obtain ⟨S, hS⟩ := exists_isAffineSimplex
    (continuous_id (X := Metric.ball (0 : Fin (v + (m + 1)) → ℂ) 1)) hP
  have hval := value_cup_eq_mul (k := 2 * (v + m) + 1) rfl hτβ hωβ
    ((hζ₁.singularCochainMap ℂ β).mono fun x hx h => hx ((hβ x).1 h))
    ((hζ₂.singularCochainMap ℂ β).mono fun x hx h => hx ((hβ' _).1
      ((DFunLike.congr_fun hproj x).symm.trans h)))
    (by
      rw [← hTβ]
      refine (hT0.singularCochainMap ℂ β).mono fun x hx (h : β x = E.zero b) => hx ?_
      have h1 := (hβ x).1 (h ▸ mem_range_self b)
      have h2 := (hβ' (ballSnd v (m + 1) x)).1 ((DFunLike.congr_fun hproj x).symm.trans
        ((congrArg E.proj h).trans (E.proj_zero b)))
      exact Subtype.ext ((splitCoord v (m + 1)).injective (Prod.ext (congrArg Subtype.val h1)
        (congrArg Subtype.val h2)))) hp hs hp' hs' hP (sn := S)
          (coe_toMap_eq_affine hP hS)
  -- the values of the factors
  have h1 : singularCochainMap ℂ ℂ (2 * v) (ballSlice v (m + 1))
      (singularCochainMap ℂ ℂ (2 * v) β τ) s = 1 := by
    have hr1' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    let A : (Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ) := ContinuousLinearEquiv.smulLeft (Units.mk0 (r : ℂ) hr1')
    have hA : ∀ y, A y = r • y := fun y => Complex.coe_smul r y
    refine hτ.apply_eq_one b _ (isPositiveSimplexAtZero_comp hp A fun j => ?_) _ fun t => ?_
    · rw [hA, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans_lt (mem_ball_zero_iff.1 (hp.1 j))
    · have h3 := ballFst_ballPair (SingularSimplex.toMap s t, ballZero (m + 1))
      have h4 := ballSnd_ballPair (SingularSimplex.toMap s t, ballZero (m + 1))
      refine (hβe (ballSlice v (m + 1) (SingularSimplex.toMap s t))).trans
        (congrArg (E.chartAt b).toFun (Prod.ext ?_ ?_))
      · exact (congrArg (fun x => r • Subtype.val x) h4).trans (smul_zero r)
      · refine (congrArg (fun x => r • Subtype.val x) h3).trans ?_
        dsimp only
        rw [coe_toMap_eq_affine hp hs, ← hA, affine_eq_sum_complex, affine_eq_sum_complex, map_sum]
        exact Finset.sum_congr rfl fun j _ => map_smul A _ _
  have h2 : singularCochainMap ℂ ℂ (2 * (m + 1)) β' ω s' = 1 := by
    obtain ⟨σ, hσ, hor⟩ := (chart b).exists_smallSimplex (chart b).centre hr hp' fun x hx => by
      rw [show ((chart b).centre : Fin (m + 1) → ℂ) = 0 from rfl, zero_add]
      exact (E.chartAt b).source_subset (hb x hx)
    rw [← hω1 _ hor, singularChainPush_single, Finsupp.linearCombination_single, one_smul,
      singularCochainMap_apply]
    refine congrArg ω (SingularSimplex.ext_toMap fun t => ?_)
    refine (hβ'e (SingularSimplex.toMap s' t)).trans
      (Eq.trans ?_ (congrArg (chart b).toFun (hσ t)).symm)
    rw [coe_toMap_eq_affine hp' hs', show ((chart b).centre : Fin (m + 1) → ℂ) = 0 from rfl,
      zero_add]
  rw [← hTβ, h1, h2, one_mul] at hval
  obtain ⟨σ, hσ, hor⟩ := c.exists_smallSimplex c.centre hr hP fun x hx => by
    rw [show (c.centre : Fin (v + (m + 1)) → ℂ) = 0 from rfl, zero_add]
    exact hball x hx
  rw [← hval]
  refine (HomologousRel.linearCombination_eq (R := ℂ) hT0 hTd (homologousRel_push c.map
    (S := {c.centre}ᶜ) (T := {E.zero b}ᶜ) (fun x hx h => hx (c.eq_centre
      (h.trans (E.total_toFun_zero b).symm)))
    (c.isOrientation_orientation.homologousRel hg hor))).trans ?_
  rw [singularChainPush_single, Finsupp.linearCombination_single, one_smul,
    singularCochainMap_apply]
  refine congrArg T (SingularSimplex.ext_toMap fun t => ?_)
  refine (congrArg c.toFun (hσ t)).trans (Eq.trans ?_ (hβe (SingularSimplex.toMap S t)).symm)
  rw [coe_toMap_eq_affine hP hS, show (c.centre : Fin (v + (m + 1)) → ℂ) = 0 from rfl, zero_add]

/-- **A cocycle at a zero vector**, over a base of dimension zero. -/
theorem exists_zeroCocycle_of_dim_zero [T2Space B] {chart : B → OrbifoldChart 0 B}
    {E : Orbibundle chart w} {τ : singularCochain E.Total ℂ (2 * v)} (hτ : E.IsThomCocycle τ)
    (b : B) {ω : singularCochain B ℂ (2 * 0)}
    (hω : singularCoboundary ℂ B ℂ (2 * 0) ω = 0) (hω0 : IsVanishingOn ω {b}ᶜ)
    (hω1 : ∀ g, (chart b).orientation g (chart b).centre →
      Finsupp.linearCombination ℤ ω (singularChainPush (2 * 0) (chart b).map g) = 1) :
    ∃ T : singularCochain E.Total ℂ (2 * (v + 0)),
      singularCoboundary ℂ E.Total ℂ (2 * (v + 0)) T = 0 ∧ IsVanishingOn T {E.zero b}ᶜ ∧
      KillsRelCycles (range E.zero) univ (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * v) (2 * 0)
        (2 * (v + 0)) τ (singularCochainMap ℂ ℂ (2 * 0) E.proj ω) - T) ∧
      ∀ g, (E.chartAt b).total.orientation g (E.chartAt b).total.centre →
        Finsupp.linearCombination ℤ T (singularChainPush _ (E.chartAt b).total.map g) = 1 := by
  have := E.t2Space
  have hb : IsClopen {b} := by
    have h := (chart b).isClopen_centre
    rwa [show (chart b).map (chart b).centre = b from E.apply_zero b] at h
  have hφ := hτ.isRelCocycleOn_cup (N := 2 * (v + 0)) (by omega) hω
  set φ : singularCochain E.Total ℂ (2 * (v + 0)) :=
    cochainCupAux (LinearMap.mul ℂ ℂ) (2 * v) (2 * 0) _ τ
      (singularCochainMap ℂ ℂ (2 * 0) E.proj ω)
  have hφd := isVanishingOn_univ_iff.1 hφ.2
  have hφ0 : IsVanishingOn φ {E.zero b}ᶜ := fun σ hσ => by
    rcases forall_toMap_mem_or_of_isClopen_preimage (A := E.proj ⁻¹' {b}) (B := E.proj ⁻¹' {b}ᶜ) σ
      ((hb.preimage E.proj.continuous).preimage (SingularSimplex.toMap σ).continuous)
      fun _ => em _ with h | h
    · refine hφ.1 σ fun t => ⟨mem_univ _, ?_⟩
      rintro ⟨b', hb'⟩
      have h1 := h t
      rw [← hb', mem_preimage, E.proj_zero, mem_singleton_iff] at h1
      exact hσ t (by rw [← hb', h1]; rfl)
    · exact (hω0.singularCochainMap ℂ E.proj).cochainCupAux_right (LinearMap.mul ℂ ℂ) _ _ _ σ h
  refine ⟨φ, hφd, hφ0, fun z _ _ => by rw [sub_self]; simp, fun g hg => ?_⟩
  set c := (E.chartAt b).total
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero v
  obtain ⟨σ, hσ, hor⟩ := c.exists_smallSimplex c.centre one_pos (p := p) hp fun x _ =>
    ⟨mem_univ _, by rw [Subsingleton.elim (splitCoord v 0 _).2 0]; exact (E.chartAt b).zero_mem⟩
  refine (HomologousRel.linearCombination_eq (R := ℂ) hφ0 hφd (homologousRel_push c.map
    (S := {c.centre}ᶜ) (T := {E.zero b}ᶜ) (fun x hx h => hx (c.eq_centre
      (h.trans (E.total_toFun_zero b).symm)))
    (c.isOrientation_orientation.homologousRel hg hor))).trans ?_
  rw [singularChainPush_single, Finsupp.linearCombination_single, one_smul]
  have hfst : ∀ t, c.map (σ t) = (E.chartAt b).toFun (0, SingularSimplex.affine p t) := fun t => by
    have h : (σ t : Fin (v + 0) → ℂ) = SingularSimplex.affine p t := by
      rw [hσ, one_smul, show (c.centre : Fin (v + 0) → ℂ) = 0 from rfl, zero_add]
    exact congrArg (E.chartAt b).toFun (Prod.ext (Subsingleton.elim _ _) h)
  refine (congrArg₂ (· * ·) ?_ ?_).trans (one_mul (1 : ℂ))
  · refine (congrArg τ (Recon.map_frontFace_self _ (2 * v) _)).trans
      (hτ.apply_eq_one b p hp _ hfst)
  · refine (chart b).apply_eq_one_of_dim_zero hω1 fun t => ?_
    exact (congrArg E.proj (hfst _)).trans ((E.chartAt b).proj_apply 0 (E.chartAt b).zero_mem _)

/-- **A cocycle at a zero vector.** -/
theorem exists_zeroCocycle [T2Space B] {τ : singularCochain E.Total ℂ (2 * v)}
    (hτ : E.IsThomCocycle τ) (b : B) {ω : singularCochain B ℂ (2 * D)}
    (hω : singularCoboundary ℂ B ℂ (2 * D) ω = 0) (hω0 : IsVanishingOn ω {b}ᶜ)
    (hω1 : ∀ g, (chart b).orientation g (chart b).centre →
      Finsupp.linearCombination ℤ ω (singularChainPush (2 * D) (chart b).map g) = 1) :
    ∃ T : singularCochain E.Total ℂ (2 * (v + D)),
      singularCoboundary ℂ E.Total ℂ (2 * (v + D)) T = 0 ∧ IsVanishingOn T {E.zero b}ᶜ ∧
      KillsRelCycles (range E.zero) univ (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * v) (2 * D)
        (2 * (v + D)) τ (singularCochainMap ℂ ℂ (2 * D) E.proj ω) - T) ∧
      ∀ g, (E.chartAt b).total.orientation g (E.chartAt b).total.centre →
        Finsupp.linearCombination ℤ T (singularChainPush _ (E.chartAt b).total.map g) = 1 := by
  rcases D with - | m
  · exact exists_zeroCocycle_of_dim_zero hτ b hω hω0 hω1
  have := E.t2Space
  have hφ := hτ.isRelCocycleOn_cup (N := 2 * (v + m) + 1 + 1) (by omega) hω
  set φ : singularCochain E.Total ℂ (2 * (v + m) + 1 + 1) :=
    cochainCupAux (LinearMap.mul ℂ ℂ) (2 * v) (2 * (m + 1)) _ τ
      (singularCochainMap ℂ ℂ (2 * (m + 1)) E.proj ω)
  obtain ⟨ζ, hζ₁, hζ₂, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := ℂ)
    (U := (range E.zero)ᶜ) (V := E.proj ⁻¹' {b}ᶜ) E.isClosed_range_zero.isOpen_compl
    (isOpen_compl_singleton.preimage E.proj.continuous) φ
    (hφ.1.mono (compl_eq_univ_sdiff _).le)
    ((hω0.singularCochainMap ℂ E.proj).cochainCupAux_right _ _ _ _)
    (hφ.2.mono (subset_univ _))
  have hζ' : IsVanishingOn (φ - singularCoboundary ℂ _ ℂ _ ζ) {E.zero b}ᶜ :=
    hζ.mono fun x hx => by
      by_contra h
      simp only [mem_union, mem_compl_iff, mem_preimage, not_or, not_not] at h
      obtain ⟨⟨b', rfl⟩, h⟩ := h
      rw [mem_singleton_iff, E.proj_zero] at h
      exact hx (congrArg E.zero h)
  have hd : singularCoboundary ℂ _ ℂ (2 * (v + m) + 1 + 1)
      (φ - singularCoboundary ℂ _ ℂ _ ζ) = 0 := by
    rw [map_sub, isVanishingOn_univ_iff.1 hφ.2, singularCoboundary_singularCoboundary, sub_zero]
  have hk : KillsRelCycles (range E.zero) univ
      (φ - (φ - singularCoboundary ℂ E.Total ℂ _ ζ)) := fun z _ hz => by
    rw [sub_sub_cancel, linearCombination_singularCoboundary_eq]
    exact hζ₁.linearCombination_eq_zero (singularChainsIn_mono (fun x hx => hx.2) _ hz)
  exact ⟨φ - singularCoboundary ℂ _ ℂ _ ζ, hd, hζ', hk, fun g hg =>
    value_eq_one_of_orientation hτ hω hω0 hω1 hζ₁ hζ₂ rfl hd hζ' hg⟩

end GromovWitten.Orbibundle
