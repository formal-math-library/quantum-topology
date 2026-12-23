/-
Standard tubes of a Y-graph are the images of the six official solid tori.
-/
import Canon.Lemmas.Links2.Proofs.Clasper.YGraphModel
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.StandardTubesSurgery
import Canon.Other.Proofs.Lemmas.Manifold.BallEmbedding

/-!
# Standard tubes of a Y-graph

`Canon.IsStandardYGraphTubes` asks of tubes around the six curves of a Y-graph in space that they
have framing zero.  Up to running backwards, these are the tubes whose closed solid tori are the
images of the solid tori `Published2.YGraph.standardTube` under a model of the Y-graph in space.

## Main results

* `Published2.Links.Clasper.isStandardYGraphTubes_iff`
-/

open Set Function Clasper
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.Clasper

/-- A curve run backwards along a null-homologous curve is null-homologous. -/
private theorem isNullHomologousCurve_inv {X : Type*} [TopologicalSpace X] {γ δ : C(Circle, X)}
    (h : Canon.IsNullHomologousCurve γ) (e : ∀ z, δ z = γ z⁻¹) : Canon.IsNullHomologousCurve δ := by
  have key : ∀ {x y : X} (p : Path x x) (hy : y = x),
      Canon.IsNullHomologous (FundamentalGroup.fromPath ⟦p⟧) →
        Canon.IsNullHomologous (FundamentalGroup.fromPath ⟦p.symm.cast hy hy⟧) := by
    rintro x _ p rfl hp
    have h1 : FundamentalGroup.fromPath ⟦p.symm.cast rfl rfl⟧ = (FundamentalGroup.fromPath ⟦p⟧)⁻¹ :=
      rfl
    rw [h1]
    have h2 : Abelianization.of (FundamentalGroup.fromPath ⟦p⟧) = 1 := hp
    show Additive.ofMul (Abelianization.of _) = 0
    rw [map_inv, h2, inv_one]
    rfl
  have h1 : δ 1 = γ 1 := by simpa using e 1
  have h2 := key (Canon.circlePath.map γ.continuous) h1 h
  refine (congrArg (fun p => Canon.IsNullHomologous (FundamentalGroup.fromPath ⟦p⟧))
    (Path.ext (funext fun t => ?_))).mp h2
  show γ (Circle.exp (2 * Real.pi * ↑(unitInterval.symm t))) = δ (Circle.exp (2 * Real.pi * t))
  rw [e, ← Circle.exp_neg, unitInterval.coe_symm_eq, mul_sub, mul_one, sub_eq_neg_add,
    Circle.exp_add_two_pi]

/-- A diffeomorphism of the solid torus, fixed far out, shrinks the closed solid torus. -/
private theorem exists_shrink {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ C : (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ),
      (∀ q : Circle × ℂ, ‖q.2‖ ≤ 1 → C q = (q.1, (r : ℂ) * q.2)) ∧
        ∀ q : Circle × ℂ, 3 ≤ ‖q.2‖ → C q = q := by
  obtain ⟨g, hin, hout⟩ := Canon.exists_radialContraction (n := 2) zero_le_one one_lt_two hr hr1
  let e := Complex.orthonormalBasisOneI.repr
  let G : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := (e.toContinuousLinearEquiv.toDiffeomorph.trans g).trans
    e.symm.toContinuousLinearEquiv.toDiffeomorph
  have hG : ∀ w, G w = e.symm (g (e w)) := fun w => rfl
  refine ⟨(Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr G, fun q hq => Prod.ext rfl ?_,
    fun q hq => Prod.ext rfl ?_⟩
  · show G q.2 = _
    rw [hG, hin _ (by simpa using hq), map_smul, LinearIsometryEquiv.symm_apply_apply,
      Complex.real_smul]
  · show G q.2 = _
    rw [hG, hout _ (by simp; linarith), LinearIsometryEquiv.symm_apply_apply]

/-- Seifert-framed tubes in space stay so in the sphere. -/
private theorem isSeifertFramedTube_sphere {K : Set (EuclideanSpace ℝ (Fin 3))}
    {θ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : Canon.IsSeifertFramedTube (Canon.standardOrientation 3) K θ) :
    Canon.IsSeifertFramedTube Canon.OrientedHomologySphere.sphere.orientation
      (Canon.toSphereThree '' K) (Canon.toSphereThree ∘ θ) := by
  obtain ⟨hθ, hl⟩ := h
  have hi := Canon.isOpenEmbedding_toSphereThree.injective
  have hc : Canon.coreCircle (Canon.toSphereThree ∘ θ) = Canon.toSphereThree '' K := by
    rw [← hθ.range_core, ← range_comp]
    rfl
  refine ⟨hc ▸ hθ.comp_of_subset (subset_univ _) hi.injOn
    (fun p _ => Canon.CircleSurgery.isLocalDiffeomorphAt_toSphereThree p)
    fun p _ => Canon.preservesOrientationAt_toSphereThree p, ?_⟩
  let g : C(↥Kᶜ, ↥(Canon.toSphereThree '' K)ᶜ) :=
    ⟨fun x => ⟨Canon.toSphereThree x, fun hx => x.2 (hi.mem_set_image.1 hx)⟩,
      (Canon.continuous_toSphereThree.comp continuous_subtype_val).subtype_mk _⟩
  exact hl.comp g

/-- A diffeomorphism which moves only points of a set keeps the set. -/
private theorem mem_iff_of_fixed {X : Type*} {Φ : X → X} (hi : Injective Φ) {D : Set X}
    (h : ∀ x ∉ D, Φ x = x) (p : X) : Φ p ∈ D ↔ p ∈ D :=
  ⟨fun hp => by_contra fun h' => h' (h p h' ▸ hp), fun hp => by_contra fun h' =>
    h' ((hi (h _ h')).symm ▸ hp)⟩

/-- **Standard tubes are unique.**  A diffeomorphism of space, which preserves orientation and
keeps the handlebody, carries the closed solid tori of one family of standard tubes to those of
another one, some of them run backwards. -/
theorem exists_diffeomorph_standardTubes
    {θ θ' : Bool × Fin 3 → Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hθ : Canon.IsStandardYGraphTubes θ) (hθ' : Canon.IsStandardYGraphTubes θ') :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
      (s : Bool × Fin 3 → Bool),
      (∀ p, (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        Φ p) ∧
      (∀ p, Φ p ∈ Canon.yGraphDomain ↔ p ∈ Canon.yGraphDomain) ∧
      ∀ c t (w : ℂ), ‖w‖ ≤ 1 → Φ (Canon.solidTorusCover (θ' c) (t, w)) =
        Canon.solidTorusCover (θ c) (Clasper.turn (s c) (t, w)) := by
  have hl : ∀ {θ : Bool × Fin 3 → Circle × ℂ → EuclideanSpace ℝ (Fin 3)},
      Canon.IsStandardYGraphTubes θ → Canon.IsFramedLinkTubes (Canon.standardOrientation 3) θ :=
    fun {θ} h => ⟨fun c => by
      have := (h.1 c).1.1
      rwa [← this.range_core] at this, h.2, inferInstance⟩
  choose R D δ hδ hR _ hD heq using fun c =>
    (isSeifertFramedTube_sphere (hθ'.1 c).1).exists_germ_eq_near
      (isSeifertFramedTube_sphere (hθ.1 c).1)
  have heq' : ∀ c q, ‖q.2‖ < δ c → θ' c (D c q) = θ c (R c q) := fun c q hq =>
    Canon.isOpenEmbedding_toSphereThree.injective (heq c q hq)
  obtain ⟨m, hm⟩ := Finite.exists_min δ
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min one_pos (hδ m))
  obtain ⟨C, hC, hC'⟩ := exists_shrink hr (hr'.le.trans (min_le_left _ _))
  obtain ⟨Φ₀, h₀, hτ₀, hf₀⟩ := (hl hθ').exists_diffeomorph_supported D hD
  obtain ⟨Φ₁, h₁, hτ₁, hf₁⟩ := (hl hθ').exists_diffeomorph_supported (fun _ => C) fun _ => ⟨3, hC'⟩
  obtain ⟨Φ₂, h₂, hτ₂, hf₂⟩ := (hl hθ).exists_diffeomorph_supported (fun _ => C) fun _ => ⟨3, hC'⟩
  have hs : ∀ c, ∃ b, ∀ t w, R c (Circle.exp t, w) =
      (Circle.exp (Clasper.turn b (t, w)).1, (Clasper.turn b (t, w)).2) := fun c => by
    rcases hR c with h | h
    · exact ⟨false, fun t w => by rw [h]; rfl⟩
    · refine ⟨true, fun t w => ?_⟩
      rw [h, Canon.tubeReversal_apply, ← Circle.exp_neg]
      rfl
  choose s hs using hs
  have hsub : ∀ {θ : Bool × Fin 3 → Circle × ℂ → EuclideanSpace ℝ (Fin 3)},
      Canon.IsStandardYGraphTubes θ → ∀ x ∉ Canon.yGraphDomain, ∀ c, x ∉ range (θ c) :=
    fun h x hx c hc => hx ((h.1 c).2 hc)
  have hmem₀ := mem_iff_of_fixed (Φ := Φ₀) Φ₀.injective fun x hx => hf₀ x (hsub hθ' x hx)
  have hmem₁ := mem_iff_of_fixed (Φ := Φ₁) Φ₁.injective fun x hx => hf₁ x (hsub hθ' x hx)
  have hmem₂ := mem_iff_of_fixed (Φ := Φ₂) Φ₂.injective fun x hx => hf₂ x (hsub hθ x hx)
  refine ⟨(Φ₁.trans Φ₀).trans Φ₂.symm, s, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_,
    fun p => ?_, fun c t w hw => ?_⟩
  · rw [Manifold.Orientation.toOther_euclidean]
    exact h₂.symm_diffeomorph.comp
      (h₀.comp h₁ (Φ₀.mdifferentiable (by simp)) (Φ₁.mdifferentiable (by simp)))
      (Φ₂.symm.mdifferentiable (by simp)) ((Φ₁.trans Φ₀).mdifferentiable (by simp))
  · show Φ₂.symm (Φ₀ (Φ₁ p)) ∈ _ ↔ _
    rw [← hmem₂, Φ₂.apply_symm_apply, hmem₀, hmem₁]
  · show Φ₂.symm (Φ₀ (Φ₁ (θ' c (Circle.exp t, w)))) = θ c (_, _)
    have hw' : ‖(Clasper.turn (s c) (t, w)).2‖ ≤ 1 := (norm_turn_snd _ _).trans_le hw
    have hrw : ‖(r : ℂ) * w‖ < δ c := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (mul_le_of_le_one_right hr.le hw).trans_lt
        (hr'.trans_le ((min_le_right _ _).trans (hm c)))
    rw [← Φ₂.symm_apply_apply (θ c (_, _)), hτ₁, hC _ hw, hτ₀, heq' _ _ hrw, hs, hτ₂, hC _ hw']
    cases s c <;> simp [Clasper.turn, turnOver]

variable {K : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}

/-- The core of a solid torus of the flat Y-graph in space. -/
private theorem coreCircle_model (c : Bool × Fin 3) :
    Canon.coreCircle (K ∘ tubeCircleForm flatYTube c) =
      range fun t : ℝ => K (YGraph.standardTube c.swap (t, 0)) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨Complex.arg (z : ℂ), (congrArg K (flatYTube_eq_standardTube c _ (by simp))).symm⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨Circle.exp t, congrArg K ?_⟩
    rw [← flatYTube_eq_standardTube c t (by simp)]
    exact flatYTube_eq_of_exp_eq _ (Circle.exp_arg _) _

/-- A model of the Y-graph carries the six solid tori to disjoint oriented tubes. -/
private theorem IsYGraphModel.isFramedLinkTubes (hK : IsYGraphModel K) :
    Canon.IsFramedLinkTubes (Canon.standardOrientation 3) fun c =>
      K ∘ tubeCircleForm flatYTube c :=
  isFramedLinkTubes_comp_flatYTube K.injective.injOn K.contMDiff.contMDiffOn
    fun y _ => hK.preservesAt y

/-- A model of the Y-graph which carries the six cores to the six curves carries the six solid
tori to standard tubes. -/
theorem IsYGraphModel.isStandardYGraphTubes (hK : IsYGraphModel K)
    (hc : ∀ c, range (fun t : ℝ => K (YGraph.standardTube c.swap (t, 0))) =
      Canon.yGraphComponent c) :
    Canon.IsStandardYGraphTubes fun c => K ∘ tubeCircleForm flatYTube c := by
  refine ⟨fun c => ⟨?_, ?_⟩, hK.isFramedLinkTubes.disjoint⟩
  · rw [← hc, ← coreCircle_model]
    exact isSeifertFramedTube_comp_flatYTube K.continuous K.injective c
      (hK.isFramedLinkTubes.tube c)
  · rintro _ ⟨q, rfl⟩
    exact (hK.mem_yGraphDomain_iff _).2
      (flatYDomain_subset_flatYPunctured (flatYTube_mem_flatYDomain _ _))

/-- **Standard tubes of a Y-graph.**  Disjoint oriented tubes in the handlebody around the six
curves have framing zero exactly when a model of the Y-graph in space carries the six official
closed solid tori to theirs, up to running some of them backwards. -/
theorem isStandardYGraphTubes_iff {θ : Bool × Fin 3 → Circle × ℂ → EuclideanSpace ℝ (Fin 3)} :
    Canon.IsStandardYGraphTubes θ ↔
      ((∀ c, Canon.IsOrientedTube (Canon.standardOrientation 3) (Canon.yGraphComponent c) (θ c) ∧
          range (θ c) ⊆ Canon.yGraphDomain) ∧
        Pairwise fun c d => Disjoint (range (θ c)) (range (θ d))) ∧
      ∃ K, ∃ s : Bool × Fin 3 → Bool, IsYGraphModel K ∧ ∀ c t (w : ℂ), ‖w‖ ≤ 1 →
        K (YGraph.standardTube c.swap (t, w)) =
          Canon.solidTorusCover (θ c) (Clasper.turn (s c) (t, w)) := by
  constructor
  · intro hθ
    obtain ⟨K, hK, hc⟩ := exists_isYGraphModel
    obtain ⟨Φ, s, hΦ, hD, h⟩ := exists_diffeomorph_standardTubes hθ (hK.isStandardYGraphTubes hc)
    refine ⟨⟨fun c => ⟨(hθ.1 c).1.1, (hθ.1 c).2⟩, hθ.2⟩, _, s, hK.trans hΦ hD, fun c t w hw => ?_⟩
    rw [← h c t w hw, ← flatYTube_eq_standardTube c t hw]
    exact congrArg (fun p => Φ (K p)) (flatYTube_eq_of_exp_eq _ (Circle.exp_arg _) _).symm
  · rintro ⟨⟨hθ, hd⟩, K, s, hK, h⟩
    refine ⟨fun c => ⟨⟨(hθ c).1, ?_⟩, (hθ c).2⟩, hd⟩
    have hθK : ∀ (z : Circle) (r : ℝ), |r| ≤ 1 → K (tubeCircleForm flatYTube c (z, (r : ℂ))) =
        θ c (if s c then z⁻¹ else z, (r : ℂ)) := fun z r hr => by
      have hr' : ‖(r : ℂ)‖ ≤ 1 := by simpa using hr
      rw [tubeCircleForm, flatYTube_eq_standardTube c _ hr', h c _ _ hr']
      cases s c <;> simp [Canon.solidTorusCover, Clasper.turn, turnOver]
    obtain ⟨hT, hl⟩ := isSeifertFramedTube_comp_flatYTube K.continuous K.injective c
      (hK.isFramedLinkTubes.tube c)
    have hcore : Canon.coreCircle (K ∘ tubeCircleForm flatYTube c) = Canon.yGraphComponent c := by
      rw [← (hθ c).1.range_core]
      have e : ∀ z : Circle, K (tubeCircleForm flatYTube c (z, 0)) =
          θ c (if s c then z⁻¹ else z, 0) := fun z => by simpa using hθK z 0 (by simp)
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩
        exact ⟨_, (e z).symm⟩
      · rintro _ ⟨z, rfl⟩
        refine ⟨if s c then z⁻¹ else z, (e _).trans ?_⟩
        cases s c <;> simp
    have key : ∀ S, Canon.coreCircle (K ∘ tubeCircleForm flatYTube c) = S →
        ∀ hT : Canon.IsOrientedTube (Canon.standardOrientation 3) S
          (K ∘ tubeCircleForm flatYTube c), Canon.IsNullHomologousCurve hT.longitude := by
      rintro _ rfl _
      exact hl
    have h1 := key _ hcore (hcore ▸ hT)
    have e : ∀ z : Circle, K (tubeCircleForm flatYTube c (z, 1)) =
        θ c (if s c then z⁻¹ else z, 1) := fun z => by simpa using hθK z 1 (by simp)
    cases hs : s c
    · convert h1 using 1
      exact ContinuousMap.ext fun z => Subtype.ext ((e z).trans (by rw [hs]; rfl)).symm
    · exact isNullHomologousCurve_inv h1 fun z =>
        Subtype.ext ((e z⁻¹).trans (by rw [hs, if_pos rfl, inv_inv]; rfl)).symm

end Published2.Links.Clasper

end
