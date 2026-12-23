import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Family
import Canon.Lemmas.FurtherNotions.SingularManifold.LinkVectors
import Canon.Lemmas.FurtherNotions.SingularManifold.WallSlides

/-!
# Functions of a stratum along the links

A smooth function of a stratum of a manifold with singularities that is constant along the collars
is, on the walls, a continuous family of smooth functions of the points of the links: near every
point of a link it is one by definition, the points on the walls inside the link are moved off them,
and the families near finitely many points are glued by bump functions.

## Main definitions

* `ConeMaps.CollarSystem.IsOver`: the tangent vectors on a cone over a point and a vector of a link.

## Main results

* `exists_isSmoothFamily_of_local`: smooth families near the points of a compact set glue.
* `ConeMaps.CollarSystem.IsOver.exists_congr`: small radial coordinates can be changed.
* `ConeMaps.CollarSystem.exists_isSmoothFamily`: the function along the links.
-/

open Bundle HigherBord Set Function Filter

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

/-- A smooth family times a smooth function. -/
theorem IsSmoothFamily.contDiff_smul {A : Type} [TopologicalSpace A] {r r' : ℕ} {U : Set A}
    {Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ)} (h : IsSmoothFamily U Ψ) {b : (Fin r → ℝ) → ℝ}
    (hb : ContDiff ℝ ∞ b) : IsSmoothFamily U fun a e => b e • Ψ a e :=
  Extend.isSmoothFamily_pre_post h (a := fun _ => 0) continuousOn_const (G := Prod.fst)
    contDiff_fst (F := fun q => b q.1.1 • q.1.2)
    ((hb.comp (contDiff_fst.comp contDiff_fst)).smul (contDiff_snd.comp contDiff_fst))

/-- Smooth families with the same values and derivatives that exist near every point of a compact
set glue. -/
theorem exists_isSmoothFamily_of_local {A : Type} [TopologicalSpace A] {N r : ℕ} {s₀ : A}
    {T : Type*} {s : T → A} {e u : T → Fin N → ℝ} {y y' : T → Fin r → ℝ} {K : Set (Fin N → ℝ)}
    (hK : IsCompact K) (hnear : ∀ O, IsOpen O → K ⊆ O → ∀ᶠ a in 𝓝 s₀, ∀ t, s t = a → e t ∈ O)
    (hloc : ∀ x ∈ K, ∃ (U : Set A) (O : Set (Fin N → ℝ)) (Ψ : A → (Fin N → ℝ) → (Fin r → ℝ)),
      IsOpen U ∧ s₀ ∈ U ∧ IsOpen O ∧ x ∈ O ∧ IsSmoothFamily U Ψ ∧ ∀ t, s t ∈ U → e t ∈ O →
        Ψ (s t) (e t) = y t ∧ fderiv ℝ (Ψ (s t)) (e t) (u t) = y' t) :
    ∃ (U : Set A) (Ψ : A → (Fin N → ℝ) → (Fin r → ℝ)), IsOpen U ∧ s₀ ∈ U ∧ IsSmoothFamily U Ψ ∧
      ∀ t, s t ∈ U → Ψ (s t) (e t) = y t ∧ fderiv ℝ (Ψ (s t)) (e t) (u t) = y' t := by
  classical
  choose! U O Ψ hU hsU hO hxO hΨ hgood using hloc
  have hball : ∀ x ∈ K, ∃ ε > (0 : ℝ), Metric.closedBall x (2 * ε) ⊆ O x := fun x hx => by
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((hO x hx).mem_nhds (hxO x hx))
    exact ⟨ε / 2, half_pos hε, by rwa [mul_div_cancel₀ ε two_ne_zero]⟩
  choose! ε hε hεO using hball
  obtain ⟨F, hFK, hF⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (ε x))
    fun x hx => Metric.ball_mem_nhds x (hε x hx)
  have hglue : ∀ F : Finset (Fin N → ℝ), (∀ x ∈ F, x ∈ K) →
      ∃ (V : Set A) (Θ : A → (Fin N → ℝ) → (Fin r → ℝ)), IsOpen V ∧ s₀ ∈ V ∧ IsSmoothFamily V Θ ∧
        ∀ t, s t ∈ V → (∃ x ∈ F, e t ∈ Metric.ball x (ε x)) →
          Θ (s t) (e t) = y t ∧ fderiv ℝ (Θ (s t)) (e t) (u t) = y' t := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨univ, fun _ _ => 0, isOpen_univ, trivial,
        IsSmoothFamily.of_contDiff contDiff_const, fun t _ ⟨x, hx, _⟩ => absurd hx (by simp)⟩
    | @insert x F hxF ih =>
      intro hF
      obtain ⟨V, Θ, hV, hsV, hΘ, hΘt⟩ := ih fun z hz => hF z (Finset.mem_insert_of_mem hz)
      have hx := hF x (Finset.mem_insert_self x F)
      let b : ContDiffBump x := ⟨ε x, 2 * ε x, hε x hx, by linarith [hε x hx]⟩
      have hΘV : IsSmoothFamily (V ∩ U x) Θ := hΘ.mono inter_subset_left
      have hΨV : IsSmoothFamily (V ∩ U x) (Ψ x) := (hΨ x hx).mono inter_subset_right
      refine ⟨V ∩ U x, fun a z => Θ a z + b z • (Ψ x a z + (-1 : ℝ) • Θ a z), hV.inter (hU x hx),
        ⟨hsV, hsU x hx⟩, hΘV.add ((hΨV.add (hΘV.smul continuousOn_const)).contDiff_smul b.contDiff),
        fun t ht hxt => ?_⟩
      by_cases hb : e t ∈ Metric.ball x (ε x)
      · have he : (fun z => Θ (s t) z + b z • (Ψ x (s t) z + (-1 : ℝ) • Θ (s t) z)) =ᶠ[𝓝 (e t)]
            Ψ x (s t) := by
          filter_upwards [b.eventuallyEq_one_of_mem_ball hb] with z hz
          rw [hz, Pi.one_apply, one_smul]
          module
        have := hgood x hx t ht.2 (hεO x hx (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith [hε x hx]) hb)))
        exact ⟨he.eq_of_nhds.trans this.1, (DFunLike.congr_fun he.fderiv_eq (u t)).trans this.2⟩
      have h1 := hΘt t ht.1 (by
        obtain ⟨z, hz, hzt⟩ := hxt
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact absurd hzt hb
        · exact ⟨z, hz, hzt⟩)
      by_cases hb' : e t ∈ Metric.closedBall x (2 * ε x)
      · have h2 := hgood x hx t ht.2 (hεO x hx hb')
        have d1 : HasFDerivAt (Θ (s t)) (fderiv ℝ (Θ (s t)) (e t)) (e t) :=
          ((hΘ.1 _ ht.1).differentiable (by simp) _).hasFDerivAt
        have d2 : HasFDerivAt (Ψ x (s t)) (fderiv ℝ (Ψ x (s t)) (e t)) (e t) :=
          (((hΨ x hx).1 _ ht.2).differentiable (by simp) _).hasFDerivAt
        have d3 : HasFDerivAt b (fderiv ℝ b (e t)) (e t) :=
          ((b.contDiff (n := 1)).differentiable (by simp) _).hasFDerivAt
        refine ⟨?_, ?_⟩
        · simp only [h1.1, h2.1]
          module
        · refine (DFunLike.congr_fun (d1.add (d3.smul (d2.add
            (d1.const_smul (-1 : ℝ))))).fderiv (u t)).trans ?_
          simp [h1, h2]
      · have he : (fun z => Θ (s t) z + b z • (Ψ x (s t) z + (-1 : ℝ) • Θ (s t) z)) =ᶠ[𝓝 (e t)]
            Θ (s t) := by
          filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hb'] with z hz
          rw [b.zero_of_le_dist (le_of_lt (not_le.1 hz)), zero_smul, add_zero]
        exact ⟨he.eq_of_nhds.trans h1.1, (DFunLike.congr_fun he.fderiv_eq (u t)).trans h1.2⟩
  obtain ⟨V, Θ, hV, hsV, hΘ, ht⟩ := hglue F hFK
  obtain ⟨W, hWV, hW, hsW⟩ := mem_nhds_iff.1 ((hnear _ (isOpen_biUnion fun x (_ : x ∈ F) =>
    Metric.isOpen_ball (x := x) (ε := ε x)) hF).and (hV.mem_nhds hsV))
  exact ⟨W, Θ, hW, hsW, hΘ.mono fun a ha => (hWV ha).2, fun t h => ht t (hWV h).2 (by
    simpa using (hWV h).1 t rfl)⟩

section Moved

variable {a : ℝ}

/-- Where `pushIn` is the identity its derivative is one. -/
theorem deriv_pushIn (ha : 0 < a) {r : ℝ} (h : 2 * a ≤ r) : deriv (pushIn a) r = 1 :=
  (uniqueDiffWithinAt_Ici r).eq_deriv _
    ((contDiff_pushIn.differentiable (by simp) r).hasDerivAt.hasDerivWithinAt)
    ((hasDerivWithinAt_id r (Ici r)).congr (fun x hx => pushIn_of_two_mul_le ha (h.trans hx))
      (pushIn_of_two_mul_le ha h))

variable {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c N N' : ℕ)

include hf

/-- Changing the first coordinates is smooth, with the derivative of the function in these. -/
theorem contDiff_mapFirst : ContDiff ℝ ∞
    fun (e : Fin N → ℝ) (q : Fin N') => mapFirst f c (extendZero N e) q := by
  refine contDiff_pi.2 fun q => ?_
  by_cases hN : (q : ℕ) < N
  · by_cases hq : (q : ℕ) < c
    · simp only [mapFirst, extendZero, if_pos hq, dif_pos hN]
      exact hf.comp (contDiff_apply ℝ ℝ _)
    · simp only [mapFirst, extendZero, if_neg hq, dif_pos hN]
      exact contDiff_apply ℝ ℝ _
  · simp only [mapFirst, extendZero, dif_neg hN]
    exact contDiff_const

/-- The derivative of a function applied to the first coordinates. -/
theorem fderiv_mapFirst (e u : Fin N → ℝ) :
    fderiv ℝ (fun (e : Fin N → ℝ) (q : Fin N') => mapFirst f c (extendZero N e) q) e u =
      fun q : Fin N' => if (q : ℕ) < c then deriv f (extendZero N e q) * extendZero N u q
        else extendZero N u q := by
  funext q
  refine (DFunLike.congr_fun (fderiv_apply ((contDiff_mapFirst hf c N N').differentiable
    (by simp) e) q) u).symm.trans ?_
  by_cases hN : (q : ℕ) < N
  · by_cases hq : (q : ℕ) < c
    · simp only [mapFirst, extendZero, if_pos hq, dif_pos hN]
      have h : HasFDerivAt (fun e : Fin N → ℝ => e ⟨q, hN⟩)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) ⟨q, hN⟩) e :=
          hasFDerivAt_apply _ e
      exact DFunLike.congr_fun (HasDerivAt.comp_hasFDerivAt e
        (hf.differentiable (by simp) (e ⟨q, hN⟩)).hasDerivAt h).fderiv u
    · simp only [mapFirst, extendZero, if_neg hq, dif_pos hN]
      exact DFunLike.congr_fun (hasFDerivAt_apply (⟨q, hN⟩ : Fin N) e).fderiv u
  · simp [mapFirst, extendZero, dif_neg hN]

end Moved

section Slide

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
  {ι : Type*} {a : ℝ} {h : ι → S → ℝ} {σ : ι → ℝ × S → S} {i : ι} {x : S}

/-- The differential of a function that is constant along a collar does not change with the
distance or its component. -/
theorem IsCollared.mfderiv_slide (H : IsCollared d a h σ) {g : S → ℝ}
    (hg : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ g)
    (hσ : ∀ x t, h i x ≤ a → 0 < t → t ≤ a → g (σ i (t, x)) = g x) {t : ℝ} (hx : h i x < a)
    (h0 : 0 < t) (ht : t < a) (b : ℝ) (u : TangentSpace (𝓡 d) x) :
    (mfderiv (𝓡 d) 𝓘(ℝ) g (σ i (t, x)) (mfderiv (𝓘(ℝ).prod (𝓡 d)) (𝓡 d) (σ i) (t, x)
      (b, u)) : ℝ) = mfderiv (𝓡 d) 𝓘(ℝ) g x u := by
  have ha := H.pos
  have hgm : ∀ y, MDifferentiableAt (𝓡 d) 𝓘(ℝ) g y := fun y => (hg y).mdifferentiableAt (by simp)
  have hopen : IsOpen {q : ℝ × S | (0 < q.1 ∧ q.1 < a) ∧ h i q.2 < a} :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
        (isOpen_lt ((H.continuous_height i).comp continuous_snd) continuous_const)
  have hmem : ((t, x) : ℝ × S) ∈ {q : ℝ × S | (0 < q.1 ∧ q.1 < a) ∧ h i q.2 < a} := ⟨⟨h0, ht⟩, hx⟩
  have hσm : MDifferentiableAt (𝓘(ℝ).prod (𝓡 d)) (𝓡 d) (σ i) (t, x) := by
    refine (((H.smooth_slide i).mono ?_).contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)
    rintro q ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by linarith⟩, by linarith⟩
  refine (mfderiv_comp_apply (t, x) (hgm _) hσm _).symm.trans ?_
  have e1 : g ∘ σ i =ᶠ[𝓝 (t, x)] g ∘ Prod.snd := by
    filter_upwards [hopen.mem_nhds hmem] with q hq
    exact hσ q.2 q.1 hq.2.le hq.1.1 hq.1.2.le
  rw [e1.mfderiv_eq]
  refine (mfderiv_comp_apply (t, x) (hgm _) mdifferentiableAt_snd _).trans ?_
  rw [mfderiv_snd]
  rfl

end Slide

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable (C : S.CollarSystem) {i i' : Fin k} {j : Fin (k + 1)}

/-- The tangent vector `w` of the stratum `j` is on the cone at the distance `a / 2` over the point
`e` of the link at `s`, and its value is that of the link at the vector `u`. -/
def IsOver (h : (j : ℕ) ≤ i) (s : S.Stratum i.succ) (e u : ℕ → ℝ)
    (w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)) : Prop :=
  (∃ hq : (e, s) ∈ S.linkPoints i (linkIdx h),
    (⟨_, hq⟩ : S.linkPoints i (linkIdx h)) ∈ S.openLinkPoints i (linkIdx h) ∧
      (w.1 : M) = S.cone i (C.a / 2, .mk (linkIdx h) ⟨_, hq⟩)) ∧
    (((e, u), (0, S.frame i.succ ⟨s, 0⟩)), S.frame j w) ∈ X.link i (linkIdx h)

variable {C} {g : S.Stratum j → ℝ} {s : S.Stratum i.succ} {e u : ℕ → ℝ}
  {w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)}

/-- Along a collar inside the links a small radial coordinate and its component can be changed. -/
theorem IsOver.exists_update (hS : S.IsSingularManifold) (h : (j : ℕ) ≤ i') (hi : i' < i)
    (hg : ContMDiff (𝓡 (n - (j : ℕ))) 𝓘(ℝ) ∞ g) (hslide : ∀ (y : S.Stratum j) (t : ℝ),
      C.height i' j y ≤ C.a → 0 < t → t ≤ C.a → g (C.slide i' j (t, y)) = g y)
    (H : C.IsOver (h.trans hi.le) s e u w) (he : e (radialCoord i i') < C.a) {t : ℝ} (h0 : 0 < t)
    (ht : t < C.a) (c : ℝ) : ∃ w', C.IsOver (h.trans hi.le) s (update e (radialCoord i i') t)
      (update u (radialCoord i i') c) w' ∧ g w'.1 = g w.1 ∧
      (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) g w'.1 w'.2 : ℝ) =
        mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) g w.1 w.2 := by
  have ha := C.pos
  obtain ⟨⟨hq, hx, hw⟩, hv⟩ := H
  obtain ⟨h1, h2⟩ := C.height_link i i' j h hi _ hx _ (half_pos ha) (by linarith) w.1 hw
  replace h1 : C.height i' j w.1 = e (radialCoord i i') :=
    h1.trans (min_eq_left (show e (radialCoord i i') ≤ 4 * C.a by linarith))
  have hlt : C.height i' j w.1 < C.a := h1.trans_lt he
  have h3 := (mfderiv_height_link hS C h hi hx (show e (radialCoord i i') < 4 * C.a by linarith)
    (half_pos ha) (by linarith) hw hv).2 c
  let w₁ : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j) := tangentMap
    (𝓘(ℝ).prod (𝓡 (n - (j : ℕ)))) (𝓡 (n - (j : ℕ))) (C.slide i' j)
      ⟨(C.height i' j w.1, w.1), (c, w.2)⟩
  let w₂ : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j) := tangentMap
    (𝓘(ℝ).prod (𝓡 (n - (j : ℕ)))) (𝓡 (n - (j : ℕ))) (C.slide i' j)
      ⟨(t, w₁.1), (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) (C.height i' j) w₁.1 w₁.2, w₁.2)⟩
  have h4 : w₁.1 = w.1 := (C.isCollared j).slide_height ⟨i', h⟩ w.1 (by linarith)
  have h5 : C.height i' j w₁.1 < C.a := (congrArg _ h4).trans_lt hlt
  have h6 : S.frame j w₂ = S.frame j w₁ :=
    C.frame_slide i' j h w₁.1 (by linarith) w₁.2 t h0 (by linarith)
  obtain ⟨h7, h8⟩ := (h2 (show e (radialCoord i i') < 4 * C.a by linarith)).1 t h0 (by linarith)
  refine ⟨w₂, ⟨⟨h7, update_mem_openLinkPoints hx h0 h7,
    (congrArg (fun y => (C.slide i' j (t, y)).1) h4).trans h8⟩, ?_⟩, ?_, ?_⟩
  · rw [h6]
    exact C.link_update i (linkIdx (h.trans hi.le)) s e _ 0 0 _ h3 ⟨i', hi⟩ h
      (show e (radialCoord i i') < 4 * C.a by linarith) t h0.le (by linarith)
  · exact (hslide w₁.1 t h5.le h0 ht.le).trans (congrArg g h4)
  · have h9 : (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) g w₁.1 w₁.2 : ℝ) =
        mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) g w.1 w.2 :=
      (C.isCollared j).mfderiv_slide (i := (⟨i', h⟩ : Deeper k j)) hg hslide hlt
        (C.height_pos i' j w.1) hlt c w.2
    exact ((C.isCollared j).mfderiv_slide (i := (⟨i', h⟩ : Deeper k j)) hg hslide h5 h0 ht _
      w₁.2).trans h9

/-- In the links small radial coordinates and their components can be changed. -/
theorem IsOver.exists_congr (hS : S.IsSingularManifold) (h : (j : ℕ) ≤ i)
    (hg : ContMDiff (𝓡 (n - (j : ℕ))) 𝓘(ℝ) ∞ g)
    (hslide : ∀ i' : Fin k, (j : ℕ) ≤ i' → i' < i → ∀ (y : S.Stratum j) (t : ℝ),
      C.height i' j y ≤ C.a → 0 < t → t ≤ C.a → g (C.slide i' j (t, y)) = g y)
    (H : C.IsOver h s e u w) {c : ℕ} (hc : c ≤ (i : ℕ) - j) {e' u' : ℕ → ℝ}
    (he : ∀ q, c ≤ q → e' q = e q ∧ u' q = u q)
    (hq : ∀ q < c, (e' q = e q ∧ u' q = u q) ∨ e q < C.a ∧ 0 < e' q ∧ e' q < C.a) :
    ∃ w', C.IsOver h s e' u' w' ∧ g w'.1 = g w.1 ∧
      (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) g w'.1 w'.2 : ℝ) =
        mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) g w.1 w.2 := by
  induction c generalizing e' u' with
  | zero =>
    obtain rfl : e' = e := funext fun q => (he q q.zero_le).1
    obtain rfl : u' = u := funext fun q => (he q q.zero_le).2
    exact ⟨w, H, rfl, rfl⟩
  | succ c ih =>
    obtain ⟨w₁, H₁, h1, h2⟩ := ih (by omega) (e' := update e' c (e c)) (u' := update u' c (u c))
      (fun q hcq => by
        rcases hcq.eq_or_lt with rfl | hlt
        · simp
        · rw [update_of_ne hlt.ne', update_of_ne hlt.ne']
          exact he q hlt)
      fun q hqc => by
        rw [update_of_ne hqc.ne, update_of_ne hqc.ne]
        exact hq q (hqc.trans c.lt_succ_self)
    rcases hq c c.lt_succ_self with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
    · rw [← h3, ← h4, update_eq_self, update_eq_self] at H₁
      exact ⟨w₁, H₁, h1, h2⟩
    · have hi := i.isLt
      let i' : Fin k := ⟨i - 1 - c, by omega⟩
      have hci : radialCoord i i' = c := by simp only [i', radialCoord]; omega
      have hji : (j : ℕ) ≤ i' := by simp only [i']; omega
      have hii : i' < i := Fin.lt_def.2 (by simp only [i']; omega)
      obtain ⟨w₂, H₂, h6, h7⟩ := H₁.exists_update hS hji hii hg (hslide i' hji hii) (by
        rw [hci, update_self]
        exact h3) h4 h5 (u' c)
      rw [hci, update_idem, update_idem, update_eq_self, update_eq_self] at H₂
      exact ⟨w₂, H₂, h6.trans h1, h7.trans h2⟩

/-- In the links at the labels of a stratum small radial coordinates can be changed. -/
theorem mapFirst_mem_link (C : S.CollarSystem) (h : (j : ℕ) ≤ i) {f : ℝ → ℝ}
    (hf : ∀ t, C.a ≤ t → f t = t) (hf' : ∀ t < C.a, 0 < f t ∧ f t < C.a) {b : ℝ}
    {v : TangentSpace (𝓡 (n - (i.succ : ℕ))) s} {z : (X.bundle j).Total}
    (hz : (((e, u), (b, S.frame i.succ ⟨s, v⟩)), z) ∈ X.link i (linkIdx h)) {c : ℕ}
    (hc : c ≤ (i : ℕ) - j) :
    (((mapFirst f c e, u), (b, S.frame i.succ ⟨s, v⟩)), z) ∈ X.link i (linkIdx h) := by
  have ha := C.pos
  induction c with
  | zero => rwa [mapFirst_zero]
  | succ c ih =>
    have hc' : mapFirst f c e c = e c := if_neg (lt_irrefl c)
    rw [mapFirst_succ]
    rcases le_or_gt C.a (e c) with h1 | h1
    · rw [hf _ h1, ← hc', update_eq_self]
      exact ih (by omega)
    · obtain ⟨h2, h3⟩ := hf' _ h1
      let i' : Fin (i : ℕ) := ⟨i - 1 - c, by omega⟩
      have hi : (j : ℕ) ≤ i' := by simp only [i']; omega
      have hq : c = radialCoord i i' := by simp only [i', radialCoord]; omega
      have := C.link_update i (linkIdx h) s _ u b v z (ih (by omega)) i' hi (by
        rw [← hq, hc']
        linarith) (f (e c)) h2.le (by linarith)
      rwa [← hq] at this

variable (hS : S.IsSingularManifold) (C : S.CollarSystem) (h : (j : ℕ) ≤ i)
  (hg : ContMDiff (𝓡 (n - (j : ℕ))) 𝓘(ℝ) ∞ g)
  (hslide : ∀ i' : Fin k, (j : ℕ) ≤ i' → i' < i → ∀ (y : S.Stratum j) (t : ℝ),
    C.height i' j y ≤ C.a → 0 < t → t ≤ C.a → g (C.slide i' j (t, y)) = g y)

include hS hg hslide

/-- On a wall the value and the derivative of the function are those at a point of the link moved
off its walls by a smooth map. -/
theorem IsWallVector.exists_isOver {q : PointVector}
    (hq : (S.label s, q) ∈ X.toStructuredShape.linkVectors i (linkIdx h))
    (hw : C.IsWallVector h ⟨s, 0⟩ q w) :
    ∃ w', C.IsOver h s (mapFirst (pushIn (C.a / 2)) (i - j) q.1)
        (fun p => if p < (i : ℕ) - j then deriv (pushIn (C.a / 2)) (q.1 p) * q.2 p else q.2 p) w' ∧
      g w'.1 = g w.1 ∧ (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) g w'.1 w'.2 : ℝ) =
        mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) g w.1 w.2 := by
  have ha := C.pos
  have ha2 := half_pos ha
  obtain ⟨⟨h1, h2⟩, h3⟩ := hw
  refine IsOver.exists_congr hS h hg hslide
    ⟨⟨h1, offWalls_mem_openLinkPoints h (fun p hp => nonneg_of_mem_linkVectors hq hp) h1, h2⟩, h3⟩
    le_rfl (fun p hp => ⟨(if_neg hp.not_gt).trans (if_neg hp.not_gt).symm, if_neg hp.not_gt⟩)
    fun p hp => ?_
  simp only [offWalls, mapFirst, if_pos hp]
  rcases le_or_gt C.a (q.1 p) with h | h
  · exact Or.inl ⟨by rw [pushIn_of_two_mul_le ha2 (by linarith), squeeze_of_le h], by
      rw [deriv_pushIn ha2 (by linarith), one_mul]⟩
  · exact Or.inr ⟨squeeze_lt h, ha2.trans_le (le_pushIn ha2),
      (pushIn_le_max ha2).trans_lt (max_lt (half_lt_self ha) h)⟩

/-- Near a point of a link the function is, on the walls, a continuous family of smooth
functions. -/
theorem exists_isSmoothFamily_near {N : ℕ} {e : Fin N → ℝ}
    (he : (extendZero N e, s) ∈ S.linkPoints i (linkIdx h)) :
    ∃ (U : Set (S.Stratum i.succ)) (O : Set (Fin N → ℝ))
      (Ψ : S.Stratum i.succ → (Fin N → ℝ) → (Fin 1 → ℝ)), IsOpen U ∧ s ∈ U ∧ IsOpen O ∧ e ∈ O ∧
      IsSmoothFamily U Ψ ∧ ∀ s' ∈ U, ∀ e₁ ∈ O, ∀ u₁ w,
        (S.label s', (extendZero N e₁, extendZero N u₁)) ∈
          X.toStructuredShape.linkVectors i (linkIdx h) →
        C.IsWallVector h ⟨s', 0⟩ (extendZero N e₁, extendZero N u₁) w →
        Ψ s' e₁ = (fun _ => g w.1) ∧ fderiv ℝ (Ψ s') e₁ u₁ =
          fun _ => mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) g w.1 w.2 := by
  have ha := C.pos
  have ha2 := half_pos ha
  have hσ : (mapFirst (pushIn (C.a / 2)) (i - j) (extendZero N e), s) ∈
      S.linkPoints i (linkIdx h) := by
    obtain ⟨⟨⟨e', b, ⟨a, v⟩⟩, z⟩, hz, he⟩ := he
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 he
    obtain ⟨v', hv'⟩ := S.exists_frame_eq s v
    rw [← hv'] at hz
    exact ⟨_, C.mapFirst_mem_link h (fun t ht => pushIn_of_two_mul_le ha2 (by linarith))
      (fun t ht => ⟨ha2.trans_le (le_pushIn ha2),
        (pushIn_le_max ha2).trans_lt (max_lt (half_lt_self ha) ht)⟩) hz le_rfl,
      Prod.ext (congrArg (fun y => y.proj) hv') rfl⟩
  have hσ' : (⟨_, hσ⟩ : S.linkPoints i (linkIdx h)) ∈ S.openLinkPoints i (linkIdx h) := by
    intro i' hi'
    change mapFirst (pushIn (C.a / 2)) (i - j) (extendZero N e) (radialCoord i i') ≠ 0
    rw [mapFirst, if_pos (radialCoord_lt_sub hi')]
    exact (ha2.trans_le (le_pushIn ha2)).ne'
  obtain ⟨_, _, _, H⟩ := hS.smooth i (linkIdx h) ⟨s⟩
  obtain ⟨U, O, N', Ψ, hU, hsU, hO, heO, hΨ, hgood⟩ := H.smooth_link g hg ⟨_, hσ⟩ hσ' (C.a / 2) ha2
    (by linarith [C.lt_width s])
  have hm := contDiff_mapFirst (contDiff_pushIn (a := C.a / 2)) (i - j) N N'
  refine ⟨U, {e | mapFirst (pushIn (C.a / 2)) (i - j) (extendZero N e) ∈ O},
    fun a e => Ψ a fun q => mapFirst (pushIn (C.a / 2)) (i - j) (extendZero N e) q, hU, hsU,
    hO.preimage (continuous_pi fun q => (continuous_apply (Fin.last q)).comp
      (contDiff_mapFirst contDiff_pushIn (i - j) N (q + 1)).continuous), heO,
    hΨ.comp (IsSmoothFamily.of_contDiff hm), fun s' hs' e₁ he₁ u₁ w hq hw => ?_⟩
  obtain ⟨w', ⟨⟨h4, h5, h6⟩, h7⟩, h8, h9⟩ := hw.exists_isOver hS C h hg hslide hq
  obtain ⟨e₂, u₂, h10, h11, h12, h13⟩ := hgood ⟨_, h4⟩ h5 he₁ hs' (by linarith [C.lt_width s'])
    w'.1 h6 _ _ h7
  have h14 : (fun q : Fin N' => mapFirst (pushIn (C.a / 2)) (i - j) (extendZero N e₁) q) = e₂ :=
    funext fun q => (congrFun h10 q).trans (dif_pos q.2)
  have h15 := (((hΨ.1 s' hs').differentiable (by simp) _).hasFDerivAt.comp e₁
    (hm.differentiable (by simp) e₁).hasFDerivAt).fderiv
  have h16 := (fderiv_mapFirst contDiff_pushIn (i - j) N N' e₁ u₁).trans
    (funext fun q => (congrFun h11 q).trans (dif_pos q.2) : _ = u₂)
  refine ⟨funext fun q => ?_, funext fun q => ?_⟩
  · rw [Subsingleton.elim q 0]
    exact (congrFun (congrArg (Ψ s') h14) 0).trans (h12.symm.trans h8)
  · rw [Subsingleton.elim q 0]
    refine (congrFun ((DFunLike.congr_fun h15 u₁).trans ?_) 0).trans ((h13 w'.2 rfl).symm.trans h9)
    rw [ContinuousLinearMap.comp_apply, h14, h16]

/-- **A smooth function that is constant along the collars** of the less deep strata is, along the
links, a continuous family of smooth functions. -/
theorem exists_isSmoothFamily (s₀ : S.Stratum i.succ) :
    ∃ (U : Set (S.Stratum i.succ)) (N : ℕ) (Ψ : S.Stratum i.succ → (Fin N → ℝ) → (Fin 1 → ℝ)),
      IsOpen U ∧ s₀ ∈ U ∧ IsSmoothFamily U Ψ ∧ ∀ v q w, v.1 ∈ U → v.2 = 0 →
        (S.label v.1, q) ∈ X.toStructuredShape.linkVectors i (linkIdx h) → C.IsWallVector h v q w →
        ∃ e u : Fin N → ℝ, q = (extendZero N e, extendZero N u) ∧ g w.1 = Ψ v.1 e 0 ∧
          mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) g w.1 w.2 = fderiv ℝ (Ψ v.1) e u 0 := by
  obtain ⟨V, N, -, hV, hsV, -, htriv, -⟩ := (X.isLinkBundle i).2.2.2 (S.label s₀)
  obtain ⟨f, f', -, -, hff, ψ, -, hψ⟩ := htriv (linkIdx h)
  have hN : ∀ a ∈ V, ∀ q, (a, q) ∈ X.toStructuredShape.linkVectors i (linkIdx h) →
      ∃ e u : Fin N → ℝ, q = (extendZero N e, extendZero N u) := fun a ha q hq => by
    obtain ⟨h1, h2⟩ := (hff a ha).2 q hq
    obtain ⟨e, u, -, h3⟩ := hψ a ha _ h1
    exact ⟨_, _, h2.symm.trans h3⟩
  let p : S.linkPoints i (linkIdx h) → S.Stratum i.succ := fun x => x.1.2
  have hp : IsProperMap p := isProperMap_iff_ultrafilter.2
    ⟨continuous_snd.comp continuous_subtype_val, fun U s hs => by
      obtain ⟨x, hx, h⟩ := S.exists_tendsto_linkPoints i (linkIdx h) U hs
      exact ⟨x, hx, h⟩⟩
  let ρ : (ℕ → ℝ) → Fin N → ℝ := fun e q => e q
  have hρe : ∀ e, ρ (extendZero N e) = e := fun e => funext fun q => dif_pos q.2
  have hρx : Continuous fun x : S.linkPoints i (linkIdx h) => ρ x.1.1 :=
    continuous_pi fun q =>
      (continuous_apply (q : ℕ)).comp (continuous_fst.comp continuous_subtype_val)
  let T : Type := {t : TangentBundle (𝓡 (n - (i.succ : ℕ))) (S.Stratum i.succ) × PointVector ×
    TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j) // S.label t.1.1 ∈ V ∧ t.1.2 = 0 ∧
      (S.label t.1.1, t.2.1) ∈ X.toStructuredShape.linkVectors i (linkIdx h) ∧
        C.IsWallVector h t.1 t.2.1 t.2.2}
  let K : Set (Fin N → ℝ) := (fun x : S.linkPoints i (linkIdx h) => ρ x.1.1) '' (p ⁻¹' {s₀})
  have hnear : ∀ O, IsOpen O → K ⊆ O → ∀ᶠ a in 𝓝 s₀, ∀ t : T, t.1.1.1 = a → ρ t.1.2.1.1 ∈ O := by
    intro O hO hKO
    filter_upwards [hp.isClosedMap.eventually_nhds_fiber s₀ (p := fun x => ρ x.1.1 ∈ O)
      fun x hx => (hO.preimage hρx).mem_nhds (hKO ⟨x, hx, rfl⟩)] with a ha t hta
    exact ha ⟨(t.1.2.1.1, t.1.1.1), X.zero_vector_mem_linkVectors i _ t.2.2.2.1⟩ hta
  have hloc : ∀ x ∈ K, ∃ (U : Set (S.Stratum i.succ)) (O : Set (Fin N → ℝ))
      (Ψ : S.Stratum i.succ → (Fin N → ℝ) → (Fin 1 → ℝ)), IsOpen U ∧ s₀ ∈ U ∧ IsOpen O ∧ x ∈ O ∧
      IsSmoothFamily U Ψ ∧ ∀ t : T, t.1.1.1 ∈ U → ρ t.1.2.1.1 ∈ O →
        Ψ t.1.1.1 (ρ t.1.2.1.1) = (fun _ => g t.1.2.2.1) ∧
          fderiv ℝ (Ψ t.1.1.1) (ρ t.1.2.1.1) (ρ t.1.2.1.2) =
            fun _ => mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) g t.1.2.2.1 t.1.2.2.2 := by
    rintro _ ⟨⟨⟨e, s⟩, hx⟩, hs, rfl⟩
    obtain rfl : s = s₀ := hs
    obtain ⟨e, rfl⟩ : ∃ e', e = extendZero N e' := by
      obtain ⟨e', u', he'⟩ := hN _ hsV _ hx
      exact ⟨e', congrArg Prod.fst he'⟩
    obtain ⟨U, O, Ψ, hU, hsU, hO, heO, hΨ, hgood⟩ :=
      C.exists_isSmoothFamily_near hS h hg hslide hx
    refine ⟨U, O, Ψ, hU, hsU, hO, show ρ (extendZero N e) ∈ O by rwa [hρe], hΨ, ?_⟩
    rintro ⟨⟨⟨s', v⟩, q, w⟩, hv, hv0, hq, hw⟩ hsU' heO'
    obtain rfl : v = 0 := hv0
    obtain ⟨e₁, u₁, rfl⟩ := hN _ hv q hq
    simp only [hρe] at heO' ⊢
    exact hgood s' hsU' e₁ heO' u₁ w hq hw
  obtain ⟨U, Ψ, hU, hsU, hΨ, hgood⟩ := exists_isSmoothFamily_of_local
    ((hp.isCompact_preimage isCompact_singleton).image hρx) hnear hloc
  refine ⟨U ∩ S.label ⁻¹' V, N, Ψ, hU.inter (hV.preimage (S.continuous_label _)), ⟨hsU, hsV⟩,
    hΨ.mono inter_subset_left, fun v q w hv hv0 hq hw => ?_⟩
  obtain ⟨e, u, rfl⟩ := hN _ hv.2 q hq
  have h1 := hgood ⟨(v, (extendZero N e, extendZero N u), w), hv.2, hv0, hq, hw⟩ hv.1
  simp only [hρe] at h1
  exact ⟨e, u, rfl, (congrFun h1.1 0).symm, (congrFun h1.2 0).symm⟩

end ConeMaps.CollarSystem

end CobordismSingularities
