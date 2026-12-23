/-
Closed curves of closed 3-manifolds are pushed off themselves and off other curves.
-/
import Canon.Lemmas.Kirby.SlideLinking
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CircleMapCover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.GeneralPosition

/-!
# Closed curves are pushed off

A closed curve in a closed oriented 3-manifold is a link.  It has a tube, and almost all small
parallels of it in the tube are off a second closed curve.  They are transverse to a surface if the
curve is, and homotopic to the curve.

## Main results

* `InstantonKnot.exists_curve_pushOff`: closed curves are pushed off themselves and other curves.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Topology Function Knot
open InstantonFloer.Admissible
open Manifold (circleDescent circleDescent_exp contMDiff_circleDescent)
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {θ : Y → ℂ} {w : Set Y} {n : ℕ} {L : Link (𝓡 3) Y n}

/-- The component of a link is the image of a map of the circle. -/
theorem range_circleDescent (L : Link (𝓡 3) Y n) (k : Fin n) :
    range (circleDescent (L k)) = range (L k) :=
  (Circle.exp_surjective.range_comp _).symm.trans
    (congrArg range (funext (circleDescent_exp (L.periodic k))))

/-- A link is given by an injective map of circles. -/
theorem injective_circleDescent (L : Link (𝓡 3) Y n) :
    Injective fun p : Fin n × Circle => circleDescent (L p.1) p.2 := fun p q e => by
  obtain ⟨h1, m, hm⟩ := L.injective e
  refine Prod.ext h1 ?_
  rw [← Circle.exp_arg p.2, ← Circle.exp_arg q.2, Circle.exp_eq_exp]
  exact ⟨m, by linarith⟩

/-- Transverse curves are links. -/
theorem isTransverseCurve_iff_exists_link [IsManifold (𝓡 3) ∞ Y] [T2Space Y] :
    IsTransverseCurve (𝓡 3) θ w ↔ ∃ n, ∃ L : Link (𝓡 3) Y n, L.carrier = w ∧
      ∀ k t, θ (L k t) = 1 → Manifold.angularForm (𝓡 3) θ (L k t)
        (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L k) t (1 : ℝ)) ≠ 0 := by
  constructor
  · rintro ⟨n, c, hc, hdisj, rfl, hv⟩
    refine ⟨n,
      { toFun := fun k t => c k (Circle.exp t)
        contMDiff' := fun k => (c k).contMDiff.comp contMDiff_circleExp
        periodic' := fun k t => congrArg (c k) (Circle.exp_add_two_pi t)
        mfderiv_ne_zero' := fun k t h => (hv k t).1 (by rw [h]; rfl)
        injective' := fun k l s t h => by
          obtain rfl : k = l := by
            by_contra hkl
            exact disjoint_left.1 (hdisj hkl) (mem_range_self (Circle.exp s)) ⟨_, h.symm⟩
          obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hc k).injective h)
          exact ⟨rfl, m, by rw [hm]; ring⟩ }, iUnion_congr fun k => ?_, fun k t => (hv k t).2⟩
    exact (Circle.exp_surjective.range_comp _ : range (c k ∘ Circle.exp) = _)
  · rintro ⟨n, L, rfl, hL⟩
    have hs : ∀ k, ContMDiff (𝓡 1) (𝓡 3) ∞ (circleDescent (L k)) := fun k =>
      contMDiff_circleDescent (L.contMDiff k) (L.periodic k)
    refine ⟨n, fun k => ⟨_, hs k⟩, fun k => ((hs k).continuous.isClosedEmbedding fun z z' e =>
      congrArg Prod.snd (injective_circleDescent L (a₁ := (k, z)) (a₂ := (k, z')) e)).isEmbedding,
      fun k l hkl => disjoint_left.2 ?_, iUnion_congr fun k => (range_circleDescent L k).symm,
      fun k t => ?_⟩
    · rintro _ ⟨z, rfl⟩ ⟨z', e⟩
      exact hkl (L.injective e).1.symm
    · have key : ∀ γ : ℝ → Y, γ = L k → mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) ≠ 0 ∧ (θ (γ t) = 1 →
          Manifold.angularForm (𝓡 3) θ (γ t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) ≠ 0) := by
        rintro _ rfl
        exact ⟨fun h => L.mfderiv_ne_zero k t (ContinuousLinearMap.ext_ring h), hL k t⟩
      exact key _ (funext (circleDescent_exp (L.periodic k)))

/-- The discs of a tube that meet a closed set in them are closed. -/
theorem isClosed_discs {X : Type*} [TopologicalSpace X] {F : ℝ × ℂ → X} (hF : Continuous F)
    (hp : ∀ v, Periodic (fun t => F (t, v)) (2 * Real.pi)) {A : Set X} (hA : IsClosed A) :
    IsClosed {v | ∃ t, F (t, v) ∈ A} := by
  have h1 : IsClosed {p : Icc (0 : ℝ) (2 * Real.pi) × ℂ | F (p.1, p.2) ∈ A} :=
    hA.preimage (hF.comp (by fun_prop))
  convert isClosedMap_snd_of_compactSpace _ h1
  ext v
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨u, hu, htu⟩ := (hp v).exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨(⟨u, Ico_subset_Icc_self hu⟩, v), (show F (u, v) ∈ A from htu ▸ ht), rfl⟩
  · rintro ⟨⟨t, v⟩, ht, rfl⟩
    exact ⟨t, ht⟩

/-- Small parallels of a transverse link are transverse. -/
theorem eventually_isTransverse (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (T : Tube L)
    (hL : ∀ k t, θ (L k t) = 1 → Manifold.angularForm (𝓡 3) θ (L k t)
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L k) t (1 : ℝ)) ≠ 0) :
    ∀ᶠ v in 𝓝 (0 : ℂ), ∀ k t, θ (T k (t, v)) = 1 → Manifold.angularForm (𝓡 3) θ (T k (t, v))
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T k (s, v)) t (1 : ℝ)) ≠ 0 := by
  have hs : ∀ k, ContDiff ℝ ∞ (θ ∘ T k) := fun k => by
    have h := hθ.comp (T.contMDiff k)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff
  let D : Fin n → ℝ × ℂ → ℝ := fun k p => (2 * Real.pi)⁻¹ *
    (conj (θ (T k p)) * fderiv ℝ (θ ∘ T k) p (1, 0)).im
  have hD : ∀ k t v, Manifold.angularForm (𝓡 3) θ (T k (t, v))
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T k (s, v)) t (1 : ℝ)) = D k (t, v) :=
      fun k t v => by
    have h1 := (hθ.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (((T.sectionLink fun _ => v).contMDiff k).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := ((hs k).differentiable (by simp) (t, v)).hasFDerivAt.comp (𝕜 := ℝ) t
      (hasFDerivAt_prodMk_left t v)
    exact congrArg (fun A => (2 * Real.pi)⁻¹ * (conj (θ (T k (t, v))) * (A (1 : ℝ) : ℂ)).im)
      (hasMFDerivAt_unique h1 h2.hasMFDerivAt)
  simp only [hD]
  rw [Filter.eventually_all]
  intro k
  have hc : Continuous fun p => (θ (T k p), D k p) :=
    (hs k).continuous.prodMk <| continuous_const.mul <| Complex.continuous_im.comp <|
      (Complex.continuous_conj.comp (hs k).continuous).mul <|
        ((hs k).continuous_fderiv (by simp)).clm_apply continuous_const
  have hp : ∀ v, Periodic (fun t => (θ (T k (t, v)), D k (t, v))) (2 * Real.pi) := fun v t => by
    have h1 : (fun p => (θ ∘ T k) (p + (2 * Real.pi, 0))) = θ ∘ T k := funext fun ⟨a, b⟩ =>
      congrArg θ (by simpa using T.periodic k a b)
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := θ ∘ T k) (x := (t, v)) (2 * Real.pi, 0)
    rw [h1, Prod.mk_add_mk, add_zero] at h2
    simp only [D, T.periodic, h2]
  have h3 := isClosed_discs hc hp (isClosed_singleton (x := ((1 : ℂ), (0 : ℝ))))
  refine (h3.isOpen_compl.eventually_mem ?_).mono fun v hv t h1 h2 => hv ⟨t, Prod.ext h1 h2⟩
  rintro ⟨t, ht⟩
  have h4 : ∀ γ : ℝ → Y, γ = L k → θ (γ t) = 1 → Manifold.angularForm (𝓡 3) θ (γ t)
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) ≠ 0 := by
    rintro _ rfl
    exact hL k t
  exact h4 _ (funext (T.core k)) (congrArg Prod.fst ht)
    ((hD k t 0).trans (congrArg Prod.snd ht))

/-- Parallels of a link have the same signs. -/
theorem hasSign_sectionLink [T2Space Y] {ρ : PathTransport Y ℤˣ} {ε : ℤˣ} (T : Tube L)
    (v : Fin n → ℂ) (h : HasSign ρ L.carrier ε) : HasSign ρ (T.sectionLink v).carrier ε := by
  let S : ℝ → Link (𝓡 3) Y n := fun s => T.sectionLink fun k => s • v k
  let F : Fin n × unitInterval × Circle → Y := fun p => circleDescent (S p.2.1 p.1) p.2.2
  have hF : Continuous F := continuous_prod_of_discrete_left.2 fun k => by
    have hq : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) Circle.exp) :=
      IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
        Circle.isCoveringMap_exp.isOpenMap⟩
    refine hq.continuous_comp_iff.1 ?_
    convert (T.contMDiff k).continuous.comp
      (by fun_prop : Continuous fun x : unitInterval × ℝ => (x.2, (x.1 : ℝ) • v k))
    ext x
    exact circleDescent_exp ((S x.1).periodic k) x.2
  have hc : ∀ s, Continuous fun p : Fin n × Circle => F (p.1, s, p.2) := fun s =>
    hF.comp (by fun_prop)
  have hr : ∀ s : unitInterval, (fun p : Fin n × Circle => F (p.1, s, p.2)) '' univ =
      (S s).carrier := fun s => by
    ext y
    simp only [image_univ, Link.carrier, mem_iUnion, ← range_circleDescent]
    exact Prod.exists
  have h0 : S 0 = L := Link.ext fun k t => by simp [S, Tube.sectionLink_apply, T.core]
  have h1 : S 1 = T.sectionLink v := Link.ext fun k t => by simp [S]
  have h2 : (⟨_, hc 0⟩ : C(Fin n × Circle, Y)).Homotopic ⟨_, hc 1⟩ :=
    ⟨{ toFun := fun p => F (p.2.1, p.1, p.2.2)
       continuous_toFun := hF.comp (by fun_prop)
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl }⟩
  have h3 := HasSign.image_of_homotopic (ρ := ρ) (ε := ε) h2 isCompact_univ
    (injective_circleDescent (S (0 : unitInterval))).injOn
    (injective_circleDescent (S (1 : unitInterval))).injOn
  simp only [ContinuousMap.coe_mk, hr] at h3
  simpa [h0, h1, h] using h3

/-- **A closed curve is pushed off** itself and off another closed curve. -/
theorem exists_curve_pushOff [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    (o : Manifold.Orientation (𝓡 3) Y) {θ' : Y → ℂ} (hθ : IsCircleMap θ)
    {δ : Set Y} (hw : IsTransverseCurve (𝓡 3) θ w) (ho : Odd (w ∩ {y | θ y = 1}).ncard)
    (hδ : IsTransverseCurve (𝓡 3) θ' δ) :
    ∃ κ, IsTransverseCurve (𝓡 3) θ κ ∧ Odd (κ ∩ {y | θ y = 1}).ncard ∧ Disjoint κ w ∧
      Disjoint κ δ ∧ ∀ ρ ε, HasSign ρ w ε → HasSign ρ κ ε := by
  obtain ⟨n, L, rfl, hL⟩ := isTransverseCurve_iff_exists_link.1 hw
  obtain ⟨m, c, -, -, rfl, -⟩ := hδ
  obtain ⟨T⟩ := L.nonempty_tube_of_compactSpace o
  have hB : Dense (⋂ p : Fin n × Fin m, {v | ∃ t, T p.1 (t, v) ∈ range (c p.2)}ᶜ) :=
    dense_iInter_of_isOpen (fun p => (isClosed_discs (T.continuous p.1)
      (fun v t => T.periodic p.1 t v)
        (isCompact_range (c p.2).contMDiff.continuous).isClosed).isOpen_compl) fun p =>
          dense_compl_disc (I := 𝓡 1) (by simp) T p.1 (c p.2).contMDiff
  obtain ⟨v, ⟨hv, hv0⟩, hκ⟩ := (hB.sdiff_singleton 0).inter_nhds_nonempty
    (eventually_isTransverse hθ.contMDiff T hL)
  have hκ' : IsTransverseCurve (𝓡 3) θ (T.sectionLink fun _ => v).carrier :=
    isTransverseCurve_iff_exists_link.2 ⟨n, _, rfl, hκ⟩
  refine ⟨_, hκ', ?_, ?_, ?_, fun ρ ε => hasSign_sectionLink T _⟩
  · obtain ⟨ρ, hρ, -⟩ := exists_pathTransport_of_isCircleMap hθ
    have h1 := (hasSign_sectionLink T (fun _ => v) (hρ _ hw)).unique (hρ _ hκ')
    rw [ho.neg_one_pow] at h1
    exact Nat.not_even_iff_odd.1 fun h2 => absurd (h1.trans h2.neg_one_pow) (by decide)
  · refine disjoint_iUnion_left.2 fun k => disjoint_iUnion_right.2 fun l => disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hv0 (T.injective ((T.core l t).trans ht)).2.1.symm
  · refine disjoint_iUnion_left.2 fun k => disjoint_iUnion_right.2 fun l => disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ h1
    exact mem_iInter.1 hv (k, l) ⟨s, h1⟩

end FurtherProofs.InstantonKnot
