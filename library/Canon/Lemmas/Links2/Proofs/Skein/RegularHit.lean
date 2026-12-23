import Canon.Geometry.Manifold.Transversality
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.RegularHit
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Regular hits of a moving curve and transversality

A family of points with two parameters hits a curve regularly, in the sense of the proofs, when
the point is interior and the two velocities of the family and that of the curve are linearly
independent. In a manifold of dimension three this is transversality.

## Main results

* `Published2.Links.RegularHit.forall_isRegularHit_iff`: for every set of parameters of the family
  all hits there are regular exactly when they are interior and the family is transverse to the
  curve throughout the set.
* `Published2.Links.RegularHit.isRegularHit_iff`: the statement for one hit, where the pair of the
  family and the curve is transverse to the diagonal.
* `Published2.Links.RegularHit.not_isTransverseOn`: in other dimensions no hit has both properties.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Published2.Links.RegularHit

open Canon.Skein
open Canon (curveVelocity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The span of three vectors. -/
theorem span_range (a b c : E) :
    Submodule.span ℝ (range ![a, b, c]) = Submodule.span ℝ {a, b} ⊔ Submodule.span ℝ {c} := by
  rw [← Submodule.span_union]
  congr 1
  ext v
  simp [eq_comm]
  tauto

/-- In dimension three, three vectors are independent exactly when they generate the space. -/
theorem linearIndependent_iff (hE : finrank ℝ E = 3) (a b c : E) :
    LinearIndependent ℝ ![a, b, c] ↔ Submodule.span ℝ {a, b} ⊔ Submodule.span ℝ {c} = ⊤ := by
  rw [← span_range]
  exact ⟨fun h => h.span_eq_top_of_card_eq_finrank (by simp [hE]),
    fun h => linearIndependent_of_top_le_span_of_card_eq_finrank h.ge (by simp [hE])⟩

/-- Three independent vectors that generate the space exist in dimension three only. -/
theorem finrank_eq_three {a b c : E} (h : LinearIndependent ℝ ![a, b, c])
    (hs : Submodule.span ℝ {a, b} ⊔ Submodule.span ℝ {c} = ⊤) : finrank ℝ E = 3 := by
  have hc := finrank_span_eq_card h
  rw [span_range, hs, finrank_top] at hc
  simpa using hc

/-- The image of a linear map of the plane. -/
theorem range_eq_span (D : ℝ × ℝ →L[ℝ] E) :
    LinearMap.range (D : ℝ × ℝ →ₗ[ℝ] E) = Submodule.span ℝ {D (1, 0), D (0, 1)} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    refine Submodule.mem_span_pair.2 ⟨v.1, v.2, ?_⟩
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

/-- The image of a linear map of the line. -/
theorem range_eq_span_singleton (D : ℝ →L[ℝ] E) :
    LinearMap.range (D : ℝ →ₗ[ℝ] E) = Submodule.span ℝ {D 1} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨1, rfl⟩)
  rintro _ ⟨v, rfl⟩
  refine Submodule.mem_span_singleton.2 ⟨v, ?_⟩
  rw [← map_smul, smul_eq_mul, mul_one]
  rfl

/-- The two velocities of a family generate the image of its derivative. -/
theorem range_mfderiv {f : ℝ × ℝ → M} {p : ℝ × ℝ} (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f p) :
    (LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p :
        TangentSpace 𝓘(ℝ, ℝ × ℝ) p →ₗ[ℝ] TangentSpace I (f p)) : Submodule ℝ E) =
      Submodule.span ℝ {(curveVelocity I (fun s => f (s, p.2)) p.1 : E),
        (curveVelocity I (fun t => f (p.1, t)) p.2 : E)} := by
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I f p
  have e : ∀ (g : ℝ → ℝ × ℝ) (r : ℝ) (v : ℝ × ℝ), HasDerivAt g v r → g r = p →
      (curveVelocity I (fun s => f (g s)) r : E) = D v := by
    rintro g r v hg rfl
    have h := mfderiv_comp_apply (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I) r hf
      hg.differentiableAt.mdifferentiableAt (1 : ℝ)
    refine h.trans (congrArg D ?_)
    rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
    exact one_smul ℝ v
  rw [e (fun s => (s, p.2)) p.1 (1, 0) (hasDerivAt_slice' _ _) rfl,
    e (fun t => (p.1, t)) p.2 (0, 1) (hasDerivAt_slice _ _) rfl]
  exact range_eq_span D

/-- At a hit the three velocities generate the tangent space exactly when the images of the two
derivatives do. -/
theorem sup_range_eq_top_iff {f : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f p) (k : ℝ → M) (u : ℝ) :
    (LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p :
        TangentSpace 𝓘(ℝ, ℝ × ℝ) p →ₗ[ℝ] TangentSpace I (f p)) : Submodule ℝ E) ⊔
      LinearMap.range (mfderiv 𝓘(ℝ) I k u : TangentSpace 𝓘(ℝ) u →ₗ[ℝ] TangentSpace I (k u)) = ⊤ ↔
    Submodule.span ℝ {(curveVelocity I (fun s => f (s, p.2)) p.1 : E),
      (curveVelocity I (fun t => f (p.1, t)) p.2 : E)} ⊔
        Submodule.span ℝ {(curveVelocity I k u : E)} = ⊤ :=
  Eq.congr_left (congrArg₂ (· ⊔ ·) (range_mfderiv hf)
    (range_eq_span_singleton (E := E) (mfderiv 𝓘(ℝ) I k u)))

/-! ### Hits -/

/-- **Regular hits are transverse hits.** In a manifold of dimension three all hits of a
differentiable family, at the parameters of a set, with a differentiable curve are regular exactly
when they are interior points and the family is transverse to the curve throughout the set. -/
theorem forall_isRegularHit_iff (hE : finrank ℝ E = 3) {Φ : ℝ × ℝ → TangentBundle I M}
    {k : ℝ → M} {X : Set (ℝ × ℝ)}
    (hΦ : ∀ p ∈ X, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun p => (Φ p).proj) p)
    (hk : ∀ u, MDifferentiableAt 𝓘(ℝ) I k u) :
    (∀ p ∈ X, ∀ u, IsRegularHit I Φ k (p.1, p.2, u)) ↔
      (∀ p ∈ X, ∀ u, (Φ p).proj = k u → I.IsInteriorPoint (k u)) ∧
        Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) I 𝓘(ℝ) (fun p => (Φ p).proj) k X := by
  have key := fun p (hp : p ∈ X) u => (linearIndependent_iff hE _ _ _).trans
    (sup_range_eq_top_iff (hΦ p hp) k u).symm
  exact ⟨fun h => ⟨fun p hp u e => (h p hp u e).1,
      fun p hp u e => ⟨hΦ p hp, hk u, (key p hp u).1 (h p hp u e).2⟩⟩,
    fun h p hp u e => ⟨h.1 p hp u e, (key p hp u).2 (h.2 p hp u e).2.2⟩⟩

/-- Two linear maps generate a space exactly when the pair of them is transverse to the
diagonal. -/
theorem sup_range_prod_eq_top_iff (D : ℝ × ℝ →L[ℝ] E) (D' : ℝ →L[ℝ] E) :
    LinearMap.range (((D.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))).prod
      (D'.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) :
        ℝ × ℝ × ℝ →L[ℝ] E × E) : ℝ × ℝ × ℝ →ₗ[ℝ] E × E) ⊔
      LinearMap.range (((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E) :
        E →L[ℝ] E × E) : E →ₗ[ℝ] E × E) = ⊤ ↔
    LinearMap.range (D : ℝ × ℝ →ₗ[ℝ] E) ⊔ LinearMap.range (D' : ℝ →ₗ[ℝ] E) = ⊤ := by
  simp only [Submodule.eq_top_iff', Submodule.mem_sup, LinearMap.mem_range]
  constructor
  · intro h v
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨w, rfl⟩, e⟩ := h (v, 0)
    have e₁ : D (a.1, a.2.1) + w = v := congrArg Prod.fst e
    have e₂ : D' a.2.2 + w = 0 := congrArg Prod.snd e
    refine ⟨_, ⟨(a.1, a.2.1), rfl⟩, _, ⟨-a.2.2, rfl⟩, ?_⟩
    show D (a.1, a.2.1) + D' (-a.2.2) = v
    rw [map_neg, ← e₁, eq_neg_of_add_eq_zero_right e₂]
  · rintro h ⟨v, w⟩
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, e⟩ := h (v - w)
    have e' : D a + D' b = v - w := e
    refine ⟨_, ⟨(a.1, a.2, -b), rfl⟩, _, ⟨v - D a, rfl⟩, ?_⟩
    refine Prod.ext (add_sub_cancel (D a) v) ?_
    show D' (-b) + (v - D a) = w
    rw [map_neg, eq_sub_of_add_eq' e']
    abel

/-- **One regular hit.** In a manifold of dimension three the hit of a family at `(s, t)` with a
curve at `u` is regular exactly when it is interior and the map that sends `(s, t, u)` to the point
of the family and the point of the curve is transverse to the diagonal at these parameters. -/
theorem isRegularHit_iff (hE : finrank ℝ E = 3) {Φ : ℝ × ℝ → TangentBundle I M} {k : ℝ → M}
    {q : ℝ × ℝ × ℝ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun p => (Φ p).proj) (q.1, q.2.1))
    (hk : MDifferentiableAt 𝓘(ℝ) I k q.2.2) :
    IsRegularHit I Φ k q ↔
      ((Φ (q.1, q.2.1)).proj = k q.2.2 → I.IsInteriorPoint (k q.2.2)) ∧
        Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod I) I
          (fun r => ((Φ (r.1, r.2.1)).proj, k r.2.2)) (fun x => (x, x)) {q} := by
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => (Φ p).proj) (q.1, q.2.1)
  let D' : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I k q.2.2
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let L' : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let F : ℝ × ℝ × ℝ → M × M := fun r => ((Φ (r.1, r.2.1)).proj, k r.2.2)
  have hF : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod I) F q ((D.comp L).prod (D'.comp L')) :=
    (HasMFDerivAt.comp (f := L) q hΦ.hasMFDerivAt L.hasMFDerivAt).prodMk
      (HasMFDerivAt.comp (f := L') q hk.hasMFDerivAt L'.hasMFDerivAt)
  have hd : ∀ x : M, HasMFDerivAt I (I.prod I) (fun x : M => (x, x)) x
      ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) := fun x =>
    (hasMFDerivAt_id x).prodMk (hasMFDerivAt_id x)
  have key := (linearIndependent_iff hE _ _ _).trans ((sup_range_eq_top_iff hΦ k q.2.2).symm.trans
    (sup_range_prod_eq_top_iff D D').symm)
  constructor
  · intro h
    refine ⟨fun e => (h e).1, fun r hr x e => ?_⟩
    obtain rfl : q = r := (mem_singleton_iff.1 hr).symm
    refine ⟨hF.mdifferentiableAt, (hd x).mdifferentiableAt, ?_⟩
    change LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod I) F q).toLinearMap ⊔ _ = ⊤
    rw [hF.mfderiv, (hd x).mfderiv]
    exact key.1 (h ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)).2
  · rintro ⟨h, h'⟩ e
    have hT := (h' q rfl (k q.2.2) (Prod.ext e rfl)).2.2
    change LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod I) F q).toLinearMap ⊔ _ = ⊤ at hT
    rw [hF.mfderiv, (hd _).mfderiv] at hT
    exact ⟨h e, key.2 hT⟩

/-- **Other dimensions.** In a manifold of another dimension than three no hit is regular and
transverse: independence of the three velocities needs at least three dimensions, and transversality
at most three. -/
theorem not_isTransverseOn (hE : finrank ℝ E ≠ 3) {Φ : ℝ × ℝ → TangentBundle I M} {k : ℝ → M}
    {q : ℝ × ℝ × ℝ} (he : (Φ (q.1, q.2.1)).proj = k q.2.2) (h : IsRegularHit I Φ k q) :
    ¬ Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) I 𝓘(ℝ) (fun p => (Φ p).proj) k {(q.1, q.2.1)} := by
  intro hT
  obtain ⟨hΦ, -, ht⟩ := hT _ rfl q.2.2 he
  exact hE (finrank_eq_three (h he).2 ((sup_range_eq_top_iff hΦ k q.2.2).1 ht))

end Published2.Links.RegularHit
