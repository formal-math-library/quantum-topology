/-
A regular triangle of a piece with thin triangles is a regular triangle.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.Intertwining
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.PairSections
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieceSection
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSections
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularTransport
import Canon.Lemmas.FloerAnalysis.TRI.VertexPieces

/-!
# Regularity of glued triangles

In a product chart family the equation at a glued triangle has as parts the equation of the piece
and that of the product of the thin triangles.  An element of the kernel of its linearisation so
has its first part in the kernel at the triangle of the piece, which is zero when that triangle is
regular of index zero, and its further part in the kernel at the thin triangles, which is zero.
An operator of index zero without kernel is onto, so the glued triangle is regular.

## Main results

* `FloerTheory.BorderedUniqueness.IsThinTriangles.eq_zero_of_fderiv`: the thin kernel is zero.
* `FloerTheory.BorderedUniqueness.IsTriangleBlock.isRegularTriangle_glueTriangle`: the glued
  triangle is regular.
-/

open Set Metric Filter MeasureTheory SymmetricProductSpace HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d m : ℕ} {e : OpenPartialHomeomorph S S'} {U P₀ : Set S'}
  {α β γ : Fin m → Circle → S'} {xL yL vL : Fin m → S'}
  {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The product of thin triangles solves the equation of the complex structure. -/
theorem IsThinTriangles.puncturedMap_eq_zero (h : IsThinTriangles U P₀ α β γ xL yL vL Ψ)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ (diskExtension (thinPart Ψ)) puncturedTriangle)
    {Φ : (ℝ × ℝ) × (Fin m → ℂ) → SymmetricProductSpace S' m}
    {Θ : (ℝ × ℝ) × SymmetricProductSpace S' m → Fin m → ℂ} {V : Set ((ℝ × ℝ) × (Fin m → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S' m)} {ρ R : ℝ}
    (hΦ : IsTriangleChart (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      (SymmetricProductSpace.mk xL) (SymmetricProductSpace.mk yL) (SymmetricProductSpace.mk vL)
      Φ Θ V W ρ R)
    {ξ : PuncturedSections m isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (rep ξ) (thinPart Ψ)) :
    puncturedMap (triangleLead Φ (smulIFamily S' m)) (triangleZero Φ (smulIFamily S' m))
      (0, ξ) = 0 := by
  refine puncturedMap_eq_zero_of_section hΦ (fun z _ q w => ?_) hsm (fun z hz => ?_) hξ
  · show Complex.I • Complex.I • (show Fin m → ℂ from w) = -(show Fin m → ℂ from w)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  · exact h.isHolomorphicDisk_thinPart.2 z hz

/-- **The kernel at the product of thin triangles is zero.** -/
theorem IsThinTriangles.eq_zero_of_fderiv (h : IsThinTriangles U P₀ α β γ xL yL vL Ψ)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ (diskExtension (thinPart Ψ)) puncturedTriangle)
    {Φ : (ℝ × ℝ) × (Fin m → ℂ) → SymmetricProductSpace S' m}
    {Θ : (ℝ × ℝ) × SymmetricProductSpace S' m → Fin m → ℂ} {V : Set ((ℝ × ℝ) × (Fin m → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S' m)} {ρ R R₁ : ℝ}
    (hΦ : IsTriangleChart (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      (SymmetricProductSpace.mk xL) (SymmetricProductSpace.mk yL) (SymmetricProductSpace.mk vL)
      Φ Θ V W ρ R)
    (hab : IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
      (triangleLead Φ (smulIFamily S' m)) (triangleZero Φ (smulIFamily S' m)))
    {ξ : PuncturedSections m isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (rep ξ) (thinPart Ψ))
    {δ : PuncturedSections m isSpaced_zero p}
    (hδ : ((fderiv ℝ (puncturedMap (triangleLead Φ (smulIFamily S' m))
        (triangleZero Φ (smulIFamily S' m))) (0, ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) _)) δ = 0) : δ = 0 := by
  choose χ hχ hst using h.exists_straight
  choose σa σb σc La Lb Lc mx my mv hσa hσc hσb hLac hLcc hLbc hLa hLc hLb hmx hmy hmv hm using
    fun k => (hst k).exists_angles
  obtain ⟨hα, hβ, hγ⟩ := h.isCurveFamily
  have hsrc : ∀ k z, z ∈ closedBall (0 : ℂ) 1 → diskExtension (Ψ k) z ∈ (χ k).source :=
    fun k z hz => by rw [StripDisc.diskExtension_apply hz]; exact (hst k).mem_source _
  have hexp : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have hinv : ∀ k (t : ℝ), (χ k).symm (χ k (diskExtension (Ψ k) (Complex.exp (t * Complex.I)))) =
      diskExtension (Ψ k) (Complex.exp (t * Complex.I)) :=
    fun k t => (χ k).left_inv (hsrc k _ (hexp t))
  refine eq_zero_of_fderiv_slice_productTriangle hp hp' (h := fun k => ⇑(χ k).symm)
    (O := fun k => (χ k).target) (χ := fun k _ => χ k) (w := fun k z => χ k (diskExtension (Ψ k) z))
    (fun k => isImmersedChart_of_mem_maximalAtlas (hχ k)) (fun k => ?_)
    (fun k z hz => (χ k).map_source (hsrc k z hz)) (fun i j hij => ?_) hα hβ hγ 1 1 1
    (σa := fun t k => σa k t) (σb := fun t k => σb k t) (σc := fun t k => σc k t)
    (La := fun t k => La k t) (Lb := fun t k => Lb k t) (Lc := fun t k => Lc k t)
    (fun t ht k => (hσa k t ht).trans (hinv k t).symm)
    (fun t ht k => (hσc k t ht).trans (hinv k t).symm)
    (fun t ht k => (hσb k t ht).trans (hinv k t).symm) hLac hLcc hLbc
    (fun t ht k => hLa k t ht) (fun t ht k => hLc k t ht) (fun t ht k => hLb k t ht)
    (mx := mx) (my := my) (mv := mv) hmx hmy hmv hm hΦ hab (fun z => ?_) hξ
    (h.puncturedMap_eq_zero hsm hΦ hξ) ?_
  · exact (χ k).continuousOn.comp (StripDisc.continuousOn_diskExtension) fun z hz => hsrc k z hz
  · refine (h.disjoint hij).mono ?_ ?_ <;>
    · rintro _ ⟨z, hz, rfl⟩
      simp only [Function.comp_apply, OpenPartialHomeomorph.left_inv _ (hsrc _ z hz)]
      rw [StripDisc.diskExtension_apply hz]
      exact mem_range_self _
  · rw [thinPart_apply]
    refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    show Ψ k z = (χ k).symm (χ k (diskExtension (Ψ k) z))
    rw [(χ k).left_inv (hsrc k z z.2), StripDisc.diskExtension_apply z.2]
  · have hz := mem_puncturedDomain_of_isTriangleSection hΦ.radius_pos
      (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ
    have hd := ((contDiffOn_puncturedMap hp hp' hab).contDiffAt
      ((isOpen_puncturedDomain hp hp' hab.isOpen ρ).mem_nhds hz)).differentiableAt (by simp)
    exact ((hd.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right 0 ξ)).fderiv).symm ▸ hδ

/-- **Regularity from the parts.**  An equation of index zero whose parts are equations with zeros
without kernel has a regular zero. -/
theorem isRegularZero_of_parts {n n' : ℕ} {C : Finset ℝ} {hC : IsSpaced C} {ρ R R₁ R₂ : ℝ}
    {a : TR.LeadCoeff (n + n') (EuclideanSpace ℝ (Fin 0))}
    {b : TR.ZeroCoeff (n + n') (EuclideanSpace ℝ (Fin 0))}
    {a₁ : TR.LeadCoeff n (EuclideanSpace ℝ (Fin 0))}
    {b₁ : TR.ZeroCoeff n (EuclideanSpace ℝ (Fin 0))}
    {a₂ : TR.LeadCoeff n' (EuclideanSpace ℝ (Fin 0))}
    {b₂ : TR.ZeroCoeff n' (EuclideanSpace ℝ (Fin 0))}
    (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C univ ρ R a b)
    (h₁ : IsPuncturedCoeff C univ ρ R₁ a₁ b₁) (h₂ : IsPuncturedCoeff C univ ρ R₂ a₂ b₂)
    {T₁ : PuncturedSections (n + n') hC p →L[ℝ] PuncturedSections n hC p}
    {T₂ : PuncturedSections (n + n') hC p →L[ℝ] PuncturedSections n' hC p}
    (hT₁ : ∀ η, (⇑(T₁ η : Lp (TR.Jet n) p (puncturedMeasure C)) =ᵐ[puncturedMeasure C]
        fun x => Stab.jetLift (leftCLM n n')
          ((η : Lp (TR.Jet (n + n')) p (puncturedMeasure C)) x)) ∧
      ∀ x, rep (T₁ η) x = leftCLM n n' (rep η x))
    (hT₂ : ∀ η, (⇑(T₂ η : Lp (TR.Jet n') p (puncturedMeasure C)) =ᵐ[puncturedMeasure C]
        fun x => Stab.jetLift (rightCLM n n')
          ((η : Lp (TR.Jet (n + n')) p (puncturedMeasure C)) x)) ∧
      ∀ x, rep (T₂ η) x = rightCLM n n' (rep η x))
    (hf₁ : ∀ x ∈ puncturedStrip C, ∀ v ∈ ball (0 : Fin (n + n') → ℂ) ρ,
      ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))),
      (∀ w, a₁ x (z, leftCLM n n' v) (leftCLM n n' w) = leftCLM n n' (a x (z, v) w)) ∧
        b₁ x (z, leftCLM n n' v) = leftCLM n n' (b x (z, v)))
    (hf₂ : ∀ x ∈ puncturedStrip C, ∀ v ∈ ball (0 : Fin (n + n') → ℂ) ρ,
      ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))),
      (∀ w, a₂ x (z, rightCLM n n' v) (rightCLM n n' w) = rightCLM n n' (a x (z, v) w)) ∧
        b₂ x (z, rightCLM n n' v) = rightCLM n n' (b x (z, v)))
    {ξ : PuncturedSections (n + n') hC p}
    (hz : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ puncturedDomain univ ρ)
    (hz₁ : puncturedMap a₁ b₁ (0, T₁ ξ) = 0) (hz₂ : puncturedMap a₂ b₂ (0, T₂ ξ) = 0)
    (hk₁ : Function.Injective ((fderiv ℝ (puncturedMap a₁ b₁) (0, T₁ ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) _)))
    (hk₂ : ∀ δ, ((fderiv ℝ (puncturedMap a₂ b₂) (0, T₂ ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) _)) δ = 0 → δ = 0)
    (hF : ((fderiv ℝ (puncturedMap a b) (0, ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) _)).IsFredholm)
    (hi : ((fderiv ℝ (puncturedMap a b) (0, ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) _)).toLinearMap.index = 0) :
    IsRegularZero a b (0, ξ) := by
  have hn₁ : ∀ v : Fin (n + n') → ℂ, ‖leftCLM n n' v‖ ≤ ‖v‖ := norm_leftVec_le
  have hn₂ : ∀ v : Fin (n + n') → ℂ, ‖rightCLM n n' v‖ ≤ ‖v‖ := norm_rightVec_le
  refine ⟨Lp_eq_zero_of_parts _
    ((compLp_puncturedMap hp hp' hab h₁ hT₁ hn₁ le_rfl hf₁ hz).2.trans hz₁)
    ((compLp_puncturedMap hp hp' hab h₂ hT₂ hn₂ le_rfl hf₂ hz).2.trans hz₂), ?_⟩
  set L := (fderiv ℝ (puncturedMap a b) (0, ξ)).comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (PuncturedSections (n + n') hC p))
  have hinj : Function.Injective L.toLinearMap := (injective_iff_map_eq_zero _).2 fun δ hδ => by
    have e₁ := compLp_fderiv_puncturedMap hp hp' hab h₁ hT₁ hn₁ le_rfl hf₁ hz δ
    have e₂ := compLp_fderiv_puncturedMap hp hp' hab h₂ hT₂ hn₂ le_rfl hf₂ hz δ
    rw [show L δ = 0 from hδ, map_zero] at e₁ e₂
    exact section_eq_zero_of_parts (fun η => (hT₁ η).1) (fun η => (hT₂ η).1)
      (hk₁ (e₁.symm.trans (map_zero _).symm)) (hk₂ _ e₂.symm)
  refine (LinearMap.range_eq_top (f := L.toLinearMap)).1 ?_
  have := hF.finite_coker
  rw [LinearMap.index_of_injective hinj, neg_eq_zero, Int.natCast_eq_zero,
    Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff] at hi
  exact hi

/-- A triangle that is a section reads inside the radius. -/
theorem exists_reading_of_isTriangleSection {T₁ T₂ T₃ : Set (SymmetricProductSpace S d)}
    {x y v : SymmetricProductSpace S d} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Θ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (h : IsTriangleChart T₁ T₂ T₃ x y v Φ Θ V W ρ R) {ξ : ℝ × ℝ → Fin d → ℂ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hξ : IsTriangleSection Φ ρ ξ u) :
    ∃ r < ρ, ∀ q ∈ triangleStrip, (q, stripForm u q) ∈ W ∧ ‖Θ (q, stripForm u q)‖ ≤ r := by
  obtain ⟨⟨r, hr, hle⟩, hval⟩ := hξ
  refine ⟨r, hr, fun q hq => ?_⟩
  obtain ⟨l₁, l₂⟩ := h.left_inv (q, ξ q)
    (h.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle q hq).trans_lt hr)⟩)
  rw [hval q hq]
  exact ⟨l₁, by rw [l₂]; exact hle q hq⟩

variable [CompactSpace S] [CompactSpace S'] {a b c : Fin d → Circle → S} {k' : ℕ} {wR : Fin k' → S}
  {A B C : Fin (d + m) → Circle → S'} {k : ℕ} {w : Fin k → S'}
  {KR : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J : ℂ → ∀ x : SymmetricProductSpace S' (d + m),
      TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x}
  {xR yR vR : SymmetricProductSpace S d}
  {uR : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

variable (h : IsTriangleBlock e U a b c wR A B C w α β γ xL yL vL Ψ KR J)
include h

omit [CompactSpace S] [CompactSpace S'] in
/-- The factors of a glued triangle that is smooth off the vertices are smooth there. -/
theorem IsTriangleBlock.contMDiffOn_factors (hs : ∀ z, ∀ r ∈ points (uR z), r ∈ e.source)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) ∞ (diskExtension (glueTriangle e Ψ uR))
      puncturedTriangle) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension uR) puncturedTriangle ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ (diskExtension (thinPart Ψ)) puncturedTriangle := by
  have hext : diskExtension (glueTriangle e Ψ uR) =
      fun z => gluePair e (diskExtension uR z, diskExtension (thinPart Ψ) z) :=
    diskExtension_gluePair fun z => (glueTriangle_apply hs z).symm
  have hmem : ∀ z, (diskExtension uR z, diskExtension (thinPart Ψ) z) ∈ blockPairs e U :=
    fun z => by
      simp only [diskExtension]
      split_ifs <;> exact ⟨hs _, points_thinPart_subset h.thin.mem _⟩
  have hfac := fun z (hz : z ∈ puncturedTriangle) =>
    contMDiffWithinAt_of_gluePair_comp h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjointU
      (f := fun z => (diskExtension uR z, diskExtension (thinPart Ψ) z)) hmem (hext ▸ hsm z hz)
  exact ⟨fun z hz => (hfac z hz).1, fun z hz => (hfac z hz).2⟩

variable {ΦR : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {ΨR : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {VR : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {WR : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {RR : ℝ}
  {ΦL : (ℝ × ℝ) × (Fin m → ℂ) → SymmetricProductSpace S' m}
  {ΨL : (ℝ × ℝ) × SymmetricProductSpace S' m → Fin m → ℂ} {VL : Set ((ℝ × ℝ) × (Fin m → ℂ))}
  {WL : Set ((ℝ × ℝ) × SymmetricProductSpace S' m)} {RL ρ : ℝ}
  {xD yD vD : SymmetricProductSpace S' (d + m)} {RD : ℝ}
  {TA TB TC : Set (SymmetricProductSpace S' (d + m))}
  {ΨD : (ℝ × ℝ) × SymmetricProductSpace S' (d + m) → Fin (d + m) → ℂ}
  {VD : Set ((ℝ × ℝ) × (Fin (d + m) → ℂ))}
  {WD : Set ((ℝ × ℝ) × SymmetricProductSpace S' (d + m))}
  (hblR : ∀ q ∈ triangleStrip, ∀ v ∈ ball (0 : Fin d → ℂ) ρ, ∀ x ∈ points (ΦR (q, v)),
    x ∈ e.source)
  (hblL : ∀ q ∈ triangleStrip, ∀ v ∈ ball (0 : Fin m → ℂ) ρ,
    (∀ x ∈ points (ΦL (q, v)), x ∈ U) ∧
      IsProductOn e {ΦL (q, v)} (fun _ => KR (trianglePoint q)) fun _ => J (trianglePoint q))

omit [CompactSpace S] [CompactSpace S'] in
include hblR hblL in
/-- The parts of a section of the product are sections of the factors. -/
theorem IsTriangleBlock.isTriangleSection_parts (hs : ∀ z, ∀ r ∈ points (uR z), r ∈ e.source)
    (hcD : IsTriangleChart TA TB TC xD yD vD (pairChart e ΦR ΦL) ΨD VD WD ρ RD)
    {ξ : PuncturedSections (d + m) isSpaced_zero p}
    (hξ : IsTriangleSection (pairChart e ΦR ΦL) ρ (rep ξ) (glueTriangle e Ψ uR))
    {ξR : PuncturedSections d isSpaced_zero p} (hR : ∀ x, rep ξR x = leftCLM d m (rep ξ x))
    {ξL : PuncturedSections m isSpaced_zero p} (hL : ∀ x, rep ξL x = rightCLM d m (rep ξ x)) :
    IsTriangleSection ΦR ρ (rep ξR) uR ∧ IsTriangleSection ΦL ρ (rep ξL) (thinPart Ψ) := by
  obtain ⟨r', hr', hle'⟩ := exists_norm_rep_le_of_isTriangleSection hcD hξ
  have hball : ∀ q, leftVec (rep ξ q) ∈ ball (0 : Fin d → ℂ) ρ ∧
      rightVec (rep ξ q) ∈ ball (0 : Fin m → ℂ) ρ := fun q =>
    parts_mem_ball hcD.radius_pos (mem_ball_zero_iff.2 ((hle' q).trans_lt hr'))
  have hparts : ∀ q ∈ triangleStrip, stripForm uR q = ΦR (q, leftVec (rep ξ q)) ∧
      stripForm (thinPart Ψ) q = ΦL (q, rightVec (rep ξ q)) := fun q hq => by
    have he := (stripForm_glueTriangle hs q).symm.trans (hξ.2 q hq)
    refine Prod.mk.inj (injOn_gluePair h.disjointU ?_
      (show (ΦR (q, leftVec (rep ξ q)), ΦL (q, rightVec (rep ξ q))) ∈ blockPairs e U from
        ⟨hblR q hq _ (hball q).1, (hblL q hq _ (hball q).2).1⟩) he)
    simp only [stripForm, diskExtension]
    split_ifs <;> exact ⟨hs _, points_thinPart_subset h.thin.mem _⟩
  exact ⟨⟨⟨r', hr', fun q _ => by rw [hR]; exact (norm_leftVec_le _).trans (hle' q)⟩,
      fun q hq => by rw [hR]; exact (hparts q hq).1⟩,
    ⟨r', hr', fun q _ => by rw [hL]; exact (norm_rightVec_le _).trans (hle' q)⟩,
      fun q hq => by rw [hL]; exact (hparts q hq).2⟩

omit [CompactSpace S] [CompactSpace S'] in
include hblR hblL in
/-- The parts of the coefficients at the glued structures are the coefficients of the factors. -/
theorem IsTriangleBlock.coefficient_parts
    (hcR : IsTriangleChart (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) xR yR vR
      ΦR ΨR VR WR ρ RR)
    (hcL : IsTriangleChart (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      (SymmetricProductSpace.mk xL) (SymmetricProductSpace.mk yL) (SymmetricProductSpace.mk vL)
      ΦL ΨL VL WL ρ RL)
    (hcD : IsTriangleChart TA TB TC xD yD vD (pairChart e ΦR ΦL) ΨD VD WD ρ RD) :
    ∀ x ∈ puncturedStrip ({0} : Finset ℝ), ∀ v ∈ ball (0 : Fin (d + m) → ℂ) ρ,
      ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))),
      ((∀ w, (triangleLead ΦR fun _ : EuclideanSpace ℝ (Fin 0) => KR) x (z, leftCLM d m v)
            (leftCLM d m w) = leftCLM d m ((triangleLead (pairChart e ΦR ΦL)
              fun _ : EuclideanSpace ℝ (Fin 0) => J) x (z, v) w)) ∧
          (triangleZero ΦR fun _ : EuclideanSpace ℝ (Fin 0) => KR) x (z, leftCLM d m v) =
            leftCLM d m ((triangleZero (pairChart e ΦR ΦL)
              fun _ : EuclideanSpace ℝ (Fin 0) => J) x (z, v))) ∧
        (∀ w, triangleLead ΦL (smulIFamily S' m) x (z, rightCLM d m v) (rightCLM d m w) =
            rightCLM d m ((triangleLead (pairChart e ΦR ΦL)
              fun _ : EuclideanSpace ℝ (Fin 0) => J) x (z, v) w)) ∧
          triangleZero ΦL (smulIFamily S' m) x (z, rightCLM d m v) =
            rightCLM d m ((triangleZero (pairChart e ΦR ΦL)
              fun _ : EuclideanSpace ℝ (Fin 0) => J) x (z, v)) := by
  intro x hx v hv z _
  have hq : x ∈ triangleStrip := puncturedStrip_zero ▸ hx
  obtain ⟨hl, hrv⟩ := parts_mem_ball hcD.radius_pos hv
  obtain ⟨hptL, hprod⟩ := hblL x hq _ hrv
  have hVR := hcR.subset_source (mk_mem_prod hq hl)
  have hVL := hcL.subset_source (mk_mem_prod hq hrv)
  obtain ⟨hA, hB₁, hB₂⟩ := pairChart_coefficients h.contMDiffOn h.contMDiffOn_symm h.isOpen
    h.disjointU (hcR.contMDiffOn.contMDiffAt (hcR.isOpen_source.mem_nhds hVR))
    (hcL.contMDiffOn.contMDiffAt (hcL.isOpen_source.mem_nhds hVL))
    ⟨hblR x hq _ hl, hptL⟩ (hcR.isInvertible _ hVR) (hcL.isInvertible _ hVL)
    (hcD.isInvertible _ (hcD.subset_source (mk_mem_prod hq hv)))
    (J := fun _ => J (trianglePoint x)) (KR := fun _ => KR (trianglePoint x))
    (KL := fun _ => (StandardDisk.smulI 0 : ∀ q : SymmetricProductSpace S' m,
      TangentSpace 𝓘(ℝ, Fin m → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℂ) q))
    (fun u τ => hprod 0 ⟨le_rfl, zero_le_one⟩ (ΦR (x, leftVec v), ΦL (x, rightVec v))
      (hblR x hq _ hl) (mem_singleton _) u τ)
  exact ⟨⟨fun w => (hA w).1.symm, hB₁.symm⟩, fun w => (hA w).2.symm, hB₂.symm⟩

/-- **A regular triangle of index zero of the piece with the thin triangles is regular.**  The
structures have coefficients in chart families, the linearisations at the two triangles are
Fredholm of index zero and chart families that read the glued triangle inside their radius have
it as a section. -/
theorem IsTriangleBlock.isRegularTriangle_glueTriangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (hs : ∀ z, ∀ r ∈ points (uR z), r ∈ e.source)
    (hW : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) xR yR vR uR)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) ∞ (diskExtension (glueTriangle e Ψ uR))
      puncturedTriangle)
    (hcoeffR : ∀ Φ Θ V W ρ R,
      IsTriangleChart (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) xR yR vR
        Φ Θ V W ρ R →
      ∃ R₁, IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => KR)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => KR))
    (hcoeff : ∀ Φ Θ V W ρ R,
      IsTriangleChart (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
        (gluePair e (xR, SymmetricProductSpace.mk xL))
        (gluePair e (yR, SymmetricProductSpace.mk yL))
        (gluePair e (vR, SymmetricProductSpace.mk vL)) Φ Θ V W ρ R →
      ∃ R₁, IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hfredR : ∀ Φ Θ V W ρ R (ξ : PuncturedSections d isSpaced_zero p),
      IsTriangleChart (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) xR yR vR
        Φ Θ V W ρ R → IsTriangleSection Φ ρ (rep ξ) uR →
      let L := (fderiv ℝ (puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => KR)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => KR)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) _)
      L.IsFredholm ∧ L.toLinearMap.index = 0)
    (hfred : ∀ Φ Θ V W ρ R (ξ : PuncturedSections (d + m) isSpaced_zero p),
      IsTriangleChart (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
        (gluePair e (xR, SymmetricProductSpace.mk xL))
        (gluePair e (yR, SymmetricProductSpace.mk yL))
        (gluePair e (vR, SymmetricProductSpace.mk vL)) Φ Θ V W ρ R →
      IsTriangleSection Φ ρ (rep ξ) (glueTriangle e Ψ uR) →
      let L := (fderiv ℝ (puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) _)
      L.IsFredholm ∧ L.toLinearMap.index = 0)
    (hsec : ∀ Φ Θ V W ρ R r,
      IsTriangleChart (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
        (gluePair e (xR, SymmetricProductSpace.mk xL))
        (gluePair e (yR, SymmetricProductSpace.mk yL))
        (gluePair e (vR, SymmetricProductSpace.mk vL)) Φ Θ V W ρ R → r < ρ →
      (∀ q ∈ triangleStrip, (q, stripForm (glueTriangle e Ψ uR) q) ∈ W ∧
        ‖Θ (q, stripForm (glueTriangle e Ψ uR) q)‖ ≤ r) →
      ∃ ξ : PuncturedSections (d + m) isSpaced_zero p,
        IsTriangleSection Φ ρ (rep ξ) (glueTriangle e Ψ uR))
    (hreg : IsRegularTriangle p KR (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      xR yR vR uR) :
    IsRegularTriangle p J (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
      (gluePair e (xR, SymmetricProductSpace.mk xL))
      (gluePair e (yR, SymmetricProductSpace.mk yL))
      (gluePair e (vR, SymmetricProductSpace.mk vL)) (glueTriangle e Ψ uR) := by
  obtain ⟨hsmR, hsmL⟩ := h.contMDiffOn_factors hs hsm
  -- the chart families
  obtain ⟨Φ₁, Θ₁, V₁, W₁, ρ₁, R₁, h₁, ξ₁, hξ₁, hz₁⟩ := id hreg
  obtain ⟨r, hr, hread⟩ := exists_reading_of_isTriangleSection h₁ hξ₁
  obtain ⟨ΦR, ΨR, VR, WR, RR, ΦL, ΨL, VL, WL, RL, ρ, ΨD, VD, WD, RD, hcR, hcL, hcD, hblR, hblL,
    hreD⟩ := h.exists_pairChart_glueTriangle hW hs hsmR hsmL h₁ hr hread
  obtain ⟨ξ, hξ⟩ := hsec _ _ _ _ _ _ _ hcD (show ρ / 4 < ρ by linarith [hcD.radius_pos]) hreD
  -- the parts of the section
  obtain ⟨TL, hTL⟩ := exists_puncturedSectionMap (hC := isSpaced_zero) (p := p) (rightCLM d m)
    fun v hv k => hv (Fin.natAdd d k)
  obtain ⟨TR', hTR⟩ := exists_puncturedSectionMap (hC := isSpaced_zero) (p := p) (leftCLM d m)
    fun v hv k => hv (Fin.castAdd m k)
  obtain ⟨hξR, hξL⟩ := h.isTriangleSection_parts hblR hblL hs hcD hξ (fun x => (hTR ξ).2 x)
    fun x => (hTL ξ).2 x
  -- the equations of the parts
  obtain ⟨_, habR⟩ := hcoeffR _ _ _ _ _ _ hcR
  obtain ⟨_, hab⟩ := hcoeff _ _ _ _ _ _ hcD
  obtain ⟨hα, hβ, hγ⟩ := h.thin.isCurveFamily
  obtain ⟨_, habL⟩ := exists_isPuncturedCoeff_smulI hα (fun j => h.thin.smooth j _ (by simp)) hβ
    (fun j => h.thin.smooth j _ (by simp)) hγ (fun j => h.thin.smooth j _ (by simp)) hcL
  have hform := h.coefficient_parts hblR hblL hcR hcL hcD
  have hzR := isRegularZero_of_isRegularTriangle hp hp' hcoeffR
    (hsmR.mono fun z hz => ⟨ball_subset_closedBall hz,
      fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩) hreg hcR hξR
  obtain ⟨hFR, hiR⟩ := hfredR _ _ _ _ _ _ _ hcR hξR
  obtain ⟨hF, hi⟩ := hfred _ _ _ _ _ _ _ hcD hξ
  exact ⟨pairChart e ΦR ΦL, ΨD, VD, WD, ρ, RD, hcD, ξ, hξ,
    isRegularZero_of_parts hp hp' hab habR habL hTR hTL
      (fun x hx v hv z hz => (hform x hx v hv z hz).1)
      (fun x hx v hv z hz => (hform x hx v hv z hz).2)
      (mem_puncturedDomain_of_isTriangleSection hcD.radius_pos (mem_univ _) hξ) hzR.1
      (h.thin.puncturedMap_eq_zero hsmL hcL hξL)
      (bijective_of_surjective_of_index_eq_zero hzR.2 hFR hiR).1
      (fun δ hδ => h.thin.eq_zero_of_fderiv hp hp' hsmL hcL habL hξL hδ) hF hi⟩

end FloerTheory.BorderedUniqueness

end
