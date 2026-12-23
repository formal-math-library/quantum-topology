/-
Families of circles that span the windings along all loops of a surface.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.DiagramJoined
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.HandleslideDegree

/-!
# Diagrams whose circles span

The winding of the maps to the circle along a loop is a functional on their classes.  A set of
circles spans when these functionals of its circles generate that of every loop; for the circles
of a pointed diagram this joins any two generators by a class.  Isotopies and handleslides of a
family keep the span, as does a homeomorphism of surfaces.

## Main definitions

* `FloerAnalysis.windingSpan`: the windings along the embedded circles with given images.
* `FloerAnalysis.IsSpannedBy`: these windings give the winding along every loop.

## Main results

* `FloerAnalysis.IsSmoothCircleIsotopy.degree_mem_windingSpan`,
  `FloerAnalysis.IsSmoothHandleslide.degree_mem_windingSpan`: the old circles lie in the span of
  the new ones.
* `FloerAnalysis.PointedDiagram.nonempty_whitneyClass_of_isSpanned`: generators are joined.
-/

open Set Function Topology Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

section Span

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {𝒞 𝒟 : Set (Set S)}

/-- The span of the windings along the embedded circles whose images lie in a given set. -/
def windingSpan (𝒞 : Set (Set S)) : Submodule ℤ (H1 S →ₗ[ℤ] ℤ) :=
  Submodule.span ℤ {L | ∃ γ : C(Circle, S), IsEmbedding γ ∧ range γ ∈ 𝒞 ∧ degree γ = L}

/-- The circles with images in the set span: the winding along every loop is an integral
combination of the windings along them. -/
def IsSpannedBy (𝒞 : Set (Set S)) : Prop :=
  ∀ c : C(Circle, S), degree c ∈ windingSpan 𝒞

/-- The winding along a circle with image in the set lies in the span. -/
theorem degree_mem_windingSpan {γ : C(Circle, S)} (hγ : IsEmbedding γ) (h : range γ ∈ 𝒞) :
    degree γ ∈ windingSpan 𝒞 :=
  Submodule.subset_span ⟨γ, hγ, h, rfl⟩

/-- More images give a larger span. -/
theorem windingSpan_mono (h : 𝒞 ⊆ 𝒟) : windingSpan 𝒞 ≤ windingSpan 𝒟 :=
  Submodule.span_mono fun _ ⟨γ, h1, h2, h3⟩ => ⟨γ, h1, h h2, h3⟩

/-- The winding along an image of a loop is the winding of the pulled back classes. -/
theorem degree_comp_pullback (g : C(S, S')) (γ : C(Circle, S)) :
    (degree γ).comp (pullback g) = degree (g.comp γ) :=
  LinearMap.ext fun a => degree_pullback g γ a

/-- A map carries the span into a submodule as soon as it carries the generators there. -/
theorem comp_pullback_mem (g : C(S, S')) {P : Submodule ℤ (H1 S' →ₗ[ℤ] ℤ)}
    (h : ∀ γ : C(Circle, S), IsEmbedding γ → range γ ∈ 𝒞 → degree (g.comp γ) ∈ P)
    {L : H1 S →ₗ[ℤ] ℤ} (hL : L ∈ windingSpan 𝒞) : L.comp (pullback g) ∈ P := by
  refine (Submodule.span_le (p := P.comap (LinearMap.lcomp ℤ ℤ (pullback g)))).2 ?_ hL
  rintro _ ⟨γ, hγ, hr, rfl⟩
  show (degree γ).comp (pullback g) ∈ P
  rw [degree_comp_pullback]
  exact h γ hγ hr

/-- A homeomorphism keeps the span, if it carries each spanning circle into the new span. -/
theorem IsSpannedBy.map (e : S ≃ₜ S') {𝒞' : Set (Set S')} (hs : IsSpannedBy 𝒞)
    (h : ∀ γ : C(Circle, S), IsEmbedding γ → range γ ∈ 𝒞 →
      degree ((e : C(S, S')).comp γ) ∈ windingSpan 𝒞') : IsSpannedBy 𝒞' := fun c => by
  have h' := comp_pullback_mem _ h (hs ((e.symm : C(S', S)).comp c))
  rw [degree_comp_pullback] at h'
  convert h' using 2
  ext z
  exact (e.apply_symm_apply _).symm

/-- Two circles with one image have windings that differ by a factor. -/
theorem exists_degree_eq_smul {γ γ' : C(Circle, S)} (h : IsEmbedding γ) (h' : IsEmbedding γ')
    (hr : range γ = range γ') : ∃ ε : ℤ, degree γ = ε • degree γ' := by
  obtain ⟨ρ, hρ⟩ := Manifold3.exists_circle_reparametrisation h h' hr
  refine ⟨Circle.degree (ρ : C(Circle, Circle)), LinearMap.ext fun a => ?_⟩
  obtain ⟨u, rfl⟩ := cls_surjective a
  have hu : u.comp γ = (u.comp γ').comp (ρ : C(Circle, Circle)) :=
    ContinuousMap.ext fun z => congrArg u (hρ z).symm
  rw [LinearMap.smul_apply, degree_cls, degree_cls, hu, Circle.degree_comp, smul_eq_mul, mul_comm]

end Span

section Moves

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {A : Set S}
  {n m : ℕ} {f : Fin n → Circle → S} {f' : Fin m → Circle → S} {γ : C(Circle, S)}

omit [T2Space S] in
/-- The circles before an isotopy lie in the span of the circles after it. -/
theorem IsSmoothCircleIsotopy.degree_mem_windingSpan (h : IsSmoothCircleIsotopy A f f')
    (hγ : IsEmbedding γ) (hr : range γ ∈ range (range ∘ f)) :
    degree γ ∈ windingSpan (range (range ∘ f')) := by
  obtain ⟨F, hF, h0, h1, hemb⟩ := h
  rw [← h0] at hr
  obtain ⟨i, hi⟩ := hr
  let γt : ℝ → C(Circle, S) := fun t => ⟨fun u => F i (t, u),
    (hF i).continuous.comp (Continuous.prodMk_right t)⟩
  have he : ∀ t ∈ Icc (0 : ℝ) 1, IsEmbedding (γt t) :=
    fun t ht => ((hemb t ht).1 i).1.isEmbedding
  obtain ⟨ε, hε⟩ := exists_degree_eq_smul hγ (he 0 ⟨le_rfl, zero_le_one⟩) hi.symm
  have hhom : (γt 0).Homotopic (γt 1) :=
    ⟨{ toFun := fun p => F i ((p.1 : ℝ), p.2)
       continuous_toFun := (hF i).continuous.comp
         ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl }⟩
  rw [hε, LinearMap.ext (degree_eq_of_homotopic hhom)]
  exact Submodule.smul_mem _ _ (FloerAnalysis.degree_mem_windingSpan (he 1 ⟨zero_le_one, le_rfl⟩)
    (h1.subset ⟨i, rfl⟩))

/-- The circles before a handleslide lie in the span of the circles after it: the slid one is,
up to signs, the sum of the two others in the boundary of the pair of pants. -/
theorem IsSmoothHandleslide.degree_mem_windingSpan (h : IsSmoothHandleslide A f f')
    (hγ : IsEmbedding γ) (hr : range γ ∈ range (range ∘ f)) :
    degree γ ∈ windingSpan (range (range ∘ f')) := by
  obtain ⟨σ, i, j, hij, hkeep, U, P, -, hsub, hinj, hP, -, -, -, hset⟩ := h
  obtain ⟨l, hl⟩ := hr
  rcases ne_or_eq l j with hlj | rfl
  · exact FloerAnalysis.degree_mem_windingSpan hγ ⟨σ l, (hkeep l hlj).trans hl⟩
  let Q : C(Manifold3.discWithHoles 2, S) := ⟨fun z => P z,
    (hP.continuousOn.mono hsub).comp_continuous continuous_subtype_val fun z => z.2⟩
  have hQ : Injective Q := fun z w he => Subtype.ext (hinj (hsub z.2) (hsub w.2) he)
  have hemb : ∀ c : C(Circle, Manifold3.discWithHoles 2), IsEmbedding c →
      IsEmbedding (Q.comp c) := fun c hc =>
    ((Q.comp c).continuous.isClosedEmbedding (hQ.comp hc.injective)).isEmbedding
  set b₀ := Q.comp Manifold3.pantsOuter
  set b₁ := Q.comp Manifold3.pantsInner₀
  set b₂ := Q.comp Manifold3.pantsInner₁
  have hrel : degree b₀ = degree b₁ + degree b₂ := LinearMap.ext fun a => by
    obtain ⟨u, rfl⟩ := cls_surjective a
    exact Manifold3.degree_comp_pantsOuter (u.comp Q)
  have hsph : ∀ (z₀ : ℂ) (r : ℝ), 0 < r →
      range (fun u : Circle => z₀ + (r : ℂ) * (u : ℂ)) = Metric.sphere z₀ r := fun z₀ r hr0 => by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      simp [abs_of_pos hr0, Circle.norm_coe]
    · intro hz
      have hz' : ‖z - z₀‖ = r := by rwa [← dist_eq_norm]
      refine ⟨⟨(z - z₀) / r, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
      · rw [norm_div, hz', Complex.norm_real, Real.norm_of_nonneg hr0.le, div_self hr0.ne']
      · simp only
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr0.ne'), add_sub_cancel]
  have hr₀ : range b₀ = P '' Metric.sphere 0 3 := by
    rw [← hsph 0 3 (by norm_num), ← range_comp]
    exact congrArg range (funext fun u => congrArg P (zero_add _).symm)
  have hr₁ : range b₁ = P '' Metric.sphere 0 (1 / 4) := by
    rw [← hsph 0 (1 / 4) (by norm_num), ← range_comp]
    exact congrArg range (funext fun u => congrArg P (zero_add _).symm)
  have hr₂ : range b₂ = P '' Metric.sphere 1 (1 / 4) := by
    rw [← hsph 1 (1 / 4) (by norm_num), ← range_comp]
    rfl
  have hne : ∀ {c c' : C(Circle, Manifold3.discWithHoles 2)},
      Disjoint (range c) (range c') → range (Q.comp c) ≠ range (Q.comp c') := fun {c c'} hd he => by
    obtain ⟨u, hu⟩ := he.subset (mem_range_self (1 : Circle))
    exact Set.disjoint_left.1 hd (mem_range_self 1) ⟨u, hQ hu⟩
  have h01 : range b₀ ≠ range b₁ := hne (by
    rw [Manifold3.range_pantsOuter, Manifold3.range_pantsInner₀, Set.disjoint_left]
    intro z hz hz'
    simp only [mem_ofPred_eq] at hz hz'
    linarith)
  have h02 : range b₀ ≠ range b₂ := hne (by
    rw [Manifold3.range_pantsOuter, Manifold3.range_pantsInner₁, Set.disjoint_left]
    intro z hz hz'
    simp only [mem_ofPred_eq] at hz hz'
    linarith [norm_sub_norm_le (z : ℂ) 1, norm_one (α := ℂ)])
  have h12 : range b₁ ≠ range b₂ := hne (by
    rw [Manifold3.range_pantsInner₀, Manifold3.range_pantsInner₁, Set.disjoint_left]
    intro z hz hz'
    simp only [mem_ofPred_eq] at hz hz'
    have h := norm_sub_le (z : ℂ) ((z : ℂ) - 1)
    rw [sub_sub_cancel, norm_one, hz, hz'] at h
    norm_num at h)
  rw [← hr₀, ← hr₁, ← hr₂] at hset
  have hnew : ∀ b : C(Circle, Manifold3.discWithHoles 2), IsEmbedding b →
      range (Q.comp b) ∈ ({range b₀, range b₁, range b₂} : Set (Set S)) →
      range (Q.comp b) ≠ range γ → degree (Q.comp b) ∈ windingSpan (range (range ∘ f')) := by
    intro b hb hmem hb'
    refine FloerAnalysis.degree_mem_windingSpan (hemb b hb) ?_
    rw [hset] at hmem
    rcases hmem with h | h | h
    · exact ⟨σ i, (hkeep i hij).trans h.symm⟩
    · exact absurd (h.trans hl) hb'
    · exact ⟨σ l, h.symm⟩
  have hγmem : range γ ∈ ({range b₀, range b₁, range b₂} : Set (Set S)) := by
    rw [hset, ← hl]
    exact Or.inr (Or.inl rfl)
  have e₀ := Manifold3.isEmbedding_pantsOuter
  have e₁ := Manifold3.isEmbedding_pantsInner₀
  have e₂ := Manifold3.isEmbedding_pantsInner₁
  rcases hγmem with h | h | h
  · obtain ⟨ε, hε⟩ := exists_degree_eq_smul hγ (hemb _ e₀) h
    rw [hε, hrel]
    exact Submodule.smul_mem _ _ (add_mem (hnew _ e₁ (Or.inr (Or.inl rfl)) (h ▸ h01.symm))
      (hnew _ e₂ (Or.inr (Or.inr rfl)) (h ▸ h02.symm)))
  · obtain ⟨ε, hε⟩ := exists_degree_eq_smul hγ (hemb _ e₁) h
    rw [hε, show degree b₁ = degree b₀ - degree b₂ by rw [hrel, add_sub_cancel_right]]
    exact Submodule.smul_mem _ _ (sub_mem (hnew _ e₀ (Or.inl rfl) (h ▸ h01))
      (hnew _ e₂ (Or.inr (Or.inr rfl)) (h ▸ h12.symm)))
  · obtain ⟨ε, hε⟩ := exists_degree_eq_smul hγ (hemb _ e₂) h
    rw [hε, show degree b₂ = degree b₀ - degree b₁ by rw [hrel, add_sub_cancel_left]]
    exact Submodule.smul_mem _ _ (sub_mem (hnew _ e₀ (Or.inl rfl) (h ▸ h02))
      (hnew _ e₁ (Or.inr (Or.inl rfl)) (h ▸ h12)))

end Moves

namespace PointedDiagram

variable {D : PointedDiagram}

/-- The circles of both families of the diagram span. -/
@[reducible] def IsSpanned (D : PointedDiagram) : Prop :=
  IsSpannedBy (range (range ∘ D.lower) ∪ range (range ∘ D.upper))

/-- When the circles span, the winding along a loop is a combination of those along the numbered
circles. -/
theorem IsSpanned.exists_degree_eq_sum (h : D.IsSpanned) (c : C(Circle, D.Surface)) :
    ∃ n m : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle), Circle.degree (u.comp c) =
      ∑ i, n i * Circle.degree (u.comp ⟨D.lower i, D.isCurveFamily_lower.continuous i⟩) +
        ∑ i, m i * Circle.degree (u.comp ⟨D.upper i, D.isCurveFamily_upper.continuous i⟩) := by
  let cA : Fin D.d → C(Circle, D.Surface) :=
    fun i => ⟨D.lower i, D.isCurveFamily_lower.continuous i⟩
  let cB : Fin D.d → C(Circle, D.Surface) :=
    fun i => ⟨D.upper i, D.isCurveFamily_upper.continuous i⟩
  have hle : windingSpan (range (range ∘ D.lower) ∪ range (range ∘ D.upper)) ≤
      Submodule.span ℤ (range fun i => degree (cA i)) ⊔
        Submodule.span ℤ (range fun i => degree (cB i)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨γ, hγ, hr | hr, rfl⟩
    · obtain ⟨i, hi⟩ := hr
      obtain ⟨ε, hε⟩ := exists_degree_eq_smul hγ (γ' := cA i)
        (D.lower_isSmoothEmbedding i).isEmbedding hi.symm
      exact hε ▸ Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
    · obtain ⟨i, hi⟩ := hr
      obtain ⟨ε, hε⟩ := exists_degree_eq_smul hγ (γ' := cB i)
        (D.upper_isSmoothEmbedding i).isEmbedding hi.symm
      exact hε ▸ Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hle (h c))
  obtain ⟨n, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℤ |>.1 hx
  obtain ⟨m, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℤ |>.1 hy
  refine ⟨n, m, fun u => ?_⟩
  have h1 := (LinearMap.congr_fun hxy (cls u)).symm
  simpa [cA, cB, degree_cls] using h1

/-- **Generators are joined.**  When the circles span, any two generators are joined by a class
of Whitney discs. -/
theorem nonempty_whitneyClass_of_isSpanned (h : D.IsSpanned) (x y : D.Generator) :
    Nonempty (HeegaardFloer.WhitneyClass (HeegaardFloer.torus (range ∘ D.lower))
      (HeegaardFloer.torus (range ∘ D.upper)) x.1 y.1) := by
  obtain ⟨φ, -⟩ := exists_isDomain_of_span h.exists_degree_eq_sum x y
  exact ⟨φ⟩

end PointedDiagram

end FurtherProofs.RationalSurgery.FloerAnalysis
