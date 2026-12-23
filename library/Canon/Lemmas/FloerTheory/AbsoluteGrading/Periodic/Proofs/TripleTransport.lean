/-
The forms of a triple under diffeomorphisms and changes of the parametrisations.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Proofs.TriangleTransport
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.MovedTriple
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry

/-!
# The forms of a carried triple

An orientation preserving diffeomorphism that carries the circles of a pointed triple to those of a
second one, as sets, carries triply periodic domains to triply periodic domains and keeps their
intersection numbers: a circle run backwards changes the sign of a coefficient and of the
intersection numbers together.  So it keeps the signature and, if it keeps the numbers `μ - 2 n_z`
of the classes of triangles, the square of the first Chern class.

## Main results

* `FloerTheory.AbsoluteGrading.exists_signs_carried`: coefficients and intersection numbers.
* `FloerTheory.AbsoluteGrading.isTripleSignature_carried`: the signature.
* `FloerTheory.AbsoluteGrading.hasTriangleChernSquare_carried`: the square.
-/

noncomputable section

open Set Function HeegaardFloer FloerAnalysis Manifold3
open FloerAnalysis.SymFamily (symmetricMap)
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']

/-- Two circles with the same points differ by one sign in jumps and intersection numbers. -/
theorem exists_sign_of_range_eq {γ γ' : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hγ' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ') (hr : range γ' = range γ) :
    ∃ ε : ℤ, ε * ε = 1 ∧
      (∀ (P : S → ℤ) (others : Set S) (k : ℤ), HasCircleJump P others γ k →
        HasCircleJump P others γ' (ε * k)) ∧
      ∀ δ : Circle → S, algebraicIntersection γ' δ = ε * algebraicIntersection γ δ := by
  obtain ⟨ε, hε, hv⟩ := MirrorDegree.exists_sign_velocity hγ hγ' hr
  choose t r ht hr' hvel using hv
  have hε' : (ε : ℤ) * (ε : ℤ) = 1 := by cases ε <;> simp_all
  refine ⟨ε, hε', fun P others k h s hs => ?_, fun δ => ?_⟩
  · rw [ht s] at hs
    have hr0 : r s ≠ 0 := fun h0 => hε (by rw [← hr' s, h0, sign_zero])
    rw [ht s, hvel s, ← hr' s]
    exact MirrorDegree.eventually_sides_smul hr0 (h (t s) hs)
  · rw [algebraicIntersection, algebraicIntersection, mul_finsum_mem]
    refine finsum_mem_eq_of_bijOn (fun p => (t p.1, p.2))
      ⟨fun p hp => show γ (t p.1) = δ p.2 from (ht p.1).symm.trans hp, fun p hp q hq e => ?_,
        fun q hq => ?_⟩ fun p hp => ?_
    · rw [Prod.mk.injEq] at e
      exact Prod.ext (hγ'.isEmbedding.injective ((ht p.1).trans (e.1 ▸ (ht q.1).symm))) e.2
    · obtain ⟨s, hs⟩ := hr.ge (mem_range_self q.1)
      refine ⟨(s, q.2), show γ' s = δ q.2 from hs.trans hq, Prod.ext ?_ rfl⟩
      exact hγ.isEmbedding.injective ((ht s).symm.trans hs)
    · show crossingSign γ' δ p.1 p.2 = (ε : ℤ) * crossingSign γ δ (t p.1) p.2
      unfold crossingSign
      rw [hvel, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul, sign_mul, hr']
      generalize SignType.sign (starRingEnd ℂ (velocity γ (t p.1)) * velocity δ p.2).im = σ
      cases ε <;> cases σ <;> rfl

variable {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {a' b' c' : Fin d → Circle → S'}
  (g : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')

omit [RiemannSurface S] [RiemannSurface S'] in
/-- The points off the carried triple. -/
theorem offTriple_carried (ha : ∀ i, g '' range (a i) = range (a' i))
    (hb : ∀ i, g '' range (b i) = range (b' i)) (hc : ∀ i, g '' range (c i) = range (c' i)) :
    offTriple a' b' c' = g '' offTriple a b c := by
  simp only [offTriple, circleSet]
  rw [image_compl_eq (f := ⇑g) g.bijective]
  simp only [image_union, image_iUnion, ha, hb, hc]

variable {g} (hg : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x : ℂ →L[ℝ] ℂ).det)
  (hT : IsPointedTriple a b c z) (hT' : IsPointedTriple a' b' c' (g z))
  (ha : ∀ i, g '' range (a i) = range (a' i)) (hb : ∀ i, g '' range (b i) = range (b' i))
  (hc : ∀ i, g '' range (c i) = range (c' i))
include hg hT hT' ha hb hc

/-- **The boundaries of carried periodic domains** have the coefficients and the intersection
numbers of the first triple, up to the signs of the circles. -/
theorem exists_signs_carried :
    ∃ εb εc : Fin d → ℤ, (∀ i, εb i * εb i = 1) ∧ (∀ i, εc i * εc i = 1) ∧
      (∀ i j, algebraicIntersection (b' i) (c' j) =
        εb i * εc j * algebraicIntersection (b i) (c j)) ∧
      ∀ (P : S → ℤ) (ja jb jc : Fin d → ℤ), HasPeriodicBoundary a b c z P ja jb jc →
        ∃ ja', HasPeriodicBoundary a' b' c' (g z) (P ∘ g.symm) ja'
          (fun i => εb i * jb i) (fun i => εc i * jc i) := by
  have hg' := BP.det_mfderiv_symm_pos g hg
  obtain ⟨ha₀, hb₀, hc₀⟩ := hT.2.1, hT.2.2.1, hT.2.2.2.1
  obtain ⟨ha₁, hb₁, hc₁⟩ := hT'.2.1, hT'.2.2.1, hT'.2.2.2.1
  have hback : ∀ {f : Fin d → Circle → S} {f' : Fin d → Circle → S'},
      (∀ i, g '' range (f i) = range (f' i)) → ∀ i, range (g.symm ∘ f' i) = range (f i) :=
    fun h i => by
      rw [range_comp, ← h i, image_image]
      simp
  choose εa hεa hja hia using fun i =>
    exists_sign_of_range_eq (ha₀.1 i) ((ha₁.1 i).diffeomorph_comp g.symm) (hback ha i)
  choose εb hεb hjb hib using fun i =>
    exists_sign_of_range_eq (hb₀.1 i) ((hb₁.1 i).diffeomorph_comp g.symm) (hback hb i)
  choose εc hεc hjc hic using fun i =>
    exists_sign_of_range_eq (hc₀.1 i) ((hc₁.1 i).diffeomorph_comp g.symm) (hback hc i)
  refine ⟨εb, εc, hεb, hεc, fun i j => ?_, fun P ja jb jc hP => ⟨fun i => εa i * ja i, ?_⟩⟩
  · rw [← MirrorDegree.algebraicIntersection_moved hg' (hb₁.1 i).contMDiff (hc₁.1 j).contMDiff,
      hib i, algebraicIntersection_swap (g.symm ∘ c' j) (b i), hic j,
      algebraicIntersection_swap (b i) (c j)]
    ring
  · have hcs : ∀ {f : Fin d → Circle → S} {f' : Fin d → Circle → S'},
        (∀ i, g '' range (f i) = range (f' i)) →
          circleSet (fun i => g.symm ∘ f' i) = circleSet f := fun h =>
      iUnion_congr (hback h)
    have hoc : ∀ {f : Fin d → Circle → S} {f' : Fin d → Circle → S'},
        (∀ i, g '' range (f i) = range (f' i)) → ∀ (U : Set S) i,
          otherCircles (fun i => g.symm ∘ f' i) U i = otherCircles f U i := fun h U i => by
      simp only [otherCircles, hback h]
    obtain ⟨hcon, hz, hJa, hJb, hJc⟩ := hP
    have hP' : HasPeriodicBoundary (fun i => g.symm ∘ a' i) (fun i => g.symm ∘ b' i)
        (fun i => g.symm ∘ c' i) (g.symm (g z)) P (fun i => εa i * ja i) (fun i => εb i * jb i)
        (fun i => εc i * jc i) := by
      refine ⟨?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · simp only [offTriple, hcs ha, hcs hb, hcs hc]
        exact hcon
      · rwa [g.symm_apply_apply]
      · rw [hcs hb, hcs hc, hoc ha]
        exact hja i _ _ _ (hJa i)
      · rw [hcs ha, hcs hc, hoc hb]
        exact hjb i _ _ _ (hJb i)
      · rw [hcs ha, hcs hb, hoc hc]
        exact hjc i _ _ _ (hJc i)
    exact MirrorDegree.hasPeriodicBoundary_moved hg' hT' hP'

/-- Periodic domains are carried. -/
theorem isTriplyPeriodicDomain_carried {P : S → ℤ} (h : IsTriplyPeriodicDomain a b c z P) :
    IsTriplyPeriodicDomain a' b' c' (g z) (P ∘ g.symm) := by
  obtain ⟨εb, εc, -, -, -, hP⟩ := exists_signs_carried hg hT hT' ha hb hc
  obtain ⟨ja, jb, jc, h⟩ := h
  obtain ⟨ja', h'⟩ := hP P ja jb jc h
  exact ⟨ja', _, _, h'⟩

/-- Intersection numbers are carried. -/
theorem hasIntersectionPairing_carried {P P' : S → ℤ} {q : ℤ}
    (h : HasIntersectionPairing a b c z P P' q) :
    HasIntersectionPairing a' b' c' (g z) (P ∘ g.symm) (P' ∘ g.symm) q := by
  obtain ⟨εb, εc, hεb, hεc, hI, hP⟩ := exists_signs_carried hg hT hT' ha hb hc
  obtain ⟨ja, jb, jc, ja', jb', jc', h₁, h₂, rfl⟩ := h
  obtain ⟨ia, h₁'⟩ := hP P ja jb jc h₁
  obtain ⟨ia', h₂'⟩ := hP P' ja' jb' jc' h₂
  refine ⟨ia, _, _, ia', _, _, h₁', h₂',
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_⟩
  rw [hI]
  linear_combination (-(jb i * jc' j * algebraicIntersection (b i) (c j))) * (εc j * εc j) *
    hεb i - (jb i * jc' j * algebraicIntersection (b i) (c j)) * hεc j

/-- Periodic domains of the carried triple are carried ones. -/
theorem isTriplyPeriodicDomain_comp {R : S' → ℤ} (h : IsTriplyPeriodicDomain a' b' c' (g z) R) :
    IsTriplyPeriodicDomain a b c z (R ∘ g) := by
  have hback : ∀ {f : Fin d → Circle → S} {f' : Fin d → Circle → S'},
      (∀ i, g '' range (f i) = range (f' i)) → ∀ i, g.symm '' range (f' i) = range (f i) :=
    fun h i => by
      rw [← h i, image_image]
      simp
  have hh := isTriplyPeriodicDomain_carried (BP.det_mfderiv_symm_pos g hg) hT'
    (by rwa [g.symm_apply_apply]) (hback ha) (hback hb) (hback hc) h
  rwa [g.symm_apply_apply, show R ∘ g.symm.symm = R ∘ g from rfl] at hh

/-- **The signature is carried.** -/
theorem isTripleSignature_carried {σ : ℤ} (h : IsTripleSignature a b c z σ) :
    IsTripleSignature a' b' c' (g z) σ := by
  obtain ⟨N, P, M, hP, hspan, hM, rfl⟩ := h
  refine ⟨N, fun i => P i ∘ g.symm, M,
    fun i => isTriplyPeriodicDomain_carried hg hT hT' ha hb hc (hP i), fun R hR => ?_,
    fun i j => hasIntersectionPairing_carried hg hT hT' ha hb hc (hM i j), rfl⟩
  obtain ⟨m, r, hm, hmr⟩ := hspan _ (isTriplyPeriodicDomain_comp hg hT hT' ha hb hc hR)
  refine ⟨m, r, hm, ?_⟩
  rw [offTriple_carried g ha hb hc]
  rintro _ ⟨p, hp, rfl⟩
  simpa using hmr p hp

omit [RiemannSurface S] [RiemannSurface S'] hT hT' ha hb hc in
/-- The image of a class has the same multiplicity at the image point. -/
theorem isTriangleMultiplicity_mapTriangleClass [Nonempty S] [Nonempty S']
    {x y v : SymmetricProductSpace S d}
    {hα : MapsTo (symmetricMap g) (torus (range ∘ a)) (torus (range ∘ a'))}
    {hβ : MapsTo (symmetricMap g) (torus (range ∘ b)) (torus (range ∘ b'))}
    {hγ : MapsTo (symmetricMap g) (torus (range ∘ c)) (torus (range ∘ c'))}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v} {p : S}
    {n : ℤ} (h : IsTriangleMultiplicity p ψ n) :
    IsTriangleMultiplicity (g p) (mapTriangleClass (symmetricMap g) hα hβ hγ ψ) n := by
  obtain ⟨u, hu, rfl, hn⟩ := h
  exact ⟨_, isWhitneyTriangle_map _ hα hβ hγ hu, rfl,
    SymFamily.hasMultiplicity_symmetricMap g (fun x _ => hg x) hn⟩

/-- **The square of the first Chern class is carried**, where the numbers `μ - 2 n_z` are. -/
theorem hasTriangleChernSquare_carried [Nonempty S] [Nonempty S']
    {x y v : SymmetricProductSpace S d}
    {hα : MapsTo (symmetricMap g) (torus (range ∘ a)) (torus (range ∘ a'))}
    {hβ : MapsTo (symmetricMap g) (torus (range ∘ b)) (torus (range ∘ b'))}
    {hγ : MapsTo (symmetricMap g) (torus (range ∘ c)) (torus (range ∘ c'))}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    (hindex : ∀ (ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x y v) (F : ℤ), HasShiftedIndex z ψ₀ F →
        HasShiftedIndex (g z) (mapTriangleClass (symmetricMap g) hα hβ hγ ψ₀) F)
    {q : ℚ} (h : HasTriangleChernSquare z ψ q) :
    HasTriangleChernSquare (g z) (mapTriangleClass (symmetricMap g) hα hβ hγ ψ) q := by
  have hmap : ∀ {ψ₁ ψ₂ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x y v} {P : S → ℤ}, IsTranslatedBy ψ₁ ψ₂ P → IsTranslatedBy
      (mapTriangleClass (symmetricMap g) hα hβ hγ ψ₁)
      (mapTriangleClass (symmetricMap g) hα hβ hγ ψ₂) (P ∘ g.symm) := by
    rintro ψ₁ ψ₂ P ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [offTriple_carried g ha hb hc]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨n, hn, hn'⟩ := hk p hp
    refine ⟨n, isTriangleMultiplicity_mapTriangleClass hg hn, ?_⟩
    rw [comp_apply, g.symm_apply_apply]
    exact isTriangleMultiplicity_mapTriangleClass hg hn'
  obtain ⟨R, m, Q, hm, hRR, hR, rfl⟩ := h
  refine ⟨R ∘ g.symm, m, Q, hm, hasIntersectionPairing_carried hg hT hT' ha hb hc hRR,
    fun P hP => ?_, rfl⟩
  obtain ⟨l, ⟨ψ₁, ψ₂, F₁, F₂, h₁, h₂, hF₁, hF₂, hl⟩, hRP⟩ :=
    hR _ (isTriplyPeriodicDomain_comp hg hT hT' ha hb hc hP)
  have e : (P ∘ g) ∘ g.symm = P := funext fun p => congrArg P (g.apply_symm_apply p)
  refine ⟨l, ⟨_, _, F₁, F₂, e ▸ hmap h₁, ?_, hindex _ _ hF₁, hindex _ _ hF₂, hl⟩,
    e ▸ hasIntersectionPairing_carried hg hT hT' ha hb hc hRP⟩
  have h' := hmap h₂
  rwa [show (-(P ∘ g)) ∘ g.symm = -P from funext fun p => by simp] at h'

end FloerTheory.AbsoluteGrading

end
