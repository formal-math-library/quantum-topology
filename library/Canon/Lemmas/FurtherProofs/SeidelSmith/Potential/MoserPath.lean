/-
Paths of submanifolds that are exact for potentials, and uniqueness in Moser's theorem.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.ExactIsotopy
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Moser

/-!
# Moser families

The diffeomorphisms of Moser's theorem carry paths of submanifolds that are exact for the potentials
to paths of exact submanifolds for the flat form.  Two such families for the same potentials on one
member, which begin with the identity, differ by Hamiltonian isotopies.

## Main definitions and results

* `SeidelSmith.IsMoserFamily`
* `SeidelSmith.IsPotentialFamily.exists_isMoserFamily`
* `SeidelSmith.IsMoserFamily.isExactPath`
* `SeidelSmith.IsMoserFamily.areHamiltonianIsotopicMaps`: uniqueness.
-/

open EmbeddedKahler Function Set Topology SeidelSmith.Transport FurtherTheory.SymplecticKhovanov
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E : Type} {B W P : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivatives of inverse maps are inverse. -/
theorem fderiv_fderiv_of_leftInverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g g' : V → V} (hg : Differentiable ℝ g) (hg' : Differentiable ℝ g') (h : LeftInverse g g')
    (y v : V) : fderiv ℝ g (g' y) (fderiv ℝ g' y v) = v := by
  have h1 := congrArg (fun T : V →L[ℝ] V => T v) (fderiv_fun_comp y (hg (g' y)) (hg' y))
  rw [show (fun z => g (g' z)) = id from funext h, fderiv_id] at h1
  exact h1.symm

/-- The maps `f r`, for `r` in `[0, 1]`, move the compact submanifold `L` of dimension `d` through
submanifolds of the members `F r` of a family that are exact for the potentials `Φ r`, starting with
`L` itself. -/
structure IsPotentialPath (d : ℕ) (F : ℝ → Set E) (Φ : ℝ → E → ℝ) (L : Set E) (f : ℝ → E → E) :
    Prop where
  isCompact : IsCompact L
  isSubmanifold : HigherBord.IsSubmanifold d L
  contDiff : ContDiff ℝ ∞ (uncurry f)
  zero : ∀ y ∈ L, f 0 y = y
  mapsTo : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (f r) L (F r)
  injOn : ∀ r ∈ Icc (0 : ℝ) 1, InjOn (f r) L
  injective_fderiv : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ (f r) y v = 0 → v = 0
  exact : ∃ k : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry k) ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ L,
    ∀ v ∈ tangent L y, potentialForm (Φ r) (f r y) (fderiv ℝ (f r) y v) = fderiv ℝ (k r) y v

/-- The maps `g p`, with the inverses `g' p`, are diffeomorphisms of the members over `b p`, for `p`
in `S`, that carry `N` times the flat form to that of the potential `Φ p`, up to differentials. -/
structure IsMoserFamily (G : B × E → W) (b : P → B) (S : Set P) (N : ℝ) (Φ : P → E → ℝ)
    (g g' : P → E → E) : Prop where
  contDiff : ContDiff ℝ ∞ (uncurry g)
  contDiff_inverse : ContDiff ℝ ∞ (uncurry g')
  left_inverse : ∀ p y, g' p (g p y) = y
  right_inverse : ∀ p y, g p (g' p y) = y
  mapsTo : ∀ p ∈ S, MapsTo (g p) (level G (b p)) (level G (b p))
  mapsTo_inverse : ∀ p ∈ S, MapsTo (g' p) (level G (b p)) (level G (b p))
  exact : ∃ κ : P → E → ℝ, ContDiff ℝ ∞ (uncurry κ) ∧ ∀ p ∈ S, ∀ y ∈ level G (b p), ∀ v,
    slope G (b p, y) v = 0 → potentialForm (Φ p) (g p y) (fderiv ℝ (g p) y v) =
      N * liouvilleForm y v + fderiv ℝ (κ p) y v

/-- **Moser's theorem.**  A family of potentials has a Moser family, which does not move the members
where the potential is flat. -/
theorem IsPotentialFamily.exists_isMoserFamily {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] {G : B × E → W}
    {b : P → B} {S : Set P} {N : ℝ} {Φ : P → E → ℝ} (hΦ : IsPotentialFamily G b S N Φ) {O : Set B}
    (h : IsTameFamily G O) (hb : ContDiff ℝ ∞ b) (hS : IsCompact S) (hbS : MapsTo b S O) :
    ∃ g g' : P → E → E, IsMoserFamily G b S N Φ g g' ∧
      ∀ p ∈ S, (∀ y ∈ level G (b p), Φ p y = N * ‖y‖ ^ 2 / 4) →
        ∀ y ∈ level G (b p), g p y = y := by
  obtain ⟨g, g', κ, -, hg, hg', hκ, hinv, -, hlev, hθ, hfix⟩ := exists_moser h hb hS hbS hΦ
  exact ⟨g, g', ⟨hg, hg', fun p y => (hinv p y).1, fun p y => (hinv p y).2,
    fun p hp y hy => (hlev p hp y hy).1, fun p hp y hy => (hlev p hp y hy).2, κ, hκ, hθ⟩, hfix⟩

namespace IsMoserFamily

variable {G : B × E → W} {b : P → B} {S : Set P} {N : ℝ} {Φ : P → E → ℝ} {g g' : P → E → E}

omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
/-- A Moser family may be restricted to a part of the parameters. -/
theorem comp (hg : IsMoserFamily G b S N Φ g g') {P' : Type*} [NormedAddCommGroup P']
    [NormedSpace ℝ P'] {ι : P' → P} (hι : ContDiff ℝ ∞ ι) {S' : Set P'} (hS : MapsTo ι S' S) :
    IsMoserFamily G (b ∘ ι) S' N (Φ ∘ ι) (g ∘ ι) (g' ∘ ι) := by
  obtain ⟨κ, hκ, hθ⟩ := hg.exact
  have h1 : ContDiff ℝ ∞ fun q : P' × E => (ι q.1, q.2) :=
    (hι.comp contDiff_fst).prodMk contDiff_snd
  exact ⟨hg.contDiff.comp h1, hg.contDiff_inverse.comp h1, fun p => hg.left_inverse (ι p),
    fun p => hg.right_inverse (ι p), fun p hp => hg.mapsTo (ι p) (hS hp),
    fun p hp => hg.mapsTo_inverse (ι p) (hS hp), κ ∘ ι, hκ.comp h1, fun p hp => hθ (ι p) (hS hp)⟩

omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
/-- Only the members and the potentials over `S` matter. -/
theorem congr (hg : IsMoserFamily G b S N Φ g g') {b₁ : P → B} {Φ₁ : P → E → ℝ} (hb : EqOn b b₁ S)
    (hΦ : EqOn Φ Φ₁ S) : IsMoserFamily G b₁ S N Φ₁ g g' := by
  obtain ⟨κ, hκ, hθ⟩ := hg.exact
  refine ⟨hg.contDiff, hg.contDiff_inverse, hg.left_inverse, hg.right_inverse, fun p hp => ?_,
    fun p hp => ?_, κ, hκ, fun p hp => ?_⟩
  · rw [← hb hp]
    exact hg.mapsTo p hp
  · rw [← hb hp]
    exact hg.mapsTo_inverse p hp
  · rw [← hb hp, ← hΦ hp]
    exact hθ p hp

variable {O : Set B} [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] {b : ℝ → B} {Φ : ℝ → E → ℝ}
  {g g' : ℝ → E → E} {d : ℕ} {L : Set E} {f : ℝ → E → E}

/-- **Exact paths for potentials.**  A Moser family carries a path of submanifolds that are exact
for the potentials to a path of exact submanifolds for the flat form. -/
theorem isExactPath (hg : IsMoserFamily G b (Icc 0 1) N Φ g g') (h : IsTameFamily G O)
    (hb : MapsTo b (Icc 0 1) O) (hN : N ≠ 0)
    (hf : IsPotentialPath d (fun r => level G (b r)) Φ L f) :
    IsExactPath d (fun r => level G (b r)) (g' 0 '' L) fun r y => g' r (f r (g 0 y)) := by
  obtain ⟨κ, hκ, hθ⟩ := hg.exact
  obtain ⟨k, hk, hfk⟩ := hf.exact
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hgd := differentiable_of_uncurry hg.contDiff
  have hgd' := differentiable_of_uncurry hg.contDiff_inverse
  have hfd := differentiable_of_uncurry hf.contDiff
  have hinj : ∀ r, Injective (g' r) := fun r => LeftInverse.injective (hg.right_inverse r)
  have hgg' := fun r => fderiv_fderiv_of_leftInverse (hgd r) (hgd' r) (hg.right_inverse r)
  have hinj' : ∀ r y v, fderiv ℝ (g' r) y v = 0 → v = 0 := fun r y v hv => by
    rw [← hgg' r y v, hv, map_zero]
  obtain ⟨hS, -⟩ := isSubmanifold_image hf.isCompact hf.isSubmanifold (f := g' 0)
    (hg.contDiff_inverse.comp (contDiff_prodMk_right 0)) (hinj 0).injOn fun y _ v _ => hinj' 0 y v
  have hu : ContDiff ℝ ∞ (uncurry fun r y => f r (g 0 y)) := hf.contDiff.comp
    (contDiff_fst.prodMk (hg.contDiff.comp (contDiff_const.prodMk contDiff_snd)))
  have hu' : ContDiff ℝ ∞ (uncurry fun r y => g' r (f r (g 0 y))) :=
    hg.contDiff_inverse.comp (contDiff_fst.prodMk hu)
  -- the derivative of the path
  have hD : ∀ r y w, fderiv ℝ (fun y => g' r (f r (g 0 y))) (g' 0 y) w =
      fderiv ℝ (g' r) (f r y) (fderiv ℝ (f r) y (fderiv ℝ (g 0) (g' 0 y) w)) := fun r y w => by
    rw [fderiv_fun_comp (g' 0 y) (hgd' r _) (differentiable_of_uncurry hu r _),
      fderiv_fun_comp (g' 0 y) (hfd r _) (hgd 0 _), hg.right_inverse]
    rfl
  have hT : ∀ y ∈ L, ∀ w ∈ tangent (g' 0 '' L) (g' 0 y), fderiv ℝ (g 0) (g' 0 y) w ∈ tangent L y :=
    fun y hy w hw => by
      have h1 := fderiv_mem_tangent (B := L) (hgd 0 (g' 0 y)) (fun z hz => by
        obtain ⟨x, hx, rfl⟩ := hz
        rwa [hg.right_inverse]) hw
      rwa [hg.right_inverse] at h1
  refine ⟨hf.isCompact.image (hgd' 0).continuous, hS, hu', ?_, ?_, ?_, ?_,
    fun r y => N⁻¹ * (k r (g 0 y) - κ r (g' r (f r (g 0 y)))), ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [hg.right_inverse, hf.zero y hy]
  · rintro r hr _ ⟨y, hy, rfl⟩
    simp only [hg.right_inverse]
    exact hg.mapsTo_inverse r hr (hf.mapsTo r hr hy)
  · rintro r hr _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hyz
    simp only [hg.right_inverse] at hyz
    rw [hf.injOn r hr hy hz (hinj r hyz)]
  · rintro r hr _ ⟨y, hy, rfl⟩ w hw h1
    rw [hD] at h1
    have h2 := hf.injective_fderiv r hr y hy _ (hT y hy w hw) (hinj' r _ _ h1)
    have h3 := fderiv_fderiv_of_leftInverse (hgd' 0) (hgd 0) (hg.left_inverse 0) (g' 0 y) w
    rw [← h3, h2, map_zero]
  · exact contDiff_const.mul ((hk.comp (contDiff_fst.prodMk (hg.contDiff.comp
      (contDiff_const.prodMk contDiff_snd)))).sub (hκ.comp (contDiff_fst.prodMk hu')))
  · rintro r hr _ ⟨y, hy, rfl⟩ w hw
    have hz : g' r (f r y) ∈ level G (b r) := hg.mapsTo_inverse r hr (hf.mapsTo r hr hy)
    have hx := fderiv_mem_tangent (B := level G (b r)) (differentiable_of_uncurry hu' r (g' 0 y))
      (fun z hz => by
        obtain ⟨x, hx, rfl⟩ := hz
        simp only [hg.right_inverse]
        exact hg.mapsTo_inverse r hr (hf.mapsTo r hr hx)) hw
    rw [hg.right_inverse, h.mem_tangent_iff (hb hr) hz] at hx
    have h1 := hθ r hr _ hz _ hx
    rw [hD, hgg', hg.right_inverse, hfk r hr y hy _ (hT y hy w hw)] at h1
    have h2 := (differentiable_of_uncurry hk r (g 0 (g' 0 y))).hasFDerivAt.comp (g' 0 y)
      (hgd 0 (g' 0 y)).hasFDerivAt
    have h3 := (differentiable_of_uncurry hκ r (g' r (f r (g 0 (g' 0 y))))).hasFDerivAt.comp
      (g' 0 y) (differentiable_of_uncurry hu' r (g' 0 y)).hasFDerivAt
    have h4 : HasFDerivAt (fun y => N⁻¹ * (k r (g 0 y) - κ r (g' r (f r (g 0 y))))) _ (g' 0 y) :=
      (h2.sub h3).const_mul N⁻¹
    rw [h4.fderiv, hD]
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, hD, hg.right_inverse,
      smul_eq_mul, h1]
    field_simp
    ring

variable {b₀ : B}

/-- A path of submanifolds of one member that are exact for the potentials joins isotopic ones,
after the maps of a Moser family. -/
theorem areHamiltonianIsotopic_of_isPotentialPath
    (hg : IsMoserFamily G (fun _ => b₀) (Icc 0 1) N Φ g g') (h : IsTameFamily G O) (hb₀ : b₀ ∈ O)
    (hN : N ≠ 0) (hf : IsPotentialPath d (fun _ => level G b₀) Φ L f) :
    AreHamiltonianIsotopic (level G b₀) (g' 0 '' L) (g' 1 '' (f 1 '' L)) := by
  have h1 := (h.isRegularFibre hb₀).areHamiltonianIsotopic_of_isExactPath
    (hg.isExactPath h (fun _ _ => hb₀) hN hf)
  rwa [image_image, show (fun y => g' 1 (f 1 (g 0 (g' 0 y)))) = fun y => g' 1 (f 1 y) from
    funext fun y => by rw [hg.right_inverse], ← image_image (g' 1)] at h1

/-- **Uniqueness in Moser's theorem.**  Two Moser families for the same potentials on one member
that begin with the same map differ by a Hamiltonian isotopy. -/
theorem areHamiltonianIsotopicMaps (hg : IsMoserFamily G (fun _ => b₀) (Icc 0 1) N Φ g g')
    {g₁ g₁' : ℝ → E → E} (hg₁ : IsMoserFamily G (fun _ => b₀) (Icc 0 1) N Φ g₁ g₁')
    (h : IsTameFamily G O) (hb₀ : b₀ ∈ O) (hN : N ≠ 0) (h0 : EqOn (g 0) (g₁ 0) (level G b₀)) :
    AreHamiltonianIsotopicMaps (level G b₀) id fun y => g₁' 1 (g 1 y) := by
  obtain ⟨κ, hκ, hθ⟩ := hg.exact
  obtain ⟨κ₁, hκ₁, hθ₁⟩ := hg₁.exact
  have hY := h.isRegularFibre hb₀
  have hgd := differentiable_of_uncurry hg.contDiff
  have hgd₁ := differentiable_of_uncurry hg₁.contDiff
  have hgd₁' := differentiable_of_uncurry hg₁.contDiff_inverse
  have hf : ContDiff ℝ ∞ (uncurry fun r y => g₁' r (g r y)) :=
    hg₁.contDiff_inverse.comp (contDiff_fst.prodMk hg.contDiff)
  have hf' : ContDiff ℝ ∞ (uncurry fun r y => g' r (g₁ r y)) :=
    hg.contDiff_inverse.comp (contDiff_fst.prodMk hg₁.contDiff)
  have hκ' : ContDiff ℝ ∞ (uncurry fun r y => N⁻¹ * (κ r y - κ₁ r (g₁' r (g r y)))) :=
    contDiff_const.mul (hκ.sub (hκ₁.comp (contDiff_fst.prodMk hf)))
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (fun y => g₁' r (g r y)) (level G b₀) (level G b₀) :=
    fun r hr => (hg₁.mapsTo_inverse r hr).comp (hg.mapsTo r hr)
  obtain ⟨H, hH⟩ := hY.exists_isExactHamiltonianIsotopy hf.contDiffOn hf'.contDiffOn hκ'.contDiffOn
    hm (fun r hr => (hg.mapsTo_inverse r hr).comp (hg₁.mapsTo r hr))
    (fun r _ => ⟨fun y _ => by simp only [hg₁.right_inverse, hg.left_inverse],
      fun y _ => by simp only [hg.right_inverse, hg₁.left_inverse]⟩) fun r hr y hy v hv => by
    have hv' := (h.mem_tangent_iff hb₀ hy v).1 hv
    have hfd := differentiable_of_uncurry hf r
    have hx := (h.mem_tangent_iff hb₀ (hm r hr hy) _).1 (fderiv_mem_tangent (hfd y) (hm r hr) hv)
    have h2 := hθ r hr y hy v hv'
    have h3 := hθ₁ r hr _ (hm r hr hy) _ hx
    have h4 : fderiv ℝ (fun y => g₁' r (g r y)) y v =
        fderiv ℝ (g₁' r) (g r y) (fderiv ℝ (g r) y v) :=
      congrArg (fun T : E →L[ℝ] E => T v) (fderiv_fun_comp y (hgd₁' r (g r y)) (hgd r y))
    have h5 : HasFDerivAt (fun y => N⁻¹ * (κ r y - κ₁ r (g₁' r (g r y)))) _ y :=
      ((differentiable_of_uncurry hκ r y).hasFDerivAt.sub ((differentiable_of_uncurry hκ₁ r
        (g₁' r (g r y))).hasFDerivAt.comp y (hfd y).hasFDerivAt)).const_mul N⁻¹
    rw [hY.fderivWithin_apply (hfd y) (.of_forall fun _ => rfl) hy hv',
      hY.fderivWithin_apply h5.differentiableAt (.of_forall fun _ => rfl) hy hv', h5.fderiv]
    simp only [hg₁.right_inverse] at h3
    rw [h4, fderiv_fderiv_of_leftInverse (hgd₁ r) (hgd₁' r) (hg₁.right_inverse r), h2, ← h4] at h3
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rw [eq_inv_mul_iff_mul_eq₀ hN]
    linear_combination -h3
  have h2 : ∀ y ∈ level G b₀, g' 0 (g₁ 0 y) = y := fun y hy => by rw [← h0 hy, hg.left_inverse]
  exact hY.areHamiltonianIsotopicMaps_of_flow ((hY.isExactSymplectomorphism_flow hH
    (left_mem_Icc.2 zero_le_one)).congr fun y hy => hH.map_zero y hy) hH fun y hy => by
      simp only [id, h2 y hy]

/-- Two Moser families for the same potentials on one member that begin with the same map give
isotopic copies of each compact subset. -/
theorem areHamiltonianIsotopic (hg : IsMoserFamily G (fun _ => b₀) (Icc 0 1) N Φ g g')
    {g₁ g₁' : ℝ → E → E} (hg₁ : IsMoserFamily G (fun _ => b₀) (Icc 0 1) N Φ g₁ g₁')
    (h : IsTameFamily G O) (hb₀ : b₀ ∈ O) (hN : N ≠ 0) (h0 : EqOn (g 0) (g₁ 0) (level G b₀))
    {K : Set E} (hK : IsCompact K) (hKY : K ⊆ level G b₀) :
    AreHamiltonianIsotopic (level G b₀) (g' 1 '' K) (g₁' 1 '' K) := by
  have h1 := (hg.areHamiltonianIsotopicMaps hg₁ h hb₀ hN h0).image
    (hK.image (differentiable_of_uncurry hg.contDiff_inverse 1).continuous)
    ((image_mono hKY).trans (hg.mapsTo_inverse 1 (right_mem_Icc.2 zero_le_one)).image_subset)
  rw [image_id, image_image] at h1
  simpa only [hg.right_inverse] using h1

end IsMoserFamily

end SeidelSmith
