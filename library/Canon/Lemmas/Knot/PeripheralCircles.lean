/-
The meridian circle and the parallel circle of a tube of a link, as subsets, and their homology.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Knot.LinkAmbientOrient
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.TubeTwist

/-!
# The meridian circle and the parallel circle of a tube

For a tube `T` of a link, the images of the meridian `θ ↦ T i (0, e^{iθ})` and of the parallel
`t ↦ T i (t, 1)` of a component are two circles on the boundary torus.  This file describes them
as subsets and shows that the homology class of a loop that runs once along such a circle is
trivial or not independently of the parametrization, the direction and the base point.

## Main statements

* `FundamentalGroup.abelianization_of_eq_one_iff_of_range_eq`: loops that run once around the
  same simple closed curve are null-homologous together.
* `Knot.Tube.carrier_meridian`, `Knot.Tube.carrier_parallel`: the two circles as images of
  `{0} × S¹` and of `S¹ × {1}`; they lie on the boundary torus and meet in one point.
* `Knot.Tube.parallelHomology_eq_one_iff_of_carrier_eq`: tubes with the same parallel circle are
  zero-framed together.
* `Knot.Tube.meridianHomology_eq_one_iff_of_carrier_eq`: the same for a meridian circle that is
  the parallel circle of another tube.
* The circles of the conjugated, reversed and twisted tubes.
-/

open scoped Manifold
open unitInterval

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- Two loops that run once around the same simple closed curve of a Hausdorff space are
null-homologous together: if `c` and `c'` are closed curves of period `2π` without double points
and with the same image, the loop `s ↦ c (2πs)` is trivial in the abelianised fundamental group
exactly when the loop `s ↦ c' (2πs)` is.  The two curves may have different parametrizations,
directions and base points. -/
theorem abelianization_of_eq_one_iff_of_range_eq [T2Space X] {c c' : ℝ → X} (hc : Continuous c)
    (hc' : Continuous c') (hp : Function.Periodic c (2 * Real.pi))
    (hp' : Function.Periodic c' (2 * Real.pi))
    (hi : ∀ s t, c s = c t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hi' : ∀ s t, c' s = c' t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hr : Set.range c = Set.range c') {b b' : X} (γ : Path b b) (γ' : Path b' b')
    (hγ : ∀ s : I, γ s = c (2 * Real.pi * s)) (hγ' : ∀ s : I, γ' s = c' (2 * Real.pi * s)) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk γ)) = 1 ↔
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk γ')) = 1 := by
  obtain ⟨ε, θ, hθ, hcθ⟩ := Circle.exists_orderIso_flip_of_range_eq hc hc' hp hp' hi hi' hr
  -- the free homotopy that straightens the change of parameter
  let K : C(I × I, X) :=
    ⟨fun q => c' (Knot.Link.flip ε
      ((1 - (q.1 : ℝ)) * θ (2 * Real.pi * q.2) + q.1 * (2 * Real.pi * q.2))), by
      have hθc : Continuous θ := θ.continuous
      have hf : Continuous (Knot.Link.flip ε) := by
        cases ε
        · exact continuous_id
        · exact continuous_neg
      exact hc'.comp (hf.comp (by fun_prop))⟩
  have hK : ∀ r, K (r, 0) = K (r, 1) := by
    intro r
    show c' (Knot.Link.flip ε ((1 - (r : ℝ)) * θ (2 * Real.pi * ((0 : I) : ℝ)) +
        r * (2 * Real.pi * ((0 : I) : ℝ)))) =
      c' (Knot.Link.flip ε ((1 - (r : ℝ)) * θ (2 * Real.pi * ((1 : I) : ℝ)) +
        r * (2 * Real.pi * ((1 : I) : ℝ))))
    have h1 : θ (2 * Real.pi * ((1 : I) : ℝ)) = θ (2 * Real.pi * ((0 : I) : ℝ)) + 2 * Real.pi := by
      rw [← hθ]
      simp
    rw [h1]
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one, add_zero]
    have h2 : (1 - (r : ℝ)) * (θ 0 + 2 * Real.pi) + r * (2 * Real.pi) =
        (1 - (r : ℝ)) * θ 0 + 2 * Real.pi := by ring
    rw [h2]
    cases ε
    · exact (hp' _).symm
    · show c' (-((1 - (r : ℝ)) * θ 0)) = c' (-((1 - (r : ℝ)) * θ 0 + 2 * Real.pi))
      rw [neg_add, ← sub_eq_add_neg, hp'.sub_eq]
  have h0 : ∀ s, γ s = K (0, s) := by
    intro s
    show γ s = c' (Knot.Link.flip ε ((1 - ((0 : I) : ℝ)) * θ (2 * Real.pi * s) +
      ((0 : I) : ℝ) * (2 * Real.pi * s)))
    rw [hγ s, hcθ]
    simp
  let δ : Path b (K (1, 0)) :=
    { toFun := fun r => K (r, 0)
      continuous_toFun := K.continuous.comp (by fun_prop)
      source' := by rw [← h0 0, γ.source]
      target' := rfl }
  have key : ∀ {b₁ : X} (γ₁ : Path b₁ b₁), (∀ s, γ₁ s = K (1, s)) →
      (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk γ)) = 1 ↔
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk γ₁)) = 1) := by
    intro b₁ γ₁ h1
    obtain rfl : b₁ = K (1, 0) := by rw [← h1 0, γ₁.source]
    have ht := transport_of_freeHomotopy K hK γ γ₁ δ h0 h1 fun _ => rfl
    rw [← ht, ← abelianizationCongr_of, MulEquiv.map_eq_one_iff]
  have hK1 : ∀ s : I, K (1, s) = c' (Knot.Link.flip ε (2 * Real.pi * s)) := by
    intro s
    show c' (Knot.Link.flip ε ((1 - ((1 : I) : ℝ)) * θ (2 * Real.pi * s) +
      ((1 : I) : ℝ) * (2 * Real.pi * s))) = _
    simp
  cases ε
  · exact key γ' fun s => by rw [hK1 s, hγ' s]; rfl
  · rw [key γ'.symm fun s => ?_, Path.Homotopic.Quotient.mk_symm]
    · show Abelianization.of (fromPath (Path.Homotopic.Quotient.mk γ'))⁻¹ = 1 ↔ _
      rw [map_inv, inv_eq_one]
    · rw [hK1 s]
      show γ' (σ s) = c' (-(2 * Real.pi * s))
      rw [hγ' (σ s)]
      rw [unitInterval.coe_symm_eq, ← hp' (-(2 * Real.pi * s))]
      congr 1
      ring

end FundamentalGroup

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-! ### The two circles -/

/-- The image of the meridian of a tube is the circle `T i ({0} × S¹)`. -/
theorem carrier_meridian (T : Tube L) (i : Fin n) :
    (T.meridian i).carrier = T i '' ({0} ×ˢ Metric.sphere (0 : ℂ) 1) := by
  ext x
  rw [Link.mem_carrier]
  constructor
  · rintro ⟨-, θ, rfl⟩
    exact ⟨(0, Complex.exp (θ * Complex.I)),
      ⟨rfl, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I θ)⟩, rfl⟩
  · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    obtain rfl : t = 0 := ht
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff w).1 (mem_sphere_zero_iff_norm.1 hw)
    exact ⟨0, θ, rfl⟩

/-- The image of the parallel of a tube is the circle `T i (S¹ × {1})`. -/
theorem carrier_parallel (T : Tube L) (i : Fin n) :
    (T.parallel i).carrier = T i '' (Set.univ ×ˢ {1}) := by
  ext x
  rw [Link.mem_carrier]
  constructor
  · rintro ⟨-, t, rfl⟩
    exact ⟨(t, 1), ⟨Set.mem_univ _, rfl⟩, rfl⟩
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    obtain rfl : w = 1 := hw
    exact ⟨0, t, rfl⟩

/-- The meridian circle of a tube lies on the boundary torus. -/
theorem carrier_meridian_subset_boundaryTorus (T : Tube L) (i : Fin n) :
    (T.meridian i).carrier ⊆ T.boundaryTorus i := by
  rw [carrier_meridian]
  exact Set.image_mono (Set.prod_mono (Set.subset_univ _) subset_rfl)

/-- The parallel circle of a tube lies on the boundary torus. -/
theorem carrier_parallel_subset_boundaryTorus (T : Tube L) (i : Fin n) :
    (T.parallel i).carrier ⊆ T.boundaryTorus i := by
  rw [carrier_parallel]
  refine Set.image_mono (Set.prod_mono subset_rfl ?_)
  rintro w rfl
  exact mem_sphere_zero_iff_norm.2 norm_one

/-- The meridian circle and the parallel circle of a tube meet in the single point
`T i (0, 1)`. -/
theorem carrier_meridian_inter_carrier_parallel (T : Tube L) (i : Fin n) :
    (T.meridian i).carrier ∩ (T.parallel i).carrier = {T i (0, 1)} := by
  ext x
  rw [carrier_meridian, carrier_parallel]
  constructor
  · rintro ⟨⟨⟨t, w⟩, ⟨ht, -⟩, rfl⟩, ⟨⟨t', w'⟩, ⟨-, hw'⟩, h⟩⟩
    obtain rfl : t = 0 := ht
    obtain rfl : w' = 1 := hw'
    rw [← T.disc_eq_of_apply_eq h]
    rfl
  · rintro rfl
    exact ⟨⟨(0, 1), ⟨rfl, mem_sphere_zero_iff_norm.2 norm_one⟩, rfl⟩,
      ⟨(0, 1), ⟨Set.mem_univ _, rfl⟩, rfl⟩⟩

/-- The loop `s ↦ T i (2πs, 1)`, `0 ≤ s ≤ 1`, runs through the parallel circle of the tube. -/
theorem range_apply_two_pi_mul_one (T : Tube L) (i : Fin n) :
    Set.range (fun s : I => T i (2 * Real.pi * s, 1)) = (T.parallel i).carrier := by
  ext x
  rw [Link.mem_carrier]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨0, 2 * Real.pi * s, rfl⟩
  · rintro ⟨-, t, rfl⟩
    obtain ⟨u, hu, e⟩ := ((T.parallel i).periodic 0).exists_mem_Ico₀ Real.two_pi_pos t
    have hs : u / (2 * Real.pi) ∈ I :=
      ⟨div_nonneg hu.1 Real.two_pi_pos.le, (div_le_one Real.two_pi_pos).2 hu.2.le⟩
    refine ⟨⟨u / (2 * Real.pi), hs⟩, ?_⟩
    show T i (2 * Real.pi * (u / (2 * Real.pi)), 1) = T.parallel i 0 t
    rw [e, mul_div_cancel₀ u Real.two_pi_pos.ne']
    rfl

/-- The loop `s ↦ T i (0, e^{2πis})`, `0 ≤ s ≤ 1`, runs through the meridian circle of the
tube. -/
theorem range_apply_zero_exp (T : Tube L) (i : Fin n) :
    Set.range (fun s : I => T i (0, Complex.exp (2 * Real.pi * s * Complex.I))) =
      (T.meridian i).carrier := by
  ext x
  rw [Link.mem_carrier]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨0, 2 * Real.pi * s, ?_⟩
    show T i (0, Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I))
    push_cast
    rfl
  · rintro ⟨-, t, rfl⟩
    obtain ⟨u, hu, e⟩ := ((T.meridian i).periodic 0).exists_mem_Ico₀ Real.two_pi_pos t
    have hs : u / (2 * Real.pi) ∈ I :=
      ⟨div_nonneg hu.1 Real.two_pi_pos.le, (div_le_one Real.two_pi_pos).2 hu.2.le⟩
    refine ⟨⟨u / (2 * Real.pi), hs⟩, ?_⟩
    show T i (0, Complex.exp (2 * Real.pi * ((u / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)) =
      T.meridian i 0 t
    rw [e]
    show _ = T i (0, Complex.exp ((u : ℂ) * Complex.I))
    congr 3
    push_cast
    field_simp

/-! ### The meridian disc -/

/-- The disc `w ↦ T i (0, w)` of a tube over the parameter `0` is continuous. -/
theorem continuous_apply_zero (T : Tube L) (i : Fin n) : Continuous fun w : ℂ => T i (0, w) :=
  (T.contMDiff i).continuous.comp (by fun_prop)

/-- The disc `w ↦ T i (0, w)` of a tube over the parameter `0` is injective. -/
theorem injective_apply_zero (T : Tube L) (i : Fin n) :
    Function.Injective fun w : ℂ => T i (0, w) := fun _ _ h => T.disc_eq_of_apply_eq h

/-- The disc `w ↦ T i (0, w)` of a tube meets the component exactly at its centre. -/
theorem apply_zero_mem_range_iff (T : Tube L) (i : Fin n) (w : ℂ) :
    T i (0, w) ∈ Set.range (L i) ↔ w = 0 := by
  constructor
  · intro h
    by_contra hw
    exact T.apply_notMem_range i 0 hw h
  · rintro rfl
    exact ⟨0, (T.core i 0).symm⟩

/-- The closed unit disc of the disc `w ↦ T i (0, w)` lies in the closed tube. -/
theorem image_apply_zero_subset_closedTube (T : Tube L) (i : Fin n) :
    (fun w : ℂ => T i (0, w)) '' Metric.closedBall 0 1 ⊆ T.closedTube := by
  rintro - ⟨w, hw, rfl⟩
  exact Set.mem_iUnion.2 ⟨i, (0, w), ⟨Set.mem_univ _, hw⟩, rfl⟩

/-- The boundary circle of the disc `w ↦ T i (0, w)` is the meridian circle. -/
theorem image_apply_zero_sphere (T : Tube L) (i : Fin n) :
    (fun w : ℂ => T i (0, w)) '' Metric.sphere 0 1 = (T.meridian i).carrier := by
  rw [carrier_meridian]
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(0, w), ⟨rfl, hw⟩, rfl⟩
  · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    obtain rfl : t = 0 := ht
    exact ⟨w, hw, rfl⟩

/-! ### The homology classes of the two circles -/

section Homology

/-- A knot in the complement of a component of a link, as a closed curve of that complement. -/
private theorem exists_curve (i : Fin n) (P : Link (𝓡 3) M 1)
    (hP : ∀ t, P 0 t ∉ Set.range (L i)) :
    ∃ c : ℝ → ↥(Set.range (L i))ᶜ, Continuous c ∧ Function.Periodic c (2 * Real.pi) ∧
      (∀ s t, c s = c t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧ (∀ t, (c t : M) = P 0 t) ∧
      Set.range c = Subtype.val ⁻¹' P.carrier := by
  refine ⟨fun t => ⟨P 0 t, hP t⟩, Continuous.subtype_mk (P.contMDiff 0).continuous _,
    fun t => Subtype.ext (P.periodic 0 t), fun s t h => (P.injective (congrArg Subtype.val h)).2,
    fun _ => rfl, ?_⟩
  ext x
  rw [Set.mem_preimage, Link.mem_carrier]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨0, t, rfl⟩
  · rintro ⟨j, t, h⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨t, Subtype.ext h⟩

variable [T2Space M]

/-- Two knots in the complement of a component of a link with the same image are null-homologous
together: a loop of the complement that runs once along the first one is trivial in the
abelianised fundamental group exactly when a loop that runs once along the second one is. -/
theorem abelianization_of_eq_one_iff_of_carrier_eq (i : Fin n) {P P' : Link (𝓡 3) M 1}
    (h : P.carrier = P'.carrier) {b b' : ↥(Set.range (L i))ᶜ} (γ : Path b b) (γ' : Path b' b')
    (hγ : ∀ s : I, (γ s : M) = P 0 (2 * Real.pi * s))
    (hγ' : ∀ s : I, (γ' s : M) = P' 0 (2 * Real.pi * s)) :
    Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 ↔
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) = 1 := by
  have hP : ∀ (Q : Link (𝓡 3) M 1) {y : ↥(Set.range (L i))ᶜ} (δ : Path y y),
      (∀ s : I, (δ s : M) = Q 0 (2 * Real.pi * s)) → ∀ t, Q 0 t ∉ Set.range (L i) := by
    intro Q y δ hδ t
    obtain ⟨u, hu, e⟩ := (Q.periodic 0).exists_mem_Ico₀ Real.two_pi_pos t
    have hs : u / (2 * Real.pi) ∈ I :=
      ⟨div_nonneg hu.1 Real.two_pi_pos.le, (div_le_one Real.two_pi_pos).2 hu.2.le⟩
    have h1 := hδ ⟨u / (2 * Real.pi), hs⟩
    rw [show 2 * Real.pi * ((⟨u / (2 * Real.pi), hs⟩ : I) : ℝ) = u from
      mul_div_cancel₀ u Real.two_pi_pos.ne'] at h1
    rw [e, ← h1]
    exact (δ _).2
  obtain ⟨c, hc, hp, hi, hcP, hr⟩ := exists_curve i P (hP P γ hγ)
  obtain ⟨c', hc', hp', hi', hcP', hr'⟩ := exists_curve i P' (hP P' γ' hγ')
  exact FundamentalGroup.abelianization_of_eq_one_iff_of_range_eq hc hc' hp hp' hi hi'
    (by rw [hr, hr', h]) γ γ' (fun s => Subtype.ext ((hγ s).trans (hcP _).symm))
    fun s => Subtype.ext ((hγ' s).trans (hcP' _).symm)

/-- Two tubes of a link whose parallels of a component have the same image are zero-framed on
that component together. -/
theorem parallelHomology_eq_one_iff_of_carrier_eq (T T' : Tube L) (i : Fin n)
    (h : (T.parallel i).carrier = (T'.parallel i).carrier) :
    T.parallelHomology i = 1 ↔ T'.parallelHomology i = 1 :=
  abelianization_of_eq_one_iff_of_carrier_eq i h (T.parallelLoop i) (T'.parallelLoop i)
    (fun _ => rfl) fun _ => rfl

/-- If the meridian circle of a tube of a link is the parallel circle of another tube, the
meridian of the first is null-homologous in the complement of the component exactly when the
parallel of the second is. -/
theorem meridianHomology_eq_one_iff_of_carrier_eq (T T' : Tube L) (i : Fin n)
    (h : (T'.meridian i).carrier = (T.parallel i).carrier) :
    T'.meridianHomology i = 1 ↔ T.parallelHomology i = 1 :=
  abelianization_of_eq_one_iff_of_carrier_eq i h (T'.meridianLoop i) (T.parallelLoop i)
    (fun s => by
      show T' i (0, Complex.exp (2 * Real.pi * s * Complex.I)) =
        T' i (0, Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
      push_cast
      rfl) fun _ => rfl

end Homology

/-! ### Symmetries of the solid torus -/

/-- A map composed with an involution of its domain has the same image on every set that the
involution preserves. -/
private theorem image_comp_involution {α β : Type*} {f : α → β} {e : α → α}
    (he : ∀ p, e (e p) = p) {S : Set α} (hS : ∀ p ∈ S, e p ∈ S) :
    (fun p => f (e p)) '' S = f '' S := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨e p, hS p hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨e p, hS p hp, congrArg f (he p)⟩

/-- Conjugating the disc coordinate of a tube on some components does not change its meridian
circles. -/
theorem carrier_meridian_conjOn (T : Tube L) (c : Fin n → Bool) (i : Fin n) :
    ((T.conjOn c).meridian i).carrier = (T.meridian i).carrier := by
  rw [carrier_meridian, carrier_meridian]
  refine image_comp_involution (f := T i) (discConjIf_discConjIf (c i)) ?_
  rintro p ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [Set.mem_singleton_iff, discConjIf_fst]
    exact h1
  · rw [mem_sphere_zero_iff_norm, norm_discConjIf_snd]
    exact mem_sphere_zero_iff_norm.1 h2

/-- Conjugating the disc coordinate of a tube on some components does not change its parallel
circles. -/
theorem carrier_parallel_conjOn (T : Tube L) (c : Fin n → Bool) (i : Fin n) :
    ((T.conjOn c).parallel i).carrier = (T.parallel i).carrier := by
  rw [carrier_parallel, carrier_parallel]
  refine image_comp_involution (f := T i) (discConjIf_discConjIf (c i)) ?_
  rintro ⟨t, w⟩ ⟨-, h2⟩
  obtain rfl : w = 1 := h2
  have h := discConjIf_ofReal (c i) t 1
  rw [Complex.ofReal_one] at h
  rw [h]
  exact ⟨Set.mem_univ _, rfl⟩

/-- The tube `(t, w) ↦ T i (-t, conj w)` of the reversed link has the same meridian circles. -/
theorem carrier_meridian_rev (T : Tube L) (i : Fin n) :
    (T.rev.meridian i).carrier = (T.meridian i).carrier := by
  rw [carrier_meridian, carrier_meridian]
  refine image_comp_involution (f := T i) (e := halfTurn) (fun p => by simp) ?_
  rintro ⟨t, w⟩ ⟨h1, h2⟩
  obtain rfl : t = 0 := h1
  refine ⟨by simp, ?_⟩
  rw [mem_sphere_zero_iff_norm] at h2 ⊢
  simpa using h2

/-- The tube `(t, w) ↦ T i (-t, conj w)` of the reversed link has the same parallel circles. -/
theorem carrier_parallel_rev (T : Tube L) (i : Fin n) :
    (T.rev.parallel i).carrier = (T.parallel i).carrier := by
  rw [carrier_parallel, carrier_parallel]
  refine image_comp_involution (f := T i) (e := halfTurn) (fun p => by simp) ?_
  rintro ⟨t, w⟩ ⟨-, h2⟩
  obtain rfl : w = 1 := h2
  exact ⟨Set.mem_univ _, by simp⟩

/-- The tube `(t, w) ↦ T i (-t, conj w)` of the reversed link has the same closed
neighbourhood. -/
theorem closedTube_rev (T : Tube L) : T.rev.closedTube = T.closedTube := by
  refine Set.iUnion_congr fun i => ?_
  refine image_comp_involution (f := T i) (e := halfTurn) (fun p => by simp) ?_
  rintro ⟨t, w⟩ ⟨-, h2⟩
  refine ⟨Set.mem_univ _, ?_⟩
  rw [mem_closedBall_zero_iff] at h2 ⊢
  simpa using h2

/-- The twist of a tube has the same meridian circles. -/
theorem carrier_meridian_twist (T : Tube L) (k : Fin n → ℤ) (i : Fin n) :
    ((T.twist k).meridian i).carrier = (T.meridian i).carrier := by
  rw [carrier_meridian, carrier_meridian]
  ext x
  constructor
  · rintro ⟨⟨t, w⟩, ⟨h1, h2⟩, rfl⟩
    obtain rfl : t = 0 := h1
    exact ⟨(0, w), ⟨rfl, h2⟩, (T.twist_apply_zero k i w).symm⟩
  · rintro ⟨⟨t, w⟩, ⟨h1, h2⟩, rfl⟩
    obtain rfl : t = 0 := h1
    exact ⟨(0, w), ⟨rfl, h2⟩, T.twist_apply_zero k i w⟩

/-- The twist of a tube by `0` on a component has the same parallel circle on that
component. -/
theorem carrier_parallel_twist_of_eq_zero (T : Tube L) {k : Fin n → ℤ} {i : Fin n}
    (hk : k i = 0) : ((T.twist k).parallel i).carrier = (T.parallel i).carrier := by
  have h : ∀ t : ℝ, T.twist k i (t, 1) = T i (t, 1) := fun t => by
    rw [twist_apply, hk]
    simp
  rw [carrier_parallel, carrier_parallel]
  ext x
  constructor
  · rintro ⟨⟨t, w⟩, ⟨-, h2⟩, rfl⟩
    obtain rfl : w = 1 := h2
    exact ⟨(t, 1), ⟨Set.mem_univ _, rfl⟩, (h t).symm⟩
  · rintro ⟨⟨t, w⟩, ⟨-, h2⟩, rfl⟩
    obtain rfl : w = 1 := h2
    exact ⟨(t, 1), ⟨Set.mem_univ _, rfl⟩, h t⟩

end Knot.Tube
