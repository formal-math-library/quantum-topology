/-
Charts and arcs on the boundary torus from periodic data in the plane.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.PushedArcs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.Crossings
import Canon.Lemmas.Surface.PlaneChartsDomain

/-!
# The boundary torus from the plane

A parametrisation of the boundary is an open map onto it, so a map of the disc to the plane that
meets each class of translates once is a chart of the boundary, a map of the plane that commutes
with the translations is a map of the boundary, and pushed arcs of the plane are pushed arcs of
the boundary.

## Main definitions

* `FloerTheory.BorderedUniqueness.boundaryMap`: the map of the boundary of a map of the plane.

## Main results

* `FloerTheory.BorderedUniqueness.exists_torusChart`: charts.
* `FloerTheory.BorderedUniqueness.continuousOn_boundaryMap`: continuity.
* `FloerTheory.BorderedUniqueness.isPushedArc_image`: arcs.
-/

open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} {bd : Set M} {φ : ℝ × ℝ → M}

/-- The map of the boundary of a map of the plane. -/
def boundaryMap (φ : ℝ × ℝ → M) (F : ℝ × ℝ → ℝ × ℝ) (y : M) : M :=
  φ (F (Function.invFun φ y))

variable [TopologicalSpace M] (hφ : IsBorderedStructure bd φ)

include hφ

/-- Points of the plane go to one point exactly when they are translates. -/
theorem apply_eq_iff_isTranslate (x y : ℝ × ℝ) : φ x = φ y ↔ IsTranslate x y :=
  hφ.apply_eq_iff x y

/-- The value on the image of a periodic set. -/
theorem apply_mem_image_iff {K : Set (ℝ × ℝ)} (hK : ∀ x y, IsTranslate x y → y ∈ K → x ∈ K)
    (x : ℝ × ℝ) : φ x ∈ φ '' K ↔ x ∈ K := by
  refine ⟨fun ⟨y, hy, e⟩ => hK _ _ ((apply_eq_iff_isTranslate hφ x y).1 e.symm) hy,
    fun h => mem_image_of_mem φ h⟩

/-- A periodic map gives a map of the boundary. -/
theorem boundaryMap_apply {F : ℝ × ℝ → ℝ × ℝ}
    (hF : ∀ x y, IsTranslate x y → IsTranslate (F x) (F y)) (x : ℝ × ℝ) :
    boundaryMap φ F (φ x) = φ (F x) :=
  (apply_eq_iff_isTranslate hφ _ _).2 (hF _ _ ((apply_eq_iff_isTranslate hφ _ _).1
    (Function.invFun_eq (f := φ) ⟨x, rfl⟩)))

/-- The images of open sets are open in the boundary. -/
theorem isOpen_preimage_image [T2Space M] {V : Set (ℝ × ℝ)} (hV : IsOpen V) :
    IsOpen (Subtype.val ⁻¹' (φ '' V) : Set bd) := by
  let sq : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hmem : ∀ x, φ x ∈ bd := fun x => hφ.range_eq.subset (mem_range_self x)
  let q : sq → bd := fun x => ⟨φ x, hmem x⟩
  have : CompactSpace sq := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hq : Continuous q := (hφ.continuous.comp continuous_subtype_val).subtype_mk _
  have hs : Surjective q := fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := hφ.range_eq.ge hy
    refine ⟨⟨(Int.fract x.1, Int.fract x.2), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Subtype.ext ?_⟩
    exact (hφ.apply_eq_iff _ _).2 ⟨-⌊x.1⌋, -⌊x.2⌋,
      Prod.ext (by simp [Int.fract, sub_eq_add_neg]) (by simp [Int.fract, sub_eq_add_neg])⟩
  rw [← (hq.isClosedMap.isQuotientMap hq hs).isOpen_preimage]
  have he : q ⁻¹' (Subtype.val ⁻¹' (φ '' V)) =
      Subtype.val ⁻¹' (⋃ p : ℤ × ℤ, (fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) ⁻¹' V) := by
    ext ⟨x, hx⟩
    simp only [mem_preimage, mem_iUnion, q]
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨i, j, rfl⟩ := (hφ.apply_eq_iff _ _).1 e
      exact ⟨(i, j), hy⟩
    · rintro ⟨p, hp⟩
      exact ⟨_, hp, (hφ.apply_eq_iff _ _).2 ⟨p.1, p.2, rfl⟩⟩
  rw [he]
  exact (isOpen_iUnion fun p => hV.preimage (by fun_prop)).preimage continuous_subtype_val

/-- **A map of the disc that meets each class once is a chart of the boundary.** -/
theorem exists_torusChart [T2Space M] {f : ℂ → ℝ × ℝ} (hf : ContinuousOn f (ball 0 1))
    (hi : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, IsTranslate (f z) (f w) → z = w) :
    ∃ c : OpenPartialHomeomorph bd ℂ, c.target = ball 0 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, ((c.symm z : bd) : M) = φ (f z) := by
  classical
  have hmem : ∀ z, φ (f z) ∈ bd := fun z => hφ.range_eq.subset (mem_range_self _)
  have hinj : InjOn f (ball 0 1) := fun z hz w hw e => hi z hz w hw (e ▸ isTranslate_refl _)
  have hopen : ∀ O ⊆ ball (0 : ℂ) 1, IsOpen O → IsOpen (f '' O) := fun O hsub hO =>
    Brouwer.isOpen_image_of_injOn_of_charts
      (show Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) by simp)
      (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩)
      (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩) hO (hf.mono hsub) (hinj.mono hsub)
  let G : ball (0 : ℂ) 1 → bd := fun z => ⟨φ (f z), hmem z⟩
  have hG : IsOpenEmbedding G := by
    refine .of_continuous_injective_isOpenMap
      ((hφ.continuous.comp_continuousOn hf).domRestrict.subtype_mk _) (fun z w e => Subtype.ext
        (hi z z.2 w w.2 ((apply_eq_iff_isTranslate hφ _ _).1 (congrArg Subtype.val e)))) ?_
    intro O hO
    have he : G '' O = Subtype.val ⁻¹' (φ '' (f '' (Subtype.val '' O))) := by
      ext y
      simp only [mem_image, mem_preimage, exists_exists_and_eq_and, G, Subtype.ext_iff]
    rw [he]
    exact isOpen_preimage_image hφ
      (hopen _ (Subtype.coe_image_subset _ O) (isOpen_ball.isOpenMap_subtype_val O hO))
  have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  have : Nonempty bd := ⟨⟨φ 0, hφ.range_eq.subset (mem_range_self _)⟩⟩
  let j : OpenPartialHomeomorph (ball (0 : ℂ) 1) ℂ :=
    isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let c := (hG.toOpenPartialHomeomorph G).symm.trans j
  refine ⟨c, ?_, fun z hz => ?_⟩
  · ext z
    simp [c, j]
  · have hj : j.symm z = ⟨z, hz⟩ := by
      rw [← j.left_inv (x := ⟨z, hz⟩) (mem_univ _)]
      rfl
    show φ (f (j.symm z : ℂ)) = φ (f z)
    rw [hj]

/-- The map of the boundary is continuous where that of the plane is. -/
theorem continuousOn_boundaryMap [T2Space M] {F : ℝ × ℝ → ℝ × ℝ} {V : Set (ℝ × ℝ)}
    (hFt : ∀ x y, IsTranslate x y → IsTranslate (F x) (F y)) (hV : IsOpen V)
    (hF : ContinuousOn F V) : ContinuousOn (boundaryMap φ F) (φ '' V) := by
  rw [_root_.continuousOn_iff]
  rintro _ ⟨x, hx, rfl⟩ O hO hxO
  rw [boundaryMap_apply hφ hFt] at hxO
  have hW : IsOpen (V ∩ (φ ∘ F) ⁻¹' O) := (hφ.continuous.comp_continuousOn hF).isOpen_inter_preimage
    hV hO
  obtain ⟨A, hA, he⟩ := isOpen_induced_iff.1 (isOpen_preimage_image hφ hW)
  refine ⟨A, hA, ?_, ?_⟩
  · exact (iff_of_eq (congrArg (fun B : Set bd =>
      (⟨φ x, hφ.range_eq.subset (mem_range_self x)⟩ : bd) ∈ B) he)).2 ⟨x, ⟨hx, hxO⟩, rfl⟩
  · rintro y ⟨hyA, z, -, rfl⟩
    obtain ⟨w, hw, e⟩ := (iff_of_eq (congrArg (fun B : Set bd =>
      (⟨φ z, hφ.range_eq.subset (mem_range_self z)⟩ : bd) ∈ B) he)).1 hyA
    show boundaryMap φ F (φ z) ∈ O
    rw [show φ z = φ w from e.symm, boundaryMap_apply hφ hFt]
    exact hw.2

/-- **A pushed arc of the plane is one of the boundary.** -/
theorem isPushedArc_image {K : Set (ℝ × ℝ)} (hK : ∀ x y, IsTranslate x y → y ∈ K → x ∈ K)
    {Pts : Set M} {c c' : OpenPartialHomeomorph bd ℂ} {f f' : ℂ → ℝ × ℝ}
    (hc : ∀ z ∈ ball (0 : ℂ) 1, ((c.symm z : bd) : M) = φ (f z))
    (hc' : ∀ z ∈ ball (0 : ℂ) 1, ((c'.symm z : bd) : M) = φ (f' z))
    {k k' : ZMod 4} {h : ℝ → ℝ → ℝ × ℝ}
    (hcont : ContinuousOn (Function.uncurry h) (Icc 0 1 ×ˢ Icc 0 1))
    (h0 : IsTranslate (h 0 0) (f 0)) (h1 : IsTranslate (h 1 0) (f' 0))
    (hon : ∀ t ∈ Ioo (0 : ℝ) 1, h t 0 ∈ K ∧ φ (h t 0) ∉ Pts)
    (hr : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      IsTranslate (h t 0) (f (r * Complex.I ^ k.val)))
    (hr' : ∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      IsTranslate (h t 0) (f' (r * Complex.I ^ k'.val)))
    (hoff : ∀ s ∈ Ioc (0 : ℝ) 1,
      (∃ z ∈ sector k, IsTranslate (h 0 s) (f z)) ∧
      (∃ z ∈ sector (k' - 1), IsTranslate (h 1 s) (f' z)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, h t s ∉ K) :
    IsPushedArc (φ '' K) Pts c k c' k' fun t s => φ (h t s) := by
  have heq := apply_eq_iff_isTranslate hφ
  have hball : ∀ {r : ℝ} (k : ZMod 4), r ∈ Ioo (0 : ℝ) 1 →
      (r : ℂ) * Complex.I ^ k.val ∈ ball (0 : ℂ) 1 := fun {r} k hr => by
    simpa [mem_ball_zero_iff, abs_of_pos hr.1] using hr.2
  obtain ⟨ε, hε, hr⟩ := hr
  obtain ⟨ε', hε', hr'⟩ := hr'
  refine ⟨hφ.continuous.comp_continuousOn hcont, ?_, ?_, fun t ht => ?_,
    ⟨ε, hε, fun t ht => ?_⟩, ⟨ε', hε', fun t ht => ?_⟩, fun s hs => ?_⟩
  · exact ((heq _ _).2 h0).trans (hc 0 (mem_ball_self one_pos)).symm
  · exact ((heq _ _).2 h1).trans (hc' 0 (mem_ball_self one_pos)).symm
  · exact ⟨(apply_mem_image_iff hφ hK _).2 (hon t ht).1, (hon t ht).2⟩
  · obtain ⟨r, hr0, he⟩ := hr t ht
    exact ⟨r, hr0, ((heq _ _).2 he).trans (hc _ (hball k hr0)).symm⟩
  · obtain ⟨r, hr0, he⟩ := hr' t ht
    exact ⟨r, hr0, ((heq _ _).2 he).trans (hc' _ (hball k' hr0)).symm⟩
  · obtain ⟨⟨z, hz, he⟩, ⟨z', hz', he'⟩, hout⟩ := hoff s hs
    refine ⟨⟨z, hz, ((hc z (mem_ball_zero_iff.2 hz.1)).trans ((heq _ _).2 he).symm)⟩,
      ⟨z', hz', ((hc' z' (mem_ball_zero_iff.2 hz'.1)).trans ((heq _ _).2 he').symm)⟩,
      fun t ht => ⟨hφ.range_eq.subset (mem_range_self _), fun e => hout t ht
        ((apply_mem_image_iff hφ hK _).1 e)⟩⟩

end FloerTheory.BorderedUniqueness
