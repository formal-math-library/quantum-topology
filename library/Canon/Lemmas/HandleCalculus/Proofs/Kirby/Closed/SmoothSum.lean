/-
Connected sums of smooth oriented three-manifolds as sums of topological ones.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopSums
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Basic

/-!
# Smooth and topological connected sums

A closed oriented smooth three-manifold is an oriented topological manifold, and two orientations
of a connected one differ at most by the sign.  A smooth connected sum gives a connected sum of
topological manifolds once the signs of the summands are chosen to fit that of the sum: the
parameters `t` of the discs are turned into those of the inversion by `x ↦ (1 + ‖x‖)⁻¹ • x`.

## Main definitions

* `HandleCalculus.reversed`: an oriented manifold with the opposite orientation.

## Main results

* `HandleCalculus.exists_isConnectedSum_of_smooth`
* `HandleCalculus.homeomorphic_or_homeomorphic_reversed`
* `HandleCalculus.isConnectedSum_reversed`
-/

noncomputable section

open Set Metric Filter Function Topology TopManifold
open scoped Manifold ContDiff
open KneserMilnor (localClass Carries IsFamilyOn preservesOn_iff isFamilyOn_localClass
  carries_or_carries_neg regularSpace_of_manifold)

universe u

namespace HandleCalculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The opposite orientation exists. -/
private theorem exists_orientation_neg (P : OrientedManifold.{u} 3) :
    ∃ o : TopManifold.Orientation 3 P.carrier, ∀ x ∈ manifoldInterior 3 P.carrier,
      localClass o x = (-localClass P.orientation) x :=
  KneserMilnor.exists_orientation P.isTopologicalManifold
    (isFamilyOn_localClass P.orientation P.isTopologicalManifold).neg

/-- An oriented manifold with the opposite orientation. -/
def reversed (P : OrientedManifold.{u} 3) : OrientedManifold.{u} 3 where
  carrier := P.carrier
  isTopologicalManifold := P.isTopologicalManifold
  orientation := (exists_orientation_neg P).choose

/-- The classes of the opposite orientation. -/
theorem localClass_reversed (P : OrientedManifold.{u} 3) {x : P.carrier}
    (hx : x ∈ manifoldInterior 3 P.carrier) :
    localClass (reversed P).orientation x = -localClass P.orientation x :=
  (exists_orientation_neg P).choose_spec x hx

/-- A map that carries the negatives carries the opposite orientations. -/
private theorem carries_reversed {P : OrientedManifold.{u} 3} {Y : Type u} [TopologicalSpace Y]
    {ν : KneserMilnor.ClassFamily 3 Y} {f : P.carrier → Y} {x : P.carrier}
    (hx : x ∈ manifoldInterior 3 P.carrier) (h : Carries (-localClass P.orientation) ν f x) :
    Carries (localClass (reversed P).orientation) ν f x := by
  obtain ⟨U, hU, p, rfl, hc, hi, α, hα, hfα⟩ := h
  exact ⟨U, hU, p, rfl, hc, hi, α, hα.trans (localClass_reversed P hx).symm, hfα⟩

/-- A map which preserves the orientations preserves the opposite ones. -/
theorem preservesOn_reversed {A B : OrientedManifold.{u} 3} {f : A.carrier → B.carrier}
    {U : Set A.carrier} (hU : IsOpen U) (hf : IsOpenEmbedding (U.domRestrict f))
    (h : A.orientation.PreservesOn B.orientation f U) :
    (reversed A).orientation.PreservesOn (reversed B).orientation f U := by
  refine (preservesOn_iff A.isTopologicalManifold B.isTopologicalManifold hU hf).2
    fun x hx hxi => carries_reversed hxi ?_
  exact (((preservesOn_iff A.isTopologicalManifold B.isTopologicalManifold hU hf).1 h x hx
    hxi).neg).congr_target (localClass_reversed B
      ((KneserMilnor.mem_manifoldInterior_iff_of_embedding hU hf hx).2 hxi)).symm

/-- The opposite orientations are related by the same homeomorphism. -/
theorem homeomorphic_reversed {A B : OrientedManifold.{u} 3} (h : A.Homeomorphic B) :
    (reversed A).Homeomorphic (reversed B) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, preservesOn_reversed isOpen_univ
    (e.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) he⟩

/-- A connected sum with all orientations reversed. -/
theorem isConnectedSum_reversed {A B P : OrientedManifold.{u} 3}
    (h : TopManifold.IsConnectedSum A B P) :
    TopManifold.IsConnectedSum (reversed A) (reversed B) (reversed P) := by
  obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := KneserMilnor.exists_isSumBy h
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  exact KneserMilnor.IsSumBy.isConnectedSum (A := reversed A) (B := reversed B) (P := reversed P)
    (i₁ := i₁) (i₂ := i₂) (j₁ := j₁) (j₂ := j₂)
    ⟨hd.chart₁, hd.chart₂, hd.piece₁, hd.piece₂,
      preservesOn_reversed isOpen_compl_singleton hd.piece₁ hd.preserves₁,
      preservesOn_reversed isOpen_compl_singleton hd.piece₂ hd.preserves₂, hd.cover, hd.meet,
      hd.glue⟩

/-- A manifold without boundary is its interior. -/
theorem manifoldInterior_eq_univ (X : Type*) [TopologicalSpace X] [ChartedSpace E3 X] :
    manifoldInterior 3 X = univ := eq_univ_of_forall fun x => fun {_} hx => by
  rw [TopManifold.boundary_eq_empty_of_chartedSpace] at hx
  exact hx

/-- **Two connected oriented manifolds without boundary on homeomorphic spaces** agree up to the
sign. -/
theorem homeomorphic_or_homeomorphic_reversed {A B : OrientedManifold.{u} 3}
    (e : A.carrier ≃ₜ B.carrier) [PreconnectedSpace A.carrier]
    (hA : manifoldInterior 3 A.carrier = univ) (hB : manifoldInterior 3 B.carrier = univ) :
    A.Homeomorphic B ∨ (reversed A).Homeomorphic B := by
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  have := regularSpace_of_manifold B.isTopologicalManifold
  have hopen : IsOpenEmbedding ((univ : Set A.carrier).domRestrict e) :=
    e.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  rcases carries_or_carries_neg (hA ▸ isFamilyOn_localClass A.orientation A.isTopologicalManifold)
    (hB ▸ isFamilyOn_localClass B.orientation B.isTopologicalManifold) isPreconnected_univ hopen
    (mapsTo_univ _ _) with h | h
  · exact .inl ⟨e, (preservesOn_iff A.isTopologicalManifold B.isTopologicalManifold isOpen_univ
      hopen).2 fun x hx _ => h x hx⟩
  · refine .inr ⟨e, (preservesOn_iff A.isTopologicalManifold B.isTopologicalManifold isOpen_univ
      hopen).2 fun x hx hxi => carries_reversed hxi ?_⟩
    have := (h x hx).neg
    rwa [neg_neg] at this

/-- A closed oriented smooth three-manifold is an oriented topological manifold. -/
theorem exists_topological (N : Canon.ClosedOrientedManifold 3) :
    ∃ _ : IsTopologicalManifold 3 N.carrier, Nonempty (TopManifold.Orientation 3 N.carrier) := by
  have : SecondCountableTopology N.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact E3 N.carrier
  refine ⟨IsTopologicalManifold.of_chartedSpace_euclideanSpace, ?_⟩
  have h := (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 3) (M := N.carrier)).1
    ⟨Manifold.Orientation.ofOther N.orientation⟩
  rwa [finrank_euclideanSpace_fin] at h

/-- The parameter of a disc as that of the inversion. -/
private def rimSquash (x : E3) : E3 := (1 + ‖x‖)⁻¹ • x

/-- The parameter is an open embedding onto the unit ball. -/
private theorem rimSquash_spec : IsOpenEmbedding rimSquash ∧ range rimSquash = ball 0 1 := by
  have hn : ∀ x, ‖rimSquash x‖ = ‖x‖ / (1 + ‖x‖) := fun x => by
    rw [rimSquash, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  let φ : OpenPartialHomeomorph E3 E3 :=
    { toFun := rimSquash
      invFun := fun y => (1 - ‖y‖)⁻¹ • y
      source := univ
      target := ball 0 1
      map_source' := fun x _ => by
        rw [mem_ball_zero_iff, hn, div_lt_one (by positivity)]
        linarith
      map_target' := fun _ _ => trivial
      left_inv' := fun x _ => by
        show (1 - ‖rimSquash x‖)⁻¹ • rimSquash x = x
        have h : (1 : ℝ) + ‖x‖ ≠ 0 := by positivity
        rw [hn, rimSquash, smul_smul]
        field_simp
        simp
      right_inv' := fun y hy => by
        rw [mem_ball_zero_iff] at hy
        show rimSquash ((1 - ‖y‖)⁻¹ • y) = y
        have h : (1 - ‖y‖) ≠ 0 := by linarith
        rw [rimSquash, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), smul_smul]
        field_simp
        simp
      open_source := isOpen_univ
      open_target := isOpen_ball
      continuousOn_toFun := by
        refine (Continuous.continuousOn ?_)
        unfold rimSquash
        exact ((continuous_const.add continuous_norm).inv₀ fun x : E3 =>
          (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne').smul continuous_id
      continuousOn_invFun := by
        refine ((continuousOn_const.sub continuous_norm.continuousOn).inv₀ fun y hy => ?_).smul
          continuousOn_id
        rw [mem_ball_zero_iff] at hy
        simp only [Pi.sub_apply]
        linarith }
  exact ⟨φ.isOpenEmbedding rfl, by
    rw [← image_univ]; exact φ.image_source_eq_target⟩

/-- The inversion in the parameters. -/
private theorem rimSquash_inversion {x : E3} (hx : x ≠ 0) :
    rimSquash (EuclideanGeometry.inversion 0 1 x) = (1 - ‖rimSquash x‖) • (‖x‖⁻¹ • x) ∧
      rimSquash x = ‖rimSquash x‖ • (‖x‖⁻¹ • x) ∧ ‖rimSquash x‖ ∈ Ioo (0 : ℝ) 1 := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hn : ‖rimSquash x‖ = ‖x‖ / (1 + ‖x‖) := by
    rw [rimSquash, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hi : EuclideanGeometry.inversion (0 : E3) 1 x = (‖x‖ ^ 2)⁻¹ • x := by
    rw [EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
      one_div, inv_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hn, hi, rimSquash, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul, smul_smul]
    congr 1
    field_simp
    ring
  · rw [hn, rimSquash, smul_smul]
    congr 1
    field_simp
  · rw [hn]; positivity
  · rw [hn, div_lt_one (by positivity)]
    linarith

/-- **A smooth connected sum gives a topological one**, with signs of the summands that fit any
orientation of the sum. -/
theorem exists_isConnectedSum_of_smooth {M N X : Canon.ClosedOrientedManifold 3}
    (h : Canon.IsOrientedConnectedSum M.orientation N.orientation X.orientation)
    (Z : OrientedManifold.{0} 3) (φ : Z.carrier ≃ₜ X.carrier) :
    ∃ A B : OrientedManifold.{0} 3, Nonempty (A.carrier ≃ₜ M.carrier) ∧
      Nonempty (B.carrier ≃ₜ N.carrier) ∧ TopManifold.IsConnectedSum A B Z := by
  classical
  obtain ⟨hMc, hNc, i₁, i₂, ψ₁, ψ₂, hs⟩ := h
  obtain ⟨hMt, ⟨oM⟩⟩ := exists_topological M
  obtain ⟨hNt, ⟨oN⟩⟩ := exists_topological N
  have : Nonempty X.carrier := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E3)
    exact ⟨ψ₁ ⟨i₁ x, fun e => hx (hs.disc₁.isOpenEmbedding.injective e)⟩⟩
  let x₀ : Z.carrier := φ.symm (Classical.arbitrary _)
  have := Z.isTopologicalManifold.t2Space
  have := regularSpace_of_manifold Z.isTopologicalManifold
  have hZi : manifoldInterior 3 Z.carrier = univ := eq_univ_of_forall fun z => fun {_} hz => by
    refine notMem_boundary_of_mem_source (φ.toOpenPartialHomeomorph.trans
      (chartAt E3 (φ z))) ?_ hz
    simp
  -- one summand with its sign
  have piece : ∀ (K : Canon.ClosedOrientedManifold 3) (_ : ConnectedSpace K.carrier)
      (hK : IsTopologicalManifold 3 K.carrier) (oK : TopManifold.Orientation 3 K.carrier)
      {i : E3 → K.carrier} (_ : IsOpenEmbedding i)
      {ψ : Canon.puncturedAt (𝓡 3) (i 0) → X.carrier} (_ : IsOpenEmbedding ψ),
      ∃ A : OrientedManifold.{0} 3, ∃ e : A.carrier ≃ₜ K.carrier, ∃ j : A.carrier → Z.carrier,
        IsOpenEmbedding (({e.symm (i 0)}ᶜ : Set A.carrier).domRestrict j) ∧
        A.orientation.PreservesOn Z.orientation j {e.symm (i 0)}ᶜ ∧
        ∀ a (ha : e a ≠ i 0), j a = φ.symm (ψ ⟨e a, ha⟩) := by
    intro K hKc hK oK i hi ψ hψ
    let j : K.carrier → Z.carrier := fun a => if ha : a = i 0 then x₀ else φ.symm (ψ ⟨a, ha⟩)
    let p : ↥({i 0}ᶜ : Set K.carrier) → Canon.puncturedAt (𝓡 3) (i 0) := fun a => ⟨a.1, a.2⟩
    have hp : IsOpenEmbedding p := (Homeomorph.setCongr rfl).isOpenEmbedding
    have hj : IsOpenEmbedding (({i 0}ᶜ : Set K.carrier).domRestrict j) := by
      rw [show ({i 0}ᶜ : Set K.carrier).domRestrict j = φ.symm ∘ ψ ∘ p from
        funext fun a => dif_neg a.2]
      exact φ.symm.isOpenEmbedding.comp (hψ.comp hp)
    let A₀ : OrientedManifold.{0} 3 := ⟨K.carrier, hK, oK⟩
    have hAi : manifoldInterior 3 K.carrier = univ := manifoldInterior_eq_univ _
    have := hK.t2Space
    have hfam : IsFamilyOn (localClass oK) ({i 0}ᶜ : Set K.carrier) :=
      (hAi ▸ isFamilyOn_localClass oK hK).mono isOpen_compl_singleton (subset_univ _)
    have hV : IsFamilyOn (localClass Z.orientation) (univ : Set Z.carrier) :=
      hZi ▸ isFamilyOn_localClass Z.orientation Z.isTopologicalManifold
    have hpre : IsPreconnected ({i 0}ᶜ : Set K.carrier) :=
      KneserMilnor.isPreconnected_compl_center hi
    rcases carries_or_carries_neg hfam hV hpre hj (mapsTo_univ _ _) with hc | hc
    · exact ⟨A₀, Homeomorph.refl _, j, hj,
        (preservesOn_iff hK Z.isTopologicalManifold isOpen_compl_singleton hj).2
          fun x hx _ => hc x hx, fun a ha => dif_neg ha⟩
    · refine ⟨reversed A₀, Homeomorph.refl _, j, hj,
        (preservesOn_iff hK Z.isTopologicalManifold isOpen_compl_singleton hj).2
          fun x hx hxi => carries_reversed (P := A₀) hxi ?_, fun a ha => dif_neg ha⟩
      have := (hc x hx).neg
      rwa [neg_neg] at this
  obtain ⟨A, e₁, j₁, hj₁, hp₁, hv₁⟩ :=
    piece M hMc hMt oM hs.disc₁.isOpenEmbedding hs.isOpenEmbedding₁
  obtain ⟨B, e₂, j₂, hj₂, hp₂, hv₂⟩ :=
    piece N hNc hNt oN hs.disc₂.isOpenEmbedding hs.isOpenEmbedding₂
  refine ⟨A, B, ⟨e₁⟩, ⟨e₂⟩, ?_⟩
  obtain ⟨hσ, hσr⟩ := rimSquash_spec
  have hσ0 : rimSquash 0 = 0 := smul_zero _
  refine ⟨e₁.symm ∘ i₁ ∘ rimSquash, e₂.symm ∘ i₂ ∘ rimSquash, j₁, j₂,
    e₁.symm.isOpenEmbedding.comp (hs.disc₁.isOpenEmbedding.comp hσ),
    e₂.symm.isOpenEmbedding.comp (hs.disc₂.isOpenEmbedding.comp hσ),
    by rwa [comp_apply, comp_apply, hσ0], by rwa [comp_apply, comp_apply, hσ0],
    by rwa [comp_apply, comp_apply, hσ0], by rwa [comp_apply, comp_apply, hσ0], ?_, ?_, ?_⟩
  all_goals simp only [comp_apply, hσ0]
  · refine eq_univ_of_forall fun z => ?_
    rcases hs.exists_eq (φ z) with ⟨p, hp⟩ | ⟨q, hq⟩
    · refine .inl ⟨e₁.symm p, fun e => p.2 (e₁.symm.injective e), ?_⟩
      rw [hv₁ _ (by rw [e₁.apply_symm_apply]; exact p.2)]
      simp [hp]
    · refine .inr ⟨e₂.symm q, fun e => q.2 (e₂.symm.injective e), ?_⟩
      rw [hv₂ _ (by rw [e₂.apply_symm_apply]; exact q.2)]
      simp [hq]
  · refine subset_antisymm ?_ (subset_inter (image_mono ?_) ?_)
    · rintro z ⟨⟨a, ha, rfl⟩, b, hb, he⟩
      have ha' : e₁ a ≠ i₁ 0 := fun e => ha (e₁.injective (e.trans (e₁.apply_symm_apply _).symm))
      have hb' : e₂ b ≠ i₂ 0 := fun e => hb (e₂.injective (e.trans (e₂.apply_symm_apply _).symm))
      rw [hv₁ a ha', hv₂ b hb'] at he
      obtain ⟨v, hv, hva⟩ := (hs.mem_range_iff _).1 ⟨_, φ.symm.injective he⟩
      obtain ⟨x, rfl⟩ : v ∈ range rimSquash := hσr.symm ▸ hv
      refine mem_image_of_mem j₁ ⟨x, fun h0 => ha' ?_, e₁.injective ?_⟩
      · rw [show x = 0 from h0, hσ0] at hva
        exact hva.symm
      · simpa using hva
    · rintro _ ⟨x, hx, rfl⟩ e
      exact hx (hσ.injective ((hs.disc₁.isOpenEmbedding.injective (e₁.symm.injective e)).trans
        hσ0.symm))
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hne : i₁ (rimSquash x) ≠ i₁ 0 := fun e => hx (hσ.injective
        ((hs.disc₁.isOpenEmbedding.injective e).trans hσ0.symm))
      obtain ⟨q, hq⟩ := (hs.mem_range_iff ⟨_, hne⟩).2
        ⟨_, hσr ▸ mem_range_self x, rfl⟩
      refine ⟨e₂.symm q, fun e => q.2 (e₂.symm.injective e), ?_⟩
      rw [hv₂ _ (by rw [e₂.apply_symm_apply]; exact q.2), hv₁ _ (by simpa using hne)]
      simp [hq]
  · intro x hx
    obtain ⟨h₂, h₁, ht⟩ := rimSquash_inversion hx
    have hu : ‖x‖⁻¹ • x ∈ sphere (0 : E3) 1 := by simp [norm_smul, hx]
    have hne₁ : i₁ (rimSquash x) ≠ i₁ 0 := fun e => hx (hσ.injective
      ((hs.disc₁.isOpenEmbedding.injective e).trans hσ0.symm))
    have hne₂ : i₂ (rimSquash (EuclideanGeometry.inversion 0 1 x)) ≠ i₂ 0 := fun e =>
      KneserMilnor.inversion_ne_zero hx (hσ.injective
        ((hs.disc₂.isOpenEmbedding.injective e).trans hσ0.symm))
    rw [hv₁ _ (by simpa using hne₁), hv₂ _ (by simpa using hne₂)]
    refine congrArg φ.symm ((hs.eq_iff _ _).2 ⟨_, hu, _, ht, ?_, ?_⟩)
    · show e₁ (e₁.symm _) = _
      rw [e₁.apply_symm_apply, ← h₁]
    · show e₂ (e₂.symm _) = _
      rw [e₂.apply_symm_apply, h₂]

end HandleCalculus

end
