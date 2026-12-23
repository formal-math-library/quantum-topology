/-
The curve bundle of the regular differentials with simple poles at given marks.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EulerSum
import Canon.Lemmas.GromovWitten.FixedMaps.PoleSections

/-!
# The differentials with poles at marks as a bundle

The regular differentials of the stable curves that may have simple poles at the marks of a set `S`
form a curve bundle.  A differential is given by its residues at the marks of `S` but the first and
by a regular differential, so the Euler class is that of the Hodge bundle times a power of the
parameter.

## Main definitions

* `GromovWitten.FixedMaps.poleBundle`: the bundle.

## Main results

* `GromovWitten.FixedMaps.eulerPolynomial_poleBundle`: the Euler class.
-/

open Filter Function Polynomial Set Topology StableMappingClass.Moduli RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten.FixedMaps

variable {g n : ℕ}

open Finset in
/-- The marks of `S` but the first. -/
abbrev laterMarks (S : Finset (Fin n)) : Finset (Fin n) :=
  {i ∈ S | ∃ j ∈ S, j < i}

theorem card_laterMarks (S : Finset (Fin n)) : (laterMarks S).card = S.card - 1 := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · rfl
  rw [← Finset.card_erase_of_mem (S.min'_mem hS)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_erase, and_comm (a := i ≠ _)]
  refine and_congr_right fun hi => ⟨fun ⟨j, hj, hji⟩ => ((S.min'_le j hj).trans_lt hji).ne',
    fun h => ⟨_, S.min'_mem hS, (S.min'_le i hi).lt_of_ne h.symm⟩⟩

variable (g) (S : Finset (Fin n))

/-- Differentials whose residue is `1` at one of the later marks of `S` and `0` at the others. -/
theorem exists_poleBasis (i : laterMarks S) :
    ∃ σ : ∀ C : StableNodalCurve g n, poleForms C.node (C.mark '' S),
      (∀ C, HasSimpleResidue (σ C : atlas ℂ C.carrier → ℂ → ℂ) (C.mark i) 1 ∧
        ∀ k : laterMarks S, k ≠ i →
          HasSimpleResidue (σ C : atlas ℂ C.carrier → ℂ → ℂ) (C.mark k) 0) ∧
      (∀ {C D : StableNodalCurve g n} (e : Biholomorph C.carrier D.carrier)
        (he : IsNodalIso C D e), poleMap S e he (σ C) = σ D) ∧
      ∀ {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
        {h : ∀ k, C.carrier → (D k).carrier}, IsNearLimit C D h →
          TendsToForm atTop h (range (specialPoint C))
            (fun k => (σ (D k) : atlas ℂ (D k).carrier → ℂ → ℂ)) (σ C) := by
  obtain ⟨hi, j, hj, hji⟩ := Finset.mem_filter.1 i.2
  have hS : S.Nonempty := ⟨j, hj⟩
  have hlt : ∀ k ∈ laterMarks S, k ≠ S.min' hS := fun k hk => by
    obtain ⟨-, j, hj, hjk⟩ := Finset.mem_filter.1 hk
    exact ((S.min'_le j hj).trans_lt hjk).ne'
  obtain ⟨σ, h1, h2, h3⟩ := exists_poleSection (g := g) (S := S) hi (S.min'_mem hS) (hlt i i.2)
  exact ⟨σ, fun C => ⟨(h1 C).1, fun k hk => (h1 C).2 k (fun h => hk (Subtype.ext h)) (hlt k k.2)⟩,
    h2, h3⟩

/-- Differentials whose residue is `1` at one of the later marks of `S` and `0` at the others,
chosen continuously for all stable curves. -/
def poleBasis (i : laterMarks S) (C : StableNodalCurve g n) : poleForms C.node (C.mark '' S) :=
  (exists_poleBasis g S i).choose C

variable {g S}

variable (S) in
/-- The residue at a mark of `S`. -/
def markResidue (C : StableNodalCurve g n) (i : S) : poleForms C.node (C.mark '' S) →ₗ[ℂ] ℂ :=
  LinearMap.proj (⟨C.mark i, i, i.2, rfl⟩ : (C.mark '' S : Set C.carrier)) ∘ₗ poleResidues _ _

theorem hasSimpleResidue_markResidue {C : StableNodalCurve g n}
    (θ : poleForms C.node (C.mark '' S)) (i : S) :
    HasSimpleResidue (θ : atlas ℂ C.carrier → ℂ → ℂ) (C.mark i) (markResidue S C i θ) :=
  hasSimpleResidue_poleResidues θ _

/-- The marks are no branches of nodes. -/
theorem disjoint_branches_marks (C : StableNodalCurve g n) (S : Set (Fin n)) :
    Disjoint (branches C.node) (C.mark '' S) :=
  disjoint_right.2 <| forall_mem_image.2 fun i _ => mark_notMem_branchSet C i

/-- A regular differential has no residues at the marks. -/
theorem markResidue_toPoleForms {C : StableNodalCurve g n} (θ : regularOneForms C.node) (i : S) :
    markResidue S C i (toPoleForms C.node (S.finite_toSet.image C.mark) θ) = 0 :=
  congrFun (LinearMap.mem_ker.1 ((range_toPoleForms (S.finite_toSet.image C.mark)
    (disjoint_branches_marks C S)).le (LinearMap.mem_range_self _ θ))) _

theorem markResidue_poleBasis (i : laterMarks S) (C : StableNodalCurve g n) (k : laterMarks S)
    (hk : k.1 ∈ S) :
    markResidue S C ⟨k, hk⟩ (poleBasis g S i C) = (Pi.single i 1 : laterMarks S → ℂ) k := by
  have h := (exists_poleBasis g S i).choose_spec.1 C
  refine (hasSimpleResidue_markResidue _ _).unique ?_
  obtain rfl | hki := eq_or_ne k i
  · rw [Pi.single_eq_same]
    exact h.1
  · rw [Pi.single_eq_of_ne hki]
    exact h.2 k hki

/-- The coordinates. -/
theorem poleSum_bijective (C : StableNodalCurve g n) :
    Function.Bijective ((toPoleForms C.node (S.finite_toSet.image C.mark)).coprod
      (Fintype.linearCombination ℂ fun i => poleBasis g S i C)) := by
  classical
  set f := (toPoleForms C.node (S.finite_toSet.image C.mark)).coprod
    (Fintype.linearCombination ℂ fun i => poleBasis g S i C)
  have hl : ∀ i : laterMarks S, i.1 ∈ S := fun i => (Finset.mem_filter.1 i.2).1
  have hres : ∀ v i, markResidue S C ⟨i.1, hl i⟩ (f v) = v.2 i := fun v i => by
    rw [LinearMap.coprod_apply, map_add, markResidue_toPoleForms, zero_add,
      Fintype.linearCombination_apply, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, markResidue_poleBasis, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [map_smul, markResidue_poleBasis, Pi.single_eq_of_ne hj.symm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun η => ?_⟩
  · have h1 : v.2 = 0 := funext fun i => by rw [← hres, hv, map_zero, Pi.zero_apply]
    refine Prod.ext (toPoleForms_injective (S.finite_toSet.image C.mark) ?_) h1
    rw [LinearMap.coprod_apply, h1, map_zero, add_zero] at hv
    rw [hv, Prod.fst_zero, map_zero]
  · set η' := η - f (0, fun i => markResidue S C ⟨i.1, hl i⟩ η)
    have h1 : ∀ i, markResidue S C ⟨i.1, hl i⟩ η' = 0 := fun i => by rw [map_sub, hres, sub_self]
    have h2 : ∀ i, markResidue S C i η' = 0 := fun i => by
      by_cases hi : i.1 ∈ laterMarks S
      · exact h1 ⟨i, hi⟩
      · have h := sum_residue_marks
          (r := fun k => if h : k ∈ S then markResidue S C ⟨k, h⟩ η' else 0) η'.2 fun k hk => by
            rw [dif_pos hk]
            exact hasSimpleResidue_markResidue η' ⟨k, hk⟩
        rw [Finset.sum_eq_single i.1, dif_pos i.2] at h
        · exact h
        · intro k hk hki
          rw [dif_pos hk]
          refine h1 ⟨k, Finset.mem_filter.2 ⟨hk, i, i.2, ?_⟩⟩
          refine lt_of_le_of_ne (not_lt.1 fun hlt => hi (Finset.mem_filter.2 ⟨i.2, k, hk, hlt⟩))
            hki.symm
        · exact fun h => absurd i.2 h
    obtain ⟨θ, hθ⟩ := (range_toPoleForms (S.finite_toSet.image C.mark)
      (disjoint_branches_marks C S)).ge (LinearMap.mem_ker.2 (show poleResidues _ _ η' = 0 from
        funext fun ⟨x, i, hi, hx⟩ => by subst hx; exact h2 ⟨i, hi⟩))
    refine ⟨(θ, fun i => markResidue S C ⟨i.1, hl i⟩ η), ?_⟩
    rw [← sub_eq_zero, ← sub_eq_zero.2 hθ]
    simp only [η', f, LinearMap.coprod_apply, map_zero]
    abel

variable (S) in
/-- A regular differential and numbers give the differential with poles in `S` that has these
residues at the marks of `S` but the first. -/
def poleSum (C : StableNodalCurve g n) :
    (regularOneForms C.node × (laterMarks S → ℂ)) ≃ₗ[ℂ] poleForms C.node (C.mark '' S) :=
  .ofBijective _ (poleSum_bijective C)

theorem poleSum_apply {C : StableNodalCurve g n} (θ : regularOneForms C.node)
    (t : laterMarks S → ℂ) : poleSum S C (θ, t) =
      toPoleForms C.node (S.finite_toSet.image C.mark) θ + ∑ i, t i • poleBasis g S i C :=
  rfl

variable {C D : StableNodalCurve g n}

/-- Isomorphisms of curves respect the regular differentials among those with poles. -/
theorem poleMap_toPoleForms {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    (θ : regularOneForms C.node) :
    poleMap S e he (toPoleForms C.node (S.finite_toSet.image C.mark) θ) =
      toPoleForms D.node (S.finite_toSet.image D.mark) (regularMap e he θ) := by
  refine Subtype.ext ?_
  refine (pullForm_indicator _).trans ?_
  rw [show e.toEquiv.symm ⁻¹' (branches C.node ∪ C.mark '' S)ᶜ = _ from he.symm.preimage_poles,
    ← coe_regularMap he]
  rfl

/-- Isomorphisms of curves respect the coordinates. -/
theorem poleMap_poleSum {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    (v : regularOneForms C.node × (laterMarks S → ℂ)) :
    poleMap S e he (poleSum S C v) = poleSum S D (regularMap e he v.1, v.2) := by
  rw [← v.eta, poleSum_apply, poleSum_apply, map_add, map_sum, poleMap_toPoleForms]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul]
  exact congrArg _ ((exists_poleBasis g S i).choose_spec.2.1 e he)

variable (S) in
/-- The coordinates of differentials with poles over a model family. -/
def poleFrame {C : StableNodalCurve g n} (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r)
    (a : Fin F.paramDim → ℂ) : poleForms (F.curveFamily hN a).node ((F.curveFamily hN a).mark '' S)
      ≃ₗ[ℂ] (Fin g ⊕ laterMarks S → ℂ) :=
  ((poleSum S _).symm.trans ((hodgeFrame F hN a).prodCongr (.refl ℂ _))).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ).symm

section

variable {C C' : StableNodalCurve g n} {F : CoverDiscs C} {hN : ∃ f P r, F.Normalises f P r}
  {a : Fin F.paramDim → ℂ} {F' : CoverDiscs C'} {hN' : ∃ f P r, F'.Normalises f P r}
  {a' : Fin F'.paramDim → ℂ}

/-- The coordinates of a sum. -/
theorem poleFrame_poleSum (v : regularOneForms (F.curveFamily hN a).node × (laterMarks S → ℂ)) :
    poleFrame S F hN a (poleSum S _ v) = Sum.elim (hodgeFrame F hN a v.1) v.2 := by
  change (LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ).symm
    ((hodgeFrame F hN a).prodCongr (.refl ℂ _) ((poleSum S _).symm (poleSum S _ v))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The differential with given coordinates. -/
theorem poleFrame_symm_apply (y : Fin g ⊕ laterMarks S → ℂ) : (poleFrame S F hN a).symm y =
    poleSum S _ ((hodgeFrame F hN a).symm fun i => y (.inl i), fun i => y (.inr i)) :=
  rfl

/-- An isomorphism of curves in coordinates. -/
theorem poleFrame_poleMap {e : Biholomorph (F.curveFamily hN a).carrier
      (F'.curveFamily hN' a').carrier} (he : IsNodalIso _ _ e) (y : Fin g ⊕ laterMarks S → ℂ) :
    poleFrame S F' hN' a' (poleMap S e he ((poleFrame S F hN a).symm y)) =
      Sum.elim (hodgeFrame F' hN' a' (regularMap e he ((hodgeFrame F hN a).symm
        fun i => y (.inl i)))) fun i => y (.inr i) := by
  rw [poleFrame_symm_apply, poleMap_poleSum, poleFrame_poleSum]

end

variable (g S) in
/-- The regular differentials of the stable curves with simple poles at the marks of `S`, as a curve
bundle. -/
def poleBundle : CurveBundle g n fun _ : Fin g ⊕ laterMarks S => 1 where
  fibre C := poleForms C.node (C.mark '' S)
  dilate C t := t • (LinearMap.id : poleForms C.node (C.mark '' S) →ₗ[ℂ] _)
  map e he := poleMap (S : Set (Fin n)) e he
  map_trans _ _ he he' v := poleMap_trans he he' v
  map_dilate _ _ _ _ := by simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  domain F hN := frameDomain F hN
  isOpen_domain _ _ := isOpen_frameDomain
  zero_mem_domain _ _ := zero_mem_frameDomain
  frame F hN a := poleFrame S F hN a
  frame_dilate F hN a t v i := by
    rw [pow_one, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    rfl
  tendsto_frame F hN F' hN' a ha a' ha' p p' h h' H H' e he γ hγ hl y := by
    simp only [poleFrame_poleMap]
    refine tendsto_pi_nhds.2 (Sum.rec (fun i => ?_) fun i => tendsto_const_nhds)
    exact tendsto_pi_nhds.1 (tendsto_hodgeFrame_regularMap H H' ha ha' he hγ hl
      tendsto_const_nhds) i

/-- **The Euler class of the differentials with poles**: each mark of `S` but the first gives a
trivial line. -/
theorem eulerPolynomial_poleBundle (hg : 2 < 2 * g + n) :
    (poleBundle g S).eulerPolynomial (fun _ => one_pos) hg =
      (hodgeBundle g n).eulerPolynomial (fun _ => one_pos) hg * X ^ (S.card - 1) := by
  have h1 : ∀ _ : laterMarks S, 0 < 1 := fun _ => one_pos
  have h2 : ∀ i : Fin g ⊕ laterMarks S, 0 < Sum.elim (fun _ => 1) (fun _ => 1) i :=
    Sum.rec (fun _ => one_pos) h1
  set V := (hodgeBundle g n).sum (.trivial g n fun _ : laterMarks S => 1)
  have h : V.eulerPolynomial h2 hg = (hodgeBundle g n).eulerPolynomial (fun _ => one_pos) hg *
      X ^ (S.card - 1) := by
    rw [CurveBundle.eulerPolynomial_sum _ _ (fun _ => one_pos) h1,
      CurveBundle.eulerPolynomial_trivial, Fintype.card_coe, card_laterMarks]
    simp
  rw [← h]
  have hc : Continuous (CurveBundle.Total.map (V := V) (V' := poleBundle g S)
      (fun C v => poleSum S C v) fun _ _ e he v => (poleMap_poleSum he v).symm) :=
    CurveBundle.Total.continuous_map (fun _ _ => inter_subset_left) fun F hN =>
      continuous_snd.continuousOn.congr fun q _ => by
        refine (poleFrame_poleSum (hN := hN) _).trans ?_
        funext i
        obtain i | i := i
        · exact congrFun ((hodgeFrame F hN q.1).apply_symm_apply fun i => q.2 (.inl i)) i
        · rfl
  refine CurveBundle.eulerPolynomial_eq_of_map h2 _ hg ⟨_, hc⟩ (fun x => ?_) (fun t x => ?_)
    (fun x => ?_) rfl ?_
  · obtain ⟨C, v, rfl⟩ := CurveBundle.Total.exists_mk x
    rfl
  · obtain ⟨C, v, rfl⟩ := CurveBundle.Total.exists_mk x
    refine congrArg CurveBundle.Total.mk ?_
    refine (congrArg (poleSum S C) (?_ : _ = t • v)).trans (map_smul _ _ _)
    exact Prod.ext rfl (funext fun i => congrArg (· * v.2 i) (pow_one t))
  · obtain ⟨C, v, rfl⟩ := CurveBundle.Total.exists_mk x
    exact fun h => CurveBundle.Total.mk_mem_range_zeroSection.2
      ((poleSum S C).map_eq_zero_iff.1 (CurveBundle.Total.mk_mem_range_zeroSection.1 h))
  · rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    rfl

end GromovWitten.FixedMaps
