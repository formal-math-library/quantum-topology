/-
The perverse sheaf of a space with infinite cyclic fundamental group.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.Shift
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.FramedCover
import Canon.Lemmas.TopologicalTheories.SkeinFloer.HypercohomologyTransport
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.OrbitCharts
import Canon.Lemmas.TopologicalTheories.SkeinFloer.SL2Cohomology
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorDescent
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorNaturality
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorPieces
import Canon.Lemmas.FurtherTheory.LagrangianFloer.QuadricSheaf
import Canon.Lemmas.FurtherTheory.SkeinFloer.FreeGroup

/-!
# The perverse sheaf of a space with infinite cyclic fundamental group

The intersection of the framed Lagrangians is a copy of `SL₂(ℂ)`, along which they meet cleanly.  It
carries an orienting form, so the perverse sheaf is the constant sheaf shifted by three, and its
hypercohomology is the cohomology of `SL₂(ℂ)`.

## Main results

* `FurtherTheory.SkeinFloer.exists_homeomorph_sl_intersection`: the intersection.
* `FurtherTheory.SkeinFloer.exists_isOrientingForm_of_infiniteCyclic`: the orienting form.
* `FurtherTheory.SkeinFloer.exists_and_iso_of_infiniteCyclic`: the perverse sheaf.
* `FurtherTheory.SkeinFloer.nonempty_hypercohomology_sl_equiv`: its hypercohomology.
-/

open CategoryTheory TopologicalSpace Topology Opposite Set Manifold3 CharacterVariety Matrix
  AlgebraicTopology MicrolocalSheaf TopCat.Sheaf.Microlocal FarTopology FarTopology.SkeinFloer
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.SkeinFloer

variable {g : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}
  (h : IsHeegaardSplitting g U₀ U₁) (μ : SplittingMarking g U₀ U₁)
  (c : FreeGroup Unit ≃* FundamentalGroup Y μ.base.1)

include h in
/-- **The intersection of the framed Lagrangians is `SL₂(ℂ)`** when the fundamental group is
infinite cyclic. -/
theorem exists_homeomorph_sl_intersection :
    ∃ q : SL(2, ℂ) ≃ₜ μ.framedPair.intersection,
      ∀ P, (q P).1 = wordMap (freeWord μ c) fun _ => Matrix.of.symm P.1 := by
  obtain ⟨w, hw⟩ := exists_inverse_freeWord h μ c
  have hX := inter_framedPair_eq_wordMap h μ c
  have hinv : ∀ P : SL(2, ℂ), wordMap w (wordMap (freeWord μ c) fun _ => Matrix.of.symm P.1) =
      fun _ => Matrix.of.symm P.1 := fun P => wordMap_wordMap hw fun _ => P.2
  have hdet : ∀ x : μ.framedPair.intersection, (Matrix.of (wordMap w x.1 ())).det = 1 := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := hX ▸ hx
    exact (congrArg (fun z => (Matrix.of (z ())).det) (wordMap_wordMap hw hy)).trans (hy ())
  have hc₀ : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (v : ι → FreeGroup κ),
      Continuous (wordMap v) := fun v =>
    continuous_iff_continuousAt.2 fun y => (analyticAt_wordMap v y).continuousAt
  refine ⟨{ toFun := fun P => ⟨wordMap (freeWord μ c) fun _ => Matrix.of.symm P.1,
              hX ▸ mem_image_of_mem _ fun _ => P.2⟩
            invFun := fun x => ⟨Matrix.of (wordMap w x.1 ()), hdet x⟩
            left_inv := fun P => Subtype.ext
              (congrArg (fun z => Matrix.of (z ())) (hinv P))
            right_inv := fun x => Subtype.ext ?_
            continuous_toFun := ((hc₀ _).comp
              (continuous_pi fun _ => continuous_subtype_val)).subtype_mk _
            continuous_invFun := Continuous.subtype_mk
              ((continuous_apply ()).comp ((hc₀ w).comp continuous_subtype_val)) _ },
    fun P => rfl⟩
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy, rfl⟩ := hX ▸ hx
  change wordMap (freeWord μ c) (fun _ => wordMap w (wordMap (freeWord μ c) y) ()) = _
  rw [wordMap_wordMap hw hy]

include h c in
/-- **The orienting form** of the whole intersection. -/
theorem exists_isOrientingForm_of_infiniteCyclic {m : ℕ}
    (e : Fin μ.framedPair.halfDim ≃ Fin m ⊕ Fin 3) :
    ∃ ν, IsOrientingForm μ.framedPair e (μ.framedPair.fst ∩ μ.framedPair.snd) ν := by
  obtain ⟨q, hq⟩ := exists_homeomorph_sl_intersection h μ c
  obtain ⟨w, hw⟩ := exists_inverse_freeWord h μ c
  have hw₀ : ∀ x ∈ μ.framedPair.fst ∩ μ.framedPair.snd, x ∈ wordImage μ.fstImage := fun x hx =>
    μ.fst_eq_wordImage ▸ hx.1
  have hw₁ : ∀ x ∈ μ.framedPair.fst ∩ μ.framedPair.snd, x ∈ wordImage μ.sndImage := fun x hx =>
    μ.snd_eq_wordImage ▸ hx.2
  let y : SL(2, ℂ) → Unit → Fin 2 → Fin 2 → ℂ := fun P _ => Matrix.of.symm P.1
  have hyc : Continuous y := continuous_pi fun _ => continuous_subtype_val
  have hy : ∀ P j, (Matrix.of (y P j)).det = 1 := fun P _ => P.2
  let E : (Fin 3 → ℂ) ≃L[ℂ] (Unit → Fin 3 → ℂ) :=
    (ContinuousLinearEquiv.funUnique Unit ℂ (Fin 3 → ℂ)).symm
  let F : SL(2, ℂ) → (Fin 3 → ℂ) →L[ℂ] SurfaceTuple g := fun P =>
    ((leftTangent (wordMap (freeWord μ c) (y P))).comp
      (wordDifferential (freeWord μ c) (y P))).comp E.toContinuousLinearMap
  have hFc : Continuous F := by
    refine continuous_clm_apply.2 fun b => continuous_pi fun s => continuous_pi fun i =>
      continuous_pi fun j => ?_
    have h₁ : Continuous fun P => wordMap (freeWord μ c) (y P) :=
      continuous_iff_continuousAt.2 fun P =>
        (analyticAt_wordMap _ _).continuousAt.comp hyc.continuousAt
    have h₂ : Continuous fun P => wordDifferential (freeWord μ c) (y P) (E b) :=
      (continuous_iff_continuousAt.2 fun P =>
        (analyticAt_wordDifferential (freeWord μ c) (y P)).continuousAt.comp
          hyc.continuousAt).clm_apply continuous_const
    change Continuous fun P => (Matrix.of (wordMap (freeWord μ c) (y P) s) *
      Matrix.of (tracelessArray (wordDifferential (freeWord μ c) (y P) (E b) s))) i j
    exact (Continuous.matrix_mul (A := fun P => Matrix.of (wordMap (freeWord μ c) (y P) s))
      (B := fun P => Matrix.of (tracelessArray (wordDifferential (freeWord μ c) (y P) (E b) s)))
      ((continuous_apply s).comp h₁)
      (tracelessArray.continuous.comp ((continuous_apply s).comp h₂))).matrix_elem i j
  have hFinj : ∀ P, Function.Injective (F P) := fun P =>
    (Function.LeftInverse.injective (leftCoord_leftTangent (det_wordMap (hy P)))).comp
      ((Function.LeftInverse.injective (wordDifferential_leftInverse hw (hy P))).comp E.injective)
  have hinter : ∀ P, range (wordFrame μ.fstImage μ.fstWord (q P)) ∩
      range (wordFrame μ.sndImage μ.sndWord (q P)) = range (F P) := fun P => by
    rw [← tangentConeAt_wordImage μ.lift_fstImage_fstWord (hw₀ _ (q P).2),
      ← tangentConeAt_wordImage μ.lift_sndImage_sndWord (hw₁ _ (q P).2), ← μ.fst_eq_wordImage,
      ← μ.snd_eq_wordImage, hq P]
    refine Subset.antisymm (fun δ hδ => ?_) ?_
    · obtain ⟨b, hb⟩ := exists_eq_leftTangent_of_mem_tangentCones h μ c (hy P) hδ.1 hδ.2
      exact ⟨E.symm b, by simpa [F] using hb⟩
    · rintro _ ⟨b, rfl⟩
      exact leftTangent_mem_tangentCones h μ c (hy P) (E b)
  exact exists_isOrientingForm_orbit e q.isOpenQuotientMap subset_rfl
    (T₀ := wordFrame μ.fstImage μ.fstWord) (T₁ := wordFrame μ.sndImage μ.sndWord)
    (continuous_wordFrame _ _).continuousOn (continuous_wordFrame _ _).continuousOn
    (fun x hx => by
      rw [μ.fst_eq_wordImage]
      exact (tangentConeAt_wordImage μ.lift_fstImage_fstWord (hw₀ x hx)).subset)
    (fun x hx => by
      rw [μ.snd_eq_wordImage]
      exact (tangentConeAt_wordImage μ.lift_sndImage_sndWord (hw₁ x hx)).subset)
    (fun x hx => wordVolume_wordFrame_ne_zero μ.lift_fstImage_fstWord (hw₀ x hx))
    (fun x hx => wordVolume_wordFrame_ne_zero μ.lift_sndImage_sndWord (hw₁ x hx))
    (fun i j x hx => (continuousAt_twistedSurfaceForm continuousAt_id
      ((continuous_wordFrame _ _).clm_apply continuous_const).continuousAt
      ((continuous_wordFrame _ _).clm_apply continuous_const).continuousAt
      (μ.framedPair.fst_subset hx.1).2).continuousWithinAt)
    (fun x hx a b => twistedSurfaceForm_wordFrame μ.lift_fstImage_surfaceRelator
      μ.lift_fstImage_fstWord (hw₀ x hx) a b)
    (fun x hx a b => twistedSurfaceForm_wordFrame μ.lift_sndImage_surfaceRelator
      μ.lift_sndImage_sndWord (hw₁ x hx) a b)
    (fun x hx b hb => leftTangent_mem_range_wordFrame μ.lift_fstImage_surfaceRelator
      μ.lift_fstImage_fstWord (hw₀ x hx) hb)
    hFc hFinj (fun P b => (hinter P).symm ▸ mem_range_self b) (fun P => (hinter P).subset)
    (H := {1}) (Or.inl ⟨isPreconnected_singleton, rfl⟩)
    (fun P P' => by rw [q.injective.eq_iff, mem_singleton_iff, inv_mul_eq_one])
    (R := fun _ => 1) (fun _ _ => det_one) fun P P' hP' b => by
      rw [mem_singleton_iff.1 hP', mul_one, one_mulVec]

include h c in
/-- A splitting of a space with infinite cyclic fundamental group has positive genus. -/
theorem three_le_halfDim_of_infiniteCyclic : 3 ≤ μ.framedPair.halfDim := by
  obtain ⟨w, hw⟩ := exists_inverse_freeWord h μ c
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have h1 : w () = 1 := Subsingleton.elim _ _
    have h2 := hw ()
    rw [h1, map_one] at h2
    exact absurd h2.symm (FreeGroup.of_ne_one ())
  · exact Nat.le_mul_of_pos_left 3 hg

include h c in
/-- **The perverse sheaf of a space with infinite cyclic fundamental group** exists and is the
constant sheaf in degree `-3`. -/
theorem exists_and_iso_of_infiniteCyclic (k : Type) [Field k] :
    letI := HasDerivedCategory.standard (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))
    (∃ K, IsPerverseSheafOfPair μ.framedPair k K) ∧
      ∀ K, IsPerverseSheafOfPair μ.framedPair k K → Nonempty (DerivedCategory.Q.obj K.obj ≅
        (DerivedCategory.singleFunctor _ (-3)).obj (rankOneSheaf k _)) := by
  let := HasDerivedCategory.standard (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))
  have hclean : ∀ x ∈ μ.framedPair.fst ∩ μ.framedPair.snd, IsCleanAt μ.framedPair 3 x :=
    fun x hx => by simpa using isCleanAt_framedPair_of_free h μ c hx
  have hclean' : ∀ x ∈ μ.framedPair.fst ∩ μ.framedPair.snd, ∃ n, IsCleanAt μ.framedPair n x :=
    fun x hx => ⟨3, hclean x hx⟩
  have hd : Pairwise fun _ _ : Unit => Disjoint (⊤ : Opens μ.framedPair.intersection) ⊤ :=
    fun a b hab => absurd (Subsingleton.elim a b) hab
  let E : Fin μ.framedPair.halfDim ≃ Fin (μ.framedPair.halfDim - 3) ⊕ Fin 3 :=
    (finCongr (Nat.sub_add_cancel (three_le_halfDim_of_infiniteCyclic h μ c)).symm).trans
      finSumFinEquiv.symm
  obtain ⟨ν, hν⟩ := exists_isOrientingForm_of_infiniteCyclic h μ c E
  have hsub : Subtype.val '' ((⊤ : Opens μ.framedPair.intersection) : Set μ.framedPair.intersection)
      ⊆ μ.framedPair.fst ∩ μ.framedPair.snd := Subtype.coe_image_subset _ _
  obtain ⟨G⟩ := nonempty_stalkGenerators_of_nonempty_pieces k (Z := fun _ : Unit => ⊤) hd
    (kk := fun _ => 3) (fun _ x _ => hclean x.1 x.2)
    (fun _ _ => ⟨_, E, ν, hν.continuousOn.mono (prod_mono hsub subset_rfl),
      fun x hx => hν.sq_mul_det x (hsub hx)⟩)
    fun n l e ν c' c f z D => D.stalkHomologyMap_element k f
  obtain ⟨C, S, hsurj, hopen, hconn⟩ := μ.exists_family_connected_fibres hclean'
  refine ⟨?_, fun K hK => ?_⟩
  · obtain ⟨K, -, -, hK⟩ :=
      G.exists_isPerverseSheafOfPair hd ciSup_const (μ.exists_chart_of_mem_intersection hclean')
    exact ⟨K, hK⟩
  · obtain ⟨s, hs⟩ := G.exists_pieceGenerators ciSup_const C S hsurj hopen hconn hK
    exact LagrangianFloer.nonempty_iso_single_of_pieceGenerators hs

/-- A copy of `SL₂(ℂ)` is a locally contractible metrizable space. -/
theorem metrizableSpace_and_exists_contractible_of_sl {Z : Type*} [TopologicalSpace Z]
    (q : SL(2, ℂ) ≃ₜ Z) : MetrizableSpace Z ∧
      ∀ (x : Z) (U : Opens Z), x ∈ U → ∃ W : Opens Z, W ≤ U ∧ x ∈ W ∧ ContractibleSpace W := by
  have : MetrizableSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (MetrizableSpace (Fin 2 → Fin 2 → ℂ))
  have : MetrizableSpace SL(2, ℂ) :=
    (IsEmbedding.subtypeVal (p := fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det = 1)).metrizableSpace
  exact ⟨q.symm.isEmbedding.metrizableSpace, CochainSheaf.exists_contractible_opens_le
    (CochainSheaf.exists_chart_of_isLocalHomeomorph q.isLocalHomeomorph q.surjective
      exists_chart_sl)⟩

/-- The hypercohomology of the constant sheaf of a copy of `SL₂(ℂ)`, shifted by three, is the
cohomology of `SL₂(ℂ)`. -/
theorem nonempty_hypercohomology_sl_equiv (k : Type) [CommRing k] {Z : TopCat.{0}}
    (q : SL(2, ℂ) ≃ₜ Z) {i : ℤ} {n : ℕ} (hn : 3 + i = n) :
    Nonempty ((ClassicalLanglands.hypercohomology k Z i).obj
      (singlePlus (-3) (CochainSheaf.unitSheaf k Z)) ≃ₗ[k] singularCohomologyB k SL(2, ℂ) k n) := by
  obtain ⟨_, hloc⟩ := metrizableSpace_and_exists_contractible_of_sl q
  obtain ⟨f⟩ := CochainSheaf.nonempty_hypercohomology_single_equiv (k := k)
    CochainSheaf.paracompactSpace_opens hloc 3 n hn
  exact ⟨f.trans (singularCohomologyB.equivOfHomotopyEquiv k k _ q.toHomotopyEquiv)⟩

end FurtherTheory.SkeinFloer

end
