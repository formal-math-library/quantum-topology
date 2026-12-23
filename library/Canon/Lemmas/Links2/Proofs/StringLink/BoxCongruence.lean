/-
Congruent tangles in a slab without fixed lines trace `C_k`-equivalent string links.
-/
import Canon.Bridge.Proofs.Clasper.PureBraid.SlabReading
import Canon.Clasper.PureBraid.Proofs
import Canon.Lemmas.Links2.Proofs.Clasper.CkEquivalence
import Canon.Lemmas.Links2.Proofs.StringLink.SlabTangle
import Canon.Lemmas.Links2.Proofs.StringLink.Surface
import Canon.Lemmas.FieldTheoryResults.RTDefect.LineSqueeze

/-!
# Congruent tangles are `C_k`-equivalent string links

The proofs compare tangles in the slab `ℝ² × [0, 1]` by congruence modulo box moves of a given
weight.  If no fixed lines are missed, a tangle traces a string link over the plane.  Tangles
congruent modulo box moves of weight `2 * k` trace string links that are `C_k`-equivalent in the
official sense, for either orientation of the plane.

For the proof all of space is put between the two ends of the thickened plane, so that the slab
lies between the heights `1 / 4` and `3 / 4`.  A tangle in this slab completes the vertical arcs to
its own string link squeezed to these heights.

## Main result

* `Published2.Links.SlabTangle.cEquivalent_of_isCongruent`
-/

noncomputable section

open Set Function Clasper
open scoped Manifold ContDiff

namespace Published2.Links.SlabTangle

variable {n : ℕ}

/-! ### Space in the thickened plane -/

/-- The point of the plane under a point of space. -/
def shadow (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : surface n 0 :=
  ⟨!₂[p 0, p 1], mem_surface_iff.2 fun ⟨j, _⟩ => j.elim0⟩

theorem contMDiff_shadow : ContMDiff (𝓡 3) (𝓡 2) ∞ (shadow n) := by
  have h : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => point (shadow n p) (p 2) := by
    convert contDiff_id with p
    ext j
    fin_cases j <;> rfl
  exact (contDiff_point_iff.1 h).1

/-- Space put in the thickened plane, the point at the height `t` at the height `σ t`. -/
def cylinderChart (n : ℕ) (σ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    surface n 0 × unitInterval :=
  Canon.SurfaceStringLink.cylinderPoint (shadow n p) (σ (p 2))

variable {σ : ℝ → ℝ}

theorem cylinderChart_height (hσI : ∀ t, σ t ∈ Ioo (0 : ℝ) 1) (p : EuclideanSpace ℝ (Fin 3)) :
    ((cylinderChart n σ p).2 : ℝ) = σ (p 2) :=
  Canon.SurfaceStringLink.cylinderPoint_height _ (Ioo_subset_Icc_self (hσI (p 2)))

theorem contMDiff_cylinderChart (hσ : ContDiff ℝ ∞ σ) (hσI : ∀ t, σ t ∈ Ioo (0 : ℝ) 1) :
    ContMDiff (𝓡 3) (Canon.surfaceCylinderModel (𝓡 2)) ∞ (cylinderChart n σ) := by
  rw [← contMDiffOn_univ]
  exact Canon.SurfaceStringLink.contMDiffOn_cylinderPoint contMDiff_shadow.contMDiffOn
    (hσ.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).contDiffOn
    fun p _ => Ioo_subset_Icc_self (hσI _)

theorem injective_cylinderChart (hσi : Injective σ) (hσI : ∀ t, σ t ∈ Ioo (0 : ℝ) 1) :
    Injective (cylinderChart n σ) := fun p q h => by
  have h1 : (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) = !₂[q 0, q 1] :=
    congrArg (fun r : surface n 0 × unitInterval => (r.1 : EuclideanSpace ℝ (Fin 2))) h
  have h2 : σ (p 2) = σ (q 2) := by
    rw [← cylinderChart_height (n := n) hσI, h, cylinderChart_height hσI]
  ext j
  fin_cases j
  · exact congrFun (congrArg WithLp.ofLp h1) 0
  · exact congrFun (congrArg WithLp.ofLp h1) 1
  · exact hσi h2

theorem bijective_mfderiv_cylinderChart (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ t, deriv σ t ≠ 0)
    (hσI : ∀ t, σ t ∈ Ioo (0 : ℝ) 1) (p : EuclideanSpace ℝ (Fin 3)) :
    Bijective (mfderiv (𝓡 3) (Canon.surfaceCylinderModel (𝓡 2)) (cylinderChart n σ) p) := by
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (Canon.surfaceCylinderModel (𝓡 2)) (cylinderChart n σ) p
  have hinj : Injective A := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have key : ∀ f : surface n 0 × unitInterval → ℝ,
        ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ f →
        fderiv ℝ (f ∘ cylinderChart n σ) p v = 0 := fun f hf => by
      have hf' : ContMDiff (Canon.surfaceCylinderModel (𝓡 2)) 𝓘(ℝ) ∞ f :=
        (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
          Canon.planeLineEquiv).2 hf
      have h := mfderiv_comp p (hf'.mdifferentiableAt (by simp))
        ((contMDiff_cylinderChart (n := n) hσ hσI).mdifferentiableAt (x := p) (by simp))
      rw [mfderiv_eq_fderiv] at h
      rw [h]
      exact (congrArg (mfderiv _ _ _ _) hv).trans (ContinuousLinearMap.map_zero _)
    have hc : ∀ j : Fin 2, v (Fin.castSucc j) = 0 := fun j => by
      have h := key (fun q => (q.1 : EuclideanSpace ℝ (Fin 2)) j)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contMDiff.comp
          (contMDiff_subtype_val.comp contMDiff_fst))
      have e : (fun q : surface n 0 × unitInterval => (q.1 : EuclideanSpace ℝ (Fin 2)) j) ∘
          cylinderChart n σ = EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc j) := by
        ext q
        fin_cases j <;> rfl
      rwa [e, ContinuousLinearMap.fderiv] at h
    have h3 := key (fun q => (q.2 : ℝ)) (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
    have e : (fun q : surface n 0 × unitInterval => (q.2 : ℝ)) ∘ cylinderChart n σ =
        σ ∘ EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) := funext (cylinderChart_height hσI)
    have hd := ((hσ.differentiable (by simp)) (p 2)).hasDerivAt.comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    rw [e, hd.fderiv] at h3
    ext j
    fin_cases j
    · exact hc 0
    · exact hc 1
    · exact (mul_eq_zero.1 h3).resolve_left (hσ' _)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ) (V := EuclideanSpace ℝ (Fin 3))
    (f := A.toLinearMap)).1 hinj⟩

/-! ### Tangles in the place of vertical arcs -/

/-- The vertical arcs of the thickened plane, as a link of the proofs. -/
def verticalArcs (n : ℕ) : Canon.ProperLink (Canon.surfaceCylinderModel (𝓡 2))
    (surface n 0 × unitInterval) 0 n :=
  (StringLink.toSurface (VerticalStringLink.trivial (feet n 0)).toStringLink).toProperLink

theorem verticalArcs_arc (i : Fin n) (t : unitInterval) :
    (verticalArcs n).arc i t = ((feet n 0 i : surface n 0), t) := by
  rw [verticalArcs, StringLink.toSurface_arc, VerticalStringLink.toStringLink_trivial_arc]

/-- The vertical lines of space lie in the vertical arcs. -/
theorem cylinderChart_strand (hσI : ∀ t, σ t ∈ Ioo (0 : ℝ) 1) (i : Fin n) (z : ℝ) :
    cylinderChart n σ (Canon.BraidWord.strand [] i z) =
      (verticalArcs n).arc i (⟨σ z, Ioo_subset_Icc_self (hσI z)⟩ : unitInterval) := by
  rw [verticalArcs_arc, Canon.BraidWord.strand_nil]
  exact Prod.ext rfl (projIcc_of_mem zero_le_one _)

variable {o : Canon.ManifoldOrientation (Canon.surfaceCylinderModel (𝓡 2))
  (surface n 0 × unitInterval)}

theorem isSlabChart_cylinderChart (hσI : ∀ t, σ t ∈ Ioo (0 : ℝ) 1)
    (ho : Canon.Skein.IsPositiveEmbedding o (cylinderChart n σ)) :
    Canon.IsSlabChart o n (cylinderChart n σ) (verticalArcs n) where
  isPositiveEmbedding := ho
  inter_slab := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, p, hp, rfl⟩
      obtain ⟨i, t, ht⟩ : ∃ (i : Fin n) (t : unitInterval),
          (verticalArcs n).arc i t = cylinderChart n σ p := by
        rcases hx with hx | hx
        · exact (mem_iUnion.1 hx).choose.elim0
        · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hx
          exact ⟨i, ⟨t, ht⟩, e⟩
      refine ⟨Canon.BraidWord.strand [] i (p 2), mem_iUnion.2 ⟨i, mem_image_of_mem _ hp⟩, ?_⟩
      rw [cylinderChart_strand hσI, verticalArcs_arc]
      rw [verticalArcs_arc] at ht
      have h1 : (feet n 0 i : surface n 0) = (cylinderChart n σ p).1 := congrArg Prod.fst ht
      exact Prod.ext h1 (Subtype.ext (cylinderChart_height hσI p).symm)
    · rintro _ ⟨_, hy, rfl⟩
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hy
      refine ⟨?_, mem_image_of_mem _ (by simpa [Canon.BraidWord.strand_two] using hz)⟩
      rw [cylinderChart_strand hσI]
      exact Canon.BraidWord.arc_mem_image _ i (Subtype.prop _)

/-- The string link of a tangle, squeezed to the heights between `1 / 4` and `3 / 4`. -/
def squeezed (X : Canon.SlabTangle n 0) :
    Clasper.StringLink (𝓡 2) fun i => (feet n 0 i : surface n 0) :=
  ((equiv X).rescale (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)).toStringLink

theorem equivalent_squeezed (X : Canon.SlabTangle n 0) :
    (squeezed X).Equivalent (stringLink X) :=
  (VerticalStringLink.isotopic_iff_equivalent (by simp)).1
    (VerticalStringLink.isotopic_rescale _ _ _ _)

/-- With a tangle in the place of the segments the vertical arcs become the squeezed string link of
the tangle. -/
theorem place_verticalArcs (hσI : ∀ t, σ t ∈ Ioo (0 : ℝ) 1)
    (hσ1 : ∀ y ∈ Icc (0 : ℝ) 1, σ y = 1 / 4 + 1 / 2 * y)
    (h : Canon.IsSlabChart o n (cylinderChart n σ) (verticalArcs n)) (X : Canon.SlabTangle n 0)
    (i : Fin n) (t : unitInterval) :
    Canon.IsSlabChart.place (cylinderChart n σ) X ((verticalArcs n).arc i t) =
      (squeezed X).arc i t := by
  set z : ℝ := (t - 1 / 4) / (1 / 2) with hz
  have htz : 1 / 4 + 1 / 2 * z = t := by rw [hz]; ring
  have hR : (squeezed X).arc i t = Canon.SurfaceStringLink.cylinderPoint
      (shadow n (X.toFun i z)) (1 / 4 + 1 / 2 * X.toFun i z 2) := rfl
  rw [hR]
  by_cases h0 : z ∈ Icc (0 : ℝ) 1
  · have ht : (verticalArcs n).arc i t =
        cylinderChart n σ (Canon.BraidWord.strand [] i z) := by
      rw [cylinderChart_strand hσI]
      congr 1
      exact htz.symm.trans (hσ1 z h0).symm
    rw [ht, h.place_strand X i h0, cylinderChart, hσ1 _ (X.toFun_mem_slab i h0)]
  · rw [Canon.IsSlabChart.place_of_notMem, verticalArcs_arc]
    · rw [toFun_of_notMem X i fun h1 => h0 (Ioo_subset_Icc_self h1)]
      refine Prod.ext rfl (Subtype.ext ?_)
      change (t : ℝ) = (projIcc (0 : ℝ) 1 zero_le_one (1 / 4 + 1 / 2 * z) : unitInterval)
      rw [htz, projIcc_val]
    · rintro ⟨p, hp, hpt⟩
      have h1 := congrArg (fun q : surface n 0 × unitInterval => (q.2 : ℝ)) hpt
      rw [verticalArcs_arc] at h1
      have h2 : σ (p 2) = t := (cylinderChart_height hσI p).symm.trans h1
      rw [hσ1 _ hp, ← htz] at h2
      exact h0 (by rwa [← show p 2 = z by linarith])

/-! ### Congruence and `C_k`-equivalence -/

theorem connectedSpace_surface : ConnectedSpace (surface n 0) := by
  have h : ((surface n 0 : TopologicalSpace.Opens _) : Set (EuclideanSpace ℝ (Fin 2))) = univ :=
    eq_univ_of_forall fun q => mem_iInter.2 fun j => j.elim0
  exact isConnected_iff_connectedSpace.1 (h ▸ isConnected_univ)

/-- **Congruence modulo box moves.**  Tangles in the slab without fixed lines that are congruent
modulo box moves of weight `2 * k` trace `C_k`-equivalent string links, for `k ≥ 1` and either
orientation of the plane. -/
theorem cEquivalent_of_isCongruent {n : ℕ} (o : Manifold.Orientation (𝓡 2) (surface n 0)) {k : ℕ}
    (hk : 1 ≤ k) {γ γ' : Canon.SlabTangle n 0} (h : γ.IsCongruent (2 * k) γ') :
    (stringLink γ).CEquivalent (o.prod (Manifold.Orientation.icc 0 1)) k (stringLink γ') := by
  obtain ⟨f, hf, hf', hfI, hf1⟩ :=
    FieldTheoryResults.RTDefect.exists_squeeze (l := 0) (r := 1) (ε := 1 / 2) (by norm_num) (by norm_num)
  set σ : ℝ → ℝ := fun t => 1 / 4 + 1 / 2 * f t with hσdef
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.add (contDiff_const.mul hf)
  have hσ' : ∀ t, 0 < deriv σ t := fun t => by
    rw [((((hf.differentiable (by simp)) t).hasDerivAt.const_mul (1 / 2 : ℝ)).const_add
      (1 / 4 : ℝ)).deriv]
    exact mul_pos one_half_pos (hf' t)
  have hσI : ∀ t, σ t ∈ Ioo (0 : ℝ) 1 := fun t => by
    have h1 := hfI t
    simp only [hσdef, mem_Ioo] at h1 ⊢
    constructor <;> linarith
  have hσ1 : ∀ y ∈ Icc (0 : ℝ) 1, σ y = 1 / 4 + 1 / 2 * y := fun y hy => by
    simp only [hσdef, hf1 y hy, sub_zero, div_one]
  have hσi : Injective σ := (strictMono_of_deriv_pos hσ').injective
  have hs := contMDiff_cylinderChart (n := n) hσ hσI
  set T := o.prod (Manifold.Orientation.icc 0 1)
  let Φ := StringLink.changeModel (I := 𝓡 2) (S := surface n 0)
  let o' : Manifold.Orientation (Canon.surfaceCylinderModel (𝓡 2)) (surface n 0 × unitInterval) :=
    Manifold.Orientation.ofOther (T.toOther.comap Φ.symm (Φ.symm.contMDiff.of_le (by simp))
      fun q => (Φ.symm.mfderivToContinuousLinearEquiv (by simp) q).bijective)
  have hor' : o'.Preserves T Φ.symm := (o'.preserves_toOther_iff T Φ.symm).1
    (T.toOther.isOrientationPreserving_comap Φ.symm (Φ.symm.contMDiff.of_le (by simp))
      fun q => (Φ.symm.mfderivToContinuousLinearEquiv (by simp) q).bijective)
  have hP : ∀ e : Fin n × Bool, Φ ((feet n 0 e.1 : surface n 0), if e.2 then 1 else 0) =
      ((feet n 0 e.1 : surface n 0), if e.2 then 1 else 0) := fun _ => rfl
  -- the claim for an orientation that the chart keeps
  have key : ∀ o₁ : Manifold.Orientation (Canon.surfaceCylinderModel (𝓡 2))
      (surface n 0 × unitInterval),
      (Manifold.Orientation.euclidean 3).Preserves o₁ (cylinderChart n σ) →
      ((squeezed γ).mapDiffeomorph Φ hP).CEquivalent o₁ k
        ((squeezed γ').mapDiffeomorph Φ hP) := fun o₁ ho₁ => by
    have hch := isSlabChart_cylinderChart hσI
      (Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving (o := o₁.toOther) hs
        (injective_cylinderChart hσi hσI) (by
          rw [← Manifold.Orientation.toOther_euclidean]
          exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 ho₁))
    have hsame : ∀ X, ProperLink.IsSame ((squeezed X).mapDiffeomorph Φ hP) (hch.linkOf X) :=
      fun X => ⟨fun j => j.elim0, place_verticalArcs hσI hσ1 hch X⟩
    have h1 := (CkEquivalence.isCkEquivalent_iff o₁.toOther k (hsame γ) (hsame γ')).1
      (hch.isCkEquivalent_of_isCongruent le_rfl h)
    rwa [Manifold.Orientation.ofOther_toOther, max_eq_left hk] at h1
  -- by Habiro's theorem `C_k`-equivalence is the same for both orientations
  have hmap : ((squeezed γ).mapDiffeomorph Φ hP).CEquivalent o' k
      ((squeezed γ').mapDiffeomorph Φ hP) := by
    rcases Clasper.Link.preserves_or_preserves_neg_of_bijective o' hs
      (bijective_mfderiv_cylinderChart hσ (fun t => (hσ' t).ne') hσI) with h1 | h1
    · exact key o' h1
    · have := connectedSpace_surface (n := n)
      let N (o₁ : Manifold.Orientation (Canon.surfaceCylinderModel (𝓡 2))
          (surface n 0 × unitInterval)) : Manifold3.Oriented (Canon.surfaceCylinderModel (𝓡 2))
          (surface n 0 × unitInterval) := ⟨o₁, by simp, inferInstance, inferInstance⟩
      exact (Link.cEquivalent_iff_pEquivalent_proved (N o') _ _ hk).2
        ((Link.cEquivalent_iff_pEquivalent_proved (N (-o')) _ _ hk).1 (key _ h1))
  exact .trans _ _ _ (.symm _ _ (.rel _ _ (.inr (equivalent_squeezed γ)))) (.trans _ _ _
    ((Link.cEquivalent_mapDiffeomorph_iff Φ hP hor'.diffeomorph_symm hor').1 hmap)
    (.rel _ _ (.inr (equivalent_squeezed γ'))))

end Published2.Links.SlabTangle

end
