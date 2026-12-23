import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.EuclideanGenerator
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.OrientationLine

/-!
# Linear isomorphisms, orientations and the classes of `H^k(ℝ^n, ℝ^n ∖ 0)`

The real `n × n` matrices of positive determinant form a path-connected set, so a linear
isomorphism of `ℝ^n` of positive determinant is homotopic to the identity through linear
isomorphisms, which are maps of the pair `(ℝ^n, ℝ^n ∖ 0)`.  It induces the identity of the
relative cohomology.  It follows that two linear isomorphisms `V → ℝ^n` that carry an orientation
of `V` to the same orientation of `ℝ^n` induce the same homomorphism
`H^k(ℝ^n, ℝ^n ∖ 0) → H^k(V, V ∖ 0)`.

The reflection of `ℝ^(n+1)` in the last coordinate reverses the orientations and pulls the
generator `e_(n+1)`, the cross product `e_n × e`, back to its opposite, as the negation of the
line pulls `e` back to `-e`.

Over a point, a class of the trivial bundle with fibre `ℝ^n` is the pull-back, along the fibre
coordinate, of its restriction to the fibre pair.

* `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.reflectLast`,
  `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.map_reflectLast_euclideanGenerator`,
  `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.map_trans_reflectLast_orientation`,
  `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.map_trans_reflectLast_euclideanGenerator`.
  -/

open AlgebraicTopology Matrix

namespace FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology

open _root_.AlgebraicTopology.relativeCohomology

open FurtherProofs.DInvariant

/-! ### The reflection in the last coordinate -/

variable (R : Type) [CommRing R]

/-- The negation of the line, as a continuous map. -/
def negLine : C(ℝ, ℝ) := ⟨fun x => -x, continuous_neg⟩

/-- The negation of the line maps the complement of the origin into itself. -/
theorem mapsTo_negLine : Set.MapsTo negLine ({0}ᶜ : Set ℝ) ({0}ᶜ : Set ℝ) :=
  fun _ hx h => hx (neg_eq_zero.1 h)

/-- The negation of the line pulls the class `e` back to `-e`. -/
theorem map_negLine_lineGenerator :
    relativeCohomology.map R R 1 negLine mapsTo_negLine (lineGenerator R) = -lineGenerator R := by
  have hc : Continuous ((id : ℝ → ℝ) ∘ negLine) := negLine.continuous
  have hS : ∀ x ∈ ({0}ᶜ : Set ℝ), ((id : ℝ → ℝ) ∘ negLine) x ≠ 0 := fun x hx => mapsTo_negLine hx
  have key : stepClass R hc hS = lineGenerator R := by
    obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_lineGenerator R (stepClass R hc hS)
    have hγ : Path (-1 : ℝ) 1 := ⟨⟨fun t => 2 * (t : ℝ) - 1, by fun_prop⟩, by norm_num, by norm_num⟩
    have h1 := evalPath_stepClass R hc hS (x := -1) (y := 1) (by norm_num) (by norm_num) hγ
    have h2 := evalPath_lineGenerator R (x := -1) (y := 1) (by norm_num) one_pos hγ
    rw [hr, map_smul, h2] at h1
    have h3 : r = 1 := by
      have : r • (-1 : R) = -1 := by
        rw [h1]
        simp [negLine]
      simpa using this
    rw [hr, h3, one_smul]
  rw [lineGenerator_eq_neg_stepClass, map_neg,
    map_stepClass R negLine mapsTo_negLine continuous_id id_ne_zero_of_mem_compl_zero hc hS, key,
    lineGenerator_eq_neg_stepClass]

/-- The reflection of `ℝ^(n+1)` in the last coordinate. -/
def reflectLast (n : ℕ) : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    if i = Fin.last n then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ

/-- The coordinates of the image of a point under the reflection in the last coordinate. -/
theorem reflectLast_apply (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    reflectLast n x i = if i = Fin.last n then -x i else x i := by
  change (if i = Fin.last n then ContinuousLinearEquiv.neg ℝ else
    ContinuousLinearEquiv.refl ℝ ℝ) (x i) = _
  split_ifs <;> rfl

/-- Splitting off the last coordinate after the reflection in the last coordinate is the
negation of the second factor after the splitting. -/
theorem euclideanSplitLast_comp_reflectLast (n : ℕ) :
    (euclideanSplitLast n).comp
        (⟨reflectLast n, (reflectLast n).continuous⟩ : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)) =
      ((ContinuousMap.id (Fin n → ℝ)).prodMap negLine).comp (euclideanSplitLast n) := by
  refine ContinuousMap.ext fun x => Prod.ext (funext fun i => ?_) ?_
  · change reflectLast n x i.castSucc = x i.castSucc
    rw [reflectLast_apply, if_neg (Fin.castSucc_lt_last i).ne]
  · change reflectLast n x (Fin.last n) = -x (Fin.last n)
    rw [reflectLast_apply, if_pos rfl]

/-- The reflection of `ℝ^(n+1)` in the last coordinate pulls the generator `e_(n+1)` back to its
opposite. -/
theorem map_reflectLast_euclideanGenerator (n : ℕ) :
    relativeCohomology.map R R (n + 1)
        (⟨reflectLast n, (reflectLast n).continuous⟩ : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ))
        (reflectLast n).mapsTo_compl_zero (euclideanGenerator R (n + 1)) =
      -euclideanGenerator R (n + 1) := by
  have hA : IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ))) :
      Set ↥(Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) :
        Set ((Fin n → ℝ) × ℝ))) :=
    isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _
  have hB : IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) :
      Set ↥(Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) :
        Set ((Fin n → ℝ) × ℝ))) :=
    isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton
  have hid : Set.MapsTo (ContinuousMap.id (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ))
      ({0}ᶜ : Set (Fin n → ℝ)) := fun _ hx => hx
  have hprod := (mapsTo_prodMap_preimage_fst (ContinuousMap.id (Fin n → ℝ)) negLine
    hid).union_union (mapsTo_prodMap_preimage_snd (ContinuousMap.id (Fin n → ℝ)) negLine
    mapsTo_negLine)
  have key : ∀ (f g : C(Fin (n + 1) → ℝ, (Fin n → ℝ) × ℝ)) (_ : f = g)
      (hf : Set.MapsTo f ({0}ᶜ : Set (Fin (n + 1) → ℝ))
        (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)))
      (hg : Set.MapsTo g ({0}ᶜ : Set (Fin (n + 1) → ℝ))
        (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)))
      (c : relativeCohomology R ((Fin n → ℝ) × ℝ) R
        (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) (n + 1)),
      relativeCohomology.map R R (n + 1) f hf c = relativeCohomology.map R R (n + 1) g hg c := by
    rintro f g rfl hf hg c
    rfl
  have hc : Set.MapsTo ((euclideanSplitLast n).comp
      (⟨reflectLast n, (reflectLast n).continuous⟩ : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)))
      ({0}ᶜ : Set (Fin (n + 1) → ℝ))
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) :=
    fun _ hx => mapsTo_euclideanSplitLast n ((reflectLast n).mapsTo_compl_zero hx)
  have hc' : Set.MapsTo (((ContinuousMap.id (Fin n → ℝ)).prodMap negLine).comp
      (euclideanSplitLast n)) ({0}ᶜ : Set (Fin (n + 1) → ℝ))
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) :=
    fun _ hx => hprod (mapsTo_euclideanSplitLast n hx)
  have h1 := relativeCohomology.map_map R R (n + 1) (euclideanSplitLast n)
    (⟨reflectLast n, (reflectLast n).continuous⟩ : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ))
    (mapsTo_euclideanSplitLast n) (reflectLast n).mapsTo_compl_zero
    (crossProduct R hA hB (euclideanGenerator R n) (lineGenerator R)) hc
  have h2 := key _ _ (euclideanSplitLast_comp_reflectLast n) hc hc'
    (crossProduct R hA hB (euclideanGenerator R n) (lineGenerator R))
  have h3 := relativeCohomology.map_map R R (n + 1) ((ContinuousMap.id (Fin n → ℝ)).prodMap negLine)
    (euclideanSplitLast n) hprod (mapsTo_euclideanSplitLast n)
    (crossProduct R hA hB (euclideanGenerator R n) (lineGenerator R)) hc'
  have h4 := map_crossProduct R hA hB hA hB (ContinuousMap.id (Fin n → ℝ)) negLine hid
    mapsTo_negLine (euclideanGenerator R n) (lineGenerator R)
  rw [map_negLine_lineGenerator, LinearMap.congr_fun (relativeCohomology.map_id R R _ n hid)
      (euclideanGenerator R n),
    map_neg] at h4
  rw [h4, map_neg] at h3
  rw [euclideanGenerator_succ, map_smul, ← smul_neg]
  exact congrArg ((-1 : R) ^ n • ·) (h1.trans (h2.trans h3.symm))

end FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology
