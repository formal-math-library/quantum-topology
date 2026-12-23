import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.GenericLevels
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LocallyCube
import Canon.Lemmas.StatementNotions.PLTopology.GluingOfCover

/-!
# Cutting piecewise-linear manifolds along generic levels

All but finitely many levels of a piecewise-linear function on a compact piecewise-linear manifold
are manifolds of one dimension less, and cut the manifold into two manifolds in whose boundaries
they lie.  The manifold is glued from these two.

## Main definitions

* `PLTopology.IsRegularValue k P h t`: the level of `h` at `t` and the part below it are manifolds.

## Main results

* `PLTopology.exists_finite_isRegularValue`: all but finitely many values are regular.
* `PLTopology.exists_finite_isCover_level`: the cover by the parts below and above a regular value.
-/

open Set Filter Topology Canon Geometry.SimplicialComplex PLBlob
open scoped Manifold

namespace PLTopology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The product of a set that is locally a cube with a half line has the germ of the orthant at a
point of its boundary. -/
theorem exists_sameGerm_prod_Iic {k : ℕ} {P : Set V} {x : V} (h : IsLocallyCube k P x)
    (hx : x ∈ P) : ∃ y : Fin (k + 1) → ℝ, y 0 = 0 ∧
      SameGerm (P ×ˢ Iic (0 : ℝ)) (x, 0) (orthant (k + 1)) y := by
  obtain ⟨y, f, g, hy⟩ := exists_sameGerm_orthant h hx
  refine ⟨Fin.cons 0 y, rfl, SameGerm.trans
    ⟨_, _, hy.prodMap (IsGermIso.refl (P := Iic (0 : ℝ)) self_mem_Iic)⟩
    ⟨fun p ↦ Fin.cons (-p.2) p.1, fun w ↦ (Fin.tail w, -w 0), ?_⟩⟩
  refine .of_affine ⟨hy.mem_right, self_mem_Iic⟩ (by simp) ⟨univ, univ_mem, ?_⟩
    ⟨univ, univ_mem, ?_⟩ (.of_forall fun p hp ↦ ⟨fun i ↦ ?_, by simp⟩)
    (.of_forall fun w hw ↦ ⟨⟨fun i ↦ hw i.succ, neg_nonpos.2 (hw 0)⟩, by simp⟩)
  · refine isPLOn_of_isLinearMap ⟨fun p q ↦ ?_, fun c p ↦ ?_⟩ univ <;>
      refine funext fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i <;> simp [add_comm]
  · exact isPLOn_of_isLinearMap ⟨fun p q ↦ Prod.ext rfl (by simp [add_comm]),
      fun c p ↦ Prod.ext rfl (by simp)⟩ univ
  · refine Fin.cases ?_ (fun i ↦ ?_) i
    · simpa using hp.2
    · simpa using hp.1 i

/-- What a value of a function on a set needs to be regular: the level is locally a cube of one
dimension less, the part below it is locally a cube, and the level lies in the boundary of that
part. -/
structure IsRegularValue (k : ℕ) (P : Set V) (h : V → ℝ) (t : ℝ) : Prop where
  /-- The level is a manifold. -/
  level : ∀ x ∈ {y ∈ P | h y = t}, IsLocallyCube k {y ∈ P | h y = t} x
  /-- The part below the level is a manifold. -/
  sublevel : ∀ x ∈ {y ∈ P | h y ≤ t}, IsLocallyCube (k + 1) {y ∈ P | h y ≤ t} x
  /-- The level lies in the boundary of the part below it. -/
  subset_boundary : {y ∈ P | h y = t} ⊆ boundarySet (k + 1) {y ∈ P | h y ≤ t}

/-- All but finitely many values of a piecewise-affine function on a compact set that is locally a
cube are regular. -/
theorem exists_finite_isRegularValue {n k : ℕ} {P : Set (Fin n → ℝ)} (hP : IsCompact P)
    (hcube : ∀ x ∈ P, IsLocallyCube (k + 1) P x) {h : (Fin n → ℝ) → ℝ}
    (hh : IsPiecewiseAffineOn h P) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ t ∉ S, IsRegularValue k P h t := by
  have hPc := isCompactPolyhedron_of_isLocallyCube hP hcube
  obtain ⟨S, hS, hreg⟩ := exists_finite_isGermIso_level hPc hh finite_empty (by simp)
  refine ⟨S, hS, fun t ht ↦ ?_⟩
  have hgerm : ∀ x ∈ {y ∈ P | h y = t}, ∃ f g,
      IsGermIso f g P x ({y ∈ P | h y = t} ×ˢ univ) (x, 0) ∧ ∀ y, (f y).2 = h y - t := by
    rintro x ⟨hx, rfl⟩
    obtain ⟨u, hu, -⟩ := hreg x hx ht
    exact ⟨_, _, hu, fun _ ↦ rfl⟩
  have hlevel : ∀ x ∈ {y ∈ P | h y = t}, IsLocallyCube k {y ∈ P | h y = t} x := fun x hx ↦ by
    obtain ⟨f, g, hf, -⟩ := hgerm x hx
    have hN : IsCompactPolyhedron {y ∈ P | h y = t} := by
      have := isCompactPolyhedron_level hPc ((isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ t) univ).comp hh
          (mapsTo_univ _ _))
      convert this using 4
      simp [sub_eq_zero]
    exact (isLocallyCube_iff hx).2 (isPLManifoldAt_of_prod_univ hN (.of_forall fun _ ↦ Iff.rfl)
      (((isLocallyCube_iff hx.1).1 (hcube x hx.1)).of_sameGerm ⟨_, _, hf.symm⟩))
  have hsub : ∀ x ∈ {y ∈ P | h y = t}, ∃ y : Fin (k + 1) → ℝ, y 0 = 0 ∧
      SameGerm {y ∈ P | h y ≤ t} x (orthant (k + 1)) y := fun x hx ↦ by
    obtain ⟨f, g, hf, hft⟩ := hgerm x hx
    have hI := hf.inter (P' := {y | h y ≤ t}) (Q' := univ ×ˢ Iic 0) hx.2.le
      (.of_forall fun z ↦ by simp [hft])
    rw [prod_inter_prod, inter_univ, univ_inter] at hI
    obtain ⟨y, hy0, hy⟩ := exists_sameGerm_prod_Iic (hlevel x hx) hx
    exact ⟨y, hy0, SameGerm.trans ⟨f, g, hI⟩ hy⟩
  refine ⟨hlevel, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases hx.2.eq_or_lt with hxt | hxt
    · obtain ⟨y, -, hy⟩ := hsub x ⟨hx.1, hxt⟩
      exact isLocallyCube_of_sameGerm hy (isLocallyCube_orthant hy.symm.choose_spec.choose_spec.mem)
    · refine isLocallyCube_of_sameGerm (sameGerm_of_eventually hx ?_) (hcube x hx.1)
      filter_upwards [eventually_nhdsWithin_iff.1 ((hh.1 x hx.1).eventually (gt_mem_nhds hxt))]
        with z hz
      exact ⟨fun hzP ↦ ⟨hzP, (hz hzP).le⟩, fun hz ↦ hz.1⟩
  · obtain ⟨y, hy0, hy⟩ := hsub x hx
    exact (mem_boundarySet_iff_of_sameGerm hy).2 ((mem_boundarySet_orthant_iff
      hy.symm.choose_spec.choose_spec.mem).2 ⟨0, hy0⟩)

/-- All but finitely many values of a piecewise-affine function on a compact set that is locally a
cube are regular from below and from above. -/
theorem exists_finite_isRegularValue_and {n k : ℕ} {P : Set (Fin n → ℝ)} (hP : IsCompact P)
    (hcube : ∀ x ∈ P, IsLocallyCube (k + 1) P x) {h : (Fin n → ℝ) → ℝ}
    (hh : IsPiecewiseAffineOn h P) : ∃ S : Set ℝ, S.Finite ∧ ∀ t ∉ S,
      IsRegularValue k P h t ∧ IsRegularValue k P (-h) (-t) := by
  obtain ⟨S, hS, hreg⟩ := exists_finite_isRegularValue hP hcube hh
  obtain ⟨S', hS', hreg'⟩ := exists_finite_isRegularValue hP hcube
    ((isPiecewiseAffineOn_continuousAffineMap (-ContinuousAffineMap.id ℝ ℝ) univ).comp hh
      (mapsTo_univ _ _))
  exact ⟨S ∪ Neg.neg ⁻¹' S', hS.union (hS'.preimage neg_injective.injOn),
    fun t ht ↦ ⟨hreg t fun h ↦ ht (.inl h), hreg' (-t) fun h ↦ ht (.inr h)⟩⟩

/-- A regular level lies in the boundary of the part above it. -/
theorem IsRegularValue.subset_boundary_upper {k : ℕ} {P : Set V} {h : V → ℝ} {t : ℝ}
    (ht : IsRegularValue k P (-h) (-t)) :
    {y ∈ P | h y = t} ⊆ boundarySet (k + 1) {y ∈ P | t ≤ h y} := by
  simpa using ht.subset_boundary

section Parts

variable {k : ℕ} (X : Manifold (k + 1)) {h : (Fin X.ambientDim → ℝ) → ℝ}
  (hh : ContinuousOn h X.carrier) {t : ℝ}

/-- The part of a manifold below a regular value. -/
def lowerPart (ht : IsRegularValue k X.carrier h t) : Manifold (k + 1) where
  ambientDim := X.ambientDim
  carrier := {y ∈ X.carrier | h y ≤ t}
  isCompact := X.isCompact.of_isClosed_subset
    (hh.preimage_isClosed_of_isClosed X.isCompact.isClosed isClosed_Iic) fun _ hy ↦ hy.1
  isLocallyCube := ht.sublevel

/-- A regular level in a manifold. -/
def levelPart (ht : IsRegularValue k X.carrier h t) : Manifold k where
  ambientDim := X.ambientDim
  carrier := {y ∈ X.carrier | h y = t}
  isCompact := X.isCompact.of_isClosed_subset
    (hh.preimage_isClosed_of_isClosed X.isCompact.isClosed isClosed_singleton) fun _ hy ↦ hy.1
  isLocallyCube := ht.level

/-- The part of a manifold above a regular value. -/
def upperPart (ht : IsRegularValue k X.carrier (-h) (-t)) : Manifold (k + 1) where
  ambientDim := X.ambientDim
  carrier := {y ∈ X.carrier | t ≤ h y}
  isCompact := X.isCompact.of_isClosed_subset
    (hh.preimage_isClosed_of_isClosed X.isCompact.isClosed isClosed_Ici) fun _ hy ↦ hy.1
  isLocallyCube := by simpa using ht.sublevel

variable (ht : IsRegularValue k X.carrier h t) (ht' : IsRegularValue k X.carrier (-h) (-t))

/-- A manifold is covered by the parts below and above a regular value, which meet in the level. -/
theorem isCover_level : IsCover
    (inclusion fun _ hy ↦ hy.1 : lowerPart X hh ht → X)
    (inclusion fun _ hy ↦ hy.1 : upperPart X hh ht' → X)
    (inclusion ht.subset_boundary : levelPart X hh ht → (lowerPart X hh ht).boundary)
    (inclusion ht'.subset_boundary_upper :
      levelPart X hh ht → (upperPart X hh ht').boundary) where
  isPL_left := isPL_inclusion _
  isPL_right := isPL_inclusion _
  injective_left := inclusion_injective _
  injective_right := inclusion_injective _
  mem_or_mem x := (le_total (h x) t).imp (fun hx ↦ ⟨⟨x.1, x.2, hx⟩, rfl⟩)
    fun hx ↦ ⟨⟨x.1, x.2, hx⟩, rfl⟩
  isPL_seam_left := isPL_inclusion _
  isPL_seam_right := isPL_inclusion _
  seam_left_injective := inclusion_injective _
  seam_right_injective := inclusion_injective _
  eq_iff x y := by
    constructor
    · intro hxy
      have he : x.1 = y.1 := congrArg Subtype.val hxy
      exact ⟨⟨x.1, x.2.1, le_antisymm x.2.2 (he ▸ y.2.2)⟩, rfl, Subtype.ext he.symm⟩
    · rintro ⟨p, rfl, rfl⟩
      rfl

end Parts

/-- For all but finitely many levels of a piecewise-linear function, a compact manifold is covered
by the parts below and above the level, which meet in a manifold in their boundaries. -/
theorem exists_finite_isCover_level {k : ℕ} (X : Manifold (k + 1)) {h : X → ℝ}
    (hh : PL.IsPLMap 𝓘(ℝ, ℝ) h) : ∃ S : Set ℝ, S.Finite ∧ ∀ t ∉ S,
      ∃ (M M' : Manifold (k + 1)) (N : Manifold k) (a : M → X) (b : M' → X) (c : N → M.boundary)
        (c' : N → M'.boundary), IsCover a b c c' ∧ range a = {x | h x ≤ t} ∧
          range b = {x | t ≤ h x} := by
  obtain ⟨H, hH⟩ := exists_extension fun x ↦ (⟨h x, mem_univ _⟩ : (univ : Set ℝ))
  have hHP : IsPiecewiseAffineOn H X.carrier := (isPL_iff_isPiecewiseAffineOn hH).1 hh
  have hHc : ContinuousOn H X.carrier := hHP.1
  obtain ⟨S, hS, hreg⟩ := exists_finite_isRegularValue_and X.isCompact X.isLocallyCube hHP
  refine ⟨S, hS, fun t ht ↦ ⟨_, _, _, _, _, _, _, isCover_level X hHc (hreg t ht).1 (hreg t ht).2,
    (range_inclusion _).trans (ext fun x ↦ ?_), (range_inclusion _).trans (ext fun x ↦ ?_)⟩⟩
  · exact (and_iff_right x.2).trans (iff_of_eq (congrArg (· ≤ t) (hH x)))
  · exact (and_iff_right x.2).trans (iff_of_eq (congrArg (t ≤ ·) (hH x)))

end PLTopology
