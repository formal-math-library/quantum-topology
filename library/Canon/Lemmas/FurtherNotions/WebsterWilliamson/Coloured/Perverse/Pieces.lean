import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Codimension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Columns
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.SemiPurity
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Degrees

/-!
# The pieces of the weight filtration are perverse

Some shift of every piece of the weight filtration of a coloured diagram is perverse. The sections
of a piece with support in a closed substack are bounded by the dimension of this substack, and the
degrees of its restrictions are given by the ranks of the square blocks.

## Main results

* `FurtherNotions.WebsterWilliamson.isZero_closedCohomology_kernelPiece`,
  `FurtherNotions.WebsterWilliamson.isZero_closedCohomology_of_isComplementDim`: the sections with
  support.
* `FurtherNotions.WebsterWilliamson.hasPerverseDegrees_of_iso_kernelPiece`: the pieces are perverse.
-/

open CategoryTheory DerivedCategory Limits Matrix WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

theorem mem_openPreimage_iff {k : Type} [CommRing k] {S T : QuotientStack k} {φ : Map S T}
    {V : OpenPart T} {A : Type} [CommRing A] [Algebra k A] {x : S.Points A} :
    x ∈ (openPreimage φ V).1 A ↔ φ.onPoints x ∈ V.1 A := .rfl

/-- A complex on the charts has the degrees of a perverse complex up to a shift, if the cohomology
of its restrictions to the irreducible closed substacks has them on an open part. -/
theorem hasPerverseDegrees_shift_toSystem {k : Type} [Field k] [Fintype k] {S : QuotientStack k}
    {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}
    {K : Plus (Charts.WeilSheaf S F R)} {e : ℤ} (h : ∀ (U : OpenPart S) (d : ℕ),
      Adic.IsIrreducibleComplement U → Adic.IsComplementDim U d → ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧
        (∀ j > e - d, IsZero ((closedCohomology F R U V false j).obj K)) ∧
        ∀ j < e - d, IsZero ((closedCohomology F R U V true j).obj K)) :
    HasPerverseDegrees ℓ (((toSystem _ F R).mapDerivedPlus.obj K)⟦e⟧) := by
  refine (HasPerverseDegrees ℓ).prop_of_iso
    (((toSystem _ F R).mapDerivedPlus.commShiftIso e).app K) fun U d hU hd ↦ ?_
  obtain ⟨V, hV, h₁, h₂⟩ := h U d hU hd
  have key (b : Bool) (j : ℤ) (hj : IsZero ((closedCohomology F R U V b (e + j)).obj K)) :
      IsTorsion ℓ ((Weil.closedPart F R U b ⋙ Plus.homologyFunctor _ j ⋙
        Weil.closedImage F R U ⋙ Weil.restriction F V R).obj
          ((toSystem _ F R).mapDerivedPlus.obj (K⟦e⟧))) := by
    obtain ⟨e₁⟩ := nonempty_homology_closedPart_toSystem_iso F R U V b j
    obtain ⟨e₂⟩ := nonempty_closedCohomology_shift_iso (U := U) (V := V) b K (rfl : e + j = _)
    let e₃ := ((openRestriction F R V).mapDerivedPlusHomologyIso j).app
      ((Charts.closedPart F R U b).obj (K⟦e⟧))
    have h₃ : IsZero ((Plus.homologyFunctor _ j).obj ((openRestriction F R V).mapDerivedPlus.obj
        ((Charts.closedPart F R U b).obj (K⟦e⟧)))) :=
      ((openSheaves F R V).map_isZero (hj.of_iso e₂)).of_iso e₃
    exact .of_isZero (((toSystem _ F R).map_isZero h₃).of_iso (e₁.app _).symm)
  exact ⟨V, hV, fun j hj ↦ key _ j (h₁ _ (by lia)), fun j hj ↦ key _ j (h₂ _ (by lia))⟩

end FurtherNotions.WebsterWilliamson

namespace WebsterWilliamson.Web

variable {N : ℕ} {W W' : Web N}

/-- A map of webs only renames the matrices. -/
theorem Hom.points_onPoints (f : W.Hom W') {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (x : (W.stack k).Points A) (a : W'.Vertex) :
    (W'.points A ((f.map k).onPoints x) a).1.1 = (W.points A x (f.vertex a)).1.1 := rfl

/-- The entries of a square block. -/
theorem Corner.points_onPoints {m : ℕ} (κ : W.Corner m) {k A : Type} [CommRing k] [CommRing A]
    [Algebra k A] (x : (W.stack k).Points A) (i j : Fin m) :
    matrixStack.points A ((κ.map k).onPoints x) i j =
      (W.points A x κ.vertex).1.1 (κ.row i) (κ.col j) := rfl

variable [Fintype W.Vertex] {k A : Type} [Field k] [CommRing A] [Algebra k A]

/-- The matrices of a point are the images of the universal ones. -/
theorem points_mapPoint_universalPoint (f : blockSubgroup.CoordinateRing W.vertex k →ₐ[k] A)
    (a : W.Vertex) : W.points A (mapPoint f (W.universalPoint k)) a =
      blockSubgroup.map (W.vertex a) f.toRingHom (blockSubgroup.universal W.vertex k a) := rfl

instance (D : W.Edge → Set (Fin N)) : Fintype (W.refined D).Vertex :=
  inferInstanceAs (Fintype W.Vertex)

/-- Cutting the strands of the edges does not change the points of the space. -/
theorem onPoints_fromRefined (D : W.Edge → Set (Fin N))
    (f : blockSubgroup.CoordinateRing W.vertex k →ₐ[k] A) :
    ((W.fromRefined D).map k).onPoints (mapPoint f ((W.refined D).universalPoint k)) =
      mapPoint f (W.universalPoint k) := by
  refine (W.points A).injective (funext fun a ↦ Subtype.ext (Units.ext ?_))
  have h : blockSubgroup.map ((W.refined D).vertex a) f.toRingHom
    (blockSubgroup.universal (W.refined D).vertex k a) =
      blockSubgroup.map (W.vertex a) f.toRingHom (blockSubgroup.universal W.vertex k a) := rfl
  rw [Hom.points_onPoints]
  exact congr($((points_mapPoint_universalPoint (W := W.refined D) f a).trans
    (h.trans (points_mapPoint_universalPoint f a).symm)).1.1)

end WebsterWilliamson.Web

namespace FurtherNotions.WebsterWilliamson

variable {N : ℕ} {W : Web N} {ι : Type} [Fintype ι] {m a J : ι → ℕ} {κ : ∀ t, W.Corner (m t)}

/-- The number of the entries in the first columns of square blocks. -/
theorem natCard_kernelEntries_le (hJ : ∀ t, J t ≤ m t) :
    Nat.card {p : W.Vertex × Fin N × Fin N // p.2 ∈ Web.kernelEntries κ J p.1} ≤
      ∑ t, m t * J t := by
  let f (x : Σ t, Fin (m t) × Fin (J t)) :
      {p : W.Vertex × Fin N × Fin N // p.2 ∈ Web.kernelEntries κ J p.1} :=
    ⟨((κ x.1).vertex, (κ x.1).row x.2.1, (κ x.1).col (Fin.castLE (hJ x.1) x.2.2)),
      x.1, rfl, ⟨_, rfl⟩, _, x.2.2.2, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨p, t, h, ⟨i, hi⟩, j, hj, hj'⟩
    exact ⟨⟨t, i, j, hj⟩, Subtype.ext (Prod.ext h (Prod.ext hi hj'))⟩
  refine (Nat.card_le_card_of_surjective f hf).trans_eq ?_
  simp

variable [Fintype W.Vertex] [Finite W.Edge] {k : Type} [Field k] [Fintype k] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O]
  [HasFrobeniusForm ℤ_[ℓ] O]

variable (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
  (hcol : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (hJ : ∀ t, J t ≤ m t)

section Support

variable {U V : OpenPart (W.stack k)} {d n : ℕ} (hd : Adic.IsComplementDim U d)
  (ha : ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∈ V.1 L → x ∉ U.1 L →
    ∀ t, (matrixStack.points L (((κ t).map k).onPoints x)).rank = a t)
  (hn : (∀ t, J t ≤ m t - a t) →
    d + n + ∑ t, (m t - a t) * J t ≤ Nat.card (blockSubgroup.Place W.vertex))

include hcol hJ hd ha hn

omit [Fintype k] in
/-- The transcendence degree of a point where the first columns of the square blocks are zero. -/
theorem trdeg_range_add_le_natCard {L : Type} [Field L] [Algebra k L]
    (f : blockSubgroup.CoordinateRing W.vertex k →ₐ[k] L)
    (hfV : ((W.fromRefined (Web.kernelColumns κ J)).map k).onPoints
      (mapPoint f ((Web.kernelWeb κ J).universalPoint k)) ∈ V.1 L)
    (hfU : ((W.fromRefined (Web.kernelColumns κ J)).map k).onPoints
      (mapPoint f ((Web.kernelWeb κ J).universalPoint k)) ∉ U.1 L)
    (hfN : mapPoint f ((Web.kernelWeb κ J).universalPoint k) ∉
      (Web.nonzeroPart (Web.isBlockUnion_kernelEntries J hκ) k).1 L) :
    Algebra.trdeg k f.range + (n + ∑ t, m t * J t : ℕ) ≤
      Nat.card (blockSubgroup.Place W.vertex) := by
  let : Fintype W.Edge := Fintype.ofFinite W.Edge
  have hx := Web.onPoints_fromRefined (Web.kernelColumns κ J) f
  have hfV' : mapPoint f (W.universalPoint k) ∈ V.1 L := (congrArg (· ∈ V.1 L) hx).mp hfV
  have hfU' : mapPoint f (W.universalPoint k) ∉ U.1 L := fun h ↦
    hfU ((congrArg (· ∈ U.1 L) hx).mpr h)
  have h₀ (t) (i j : Fin (m t)) (hj : (j : ℕ) < J t) : matrixStack.points L
      (((κ t).map k).onPoints (mapPoint f (W.universalPoint k))) i j = 0 := by
    have h : Web.entryIdeal (Web.kernelEntries κ J)
        (mapPoint f ((Web.kernelWeb κ J).universalPoint k)) = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right hfN
    rw [← hx, Web.Corner.points_onPoints, Web.Hom.points_onPoints, ← Ideal.mem_bot, ← h]
    exact Ideal.subset_span
      ⟨(κ t).vertex, ((κ t).row i, (κ t).col j), ⟨t, rfl, ⟨i, rfl⟩, j, hj, rfl⟩, rfl⟩
  have h₁ := Web.trdeg_range_add_le hκ hcol hJ hd ha f hfV' hfU' h₀
  have h₂ (t) : a t ≤ m t - J t := ha L _ hfV' hfU' t ▸ rank_le_sub_of_forall_eq_zero (h₀ t)
  have h₃ : n + ∑ t, m t * J t = ∑ t, a t * J t + (n + ∑ t, (m t - a t) * J t) := by
    rw [add_left_comm, ← Finset.sum_add_distrib]
    refine congrArg (n + ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [← add_mul, Nat.add_sub_cancel' ((h₂ t).trans (Nat.sub_le _ _))]
  rw [h₃, Nat.cast_add, ← add_assoc]
  refine (add_le_add_left h₁ _).trans ?_
  exact_mod_cast (add_assoc _ _ _).symm.trans_le (hn fun t ↦ by have := h₂ t; have := hJ t; lia)

/-- **The sections of a piece with support in a closed substack** of dimension `d`, where the square
blocks have the ranks `a t`, lie in degrees at least `2 n`, if the codimension is at least the sum
of `n` and the numbers `(m t - a t) * J t`. -/
theorem isZero_closedCohomology_kernelPiece {q : Oˣ} (hq : (q : O) = Nat.card k) (u : Oˣ) {j : ℤ}
    (hj : j < 2 * n) : IsZero ((closedCohomology F O U V true j).obj
      (Web.kernelPiece J hκ F (adicQuotients ℓ O) (scalarAut _ u))) := by
  let ψ := (W.fromRefined (Web.kernelColumns κ J)).map k
  have hf : ψ.IsSmooth := W.isSmooth_fromRefined _ k
  obtain ⟨e⟩ := nonempty_derivedChartImage_closedPart_iso F hf O U
  refine IsZero.of_iso ?_ ((Charts.restriction F O V).mapIso
    ((Plus.homologyFunctor _ j).mapIso (e.app _)))
  refine isZero_restriction_derivedChartImage hf (fun i hi ↦ ?_) hj
  have : Finite (Web.kernelWeb κ J).Edge := ‹Finite W.Edge›
  refine Web.isZero_closedCohomology_nonzeroPart (W := Web.kernelWeb κ J) (F := F) (ℓ := ℓ) hq u
    (U := openPreimage ψ U) (V := openPreimage ψ V) (n := n)
      (Web.isBlockUnion_kernelEntries J hκ) ?_ (natCard_kernelEntries_le (κ := κ) hJ)
        (fun L _ _ f hfV hfU hfN ↦ ?_) hi
  · rintro _ p ⟨t, rfl, ⟨i, hi⟩, j, -, hj⟩
    exact hi ▸ hj ▸ (κ t).vertex_eq i j
  · exact trdeg_range_add_le_natCard hκ hcol hJ hd ha hn f (mem_openPreimage_iff.1 hfV)
      (fun h ↦ hfU (mem_openPreimage_iff.2 h)) hfN

end Support

/-- The shift of a piece, as a sum of squares and the degree of the level. -/
theorem sum_mul_sub_eq (J : ι → ℕ) (ε : ι → ℤˣ) : ∑ t, (J t * (J t - ε t) : ℤ) =
    (∑ t, J t ^ 2 : ℕ) - ∑ t, (ε t * J t : ℤ) := by
  rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by push_cast; ring

include hcol hJ

section

variable {q : Oˣ} (hq : (q : O) = Nat.card k) {u : Oˣ} {ε : ι → ℤˣ}
  {X : Plus (Charts.WeilSheaf (W.stack k) F O)} (e : X ≅ (Web.kernelPiece J hκ F (adicQuotients ℓ O)
    (scalarAut _ u))⟦(-∑ t, (J t * (J t - ε t) : ℤ))⟧)

include hq e

/-- The sections of a shifted piece with support in an irreducible closed substack of dimension `d`,
on an open part where the square blocks have constant ranks. -/
theorem isZero_closedCohomology_of_isComplementDim {U V : OpenPart (W.stack k)} {d : ℕ}
    (hU : Adic.IsIrreducibleComplement U) (hd : Adic.IsComplementDim U d) (hV : ¬ V.1 ≤ U.1)
    (ha : ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∈ V.1 L → x ∉ U.1 L →
      ∀ t, (matrixStack.points L (((κ t).map k).onPoints x)).rank = a t) {j : ℤ}
    (hj : j < Nat.card (blockSubgroup.Place W.vertex) - ∑ t, (ε t * J t : ℤ) - d) :
    IsZero ((closedCohomology F O U V true j).obj X) := by
  have h₁ := Web.add_sum_sq_le_natCard hκ hd hU hV ha
  obtain ⟨e'⟩ := nonempty_closedCohomology_shift_iso (U := U) (V := V) true
    (Web.kernelPiece J hκ F (adicQuotients ℓ O) (scalarAut _ u))
      (rfl : -∑ t, (J t * (J t - ε t) : ℤ) + j = _)
  refine IsZero.of_iso ?_ ((closedCohomology F O U V true j).mapIso e ≪≫ e')
  by_cases h : ∀ t, J t ≤ m t - a t
  · have h₃ : ∑ t, (m t - a t) * J t ≤ ∑ t, (m t - a t) ^ 2 :=
      Finset.sum_le_sum fun t _ ↦ (Nat.mul_le_mul_left _ (h t)).trans_eq (sq _).symm
    have h₄ : 2 * ∑ t, (m t - a t) * J t ≤ ∑ t, (m t - a t) ^ 2 + ∑ t, J t ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ ↦ (mul_assoc _ _ _).symm.trans_le (two_mul_le_add_sq _ _)
    refine isZero_closedCohomology_kernelPiece hκ hcol hJ hd ha (n := Nat.card
      (blockSubgroup.Place W.vertex) - d - ∑ t, (m t - a t) * J t) (fun _ ↦ by lia) hq u ?_
    rw [sum_mul_sub_eq]
    lia
  · exact isZero_closedCohomology_kernelPiece hκ hcol hJ hd ha (fun h' ↦ (h h').elim) hq u
      (n := (-∑ t, (J t * (J t - ε t) : ℤ) + j).toNat + 1) (by lia)

/-- **The pieces are perverse** up to a shift. Let the complex `X` be a piece with a twist and a
shift, and let it have the degrees that the ranks of the square blocks determine. Then the shift of
`X` by the dimension of the space minus the degree of the level is perverse. -/
theorem hasPerverseDegrees_of_iso_kernelPiece
    (hX : HasRankDegrees (fun t ↦ (κ t).map k) ε J X) :
    HasPerverseDegrees ℓ (((toSystem _ F O).mapDerivedPlus.obj X)⟦
      (Nat.card (blockSubgroup.Place W.vertex) - ∑ t, (ε t * J t : ℤ))⟧) := by
  refine hasPerverseDegrees_shift_toSystem fun U d hU hd ↦ ?_
  obtain ⟨V, a, hV, ha⟩ := exists_rank_eq (fun t ↦ (κ t).map k) hU.1
  have h₁ := Web.add_sum_sq_le_natCard hκ hd hU hV ha
  refine ⟨V, hV, fun j hj ↦ hX.restriction ha fun h ↦ ?_, fun j ↦
    isZero_closedCohomology_of_isComplementDim hκ hcol hJ hq e hU hd hV ha⟩
  rw [Finset.sum_add_distrib, sum_mul_sub_eq, ← Finset.mul_sum, ← Nat.cast_sum]
  have h₃ : 2 * ∑ t, J t * (m t - a t - J t) + ∑ t, J t ^ 2 ≤ ∑ t, (m t - a t) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (h t)
    rw [hb, Nat.add_sub_cancel_left]
    nlinarith
  lia

end

end FurtherNotions.WebsterWilliamson
